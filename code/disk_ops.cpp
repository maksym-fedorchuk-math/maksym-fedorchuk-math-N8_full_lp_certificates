// Bounded external merge and incidence propagation. Linux/POSIX, little endian.
#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <list>
#include <memory>
#include <queue>
#include <stdexcept>
#include <string>
#include <vector>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
namespace fs=std::filesystem;
using U=uint64_t;
void require(bool x,const std::string&s){if(!x)throw std::runtime_error(s);}
U u(const char*s){return std::stoull(s);}
void syncfile(const fs::path&p){int fd=open(p.c_str(),O_RDONLY);require(fd>=0,"open for fsync: "+p.string());int r=fsync(fd);close(fd);require(r==0,"fsync failed");}
struct Map{
 int fd=-1;size_t bytes=0;unsigned char*p=nullptr;bool write=false;
 Map(const fs::path&path,bool writable=false):write(writable){fd=open(path.c_str(),writable?O_RDWR:O_RDONLY);require(fd>=0,"cannot map "+path.string());struct stat st;require(fstat(fd,&st)==0,"fstat");bytes=st.st_size;if(bytes){void*q=mmap(nullptr,bytes,writable?PROT_READ|PROT_WRITE:PROT_READ,MAP_SHARED,fd,0);require(q!=MAP_FAILED,"mmap");p=(unsigned char*)q;}}
 ~Map(){if(p)munmap(p,bytes);if(fd>=0)close(fd);}
 void sync(){if(write&&p)require(msync(p,bytes,MS_SYNC)==0,"msync");if(write)require(fsync(fd)==0,"fsync mapped file");}
 U get(U i)const{require(i<=bytes&&bytes-i>=8,"mapped read out of bounds");U z;memcpy(&z,p+i,8);return z;}
};
struct Output{
 fs::path path;std::vector<char>buf;int fd=-1;size_t used=0;
 Output(fs::path p):path(p),buf(1<<20){fd=open(p.c_str(),O_WRONLY|O_CREAT|O_TRUNC,0660);require(fd>=0,"output "+p.string());}
 ~Output(){if(fd>=0)close(fd);}
 void flush(){size_t done=0;while(done<used){ssize_t n=write(fd,buf.data()+done,used-done);if(n<0&&errno==EINTR)continue;require(n>0,"output write failed");done+=n;}used=0;}
 void put(const void*p,size_t n){auto b=(const char*)p;while(n){size_t take=std::min(n,buf.size()-used);memcpy(buf.data()+used,b,take);used+=take;b+=take;n-=take;if(used==buf.size())flush();}}
 void num(U x){put(&x,8);}
 void finish(){flush();require(fsync(fd)==0,"output fsync failed");require(close(fd)==0,"output close failed");fd=-1;}
};
struct Reader{
 int fd=-1;std::vector<char>buf;std::array<unsigned char,256>r{};int width;size_t used=0,valid=0;
 Reader(const fs::path&p,int w):buf(((1<<16)/w)*w),width(w){require(w>0&&w<=256,"record width");fd=open(p.c_str(),O_RDONLY);require(fd>=0,"input "+p.string());require(fs::file_size(p)%w==0,"truncated sorted run");}
 ~Reader(){if(fd>=0)close(fd);}
 bool next(){if(used==valid){used=valid=0;while(valid<buf.size()){ssize_t n=read(fd,buf.data()+valid,buf.size()-valid);if(n<0&&errno==EINTR)continue;require(n>=0,"sorted input read failed");if(!n)break;valid+=n;}require(valid%width==0,"short sorted record");if(!valid)return false;}memcpy(r.data(),buf.data()+used,width);used+=width;return true;}
};
int cmp(const unsigned char*a,const unsigned char*b,int k){for(int j=k-1;j>=0;--j)if(a[j]!=b[j])return a[j]<b[j]?-1:1;U x,y;memcpy(&x,a+k,8);memcpy(&y,b+k,8);return x<y?-1:x>y?1:0;}
std::vector<std::string> paths(const char*list){std::ifstream f(list);require(bool(f),"input list");std::vector<std::string>v;std::string s;while(std::getline(f,s))if(!s.empty())v.push_back(s);return v;}
template<class F> U merge(int k,const char*list,F consume){
 auto names=paths(list);require(names.size()<=256,"merge fan-in exceeds 256");std::vector<std::unique_ptr<Reader>>r;
 for(auto&s:names)r.emplace_back(new Reader(s,k+8));
 auto greater=[&](size_t a,size_t b){int c=cmp(r[a]->r.data(),r[b]->r.data(),k);return c?c>0:a>b;};
 std::priority_queue<size_t,std::vector<size_t>,decltype(greater)>q(greater);
 for(size_t i=0;i<r.size();++i)if(r[i]->next())q.push(i);
 U count=0;std::array<unsigned char,256>prev{};bool have=false;
 while(!q.empty()){auto i=q.top();q.pop();auto&x=r[i]->r;require(!have||cmp(prev.data(),x.data(),k)<=0,"unsorted input/merge");consume(x.data());prev=x;have=true;++count;if(r[i]->next())q.push(i);}
 return count;
}
struct Parts{
 struct Part{std::vector<std::array<U,2>>buf;std::unique_ptr<std::ofstream>f;U age=0;};
 fs::path root;std::vector<Part>parts;size_t cap,opened=0;U clock=0;
 Parts(fs::path p,size_t n):root(p),parts(n){fs::create_directories(p);cap=std::max<size_t>(1,(64ull<<20)/std::max<size_t>(1,n)/16);for(auto&x:parts)x.buf.reserve(cap);}
 fs::path path(size_t j){return root/(std::to_string(j)+".bin");}
 void flush(size_t j){auto&x=parts[j];if(x.buf.empty())return;
  if(!x.f){if(opened>=256){size_t old=parts.size();for(size_t a=0;a<parts.size();++a)if(parts[a].f&&(old==parts.size()||parts[a].age<parts[old].age))old=a;parts[old].f->flush();require(bool(*parts[old].f),"part flush");parts[old].f.reset();--opened;}
   x.f.reset(new std::ofstream(path(j),std::ios::binary|std::ios::app));require(bool(*x.f),"part open");++opened;}
  x.age=++clock;x.f->write((char*)x.buf.data(),x.buf.size()*16);require(bool(*x.f),"part write");x.buf.clear();}
 void add(size_t j,U edge,U child){require(j<parts.size(),"parent partition index");parts[j].buf.push_back({edge,child});if(parts[j].buf.size()>=cap)flush(j);}
 void finish(){for(size_t j=0;j<parts.size();++j){flush(j);if(parts[j].f){parts[j].f->flush();require(bool(*parts[j].f),"part flush");parts[j].f.reset();}if(!fs::exists(path(j))){std::ofstream f(path(j),std::ios::binary);}syncfile(path(j));}}
};
void finalize(int k,const char*list,const fs::path&out,const fs::path&weights,U offset,U parents,U d,U partrows){
 require(k>0&&k<=248&&d>0&&partrows>0,"invalid finalization layout");
 fs::create_directories(out);Map w(weights);require(w.bytes==offset+parents*8,"parent weight length");
 Output cells(out/"cells.bin"),coverage(out/"coverage.bin"),offsets(out/"offsets.bin"),edges(out/"incidence.bin");Parts parts(out/"pairs",(parents+partrows-1)/partrows);
 std::array<unsigned char,256>key{};bool have=false;U children=0,total=0,inc=0,previous_edge=0;bool have_edge=false;
 U rows=merge(k,list,[&](const unsigned char*r){bool fresh=!have||memcmp(key.data(),r,k)!=0;
  if(fresh){if(have)coverage.num(total);cells.put(r,k);offsets.num(inc);memcpy(key.data(),r,k);have=true;++children;total=0;have_edge=false;}
  U edge;memcpy(&edge,r+k,8);require(edge/d<parents,"edge parent out of range");require(!have_edge||edge!=previous_edge,"duplicate parent/divisor incidence");previous_edge=edge;have_edge=true;
  U pw=w.get(offset+(edge/d)*8);require(pw>0&&pw<=362880,"invalid parent weight");total+=pw;
  edges.num(edge);parts.add((edge/d)/partrows,edge,children-1);++inc;
 });
 if(have)coverage.num(total);
 offsets.num(inc);cells.finish();coverage.finish();offsets.finish();edges.finish();parts.finish();
 std::cout<<"{\"rows\":"<<rows<<",\"children\":"<<children<<",\"parents\":"<<parents<<",\"part_rows\":"<<partrows<<"}\n";
}
void buildmap(const fs::path&input,const fs::path&output,U start,U count,U d){
 require(count<=SIZE_MAX/d/8,"parent map overflow");std::vector<int64_t>a(count*d,-1);std::ifstream f(input,std::ios::binary);require(bool(f),"pairs input");require(fs::file_size(input)%16==0,"truncated pairs");std::array<U,2>r;U rows=0;
 while(f.read((char*)r.data(),16)){require(r[0]>=start*d&&r[0]<(start+count)*d,"partition mismatch");auto&x=a[r[0]-start*d];require(x==-1,"duplicate parent map slot");require(r[1]<=INT64_MAX,"child id overflow");x=(int64_t)r[1];++rows;}
 require(f.eof(),"pairs read");Output out(output);out.put(a.data(),a.size()*8);out.finish();std::cout<<"{\"incidences\":"<<rows<<"}\n";
}
void propagate(const fs::path&table,const fs::path&maps,U p,U c,U d,U partrows,const fs::path&before,const fs::path&after,const fs::path&alivepath,const fs::path&pendingpath,const fs::path&changedpath){
 Map olddead(before),dead(after),alive(alivepath,true),pending(pendingpath,true),changed(changedpath,true),offs(table/"offsets.bin"),edges(table/"incidence.bin");
 require(olddead.bytes==p&&dead.bytes==p&&pending.bytes==p&&alive.bytes==c&&changed.bytes==c,"propagation flag length");require(offs.bytes==(c+1)*8,"offset length");U lost=0,newdead=0;
 for(U start=0;start<p;start+=partrows){U stop=std::min(p,start+partrows);bool any=false;for(U i=start;i<stop;++i)if(dead.p[i]&&!olddead.p[i]){any=true;break;}if(!any)continue;
  Map m(maps/(std::to_string(start/partrows)+".bin"));require(m.bytes==(stop-start)*d*8,"parent map length");
  for(U i=start;i<stop;++i)if(dead.p[i]&&!olddead.p[i]){++newdead;for(U j=0;j<d;++j){U id=m.get(((i-start)*d+j)*8);if(id==UINT64_MAX)continue;require(id<c,"child id out of range");if(alive.p[id]){alive.p[id]=0;changed.p[id]=1;++lost;}}}
 }
 for(U child=0;child<c;++child)if(changed.p[child]){U a=offs.get(child*8),b=offs.get((child+1)*8);require(a<=b&&b<=edges.bytes/8,"bad incidence offsets");for(U j=a;j<b;++j){U parent=edges.get(j*8)/d;require(parent<p,"bad parent id");if(!dead.p[parent])pending.p[parent]=1;}}
 U todo=0;for(U i=0;i<p;++i)todo+=bool(pending.p[i]);alive.sync();pending.sync();changed.sync();std::cout<<"{\"new_dead\":"<<newdead<<",\"removed_children\":"<<lost<<",\"pending\":"<<todo<<"}\n";
}
// Compute sparse transition lists without mutating committed flags. Sparse
// temporary marker files deduplicate IDs; no child/parent-wide scan is needed.
void delta(const fs::path&table,const fs::path&maps,U p,U c,U d,U partrows,const fs::path&deadpath,const fs::path&alivepath,const fs::path&newdeadpath,const fs::path&rejectpath,const fs::path&out,const fs::path&prior={}){
 fs::create_directories(out);
 auto marker=[&](const fs::path&path,U bytes){int fd=open(path.c_str(),O_RDWR|O_CREAT|O_TRUNC,0660);require(fd>=0,"marker open");require(ftruncate(fd,bytes)==0,"marker allocation");close(fd);};
 marker(out/"seen-children.tmp",c);marker(out/"seen-parents.tmp",p);marker(out/"newdead.tmp",p);
 Map dead(deadpath),alive(alivepath),nds(newdeadpath),reject(rejectpath),seen(out/"seen-children.tmp",true),pending(out/"seen-parents.tmp",true),fresh(out/"newdead.tmp",true),offs(table/"offsets.bin"),edges(table/"incidence.bin");
 require(dead.bytes==p&&alive.bytes==c&&nds.bytes%8==0&&reject.bytes%8==0&&offs.bytes==(c+1)*8&&edges.bytes%8==0,"delta layout");
 U newdead=0,lost=0,todo=0;Output removed(out/"removed.bin"),next(out/"pending.bin");
 for(U a=0;a<nds.bytes;a+=8){U i=nds.get(a);require(i<p&&!dead.p[i]&&!fresh.p[i],"invalid/duplicate newly dead parent");fresh.p[i]=1;++newdead;}
 if(!prior.empty()){Map prev(prior);require(prev.bytes%8==0,"prior pending layout");for(U a=0;a<prev.bytes;a+=8){U i=prev.get(a);require(i<p,"prior pending id");if(!dead.p[i]&&!fresh.p[i]&&!pending.p[i]){pending.p[i]=1;next.num(i);++todo;}}}
 auto drop=[&](U child){require(child<c,"bad removed child");if(!alive.p[child]||seen.p[child])return;seen.p[child]=1;removed.num(child);++lost;
  U a=offs.get(child*8),b=offs.get((child+1)*8);require(a<=b&&b<=edges.bytes/8,"bad incidence offsets");
  for(U j=a;j<b;++j){U parent=edges.get(j*8)/d;require(parent<p,"bad parent");if(!dead.p[parent]&&!fresh.p[parent]&&!pending.p[parent]){pending.p[parent]=1;next.num(parent);++todo;}}
 };
 for(U a=0;a<reject.bytes;a+=8)drop(reject.get(a));
 std::unique_ptr<Map>m;U lastpart=UINT64_MAX;
 for(U a=0;a<nds.bytes;a+=8){U i=nds.get(a),part=i/partrows,first=part*partrows;
  if(part!=lastpart){m.reset(new Map(maps/(std::to_string(part)+".bin")));require(m->bytes==std::min(partrows,p-first)*d*8,"delta map length");lastpart=part;}
  for(U j=0;j<d;++j){U id=m->get(((i-first)*d+j)*8);if(id!=UINT64_MAX)drop(id);}
 }
 removed.finish();next.finish();
 for(auto name:{"seen-children.tmp","seen-parents.tmp","newdead.tmp"})fs::remove(out/name);
 std::cout<<"{\"new_dead\":"<<newdead<<",\"removed_children\":"<<lost<<",\"pending\":"<<todo<<"}\n";
}
int main(int argc,char**argv){try{
 uint16_t test=1;require(*(uint8_t*)&test==1,"little-endian host required");require(argc>=2,"missing operation");std::string op=argv[1];
 if(op=="version"){std::cout<<"{\"format\":\"anton-disk-incidence-v1\"}\n";}
 else if(op=="merge"){require(argc==5,"merge k list output");int k=u(argv[2]);require(k>0&&k<=248,"invalid cell width");Output out(argv[4]);U n=merge(k,argv[3],[&](const unsigned char*r){out.put(r,k+8);});out.finish();std::cout<<"{\"rows\":"<<n<<"}\n";}
 else if(op=="finalize"){require(argc==10,"finalize arguments");finalize(u(argv[2]),argv[3],argv[4],argv[5],u(argv[6]),u(argv[7]),u(argv[8]),u(argv[9]));}
 else if(op=="map"){require(argc==7,"map input output start count d");buildmap(argv[2],argv[3],u(argv[4]),u(argv[5]),u(argv[6]));}
 else if(op=="propagate"){require(argc==13,"propagate arguments");propagate(argv[2],argv[3],u(argv[4]),u(argv[5]),u(argv[6]),u(argv[7]),argv[8],argv[9],argv[10],argv[11],argv[12]);}
 else if(op=="delta"){require(argc==13||argc==14,"delta arguments");delta(argv[2],argv[3],u(argv[4]),u(argv[5]),u(argv[6]),u(argv[7]),argv[8],argv[9],argv[10],argv[11],argv[12],argc==14?fs::path(argv[13]):fs::path());}
 else throw std::runtime_error("unknown operation");
 return 0;
 }catch(const std::exception&e){std::cerr<<"disk_ops: "<<e.what()<<"\n";return 1;}}
