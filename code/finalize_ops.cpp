// Parallel, restartable construction of the existing Anton incidence tables.
// Reuse the original byte ordering and buffered I/O without changing disk_ops.
#define main anton_original_disk_ops_main
#include "disk_ops.cpp"
#undef main
#include <limits>
#include <numeric>

using Key=std::array<unsigned char,256>;
using Range=std::array<U,2>;
using Pair=std::array<U,2>;

U mul(U a,U b){require(!b||a<=std::numeric_limits<U>::max()/b,"byte-count overflow");return a*b;}
void readat(int fd,void*target,size_t bytes,U offset){
 require(offset<=U(std::numeric_limits<off_t>::max())-bytes,"read offset overflow");
 auto p=static_cast<char*>(target);size_t done=0;
 while(done<bytes){ssize_t n=pread(fd,p+done,bytes-done,off_t(offset+done));if(n<0&&errno==EINTR)continue;require(n>0,"short positioned read");done+=size_t(n);}
}
void writeat(int fd,const void*source,size_t bytes,U offset){
 require(offset<=U(std::numeric_limits<off_t>::max())-bytes,"write offset overflow");
 auto p=static_cast<const char*>(source);size_t done=0;
 while(done<bytes){ssize_t n=pwrite(fd,p+done,bytes-done,off_t(offset+done));if(n<0&&errno==EINTR)continue;require(n>0,"positioned output write failed");done+=size_t(n);}
}
int keycmp(const unsigned char*a,const unsigned char*b,int k){for(int j=k-1;j>=0;--j)if(a[j]!=b[j])return a[j]<b[j]?-1:1;return 0;}
struct FD{
 int fd=-1;U bytes=0;
 FD(const fs::path&p,bool writing=false){fd=open(p.c_str(),writing?O_RDWR:O_RDONLY);require(fd>=0,"open: "+p.string());struct stat st;require(fstat(fd,&st)==0&&st.st_size>=0,"fstat");bytes=U(st.st_size);}
 ~FD(){if(fd>=0)close(fd);}
 FD(const FD&)=delete;FD&operator=(const FD&)=delete;
 void sync(){require(fsync(fd)==0,"fsync assembled output failed");}
};
struct PlanFile{
 FD f;U rows;int k;
 PlanFile(const fs::path&p,int width):f(p),rows(f.bytes/U(width+8)),k(width){require(f.bytes%U(k+8)==0,"truncated sorted input");}
 Key at(U row){require(row<rows,"plan row out of bounds");Key key{};readat(f.fd,key.data(),k,mul(row,k+8));return key;}
 U bound(U a,U b,const Key&key,bool upper){while(a<b){U mid=a+(b-a)/2;auto value=at(mid);int c=keycmp(value.data(),key.data(),k);if(c<0||(upper&&c==0))a=mid+1;else b=mid;}return a;}
};
struct Planner{
 int k;U target,shards=0,maximum=0,total=0;size_t n;
 std::vector<std::unique_ptr<PlanFile>>f;
 Output ranges,counts,firsts,lasts,inputrows;
 Planner(int width,const char*list,U goal,const fs::path&out):k(width),target(goal),
 ranges(out/"ranges.bin"),counts(out/"rows.bin"),firsts(out/"first.bin"),lasts(out/"last.bin"),inputrows(out/"input-rows.bin"){
  auto names=paths(list);n=names.size();require(n>0&&n<=256,"plan needs 1..256 sorted inputs");
  for(auto&name:names){f.emplace_back(new PlanFile(name,k));inputrows.num(f.back()->rows);total+=f.back()->rows;}
 }
 void emit(const std::vector<Range>&r,U rows){
  require(rows>0,"empty shard");Key low{},high{};bool have=false;
  for(size_t j=0;j<n;++j)if(r[j][0]<r[j][1]){auto a=f[j]->at(r[j][0]),b=f[j]->at(r[j][1]-1);if(!have||keycmp(a.data(),low.data(),k)<0)low=a;if(!have||keycmp(b.data(),high.data(),k)>0)high=b;have=true;}
  ranges.put(r.data(),mul(n,sizeof(Range)));counts.num(rows);firsts.put(low.data(),k);lasts.put(high.data(),k);++shards;maximum=std::max(maximum,rows);
 }
 void split(const std::vector<Range>&r,unsigned depth=0){
  U rows=0;for(auto x:r)rows+=x[1]-x[0];if(!rows)return;
  if(rows<=target){emit(r,rows);return;}require(depth<128,"partition recursion exceeded bound");
  std::vector<std::pair<Key,U>>mids;
  for(size_t j=0;j<n;++j)if(r[j][0]<r[j][1]){U count=r[j][1]-r[j][0];mids.push_back({f[j]->at(r[j][0]+count/2),count});}
  std::sort(mids.begin(),mids.end(),[&](auto&a,auto&b){return keycmp(a.first.data(),b.first.data(),k)<0;});
  U weight=0;Key pivot{};for(auto&m:mids){weight+=m.second;pivot=m.first;if(weight>=rows/2+rows%2)break;}
  std::vector<Range>left=r,right=r;U lrows=0;
  for(size_t j=0;j<n;++j){U cut=f[j]->bound(r[j][0],r[j][1],pivot,false);left[j][1]=right[j][0]=cut;lrows+=cut-r[j][0];}
  if(lrows==0){ // The pivot is the first key. Keep that entire key together.
   for(size_t j=0;j<n;++j){U cut=f[j]->bound(r[j][0],r[j][1],pivot,true);left[j][1]=right[j][0]=cut;}
   lrows=0;for(auto x:left)lrows+=x[1]-x[0];
  }
  if(lrows==0||lrows==rows){emit(r,rows);return;}
  split(left,depth+1);split(right,depth+1);
 }
 void run(){std::vector<Range>r;for(auto&x:f)r.push_back({0,x->rows});split(r);ranges.finish();counts.finish();firsts.finish();lasts.finish();inputrows.finish();
  std::cout<<"{\"rows\":"<<total<<",\"shards\":"<<shards<<",\"inputs\":"<<n<<",\"max_shard_rows\":"<<maximum<<",\"target_rows\":"<<target<<"}\n";
 }
};

std::vector<Range> getranges(const fs::path&path,U shard,U n){
 FD file(path);U width=mul(n,sizeof(Range));require(width&&file.bytes%width==0&&shard<file.bytes/width,"invalid range plan");
 std::vector<Range>r(n);readat(file.fd,r.data(),width,mul(shard,width));return r;
}
template<class F> U rangemerge(int k,const std::vector<std::string>&names,const std::vector<Range>&bounds,F consume){
 require(names.size()==bounds.size()&&names.size()<=256,"range input count differs");
 std::vector<std::unique_ptr<Reader>>r;std::vector<U>remaining;U expected=0;
 for(size_t j=0;j<names.size();++j){auto b=bounds[j];require(b[0]<=b[1]&&mul(b[1],k+8)<=fs::file_size(names[j]),"range exceeds sorted input");r.emplace_back(new Reader(names[j],k+8));require(lseek(r.back()->fd,off_t(mul(b[0],k+8)),SEEK_SET)>=0,"range seek failed");remaining.push_back(b[1]-b[0]);expected+=remaining.back();}
 auto greater=[&](size_t a,size_t b){int c=cmp(r[a]->r.data(),r[b]->r.data(),k);return c?c>0:a>b;};
 std::priority_queue<size_t,std::vector<size_t>,decltype(greater)>q(greater);
 for(size_t i=0;i<r.size();++i)if(remaining[i]){require(r[i]->next(),"short range input");--remaining[i];q.push(i);}
 U count=0;Key previous{};bool have=false;
 while(!q.empty()){auto i=q.top();q.pop();auto&x=r[i]->r;require(!have||cmp(previous.data(),x.data(),k)<=0,"unsorted range merge");consume(x.data());previous=x;have=true;++count;if(remaining[i]){require(r[i]->next(),"short range input");--remaining[i];q.push(i);}}
 require(count==expected,"range merge lost records");return count;
}

void make_shard(int k,const char*list,const fs::path&rangefile,U shard,U n,const fs::path&weights,U weightoffset,U parents,U d,U partrows,U cap,const fs::path&out){
 require(k>0&&k<=248&&d>U(k-1)&&partrows>0,"invalid shard layout");auto bounds=getranges(rangefile,shard,n);U expected=0;for(auto b:bounds)expected+=b[1]-b[0];
 require(expected<=cap,"indivisible canonical-key group exceeds shard memory limit; increase finalize-rows");
 require(expected<=SIZE_MAX/sizeof(Pair),"pair buffer exceeds address space");
 auto names=paths(list);require(names.size()==n,"shard input count differs");Map w(weights);require(w.bytes==weightoffset+mul(parents,8),"parent weight length");
 fs::create_directories(out);Output cells(out/"cells.bin"),coverage(out/"coverage.bin"),offsets(out/"offsets.bin"),edges(out/"incidence.bin");
 U nparts=(parents+partrows-1)/partrows;std::vector<U>partcounts(nparts,0);std::vector<Pair>pairs;pairs.reserve(expected);
 U children=0,total=0,inc=0,previous_edge=0;bool have=false,have_edge=false;Key key{};
 U rows=rangemerge(k,names,bounds,[&](const unsigned char*r){
  bool fresh=!have||memcmp(key.data(),r,k)!=0;
  if(fresh){if(have)coverage.num(total);cells.put(r,k);offsets.num(inc);memcpy(key.data(),r,k);have=true;++children;total=0;have_edge=false;}
  U edge;memcpy(&edge,r+k,8);require(edge/d<parents,"edge parent out of range");require(!have_edge||edge!=previous_edge,"duplicate parent/divisor incidence");previous_edge=edge;have_edge=true;
  U pw=w.get(weightoffset+mul(edge/d,8));require(pw>0&&pw<=362880,"invalid parent weight");require(total<=std::numeric_limits<U>::max()-pw,"coverage overflow");total+=pw;
  edges.num(edge);pairs.push_back({edge,children-1});++partcounts[(edge/d)/partrows];++inc;
 });
 if(have){coverage.num(total);}
 offsets.num(inc);require(rows==expected&&pairs.size()==rows,"shard row count differs");
 // Linear stable bucket distribution, with at most two bounded pair buffers.
 std::vector<U>prefix(nparts+1,0);for(U j=0;j<nparts;++j)prefix[j+1]=prefix[j]+partcounts[j];auto cursor=prefix;
 std::vector<Pair>bucket(rows);for(auto pair:pairs)bucket[cursor[(pair[0]/d)/partrows]++]=pair;
 std::vector<Pair>().swap(pairs);
 Output pairout(out/"pairs.bin"),partout(out/"parts.bin");pairout.put(bucket.data(),mul(rows,sizeof(Pair)));partout.put(prefix.data(),mul(prefix.size(),8));
 cells.finish();coverage.finish();offsets.finish();edges.finish();pairout.finish();partout.finish();
 std::cout<<"{\"rows\":"<<rows<<",\"children\":"<<children<<",\"parents\":"<<parents<<",\"part_rows\":"<<partrows<<",\"parts\":"<<nparts<<",\"shard\":"<<shard<<"}\n";
}

void copyat(const fs::path&source,FD&target,U start,U bytes){
 FD input(source);require(input.bytes==bytes&&start<=target.bytes&&bytes<=target.bytes-start,"assembly copy bounds differ");
 std::vector<char>buffer(8<<20);for(U offset=0;offset<bytes;){size_t n=size_t(std::min<U>(buffer.size(),bytes-offset));readat(input.fd,buffer.data(),n,offset);writeat(target.fd,buffer.data(),n,start+offset);offset+=n;}
}
void assemble(int k,const fs::path&source,const fs::path&target,const fs::path&layout,U shard,U nparts,U rows,U children,U allrows,U allchildren){
 require(k>0&&k<=248,"invalid assembly cell width");FD index(layout);U stride=mul(nparts+2,8);require(index.bytes%stride==0&&shard<index.bytes/stride,"assembly index out of bounds");
 std::vector<U>where(nparts+2);readat(index.fd,where.data(),stride,mul(shard,stride));U childbase=where[0],rowbase=where[1];
 require(childbase<=allchildren&&children<=allchildren-childbase&&rowbase<=allrows&&rows<=allrows-rowbase,"assembly range exceeds table");
 FD cells(target/"cells.bin",true),coverage(target/"coverage.bin",true),offsets(target/"offsets.bin",true),edges(target/"incidence.bin",true),pairs(target/"pairs.bin",true);
 require(cells.bytes==mul(allchildren,k)&&coverage.bytes==mul(allchildren,8)&&offsets.bytes==mul(allchildren+1,8)&&edges.bytes==mul(allrows,8)&&pairs.bytes==mul(allrows,16),"assembly table layout differs");
 copyat(source/"cells.bin",cells,mul(childbase,k),mul(children,k));copyat(source/"coverage.bin",coverage,mul(childbase,8),mul(children,8));copyat(source/"incidence.bin",edges,mul(rowbase,8),mul(rows,8));
 FD localoffsets(source/"offsets.bin");require(localoffsets.bytes==mul(children+1,8),"local offsets length differs");std::vector<U>buffer(1<<20);U terminal=0;readat(localoffsets.fd,&terminal,8,mul(children,8));require(terminal==rows,"local terminal offset differs");
 for(U first=0;first<children;){U n=std::min<U>(buffer.size(),children-first);readat(localoffsets.fd,buffer.data(),mul(n,8),mul(first,8));for(U j=0;j<n;++j){require(buffer[j]<rows,"local offset exceeds incidences");buffer[j]+=rowbase;}writeat(offsets.fd,buffer.data(),mul(n,8),mul(childbase+first,8));first+=n;}
 FD localpairs(source/"pairs.bin"),parts(source/"parts.bin");require(localpairs.bytes==mul(rows,16)&&parts.bytes==mul(nparts+1,8),"local pair layout differs");
 std::vector<U>prefix(nparts+1);readat(parts.fd,prefix.data(),parts.bytes,0);require(prefix.front()==0&&prefix.back()==rows,"local pair endpoints differ");
 std::vector<Pair>chunk(1<<19);U copied=0;
 for(U part=0;part<nparts;++part){require(prefix[part]<=prefix[part+1],"decreasing part offsets");U count=prefix[part+1]-prefix[part];require(where[part+2]<=allrows&&count<=allrows-where[part+2],"pair destination out of bounds");
  for(U pos=0;pos<count;){U n=std::min<U>(chunk.size(),count-pos);readat(localpairs.fd,chunk.data(),mul(n,16),mul(prefix[part]+pos,16));for(U j=0;j<n;++j){require(chunk[j][1]<children,"local child ID out of bounds");chunk[j][1]+=childbase;}writeat(pairs.fd,chunk.data(),mul(n,16),mul(where[part+2]+pos,16));pos+=n;copied+=n;}
 }
 require(copied==rows,"assembly lost pair records");cells.sync();coverage.sync();offsets.sync();edges.sync();pairs.sync();
 std::cout<<"{\"rows\":"<<rows<<",\"children\":"<<children<<",\"child_base\":"<<childbase<<",\"row_base\":"<<rowbase<<",\"shard\":"<<shard<<"}\n";
}

void map_slice(const fs::path&input,U firstrecord,U records,const fs::path&output,U start,U count,U d){
 require(d>0&&count<=SIZE_MAX/d/8,"parent map overflow");FD inputfile(input);require(mul(firstrecord,16)<=inputfile.bytes&&mul(records,16)<=inputfile.bytes-mul(firstrecord,16),"pair slice out of bounds");
 std::vector<int64_t>a(count*d,-1);std::vector<Pair>buffer(1<<19);U end=start+count;
 for(U pos=0;pos<records;){U n=std::min<U>(buffer.size(),records-pos);readat(inputfile.fd,buffer.data(),mul(n,16),mul(firstrecord+pos,16));
  for(U j=0;j<n;++j){auto&r=buffer[j];require(r[0]/d>=start&&r[0]/d<end,"pair partition mismatch");auto&x=a[r[0]-start*d];require(x==-1,"duplicate parent map slot");require(r[1]<=INT64_MAX,"child ID overflow");x=int64_t(r[1]);}pos+=n;
 }
 Output out(output);out.put(a.data(),mul(a.size(),8));out.finish();std::cout<<"{\"incidences\":"<<records<<"}\n";
}

int main(int argc,char**argv){try{
 uint16_t endian=1;require(*(uint8_t*)&endian==1,"little-endian host required");require(argc>=2,"missing operation");std::string op=argv[1];
 if(op=="version")std::cout<<"{\"format\":\"anton-parallel-finalize-v1\"}\n";
 else if(op=="plan"){require(argc==6,"plan k inputs target_rows output");int k=u(argv[2]);require(k>0&&k<=248&&u(argv[4])>0,"invalid plan parameters");fs::create_directories(argv[5]);Planner plan(k,argv[3],u(argv[4]),argv[5]);plan.run();}
 else if(op=="shard"){require(argc==14,"shard k inputs ranges index ninputs weights header parents divisors partrows cap output");make_shard(u(argv[2]),argv[3],argv[4],u(argv[5]),u(argv[6]),argv[7],u(argv[8]),u(argv[9]),u(argv[10]),u(argv[11]),u(argv[12]),argv[13]);}
 else if(op=="assemble"){require(argc==12,"assemble k source target layout shard nparts rows children allrows allchildren");assemble(u(argv[2]),argv[3],argv[4],argv[5],u(argv[6]),u(argv[7]),u(argv[8]),u(argv[9]),u(argv[10]),u(argv[11]));}
 else if(op=="map-slice"){require(argc==9,"map-slice input firstrecord records output firstparent parents divisors");map_slice(argv[2],u(argv[3]),u(argv[4]),argv[5],u(argv[6]),u(argv[7]),u(argv[8]));}
 else throw std::runtime_error("unknown parallel finalization operation: "+op);
 return 0;
 }catch(const std::exception&e){std::cerr<<"finalize_ops: "<<e.what()<<"\n";return 1;}}
