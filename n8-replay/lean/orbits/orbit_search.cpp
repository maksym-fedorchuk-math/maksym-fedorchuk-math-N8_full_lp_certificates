// Recover extension masks from deletion incidences, without retaining the candidate table.
// Compile: g++ -O3 -march=native -fopenmp -std=c++20 check_waves.cpp -o check_waves
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fcntl.h>
#include <immintrin.h>
#include <map>
#include <numeric>
#include <omp.h>
#include <string>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>
using namespace std;
using Byte=uint8_t; using U=uint32_t; using V=uint64_t;
static void check(bool c,const char *s){if(!c){fprintf(stderr,"ERROR %s\n",s);exit(2);}}
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
static double t0;
static void step(const char*s){printf("%.1fs  %s\n",now()-t0,s);fflush(stdout);}
struct Npy {
 int fd; size_t sz; unsigned char *data;
 Npy(const string &path,size_t expected){
  fd=open(path.c_str(),O_RDONLY);if(fd<0){perror(path.c_str());exit(2);}
  struct stat st;check(!fstat(fd,&st),"stat");sz=st.st_size;
  Byte *p=(Byte*)mmap(nullptr,sz,PROT_READ,MAP_PRIVATE,fd,0);check(p!=MAP_FAILED && sz>=12 && !memcmp(p,"\x93NUMPY",6),"npy header");
  size_t header=p[6]==1?10+U(p[8])+(U(p[9])<<8):12+U(p[8])+(U(p[9])<<8)+(U(p[10])<<16)+(U(p[11])<<24);
  check(header<=sz && sz-header==expected,"npy byte count");data=p+header;
 }
};
struct Mask {
 V a=0,b=0;
 void set(int i){if(i<64)a|=V(1)<<i;else b|=V(1)<<(i-64);}
 bool has(int i)const{return i<64?(a>>i)&1:(b>>(i-64))&1;}
 bool operator==(const Mask&) const=default;
};
// Eight equivariant marking colors. Equality is only a necessary filter for
// isomorphism; every successful lookup verifies the actual transformed set.
using Color=U __attribute__((vector_size(32)));
static Color pairColor[119][119],singleColor[119];
alignas(64) static Byte actions[40320][128]; static vector<uint16_t> ids(1<<24);
static U mix32(U x){x^=x>>16;x*=0x7feb352d;x^=x>>15;x*=0x846ca68b;return x^(x>>16);}
static V mix64(V x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
static int masks[119],ix[256];
static array<Byte,8> markingPermutation[40320];
static Mask fixedLabels[40320];
static map<vector<int>,pair<int,int>> classes;

void choose(int size,int next,int m,int &n){if(!size){masks[n]=m;ix[m]=ix[255^m]=n++;return;}for(int j=next;j<=7-size;j++)choose(size-1,j+1,m|(1<<j),n);}
void geometry(){
 int n=0;for(int size=2;size<=6;size++)choose(size,0,0,n);check(n==119,"partitions");
 for(int i=0;i<119;i++)for(int t=0;t<8;t++){
  int a=masks[i]; if(!(a&(1<<t)))a^=255;
  int la=__builtin_popcount(a);singleColor[i][t]=mix32(la+43);
  for(int j=0;j<119;j++){int b=masks[j];if(!(b&(1<<t)))b^=255;int lb=__builtin_popcount(b);
   int code=min(la,lb)*64+max(la,lb)*8+__builtin_popcount(a&b);pairColor[i][j][t]=mix32(code+551);
  }
 }
 array<int,8> p{0,1,2,3,4,5,6,7};int count=0;
 do{U packed=0;for(int j=0;j<8;j++){
     markingPermutation[count][j]=static_cast<Byte>(p[j]);
     packed|=U(p[j])<<(3*j);
  }ids[packed]=count;
  for(int i=0;i<119;i++){int m=0;for(int j=0;j<7;j++)if((masks[i]>>j)&1)m|=1<<p[j];actions[count][i]=ix[m];}
  for(int i=0;i<119;i++) if(actions[count][i]==i) fixedLabels[count].set(i);
  int seen=0;
  vector<int> type;
  for(int i=0;i<8;i++) if(!(seen&(1<<i))) {
   int length=0;
   for(int j=i;!(seen&(1<<j));j=p[j]) { seen|=1<<j; length++; }
   type.push_back(length);
  }
  sort(type.begin(),type.end());
  auto& cl=classes[type];cl.first=count;cl.second++;
  count++;
 }while(next_permutation(p.begin(),p.end()));
 check(count==40320,"S8");
}
static Color colorOf(const Byte* cell,int k){
 Color c{};for(int i=0;i<k;i++){int v=cell[i];c+=singleColor[v];for(int j=0;j<i;j++)c+=pairColor[v][cell[j]];}return c;
}
static Color allFacets(const Byte* cell,int k,Color* faces){
 Color c{};for(int i=0;i<k;i++)faces[i]=singleColor[cell[i]];
 for(int i=0;i<k;i++){int v=cell[i];c+=singleColor[v];for(int j=0;j<i;j++){Color d=pairColor[v][cell[j]];faces[i]+=d;faces[j]+=d;c+=d;}}
 for(int i=0;i<k;i++)faces[i]=c-faces[i];
 return c;
}
static V key(Color c){
 // Sum of coordinate-wise functions is invariant under reordering the markings.
 Color d=c^(c>>16);d*=U(0x7feb352d);d^=d>>15;d*=U(0x846ca68b);d^=d>>16;
 V sum=0;U sum2=0;for(int i=0;i<8;i++){sum+=V(d[i])*d[i];sum2+=d[i];}
 return mix64(sum^(V(sum2)<<32));
}
struct Mapping {U index;uint16_t perm;};
constexpr U NONE=~U(0);
struct Index {
 const Byte* cells;int k;U n;vector<U> slots;vector<V> keys;
 vector<Color> colors;vector<Mask> bits;
 const Byte* at(U i)const{return cells+size_t(i)*k;}
 bool maps(const Byte* face,int skip,uint16_t p,U target) const {
  const auto&a=actions[p];const Mask &b=bits[target];
  for(int j=0;j<k+(skip>=0);j++)if(j!=skip && !b.has(a[face[j]]))return false;
  return true;
 }
 template<class Visit> bool enumerate(const Byte*face,int skip, U target,const U* matching,int i,U used,U packed,Visit &visit)const{
  if(i==8){uint16_t p=ids[packed];return maps(face,skip,p,target) && visit(p);}
  U av=matching[i]&~used;
  while(av){U bit=av&-av;av-=bit;if(enumerate(face,skip,target,matching,i+1,used|bit,packed|(countr_zero(bit)<<(3*i)),visit)) return true;}
  return false;
 }
 bool matches(const Byte*face,int skip,Color c,U target,uint16_t& answer)const{
  U matching[8],used=0,packed=0;Color b=colors[target];
  for(int i=0;i<8;i++){
   U m=_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(_mm256_set1_epi32(c[i]),(__m256i)b)));
   matching[i]=m;U av=m&~used;if(!av)return false;U bit=av&-av;used|=bit;packed|=countr_zero(bit)<<(3*i);
  }
  uint16_t p=ids[packed];if(maps(face,skip,p,target)){answer=p;return true;}
  auto visit=[&](uint16_t perm){answer=perm;return true;};
  return enumerate(face,skip,target,matching,0,0,0,visit);
 }
 Mapping locate(const Byte* face,int skip,Color c)const{
  V h=key(c);size_t mask=slots.size()-1, s=h&mask;
  while(slots[s]!=NONE){U i=slots[s];uint16_t p;if(keys[i]==h && matches(face,skip,c,i,p))return {i,p};s=(s+1)&mask;}
  return{NONE,0};
 }
 template<class Func>void automorphisms(U i,Func f)const{
  U groups[8];Color c=colors[i];
  for(int j=0;j<8;j++)groups[j]=_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(_mm256_set1_epi32(c[j]),(__m256i)c)));
  auto visit=[&](uint16_t p){f(p);return false;};enumerate(at(i),-1,i,groups,0,0,0,visit);
 }
 Index(const Byte*p,int width,U count):cells(p),k(width),n(count),keys(n),colors(n),bits(n){
  size_t cap=1;while(cap<size_t(n)*3/2+1)cap*=2;slots.assign(cap,NONE);
  #pragma omp parallel for schedule(static)
  for(U i=0;i<n;i++){const Byte* c=at(i);for(int j=0;j<k;j++){check(c[j]<119 && (!j||c[j]>c[j-1]),"unordered parent");bits[i].set(c[j]);}
   colors[i]=colorOf(c,k);keys[i]=key(colors[i]);
  }
  size_t mask=cap-1;
  for(U i=0;i<n;i++){size_t s=keys[i]&mask;while(slots[s]!=NONE){U x=slots[s];uint16_t p;if(keys[i]==keys[x])check(!matches(at(i),-1,colors[i],x,p),"repeated orbit");s=(s+1)&mask;}slots[s]=i;}
 }
};
struct Autos {
 vector<U> ends; vector<uint16_t> elements;
 Autos(const Index& idx,const V*weights):ends(idx.n+1) {
  for(U i=0;i<idx.n;i++){check(weights[i]>0 && 40320%weights[i]==0,"invalid stored orbit weight");ends[i+1]=ends[i]+40320/weights[i];}
  elements.resize(ends.back());
  #pragma omp parallel for schedule(dynamic,256)
  for(U i=0;i<idx.n;i++){U j=ends[i];idx.automorphisms(i,[&](uint16_t p){check(j<ends[i+1],"orbit weight too large");elements[j++]=p;});check(j==ends[i+1],"orbit weight too small");}
 }
};
struct Chart {U face;uint16_t perm;};
struct alignas(64) Grade {Byte d[128]{};};
struct alignas(16) Bits {Mask crit,alive;};
static inline Mask query(const Grade *atlas,const Chart *cs,int k,Byte wave,Mask &initial){
#ifdef __AVX512VBMI__
 __m512i lo=_mm512_set1_epi8(char(255)),hi=lo;
 for(int i=0;i<k;i++){
  const Byte *table=atlas[cs[i].face].d;
  const Byte *perm=actions[cs[i].perm];
  __m512i x=_mm512_load_si512(table),y=_mm512_load_si512(table+64);
  lo=_mm512_min_epu8(lo,_mm512_permutex2var_epi8(x,_mm512_load_si512(perm),y));
  hi=_mm512_min_epu8(hi,_mm512_permutex2var_epi8(x,_mm512_load_si512(perm+64),y));
 }
 initial={_mm512_cmpneq_epu8_mask(lo,_mm512_setzero_si512()),_mm512_cmpneq_epu8_mask(hi,_mm512_setzero_si512())&((V(1)<<55)-1)};
 __m512i w=_mm512_set1_epi8(char(wave));
 return{_mm512_cmpge_epu8_mask(lo,w),_mm512_cmpge_epu8_mask(hi,w)&((V(1)<<55)-1)};
#else
 Mask m;for(int d=0;d<119;d++){Byte minimum=255;for(int i=0;i<k;i++)minimum=min(minimum,atlas[cs[i].face].d[actions[cs[i].perm][d]]);if(minimum)initial.set(d);if(minimum>=wave)m.set(d);}return m;
#endif
}
// Count the covered labelled cells preserved by g with no g-fixed member.
// They are precisely unions of nonsingleton cycles of g on the partitions.
static V coveredCycleUnions(const Index &parents, const vector<vector<Byte>> &cycles,
                            size_t start, vector<Byte> &cell) {
 int goal=parents.k+1;
 if(int(cell.size())==goal) {
  Color facets[16];
  allFacets(cell.data(),goal,facets);
  for(int j=0;j<goal;j++)
   if(parents.locate(cell.data(),j,facets[j]).index==NONE) return 0;
  return 1;
 }
 V result=0;
 for(size_t j=start;j<cycles.size();j++) {
  const auto &cycle=cycles[j];
  size_t old=cell.size();
  if(old+cycle.size()>size_t(goal)) continue;
  cell.insert(cell.end(),cycle.begin(),cycle.end());
  result+=coveredCycleUnions(parents,cycles,j+1,cell);
  cell.resize(old);
 }
 return result;
}
static V withoutFixedMember(const Index& parents) {
 V sum=0;
 for(const auto&[type,cl]:classes) {
  if(type.size()==8) continue; // identity fixes every partition
  const auto &action=actions[cl.first];
  Mask seen;
  vector<vector<Byte>> cycles;
  for(int i=0;i<119;i++) if(!seen.has(i)) {
   vector<Byte> cycle;
   for(int j=i;!seen.has(j);j=action[j]) {seen.set(j);cycle.push_back(j);}
   if(cycle.size()>1 && cycle.size()<=size_t(parents.k+1)) cycles.push_back(cycle);
  }
  vector<Byte> cell;
  sum+=cl.second*coveredCycleUnions(parents,cycles,0,cell);
 }
 return sum;
}
static string fmt(int k){char b[12];snprintf(b,sizeof(b),"%03d",k);return b;}
int main(int argc,char**argv){
 check(argc==10 || argc==11,"usage: binary run wave_directory k nprev nparents ncritical nnext threads pilot_count [expected_initial_orbit_count]");
 t0=now();string dir=argv[1],wd=argv[2];int k=atoi(argv[3]);U nf=stoul(argv[4]),n=stoul(argv[5]),ncrit=stoul(argv[6]),nn=stoul(argv[7]);omp_set_num_threads(atoi(argv[8]));
 U limit=stoul(argv[9]);bool pilot=limit && limit<n;if(!pilot)limit=n;
 bool burnside=argc==11; V units=1; for(int i=1;i<=k+1;i++) units=lcm(units,V(i));
 check(k>=1 && k<=15,"k range");
 string ds=dir+"/size-"+fmt(k+1)+"/",dp=dir+"/size-"+fmt(k)+"/",df=k==1?dir+"/initial/":dir+"/size-"+fmt(k-1)+"/";
 Npy fp(df+"frontier.npy",size_t(nf)*(k-1)), fw(df+"weights.npy",size_t(nf)*8), pp(dp+"frontier.npy",size_t(n)*k),
  pw(dp+"weights.npy",size_t(n)*8), cc(ds+"critical.npy",size_t(ncrit)*(k+1)), nnf(ds+"frontier.npy",size_t(nn)*(k+1)),
  waves(wd+"/wave-"+fmt(k)+".npy",n),extras(wd+"/extra-"+fmt(k)+".npy",size_t(n)*16);
 Npy prevwave(wd+"/wave-"+fmt(k-1)+".npy",nf);
 geometry();
 Index parents(pp.data,k,limit);step("all current parent orbits distinct");
 Index faces(fp.data,k-1,nf);step("facet orbit index complete");
 Autos fauto(faces,(const V*)fw.data);step("facet automorphism and orbit weights checked");
 vector<Grade> atlas(nf);vector<Chart> charts(size_t(limit)*k);
 #pragma omp parallel for schedule(dynamic,1024)
 for(U i=0;i<limit;i++){const Byte *p=pp.data+size_t(i)*k;Color fc[16];allFacets(p,k,fc);
  Byte w=waves.data[i]?waves.data[i]:255;
  for(int j=0;j<k;j++){
   auto hit=faces.locate(p,j,fc[j]);check(hit.index!=NONE,"input parent has missing deletion");
   check(prevwave.data[hit.index]==0,"input parent has a deleted facet");
   auto &chart=charts[size_t(i)*k+j];chart={hit.index,hit.perm};
   int d=actions[hit.perm][p[j]];
   for(U x=fauto.ends[hit.index];x<fauto.ends[hit.index+1];x++)
    atlas[hit.index].d[actions[fauto.elements[x]][d]]=w;
  }
 }
 step("all parent-deletion charts built");
 if(pilot)return 0;
 // Each atlas slot determines a unique parent orbit. The distinctness
 // check precedes the parallel writes, so rows cannot share a slot.
 vector<Bits> output(n);
 Autos pauto(parents,(const V*)pw.data);step("current automorphisms and orbit weights checked");
 for(int kind=0;kind<2;kind++){
  const Byte*ary=kind?nnf.data:cc.data;U count=kind?nn:ncrit;
  Index children(ary,k+1,count); // check distinctness within each published list
  for(U i=0;i<count;i++){const Byte*c=ary+size_t(i)*(k+1);Color fc[16];allFacets(c,k+1,fc);
   for(int j=0;j<k+1;j++){auto hit=parents.locate(c,j,fc[j]);check(hit.index!=NONE,"published child has missing parent");
    auto &b=output[hit.index];int d=actions[hit.perm][c[j]];
    for(U x=pauto.ends[hit.index];x<pauto.ends[hit.index+1];x++) (kind?b.alive:b.crit).set(actions[pauto.elements[x]][d]);
   }
  }
 }
 step("published critical and final child incidences reconstructed");
 V dead=0,live=0,firstedges=0,finaledges=0,savedextras=0,weighted=0,fixedUnits=0;
 #pragma omp parallel for reduction(+:dead,live,firstedges,finaledges,savedextras,weighted,fixedUnits) schedule(static)
 for(U i=0;i<n;i++){
  Byte w=waves.data[i]?waves.data[i]:255;
  Mask initial; Mask m=query(atlas.data(),charts.data()+size_t(i)*k,k,w,initial);
  Mask own=parents.bits[i],crit=output[i].crit,alive=output[i].alive;
  check(!(crit.a&alive.a) && !(crit.b&alive.b),"critical/retained overlap");
  m.a&=~(own.a|crit.a);m.b&=~(own.b|crit.b);
  if(w==255){live++;check(m.a || m.b,"unexplained live parent with no children");check(m==alive,"final live extension mask differs");finaledges+=popcount(m.a)+popcount(m.b);}
  else{dead++; const V *saved=(const V*)(extras.data+size_t(i)*16);
   if(!(m.a==saved[0] && m.b==saved[1])){fprintf(stderr,"parent %u wave %d reconstructed %llx:%llx archived %llx:%llx\n",i,w,(long long)m.b,(long long)m.a,(long long)saved[1],(long long)saved[0]);check(false,"archived dead-parent mask differs");}
   check(alive.a==0 && alive.b==0,"dead parent has final child");savedextras+=popcount(m.a)+popcount(m.b);
  }
  initial.a&=~own.a; initial.b&=~own.b;
  V first=popcount(initial.a)+popcount(initial.b);
  V weight=((const V*)pw.data)[i];
  firstedges+=first; weighted+=first*weight;
  if(burnside) for(U x=pauto.ends[i];x<pauto.ends[i+1];x++) {
   uint16_t perm=pauto.elements[x];
   if(perm==0) continue; // the identity is counted by weighted / (k+1)
   Mask fixed=fixedLabels[perm];
   int choices=popcount(initial.a&fixed.a)+popcount(initial.b&fixed.b);
   int multiplicity=1+popcount(own.a&fixed.a)+popcount(own.b&fixed.b);
   fixedUnits+=weight*choices*(units/multiplicity);
  }
 }
 check(weighted%(k+1)==0,"total labelled incidence count not divisible by child size");
 if(burnside) {
  // Each (cell,g) with a fixed member is counted once per fixed member
  // by the previous loop. Division by that multiplicity removes the flag.
  check(fixedUnits%units==0,"fixed-member counts were fractional");
  V identity=weighted/(k+1), fixedMember=fixedUnits/units, fixedFree=withoutFixedMember(parents);
  V sum=identity+fixedMember+fixedFree;
  check(sum%40320==0,"Burnside sum not divisible by |S8|");
  printf("BURNSIDE k=%d identity=%llu nonidentity_with_fixed_member=%llu without_fixed_member=%llu initially_covered_orbits=%llu\n",
      k,(unsigned long long)identity,(unsigned long long)fixedMember,(unsigned long long)fixedFree,(unsigned long long)(sum/40320));
  check(sum/40320==stoull(argv[10]),"initially covered orbit count differs from job");
 }
 printf("PASS k=%d parents=%u dead=%llu live=%llu critical_orbits=%u frontier_orbits=%u archived_dead_labelled_extras=%llu final_labelled_incidences=%llu initial_parent_label_incidences=%llu distinct_labelled_covered_cells=%llu seconds=%.1f\n",k,n,(unsigned long long)dead,(unsigned long long)live,ncrit,nn,(unsigned long long)savedextras,(unsigned long long)finaledges,(unsigned long long)firstedges,(unsigned long long)(weighted/(k+1)),now()-t0);
 return 0;
}
