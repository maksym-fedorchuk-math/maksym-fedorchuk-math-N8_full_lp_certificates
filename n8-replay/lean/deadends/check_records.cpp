// Validate a batch in the producer's JSON format using integer arithmetic.
// The Python caller supplies K, the frozen input frontier, and the decompressed
// record bytes. The input matrix has entries in {-1,0,1}; 128-bit dot products
// permit arbitrary signed 64-bit certificate entries without overflow.
#include <algorithm>
#include <array>
#include <charconv>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
using Mask = unsigned __int128;
using Vec = std::array<int64_t,20>;
struct Signs { Mask neg=0, pos=0; };

struct VecHash {
  size_t operator()(Vec const& x) const noexcept {
    uint64_t h=1469598103934665603ull;
    for(auto v : x) h=(h^static_cast<uint64_t>(v))*1099511628211ull;
    return h;
  }
};
struct Context {
  const int8_t* K;
  const uint8_t* parents;
  uint8_t* seen;
  uint64_t* extras;
  size_t n;
  int k;
  std::unordered_map<Vec,Signs,VecHash> cache;
  Signs signs(Vec const& z) {
    auto it=cache.find(z);
    if(it!=cache.end()) return it->second;
    Signs s;
    for(int i=0;i<119;++i){
      __int128 dot=0;
      for(int j=0;j<20;++j)
        dot+=static_cast<__int128>(K[i*20+j])*z[j];
      if(dot<0)s.neg|=Mask(1)<<i;
      if(dot>0)s.pos|=Mask(1)<<i;
    }
    if(cache.size()>=65536) cache.clear();
    cache.emplace(z,s);
    return s;
  }
};
void need(bool p, const char* why) { if(!p)throw std::runtime_error(why); }
struct Reader {
  const char *p,*end;
  void ws(){while(p!=end && (*p==' '||*p=='\t'||*p=='\n'||*p=='\r'))++p;}
  void take(char ch){ws(); need(p!=end && *p==ch,"malformed JSON record");++p;}
  bool accept(char ch){ws(); if(p!=end && *p==ch){++p;return true;}return false;}
  int64_t integer(){
    ws(); int64_t val=0;
    auto v=std::from_chars(p,end,val);
    need(v.ec==std::errc() && v.ptr!=p,"malformed or out-of-range JSON integer");
    p=v.ptr;return val;
  }
  std::string_view string(){
    take('"');const char* a=p;
    while(p!=end && *p!='"')++p;
    need(p!=end,"missing JSON closing quote");
    return std::string_view(a,size_t(p++-a));
  }
  Mask mask(){
    auto text=string();need(text.size()>=3 && text.size()<=32 && text.substr(0,2)=="0x","invalid extension mask");
    Mask out=0;
    for(char c:text.substr(2)){
      int d= c>='0'&&c<='9'? c-'0':c>='a'&&c<='f'? c-'a'+10:-1;
      need(d>=0,"invalid mask digit");out=(out<<4)|d;
    }
    need((out>>119)==0,"extension mask exceeds the 119 partition IDs");
    return out;
  }
  void list(int64_t* out,int m){
    take('[');
    for(int j=0;j<m;++j){if(j)take(',');out[j]=integer();}
    take(']');
  }
};
extern "C" void* make_context(const int8_t* K,const uint8_t* parents,uint8_t* seen,
                              uint64_t* extras,size_t n,int k) {
  if(k<0 || k>12)return nullptr;
  return new Context{K,parents,seen,extras,n,k,{}};
}
extern "C" void drop_context(void* ptr){delete static_cast<Context*>(ptr);}
extern "C" int check_batch(void* ptr,const char* bytes,size_t length,int wave,int64_t* counts,
                            char* error,size_t error_size){
  Reader r{bytes,bytes+length};Context& ctx=*static_cast<Context*>(ptr);
  int64_t id=-1;
  try {
    std::fill(counts,counts+3,0);
    need(wave>0 && wave<128,"unsupported wave number");
    r.take('[');
    if(!r.accept(']')){
      do {
        r.take('[');id=r.integer();r.take(',');
        need(id>=0 && uint64_t(id)<ctx.n && !ctx.seen[id],"invalid or duplicated parent ID");
        Vec cell{};r.list(cell.data(),ctx.k);r.take(',');
        Mask pm=0;
        for(int j=0;j<ctx.k;++j){
          auto i=cell[j];
          need(i>=0 && i<119 && (j==0||cell[j-1]<i) &&
               i==ctx.parents[id*ctx.k+j],"parent labels differ from frontier");
          pm|=Mask(1)<<i;
        }
        Mask t=r.mask();need(!(t&pm),"parent and extra sets overlap");r.take(',');
        auto kind=r.string();r.take(',');
        if(kind=="dead"){
          Vec z{};r.list(z.data(),20);
          auto s=ctx.signs(z);
          need((s.neg&(pm|t))==0 && (s.pos&pm)!=0,
               "separator fails nonnegativity on the upper set or strictness on the parent");
          ++counts[0]; if(t==0)++counts[2];
          ctx.seen[id]=static_cast<uint8_t>(wave);
        }else{
          need(kind=="positive" && ctx.k && t==0,"incorrect childless-positive status");
          Vec a{};r.list(a.data(),ctx.k);
          for(int j=0;j<ctx.k;++j)need(a[j]>0,"childless design coefficient is not positive");
          for(int j=0;j<20;++j){
            __int128 dot=0;
            for(int i=0;i<ctx.k;++i)dot+=static_cast<__int128>(ctx.K[cell[i]*20+j])*a[i];
            need(dot==0,"childless design is not balanced");
          }
          ++counts[1];ctx.seen[id]=static_cast<uint8_t>(128+wave);
        }
        if(ctx.extras){
          ctx.extras[2*id]=static_cast<uint64_t>(t);
          ctx.extras[2*id+1]=static_cast<uint64_t>(t>>64);
        }
        r.take(']');
      } while(r.accept(','));
      r.take(']');
    }
    r.ws();need(r.p==r.end,"trailing bytes in JSON batch");
    return 0;
  }catch(const std::exception& ex){
    std::snprintf(error,error_size,"wave %d, parent %lld, byte %zu: %s",wave,
                  static_cast<long long>(id),size_t(r.p-bytes),ex.what());return 1;
  }
}
