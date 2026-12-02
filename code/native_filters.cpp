// Exact negative-row containment and modular full-row-rank certificates.
#include <array>
#include <unordered_set>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <new>
using I=int64_t;constexpr I prime=1000003;
struct Filters{int d,r;std::vector<I>K;std::array<std::unordered_set<uint32_t>,4>patterns;};
I power(I a,I n){I v=1;for(;n;n>>=1,a=a*a%prime)if(n&1)v=v*a%prime;return v;}
extern "C" {
void* filters_create(int d,int r,const I*K,int m,const uint8_t*rows){
 try{auto*f=new Filters;f->d=d;f->r=r;f->K.resize(d*r);
  for(int i=0;i<d*r;++i)f->K[i]=(K[i]%prime+prime)%prime;
  for(int i=0;i<m;++i){int n=rows[4*i];if(n<1||n>3){delete f;return nullptr;}uint32_t code=0;for(int j=0;j<n;++j)code|=uint32_t(rows[4*i+1+j])<<(8*j);f->patterns[n].insert(code);}return f;
 }catch(...){return nullptr;}
}
void filters_destroy(void*p){delete static_cast<Filters*>(p);}
int filters_batch(void*p,int n,int k,const uint8_t*cells,uint8_t*rowbad,uint8_t*independent,int ranks){
 try{auto*f=static_cast<Filters*>(p);if(!f||n<0||k<0)return 1;std::vector<I>A;
  for(int z=0;z<n;++z){auto*c=cells+z*k;bool bad=false;
   for(int i=0;i<k;++i){if(c[i]>=f->d||(i&&c[i]<=c[i-1]))return 2;
    bad|=f->patterns[1].count(c[i]);
    for(int j=i+1;j<k;++j){bad|=f->patterns[2].count(uint32_t(c[i])|(uint32_t(c[j])<<8));
     for(int h=j+1;h<k;++h)bad|=f->patterns[3].count(uint32_t(c[i])|(uint32_t(c[j])<<8)|(uint32_t(c[h])<<16));}
   }rowbad[z]=bad;independent[z]=0;
   if(!ranks||bad||k>f->r)continue;
   A.resize(k*f->r);for(int i=0;i<k;++i)std::copy_n(f->K.data()+c[i]*f->r,f->r,A.data()+i*f->r);
   int rank=0;for(int j=0;j<f->r&&rank<k;++j){int pivot=rank;while(pivot<k&&!A[pivot*f->r+j])++pivot;if(pivot==k)continue;
    if(pivot!=rank)for(int h=j;h<f->r;++h)std::swap(A[pivot*f->r+h],A[rank*f->r+h]);
    I inv=power(A[rank*f->r+j],prime-2);
    for(int i=rank+1;i<k;++i){I factor=A[i*f->r+j]*inv%prime;if(!factor)continue;for(int h=j;h<f->r;++h)A[i*f->r+h]=(A[i*f->r+h]-factor*A[rank*f->r+h]%prime+prime)%prime;}
    ++rank;
   }independent[z]=rank==k;
  }return 0;
 }catch(...){return 3;}
}
}
