/* Serial per-process adapter to bundled nauty 2.8.8. Same coloured graph,
 * partition, dense algorithm and options as pynauty 2.8.8.1.
 * No Python objects per graph; all labelled incidences survive orbit batching.
 */
#include "nauty.h"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define ND 256
#define NV 521
#define NW SETWORDSNEEDED(NV)
#define NC 2048
static int N,D,mask_to_id[512],splitmask[ND],root[ND],capture,callback_error;
static uint64_t factorial;
static graph adj[NV*NW],canon[NV*NW];
static int lab[NV],ptn[NV],orbits[NV];
static setword workspace[66*NW];
static unsigned char cache_keys[NC][ND];
static uint64_t cache_weights[NC];
static int cache_sizes[NC];
static uint64_t cache_hits;
static int find_root(int x){while(root[x]!=x){root[x]=root[root[x]];x=root[x];}return x;}
static void join(int a,int b){a=find_root(a);b=find_root(b);if(a!=b)root[b]=a;}
static int mapped(int id,const int *perm){
    int bits=splitmask[id],out=0;
    for(int v=0;v<N;v++)if(bits&(1<<v))out|=1<<perm[v];
    return mask_to_id[out];
}
static void generator(int count,int *perm,int *orb,int norb,int stab,int nv){
    (void)count;(void)orb;(void)norb;(void)stab;(void)nv;
    for(int i=0;i<D;i++){int j=mapped(i,perm);if(j<0){callback_error=1;return;}join(i,j);}
}
static int run(const unsigned char *cell,int k,int getcanon,uint64_t *weight){
    int nv=N+2*k,m=SETWORDSNEEDED(nv),all=(1<<N)-1;
    if(k<0||k>D||nv>NV)return 1;
    memset(adj,0,(size_t)nv*m*sizeof(graph));
    unsigned char seen[ND]={0};
    for(int j=0;j<k;j++){
        int id=cell[j];if(id>=D||seen[id])return 2;seen[id]=1;
        int bits=splitmask[id];
        for(int side=0;side<2;side++){
            int block=N+2*j+side,b=side?(all^bits):bits;
            for(int v=0;v<N;v++)if(b&(1<<v))ADDONEEDGE(adj,v,block,m);
        }
    }
    for(int v=0;v<nv;v++){lab[v]=v;ptn[v]=1;}
    ptn[N-1]=0;ptn[nv-1]=0;
    DEFAULTOPTIONS(options);
    options.defaultptn=FALSE;options.getcanon=getcanon;options.cartesian=TRUE;
    options.linelength=0;options.userautomproc=capture?generator:NULL;
    statsblk stats;callback_error=0;
    nauty(adj,lab,ptn,NULL,orbits,&options,&stats,workspace,66*m,m,nv,getcanon?canon:NULL);
    if(stats.errstatus||callback_error)return 3;
    double value=stats.grpsize1*pow(10.,stats.grpsize2);
    uint64_t order=(uint64_t)llround(value);
    if(order<1||order>factorial||factorial%order||fabs(value-order)>1e-6)return 4;
    *weight=factorial/order;return 0;
}
static size_t cache_slot(const unsigned char *cell,int k){
    uint64_t h=(uint64_t)k+1469598103934665603ULL;
    for(int j=0;j<k;j++)h=(h^cell[j])*1099511628211ULL;
    return (size_t)(h%NC);
}
static void remember(const unsigned char *cell,int k,uint64_t weight){
    size_t s=cache_slot(cell,k);cache_sizes[s]=k;cache_weights[s]=weight;memcpy(cache_keys[s],cell,k);
}
static int canonicalize(const unsigned char *cell,int k,unsigned char *out,uint64_t *weight){
    int rc=run(cell,k,TRUE,weight);if(rc)return rc;
    int perm[9],a=0;
    for(int v=0;v<N+2*k;v++)if(lab[v]<N)perm[lab[v]]=a++;
    if(a!=N)return 5;
    for(int j=0;j<k;j++){int id=mapped(cell[j],perm);if(id<0)return 6;out[j]=(unsigned char)id;}
    for(int j=1;j<k;j++){unsigned char v=out[j];int i=j;while(i&&out[i-1]>v){out[i]=out[i-1];i--;}out[i]=v;}
    remember(out,k,*weight);return 0;
}
int cells_init(int n,int d,const uint16_t *masks){
    if(n<6||n>9||d<1||d>ND)return 1;N=n;D=d;factorial=1;
    for(int i=2;i<=N;i++)factorial*=i;
    for(int i=0;i<512;i++)mask_to_id[i]=-1;
    for(int i=0;i<D;i++){splitmask[i]=masks[i];mask_to_id[masks[i]]=i;mask_to_id[((1<<N)-1)^masks[i]]=i;}
    for(int i=0;i<NC;i++)cache_sizes[i]=-1;
    cache_hits=0;capture=0;nauty_check(WORDSIZE,SETWORDSNEEDED(NV),NV,NAUTYVERSIONID);return 0;
}
int cells_batch(const unsigned char *cells,size_t count,int k,int mode,unsigned char *out,uint64_t *weights){
    if(k<0||k>D||mode<1||mode>3)return 1;capture=0;
    for(size_t j=0;j<count;j++){
        const unsigned char *c=cells+j*k;uint64_t w;int rc;
        if(mode==2){size_t s=cache_slot(c,k);
            if(cache_sizes[s]==k&&!memcmp(cache_keys[s],c,k)){w=cache_weights[s];cache_hits++;rc=0;}
            else{rc=run(c,k,FALSE,&w);if(!rc)remember(c,k,w);}
        }else rc=canonicalize(c,k,out+j*k,&w);
        if(rc)return rc;weights[j]=w;
    }return 0;
}
/* Counters: labelled rows, representative children, parent aut calls, cache hits. */
int cells_extensions(const unsigned char *parents,const uint64_t *pweights,size_t p,int k,
        const unsigned char *good,int ngood,int batch_orbits,unsigned char *out,uint64_t *counts){
    if(k<0||k>D||ngood<k||ngood>D)return 1;
    size_t pos=0;uint64_t reps=0,autcalls=0;
    unsigned char allowed[ND]={0};for(int j=0;j<ngood;j++){if(good[j]>=D||allowed[good[j]])return 2;allowed[good[j]]=1;}
    for(size_t a=0;a<p;a++){
        const unsigned char *par=parents+a*k;unsigned char used[ND]={0};
        for(int j=0;j<k;j++){if(par[j]>=D||used[par[j]]||!allowed[par[j]])return 2;used[par[j]]=1;}
        for(int i=0;i<D;i++)root[i]=i;
        if(batch_orbits&&(!pweights||pweights[a]!=factorial)){
            capture=1;uint64_t w;int rc=run(par,k,FALSE,&w);capture=0;if(rc)return rc;
            if(pweights&&pweights[a]!=w)return 7;autcalls++;
        }
        for(int i=0;i<D;i++)if(allowed[i]&&!used[i]){
            int r=find_root(i);if(!allowed[r]||used[r])return 8;
        }
        int representative[ND];for(int i=0;i<D;i++)representative[i]=-1;
        unsigned char saved[ND][ND],child[ND];if(k)memcpy(child,par,k);
        for(int id=0;id<D;id++)if(allowed[id]&&!used[id]){
            int r=batch_orbits?find_root(id):id;
            if(representative[r]<0){child[k]=(unsigned char)id;uint64_t w;
                int rc=canonicalize(child,k+1,saved[r],&w);if(rc)return rc;representative[r]=id;reps++;
            }
            memcpy(out+pos*(k+1),saved[r],k+1);pos++;
        }
    }
    counts[0]=pos;counts[1]=reps;counts[2]=autcalls;counts[3]=cache_hits;return 0;
}
uint64_t cells_cache_hits(void){return cache_hits;}
/* Return canonical cells, full divisor transports and original-face divisor
 * orbit labels in one nauty traversal. Used for exact incidence recovery. */
int cells_analyze(const unsigned char *cells,size_t count,int k,unsigned char *out,
        unsigned char *images,unsigned char *roots,uint64_t *weights){
    if(k<0||k>D)return 1;
    for(size_t j=0;j<count;j++){
        for(int i=0;i<D;i++)root[i]=i;
        capture=1;int rc=canonicalize(cells+j*k,k,out+j*k,weights+j);capture=0;
        if(rc)return rc;
        int perm[9],a=0;
        for(int v=0;v<N+2*k;v++)if(lab[v]<N)perm[lab[v]]=a++;
        if(a!=N)return 5;
        for(int i=0;i<D;i++){
            images[j*D+i]=(unsigned char)mapped(i,perm);
            roots[j*D+i]=(unsigned char)find_root(i);
        }
    }return 0;
}
