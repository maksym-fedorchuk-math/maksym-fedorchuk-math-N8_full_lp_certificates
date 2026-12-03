// Untrusted producer of transporters and purported stabilizer elements.
// OrbitHints.lean checks the hints using the original input cells.
#define main previous_replay_main
#include "orbit_search.cpp"
#undef main
#include <fstream>
#include <stdexcept>
template<class T> void writeFile(const string& path, const vector<T>& v){
 std::ofstream out(path,std::ios::binary);
 out.write(reinterpret_cast<const char*>(v.data()),std::streamsize(sizeof(T)*v.size()));
 if(!out) throw std::runtime_error("Failed to write "+path);
}
static void charts(const Index& prev,const Npy& records,U n,int k,const string& output){
 vector<U> idx(size_t(n)*k);
 vector<uint16_t> perm(size_t(n)*k);
 #pragma omp parallel for schedule(dynamic,1024)
 for(U i=0;i<n;i++){
   const Byte* p=records.data+size_t(i)*k;Color col[16];allFacets(p,k,col);
   for(int j=0;j<k;j++){
     auto hit=prev.locate(p,j,col[j]);check(hit.index!=NONE,"no proposed transporter");
     idx[size_t(i)*k+j]=hit.index;perm[size_t(i)*k+j]=hit.perm;
   }
 }
 writeFile(output+".idx",idx);writeFile(output+".perm",perm);
}
int main(int argc,char**argv){
 check(argc==5,"usage: export_hints RUN CACHE COUNTS THREADS");
 string root=argv[1],out=argv[2];std::ifstream counts(argv[3]);omp_set_num_threads(atoi(argv[4]));
 geometry();
 vector<uint16_t> all(40320); iota(all.begin(),all.end(),0);
 writeFile(out+"/000.aut",all);writeFile(out+"/000.off",vector<U>{0,40320});
 for(int k=1;k<=13;k++){
  U np,n,nc;counts>>np>>n>>nc;check(bool(counts),"invalid counts file");
  string level=fmt(k),prev=k==1?"initial":"size-"+fmt(k-1),cur="size-"+level;
  Npy f(root+"/"+prev+"/frontier.npy",size_t(np)*(k-1)),p(root+"/"+cur+"/frontier.npy",size_t(n)*k),
       w(root+"/"+cur+"/weights.npy",size_t(n)*8),c(root+"/"+cur+"/critical.npy",size_t(nc)*k);
  {
    Index faces(f.data,k-1,np);
    charts(faces,p,n,k,out+"/"+level);
    charts(faces,c,nc,k,out+"/"+level+"c");
  }
  Index current(p.data,k,n); Autos autos(current,(const V*)w.data);
  for(U i=0;i<n;i++)sort(autos.elements.begin()+autos.ends[i],autos.elements.begin()+autos.ends[i+1]);
  writeFile(out+"/"+level+".off",autos.ends);writeFile(out+"/"+level+".aut",autos.elements);
  printf("level %d: %u frontier, %u critical; hints exported\n",k,n,nc);fflush(stdout);
 }
}
