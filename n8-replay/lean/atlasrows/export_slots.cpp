// Supply witnesses for the nonempty incidences in the checked atlas. Lean
// checks the resulting transporter on the literal parent and child rows.
#define main generate_original_hints
#include "../orbits/orbit_search.cpp"
#undef main
#include <fstream>
#include <stdexcept>
template<class T> void writeFile(const string& path, const vector<T>& v){
 std::ofstream output(path,std::ios::binary);
 output.write(reinterpret_cast<const char*>(v.data()),std::streamsize(sizeof(T)*v.size()));
 if(!output) throw std::runtime_error("write failure "+path);
}

template <typename T> struct Binary {
    size_t length;
    const T* v;
    Binary(const string& name,size_t n):length(n),v(nullptr) {
        int f=open(name.c_str(),O_RDONLY);
        check(f>=0,"failed to open binary");
        struct stat st{};
        check(!fstat(f,&st) && size_t(st.st_size)==sizeof(T)*n,"wrong binary length");
        if (n) {
            auto p=mmap(nullptr,n*sizeof(T),PROT_READ,MAP_PRIVATE,f,0);
            check(p!=MAP_FAILED,"mmap");
            v=static_cast<const T*>(p);
        }
        close(f);
    }
    T operator[](size_t i)const {check(i<length,"index"); return v[i];}
    ~Binary(){if(length)munmap((void*)v,length*sizeof(T));}
};
static uint16_t compose_markings(uint16_t h,uint16_t g) {
    if(!h)return g;
    if(!g)return h;
    U code=0;
    for(int a=0;a<8;a++)code|=U(markingPermutation[h][markingPermutation[g][a]])<<(3*a);
    return ids[code];
}
static bool extTag(unsigned char value) {return value!=0 && value!=253;}
int main(int argc,char**argv){
    check(argc==4,"expected: original run directory, hint/atlas cache, slot output directory");
    const string run=argv[1],hints=argv[2],out=argv[3];
    geometry();
    std::ifstream counts(hints+"/counts");
    for(int k=0;k<=12;k++){
        size_t n,nx,nc;counts>>n>>nx>>nc;check(bool(counts),"bad counts");
        string s=fmt(k),u=fmt(k+1);
        Binary<Byte> tags(hints+"/"+u+".atlas",119*n);
        vector<U> off(n+1); vector<Mask> masksOfPositive(n);
        vector<Byte> labels;
        for(size_t i=0;i<n;i++){
            off[i]=labels.size();
            for(int d=0;d<119;d++)if(extTag(tags[119*i+d])){
                masksOfPositive[i].set(d);
                labels.push_back(d);
            }
        }
        off[n]=labels.size();
        vector<U> child(labels.size(),NONE);vector<uint16_t> transporter(labels.size());
        Binary<U> ao(hints+"/"+s+".off",n+1);
        Binary<uint16_t> ae(hints+"/"+s+".aut",ao[n]);
        Binary<U> criticalMap(out+"/"+u+".critical",nc);
        for(int critical=0;critical<=1;critical++){
            size_t rows=critical?nc:nx;
            string file=critical?"critical":"frontier", key=u+(critical?"c":"");
            Npy cells(run+"/size-"+u+"/"+file+".npy",rows*(k+1));
            Binary<U> face(hints+"/"+key+".idx",rows*(k+1));
            Binary<uint16_t> tr(hints+"/"+key+".perm",rows*(k+1));
            for(size_t j=0;j<rows;j++){
                U code=critical?criticalMap[j]:U(j);
                for(int p=0;p<=k;p++){
                    size_t at=j*(k+1)+p;
                    U i=face[at];uint16_t g=tr[at];
                    int a=actions[g][cells.data[at]];
                    for(U l=ao[i];l<ao[i+1];l++){
                        uint16_t h=ae[l]; int d=actions[h][a];
                        const Mask m=masksOfPositive[i];
                        check(m.has(d),"hint refers to unregistered label");
                        V bit=V(1)<<(d%64);
                        U rank=d<64?popcount(m.a&(bit-1)):popcount(m.a)+popcount(m.b&(bit-1));
                        size_t z=off[i]+rank;
                        check(labels[z]==d && (tags[119*i+d]==254)==bool(critical),"grade disagreement");
                        if(child[z]!=NONE){check(child[z]==code,"competing child indices");continue;}
                        child[z]=code;transporter[z]=compose_markings(h,g);
                    }
                }
            }
        }
        check(find(child.begin(),child.end(),NONE)==child.end(),"unattributed slot");
        writeFile(out+"/"+s+".off",off);writeFile(out+"/"+s+".d",labels);
        writeFile(out+"/"+s+".idx",child);writeFile(out+"/"+s+".perm",transporter);
        printf("parent %d, %zu attributed slots\n",k,labels.size());fflush(stdout);
    }
}
