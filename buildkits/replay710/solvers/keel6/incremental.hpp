// Retain the intersection of the current candidate multiset with each
// previous colour class. Colour the remaining candidates by first fit.
// The hash table represents a multiset by a stack of old entries per key.
// Every hit compares the entire row, not just its hash.
namespace reused {
static constexpr int H=262144,Max=Classes::Max;
struct Index {
   struct Pair {W row;int group,link;};
   Pair items[Max];
   int head[H],classes,num;
   int lengths[16384];
   static int hash(W w){
       w^=w>>27;w*=0x9e3779b97f4a7c15ULL;w^=w>>31;
       return w>>(64-18);
   }
   void store(){
       classes=cls.size;
       if(classes>=16384)__builtin_trap();
       for(int i=0;i<H;i++)head[i]=0;
       num=0;
       for(int i=classes-1;i>=0;i--){
           lengths[i]=0;
           for(int j=cls.head[i];j>=0;j=cls.back[j]){
               int k=hash(cls.vertex[j]);
               items[num]={cls.vertex[j],i,head[k]};
               head[k]=++num;
               lengths[i]++;
           }
       }
       if(num!=cls.count)__builtin_trap();
   }
   int find(W w){
       int *i=&head[hash(w)];
       while(*i){
           Pair &r=items[*i-1];
           if(r.row==w){*i=r.link;return r.group;}
           i=&r.link;
       }
       return -1;
   }
};
static Index old[4];
static Candidate more[Max];
static int mapping[16384];

static constexpr int evict=10;
static bool include(int a,const Candidate& v){
    const W even=0x5555555555555555ULL;
    return a==1?(!v.step||v.step%2):a==2?(v.v&even)!=0:a==3?(v.v&~even)!=0:true;
}
static void add_extra(int len){
    W P=0,extras=0;
    for(int j=0;j<len;j++){
        auto &v=more[j];
        if(v.step){cls.add(v.v,1);continue;}
        if(P!=v.core){
            if(P)block(P,extras);
            extras=0;P=v.core;
        }
        if(extras&(v.v^P))__builtin_trap();
        extras|=v.v^P;
    }
    if(P)block(P,extras);
}
static void paint_saved(int a,bool force=false){
    Index &prior=old[a];
    if(force||!prior.classes){
        paint(a,0);prior.store();return;
    }
    cls.count=cls.price=cls.size=0;
    for(int i=0;i<prior.classes;i++)mapping[i]=-1;
    int size=0;
    for(int i=0;i<total;i++){
        auto &v=all[i];
        if(!include(a,v))continue;
        for(int t=0;t<=!!v.step;t++){
            int c=prior.find(v.v);
            if(c>=0&&prior.lengths[c]>evict){
                if(mapping[c]<0)mapping[c]=cls.size;
                int k=mapping[c];
                quick.add(k,v.v,k==cls.size);
                put(k,v.v);
            } else {
                if(size==Max)__builtin_trap();
                more[size++]=v;
            }
        }
    }
    
    add_extra(size);
    prior.store();
}
static void audit(int a){
    int count=0;
    for(int i=0;i<total;i++){
        auto &v=all[i];if(!include(a,v))continue;
        for(int t=0;t<=!!v.step;t++){
            if(old[a].find(v.v)<0)__builtin_trap();
            count++;
        }
    }
    if(count!=cls.count)__builtin_trap();
    for(int i=0;i<cls.size;i++){
        for(int j=cls.head[i];j>=0;j=cls.back[j]){
            for(int k=cls.back[j];k>=0;k=cls.back[k]){
                if(ap(cls.vertex[j]&cls.vertex[k]))__builtin_trap();
            }
        }
    }
    old[a].store();
}
}
