namespace leaf {
using V=unsigned long long;
using color422::mn;using color422::mx;using color422::low;using color422::bit;using color422::ap;using color422::less;using color422::cls;
static constexpr int MAX=24000, stride=(MAX+63)/64, DEP=70;
static V adj[MAX][stride], left[stride],work[stride],live[DEP+1][stride],vertex[MAX];
static int order[DEP+1][MAX],offset[DEP+1][MAX+1];
static int depth,remaining,calls[DEP+1];
static void matrix(int n){
  int nblocks=(n+63)/64;
  for(int x=0;x<n;x++){
    V u=vertex[x];
    for(int j=0;j<nblocks;j++){
       V b=0;int hi=mn(n,64*j+64);
       for(int y=64*j;y<hi;y++)if(y!=x&&ap(u&vertex[y]))b|=bit(y%64);
       adj[x][j]=b;
    }
  }
}
static int paint(int words,int dep){
 int amount=0,t=0;
 int *ids=order[dep],*slot=offset[dep];
 for(int j=0;j<words;j++)left[j]=live[dep][j];
 for(int j=0;j<words;j++)while(left[j]){
    slot[amount++]=t;
    int y=64*j+low(left[j]);left[j]&=left[j]-1;ids[t++]=y;
    for(int b=j;b<words;b++)work[b]=left[b]&~adj[y][b];
    for(int b=j;b<words;b++)while(work[b]){
       int z=64*b+low(work[b]);work[b]&=work[b]-1;left[b]&=~bit(z%64);ids[t++]=z;
       for(int h=b;h<words;h++)work[h]&=~adj[z][h];
    }
 }
 slot[amount]=t;return amount;
}
static bool seek(int words,int dep,int target){
 if(--remaining<0)return false;
 calls[dep]++;
 int count=paint(words,dep);
 if(count<=target)return true;
 if(dep>=depth||target<=0)return false;
 int *ids=order[dep],*slot=offset[dep];V*now=live[dep],*next=live[dep+1];
 for(int j=count-1;j>=target;j--){
    for(int i=slot[j];i<slot[j+1];i++){int x=ids[i];now[x/64]&=~bit(x%64);}
    for(int i=slot[j];i<slot[j+1];i++){
       int x=ids[i];
       for(int b=0;b<words;b++)next[b]=now[b]&adj[x][b];
       if(!seek(words,dep+1,target-1))return false;
    }
 }
 return true;
}
static int bound(int target,int*info,int mode,int limit=30000){
  int n=cls.count;if(n>MAX||target<=0||cls.size<=target)return cls.size;
  int t=0;
  for(int j=0;j<cls.size;j++)for(int i=cls.head[j];i>=0;i=cls.back[i])vertex[t++]=cls.vertex[i];
  matrix(n);
  remaining=limit;depth=mn(DEP,mode);
  for(int i=0;i<=DEP;i++)calls[i]=0;
  for(int j=0;j<(n+63)/64;j++)live[0][j]=~V(0);
  if(n%64)live[0][n/64]=less(n%64);
  bool good=seek((n+63)/64,0,target);
  for(int i=0;i<=DEP;i++)info[i]=calls[i];
  return good?target:cls.size;
}
}
