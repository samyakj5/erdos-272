// For exact arms, enumerate every possible pair of traces and outside subset.
// The number returned is useful only when at most the threshold.
namespace traces {
static constexpr int maxarm=10000;
static W left[maxarm],right[maxarm];
static int head[64][2],next[maxarm];
static int arms(int l,int r,W *rows){
    int z=0;
    auto push=[&](W u){if(z==maxarm)__builtin_trap();rows[z++]=u;};
    push(0);
    for(int i=l;i<=r;i++){
       push(bit(i));
       for(int d=1;i+d<=r;d++){
          W v=bit(i);
          for(int j=i+d;j<=r;j+=d)push(v|=bit(j));
       }
    }
    return z;
}
extern "C" int tracebound(int n,int p,int a,int t,int z,int e,int q,int goal){
   using color422::eligible;
   if(a<=0||t<=0||p+1<a||n-p<t||n>59||goal<0)__builtin_trap();
   int l=p+1-a,r=p+t-1;
   color422::setup(p,l,r,z,e,5);
   int A=arms(l,p,left),T=arms(p,r,right);
   W open=less(l)|(less(n)^less(r+1));int ext=pop(open);
   if(ext>8)return goal+1;
   for(auto &row:head)for(int &u:row)u=-1;
   for(int j=T-1;j>=0;j--){
       int &u=head[pop(right[j]&~bit(p))][!!(right[j]&bit(p))];
       next[j]=u;u=j;
   }
   auto &c=color422::cls;c.size=c.price=c.count=0;
   for(int len=mx(0,5-ext);len<=n-ext;len++){
      for(int i=0;i<A;i++){
         W u=left[i];int m=len-pop(u);
         if(m<0)continue;
         for(int j=head[m][!!(u&bit(p))];j>=0;j=next[j]){
            W x=u|right[j];
            if(!eligible(x,p,l,r,z,q,false))continue;
            for(W b=open;;b=(b-1)&open){
               W row=x|b;int size=pop(row);
               if(size>=5 && (row&less(p+1)) && (row&~less(p))
                     && high(row)-low(row)+1>size){
                  if(c.count==390000)return goal+1;
                  c.add(row,1);
                  if(c.size>goal)return goal+1;
               }
               if(!b)break;
            }
         }
      }
   }
   return c.size;
}
}
