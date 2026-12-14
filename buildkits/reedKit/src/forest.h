// Upper bound on all short deficits when an actual member X avoids C,D
// and has at most size h, quantified over possible D-extensions hit by X.
static int disjointcap(int d,int h) {
 int best=0;
 W aux=good&~(bit(C)|bit(d));
 for(W sub=aux;;sub=(sub-1)&aux) {
   int total=0;
   for(int i=0;i<nz;i++)if(zero[i].m&sub)total+=zero[i].fee;
   int count=0,loss[64];
   for(W k=off;k;k&=k-1){
      int i=low(k),s=0;
      for(int j=0;j<len[i];j++)if(single[i][j].m&sub)s=mx(s,single[i][j].fee);
      total+=s;
      int b=count++;
      while(b>0&&loss[b-1]<Q-s)loss[b]=loss[b-1],b--;
      loss[b]=Q-s;
   }
   for(int j=0;j<mn(count,h-__builtin_popcountll(sub));j++)total+=loss[j];
   best=mx(total,best);
   if(!sub)break;
 }
 return best;
}
static void setup(int n,int h,int q,int a,int c,int p,int d,int*ws) {
 N=n;H=h;Q=q;A=a;C=c;P=p;
 for(int i=0;i<n;i++)AW[i]=ws[i];
 setpair(d);
}
extern "C" int prices(int n,int h,int q,int a,int c,int p,int d,int*ws,int rounds,int*o){
 if(n<20||n>58||p<0||p>=n||c<0||c>=n||d<0||d>=n||c==d||q>1500||a<0)return -1;
 setup(n,h,q,a,c,p,d,ws);
 for(int i=0;i<n;i++)if(AW[i]<0||AW[i]>q)return -2;
 o[0]=smallcap(0,d);o[1]=disjointcap(d,h);
 if(rounds<=0)return 0;
 initialize(n,h,q,0,c,p,5);
 return solve(rounds,o+2)/scale;
}
extern "C" int includeprice(int n,int h,int q,int a,int c,int p,int d,int z,int*ws,int rounds,int H0,int hard,int*o){
 if(n<20||n>58||p<0||p>=n||c<0||c>=n||d<0||d>=n||c==d||q>1500||a<0||z==c||z==d||z<0||z>=n)return -1;
 setup(n,h,q,a,c,p,d,ws);
 for(int i=0;i<n;i++)if(AW[i]<0||AW[i]>q)return -2;
 W triple=bit(c)|bit(d)|bit(z);
 o[0]=smallcap(0,d);o[1]=disjointcap(d,h);
 if(rounds<=0)return 0;
 initialize(n,h,q,0,c,p,5);
 for(int g=1;g<=highstep;g++)for(int x=0;x<=p;x++){
   W cell=0;
   for(int y=x;y<n;y+=g){
     cell|=bit(y);
     if(y<p||y-x<4*g)continue;
     forced[g][x][y]=hard?!ap(cell&triple):(!(cell&triple)&&y-x<(H0-1)*g);
   }
 }
 int v=solve(rounds,o+2)/scale;
 for(int g=1;g<=highstep;g++)for(int x=0;x<=p;x++)
   for(int y=x+4*g;y<n;y+=g)forced[g][x][y]=0;
 return v;
}
