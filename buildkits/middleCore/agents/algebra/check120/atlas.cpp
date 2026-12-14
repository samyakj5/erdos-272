#include "reactor.cpp"
static inline I nest(I M,I k,I d,I e,I p) {
    I b=1+(M-1)/d,L=k-2,w=min(b,(e+2*d-2)/d),T=(d%2==0)+2*(d%3==0);
    I v=min(b/(L-3),(b+(T?4:0))/(L-1)),g=min(M/(L-3),(M+4*T)/(L-1),v*d),j=(b-1)/(L-1);
    I own=min(e*v,(e*v+p)/2,e+p/2+j*w+2*v);
    if(d==1)return own;
    I both=d<=2?0:max(w*v,2*v+max(g,2*v));
    I sub=min((d-1)*w*v,w*g,both+max(2*w*v,8*v+2*g));
    I bound=max(own,max(min(3,d)*min((w+2)*v,own),min(d*6*v,18*v+2*g)));
    return min(own*d,sub+bound);
}
static inline I narrow(I M,I k,I N,I d,I A,I T,I o,I z,I D){
    I L=k-2,h=(L-5)*d+2;
    I u=min((N+1)/2,h-1),e=M;
    if(2*u*u>D)e=min(e,u-root(u*u-(D+1)/2));
    if(h<N&&h*(2*N-h)>D)e=min(e,h+D/(4*h));
    I v=pos((L-4)*d+1-o);
    if(o<=(L-5)*d&&min(A,T)>=2*d-1&&(A-2*d+2)*(T-2*d+2)>z)v=max(v,(L-2)*d+1-o);
    I r=max(pos(h-o),min(pos(N-o-4*d+1),v));
    if(r>0)e=min(e,r*r<=z?o+r+z/r:o+2*r-ceilroot(4*(r*r-z)));
    return e;
}
extern "C" int revised(int N,int M,int k,int s,int D,int A,int T,int mp,int o,int z,int e,int level,int lo,int la,int ha){
    assert(s==2&&k>=8&&M<=300&&N>=120&&M>=N&&level>0);
    I ans=0;
    for(I d=1;d<=(M-1)/(k-3);d++){
        I cap=narrow(M,k,N,d,A,T,o,z,D);
        I p=(d<=(M-1)/(k-2))?oriented(N,M,k,1,d,D,A,T,mp,o,z,e,level,lo,la,ha):0;
        I b=oriented(N,M,k,2,d,D,A,T,mp,o,z,e,level,lo,la,ha);
        ans+=min(nest(M,k,d,cap,p),slim(M,k,2,d,cap),b);
    }
    assert(0<=ans&&ans<2000000000);return (int)ans;
}
