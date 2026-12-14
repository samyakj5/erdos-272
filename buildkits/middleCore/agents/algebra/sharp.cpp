// Optional integer accelerator for the scalar estimates in slim.py and lower.py.
using I=long long;
constexpr I min(I a,I b){return a<b?a:b;}
constexpr I max(I a,I b){return a>b?a:b;}
template<typename... Q> constexpr I min(I a,I b,Q... xs){return min(min(a,b),xs...);}
#define assert(p) do {if(!(p)) __builtin_trap();} while(0)
constexpr I INF=100000000;
static inline I root(I x){
  assert(x>=0);
  I q=I(__builtin_sqrt(double(x)));
  while(q*q>x)--q;
  while((q+1)*(q+1)<=x)++q;
  return q;
}
static inline I ceilroot(I x){return x ? root(x-1)+1 : 0;}
static inline I pos(I x){return max(I(0),x);}
constexpr I euler[]={0,1,1,2,2,4,2,6,4,6,4,10,4};
static inline I slim(I M,I k,I top,I d,I e,I mid=INF,I R=INF,I wCap=INF,I select=0){
    if(!e)return 0;
    I b=(M-1)/d+1;
    I caps[12]={},sw=0,T=0;
    for(I s=1;s<=top;s++){
        if(d%(s+1)==0)T+=euler[s+1];
        if(b<k-s)continue;
        I a=k-2*s-1,L=k-s,q=s==1?1:2*s;
        I g=min(M/a,(M+q*T)/(L-1));
        I v=min(b/a,(b+(T?q:0))/(L-1));
        I w=(wCap==INF ? min(b,e/d+2) : min(b,wCap)),occ=d;
        if(R<INF){
          g=min(g,R/a);v=min(v,((R+d-1)/d)/a);
          if(!g||!v)continue;
        }
        if(mid<INF){
          v=min(v,2+((mid-1)/d+s)/a);
          occ=min(d,mid);g=min(g,occ*v);
        }
        I c=k>=4*s+2?3:4;
        I D=min(e*v,(select?INF:e*b/(k-3)),2*e+(w+s)*v);
        if(b<=2*L-s-2)D=min(D,e);
        I m=(w+s)*v;
        I big=min((2*s-1)*w*v+s*(g-1),w*g,(occ-1)*w*v);
        if(s==1)big=min(big,max(g,w*v));
        I tail=max((2*s+1)*m+s*(g-1),D+big);
        I direct=min(c*e,D)+2*w*g+s*(g-1);
        I best=min(occ*D,e*g,tail,direct);
        if(s==1){
          if(L>=5){
            I conf=d%2?2:3;
            I hi=min(e,w+2*conf+1);
            if(L>=9)hi=min(hi,(2*conf+1)*(2+2*(b-1)/(L-3)));
            best=min(best,2*e+hi+min(e,2*conf+3)+pos(g-4));
          }
          best=min(best,(c+2)*e+5*g);
        }else if(select){
          best=min(best,min(D,c*e)+2*min(w*g,2*e*s,e*s+(s+1)*g)+s*(g-1));
        }else{
          best=min(best,(e*g+sw)/s);
          I Dw=min(e*v,2*e+s*m);
          best=min(best,max((2*s+1)*m+s*(g-1),min(D,(Dw+sw)/s)+big));
          I core=min(c*e,Dw);
          auto test=[&](I A,I B,I a0){
            I C=A+B,base=(s-1)*B*B+4*a0;
            best=min(best,(C+root(C*C+base))/2);
            if(2*best<2*caps[1]+B)return;
            I term=0,cnt=0;
            for(I i=1;i<s;i++){
              I dist=2*(best-caps[i])-B;
              if(dist>0){term+=dist*(4*best-dist);cnt+=dist;}
            }
            I c2=C-cnt;
            best=min(best,(c2+root(c2*c2+base+term))/2);
          };
          test(core+2*s*g,2*e+3*s*g+1-s,0);
          test(core,2*min(2*e,w*g)+s*(g-1),0);
          test(core,2*e+2*g+s*(g-1),2*pos(q*T-1)*g*e);
        }
        caps[s]=best;sw+=best;
    }
    return caps[top];
}
static inline I centralized(I M,I k,I s,I d,I e,I a,I o,I dl,I dr){
    if(!e)return 0;
    I one=o+max(dl,dr),both=o+dl+dr;
    I g=both/a,v=(both/d+2)/a,gs=one/a,vs=(one/d+2)/a;
    if(!gs||!vs)return 0;
    if(s==1)return k>=6?max(gs,min(e*vs,max(2*e,e+vs-1))):e*gs;
    I c=k>=4*s+2?3:4;
    I w=min((M-1)/d+1,both/d+2+2*(s+2));
    I m=(w+s)*v,D=min(e*vs,2*e+m);
    I T=max((2*s-1)*m,D+(2*s-3)*w*v)+s*(g-1);
    return min(e*gs,d*D,T,(c+4*s-4)*e+s*(g-1),
               (c+2*s-2)*e+(3*s+2)*g,min(c*e,D)+2*w*g+s*(g-1));
}
static inline bool ends(I A,I B,I z,I e,I& x,I& c){
    I v=A*B-z-e,dc=v*v-4*z*e;
    if(v<=0||dc<=0)return false;
    I h=root(dc);
    x=(A*B+z-e-h)/(2*B);c=(A*B+e-z-h)/(2*B);
    return true;
}

// Minimum actual interval length when endpoints lie within r each side.
static inline I central_length(I A,I T,I r,I z,I e,I mp){
    I R=min(A,T)-r-1;
    if(R<0)return INF;
    I q=root(e);
    I best=INF;
    auto length=[&](I u,I val){
        if(u<0||(u+1)*(u+1)<=val)return;
        I s=root(2*val);
        while((s+1)*(s+2)/2<=val)s++;
        if(s<=u){best=min(best,s+1);return;}
        I v=root(2*((u+1)*(u+1)-val-1));
        while(v*(v+1)>2*((u+1)*(u+1)-val-1))v--;
        best=min(best,2*u+1-v);
    };
    if(q<=R&&(A-q)*(T-q)>z){
        // largest radius with all cells covered
        I h=(A+T-ceilroot((A-T)*(A-T)+4*z+4))/2;
        length(min(R,h),e);
    }
    if(mp<=R)best=min(best,2*mp+1);
    length(R,z+e);
    return best;
}
static inline I cover_mask(I N,I M,I D,I lo,I o,I z,I e,I ha,I m){
    I V=N-o+1-2*m,U=M-lo+1;
    I b=min(ha*ha+4*(z+e),D-lo*(2*N+2-lo))+4*U;
    return V>0&&V*V>b+4*m*m ? V-ceilroot(V*V-b) : M;
}
static inline I step(I N,I M,I k,I s,I d,I D,I A,I T,I mp,I o,I z,I e,I level,I lo,I la,I ha){
    I a=k-2*s-1,a0=a-1,m=(s+1)*d,C=m+d;
    I h=(a-2)*d+2;
    I u=min((N+1)/2,h-1);
    I e0=M;
    if(2*u*u>D)e0=min(e0,u-root(u*u-(D+1)/2));
    if(h<N&&h*(2*N-h)>D)e0=min(e0,h+D/(4*h));
    if(level>0){
        I t=h-o;
        if(t>0)e0=min(e0,t*t<=z?o+t+z/t:o+2*t-ceilroot(4*(t*t-z)));
    }
    I full=slim(M,k,s,d,e0);
    if(!full||level<2||min(A,T)<=m)return full;
    bool sharp=z<(A-2*d+2)*(T-2*d+2);
    if(sharp)m=d;
    I mask=0;
    if(o>=(a0-1)*d+1){
        if(min(A,T)<=C+mp||N-o<=(s+3)*d)return full;
        mask=2*mp+1;
    }
    I x,c,y,t;
    I H=INF;
    if(ends(A,T-m,z,e,x,c)&&ends(T,A-m,z,e,y,t))H=x+y;
    I width=N-o+1,upper=M-lo+1;
    I P=(width*width-ha*ha-2*m*(width+ha))/4;
    I d0=P-z-e;
    I d1=d0*d0-4*z*e;
    if(P>0&&d0>0&&d1>0){
        I den=2*P,j=P+z-e-root(d1),w=P+e-z-root(d1);
        I xx=(upper-la)*j/(2*den),yy=(upper+ha)*j/(2*den);
        I cc=(upper-la)*w/(2*den),tt=(upper+ha)*w/(2*den);
        if(H==INF){
            x=xx;y=yy;c=cc;t=tt;
        }else{x=min(x,xx);y=min(y,yy);c=min(c,cc);t=min(t,tt);}
        H=min(x+y,upper*j/den);
    }
    if(H==INF||x>=A||y>=T||c>=A||t>=T)return full;
    if(x&&y){
        I deg=min(T-m-e/(A-x),A-m-e/(T-y));
        if(deg>0&&z<deg*deg&&H<=2*deg)H=min(H,2*deg-ceilroot(4*(deg*deg-z)));
    }
    I outer=min(e0,o+H),hit=A>x+mp&&T>y+mp?2*mp+1:INF;
    I outer0=slim(M,k,s,d,outer,hit);
    if(outer0>=full)return full;
    I ptr=mask*(o/a0);
    auto radius=[&](I side,I& cc){
        I tau=z/(side-cc);
        if(!cc||o+tau<(a-1)*d+1){cc=0;return I(0);}
        if(!mask)ptr+=cc*((o+tau)/a);
        else{
            ptr+=pos(cc-mp)*((o+tau)/a);
            ptr+=min(cc,mp)*pos((o+pos(tau-d))/a0-o/a0);
        }
        return tau;
    };
    I da=radius(A,c),db=radius(T,t);
    if(mask){
        I cap=centralized(M,k,s,d,min(mask,central_length(A,T,C,z,e,mp)),a0,o,0,0);
        ptr=min(ptr,cap+c*((o+da)/a)+t*((o+db)/a));
    }
    if(A>max(mask?mp:0,c)+C+db&&T>max(mask?mp:0,t)+C+da){
        I count=mask?max(mp,c)+max(mp,t)+1:c+t;
        ptr=min(ptr,centralized(M,k,s,d,count,mask?a0:a,o,da,db));
    }
    return min(full,outer0+ptr);
}
static inline I chosen(I M,I k,I s,I d,I E,I R,I w,I safe){
    if(E<=0||R<=0)return 0;
    I a=k-2*s-1,v=((R+d-1)/d)/a,g=R/a;
    if(!g||!v)return 0;
    if(s==1&&safe&&k>=6)return max(g,min(E*v,max(2*E,E+v-1)));
    I b=s-safe,c=k>=4*s+2?3:4,m=(w+s)*v,D=min(E*v,2*E+m);
    I w0=b?w:0;
    I big=min(w0*g,(d-1)*w0*v,(2*b-1)*w0*v+s*(g-1));
    if(s==1)big=min(big,max(g,w0*v));
    if(!b)big=s*(g-1);
    I T=max(m*(2*b+1)+s*(g-1),D+big);
    return min(d*D,E*g,T,min(D,c*E)+2*min(w0*g,2*E*b,E*b+(s+1)*g)+s*(g-1));
}
static inline I oriented(I N,I M,I k,I s,I d,I D,I A,I T,I mp,I o,I z,I e,I level,I lo,I la,I ha){
    I original=step(N,M,k,s,d,D,A,T,mp,o,z,e,level,lo,la,ha);
    I a=k-2*s-1,a0=a-1,m=(s+1)*d,C=m+d;
    if(min(A,T)<=m||level<2)return original;
    if(d%2==0&&z>=min((A-2*d+2)*(T-d+1),(T-2*d+2)*(A-d+1)))return original;
    bool sharp=z<(A-2*d+2)*(T-2*d+2);
    if(sharp)m=d;
    I tail=0;
    if(o>=(a0-1)*d+1){
        I j=central_length(A,T,C,z,e,mp);
        if(j==INF||N-o<=(s+3)*d)return original;
        tail=centralized(M,k,s,d,j,a0,o,0,0);
    }
    I outside=slim(M,k,s,d,o,central_length(A,T,0,z,e,mp));
    I h=(a-2)*d+2;
    I u=min((N+1)/2,h-1);
    I e0=M;
    if(2*u*u>D)e0=min(e0,u-root(u*u-(D+1)/2));
    if(h<N&&h*(2*N-h)>D)e0=min(e0,h+D/(4*h));
    I t=h-o;
    if(t>0)e0=min(e0,t*t<=z?o+t+z/t:o+2*t-ceilroot(4*(t*t-z)));
    if(sharp){
        I t=(k-s-2)*d+1-o;
        if(t>0)e0=min(e0,t*t<=z?o+t+z/t:o+2*t-ceilroot(4*(t*t-z)));
    }
    I agg=cover_mask(N,M,D,lo,o,z,e,ha,m);
    if(o+agg<e0){
        original=min(original,tail+slim(M,k,s,d,o+agg,INF,INF,e0/d+2,1));
    }
    if(original<=tail+outside)return original;
    auto side=[&](I A0,I T0,I os,I sign,I& vx,I& vy){
        I R=min(M-A0,(M-lo-1+(sign==1?ha:-la))/2+os);
        I emax=(M-lo-1+(sign==-1?ha:-la))/2;
        I req=(sharp?k-s-2:a-1)*d+1;
        if(R<req){vx=0;vy=0;return;}
        I ec=min(e0,M-T0),E=min(ec,M-lo-T0,emax);
        if(req>os){
            E=min(E,z/(req-os));
            ec=min(ec,o+E);
        }
        I w=(sharp?1:s)+(os+d-1)/d;
        I safe=min(E,pos(emax-(sharp?d-1:s*d)));
        E=min(E,agg,(z+e+M)/(T0-m));
        I v=chosen(M,k,s,d,E,R,w,0);
        vy=chosen(M,k,s,d,safe,R,w,1);
        vx=min(v,slim(M,k,s,d,ec,INF,R,w));
    };
    I val=0,safe=0;
    for(int j=0;j<=(o?1:0);j++){
        I x,y,xx,yy;
        side(A,T,j?o:o/2,1,x,y);side(T,A,j?o/2:o,-1,xx,yy);
        val=max(val,x+xx);safe=max(safe,y+yy);
    }
    I v=tail+outside+val;
    if(tail+safe<min(v,original)){
        I risk=min(e0,o+2*(sharp?d-1:s*d));
        I w=(o+d-1)/d+2+2*(sharp?1:s);
        v=min(v,tail+safe+slim(M,k,s,d,risk,INF,M,w));
    }
    return min(original,v);
}
extern "C" int nearsum(int N,int M,int k,int s,int D,int A,int T,int mp,int o,int z,int e,int level,int lo,int la,int ha){
    assert(100<=N&&N<=M&&M<=800&&s>=1&&s<=10&&k>=3*s+2&&k<=M);
    I total=0;
    for(I d=1;d<=(M-1)/(k-s-1);d++)total+=oriented(N,M,k,s,d,D,A,T,mp,o,z,e,level,lo,la,ha);
    assert(total>=0&&total<2000000000);
    return int(total);
}
