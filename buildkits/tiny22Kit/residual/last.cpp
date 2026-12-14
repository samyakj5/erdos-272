// Independent checks of the 12 residual masks, n=24, t=3.
// Input lines are p, mask, b, list length, and recorded level-zero/one upper bounds followed by the initial short allowance.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
using Set=unsigned;
using Cost=array<array<array<int,24>,24>,6>;
using Vec=vector<Set>;
using Key=array<int,4>;
static Set at(int x){return 1u<<x;}
static int sizeOf(Set x){return __builtin_popcount(x);}
static int leftOf(Set x){return __builtin_ctz(x);}
static int rightOf(Set x){return 31-__builtin_clz(x);}
static bool regular(Set x){
    if(!x)return false;
    if(sizeOf(x)<3)return true;
    int lo=leftOf(x),hi=rightOf(x),k=sizeOf(x)-1;
    if((hi-lo)%k)return false;
    for(int i=lo;i<=hi;i+=(hi-lo)/k)if(!(x&at(i)))return false;
    return true;
}
static vector<Set> Bad,Input;
static Set hull[24][24][24],line[6][24][24];
static vector<int> points(Set x){
    vector<int> v;
    for(int i=0;i<24;i++)if(x&at(i))v.push_back(i);
    return v;
}
static Vec privateTriples(Set m){
    Vec z; vector<int> v=points(m);
    for(int a:v)for(int b:v)if(a<b)for(int c:v)if(b<c)
        if(hull[a][b][c]&~m)z.push_back(at(a)+at(b)+at(c));
    return z;
}
static map<Set,Key> keys;
static void makeSet(int lo,int add,Set mask){
    if(add){for(int i=lo;i<=24-add;i++)makeSet(i+1,add-1,mask|at(i));return;}
    if(regular(mask))return;
    int v=privateTriples(mask).size();
    if(v>=14)return;
    for(Set a=mask;a<at(24);a*=2)Input.push_back(a);
}
static void initialize(){
    for(int i=0;i<24;i++)for(int j=i+1;j<24;j++)for(int k=j+1;k<24;k++){
        for(int t=i;t<=k;t+=gcd(j-i,k-j))hull[i][j][k]|=at(t);
        if(i+k!=2*j)Bad.push_back(at(i)+at(j)+at(k));
    }
    for(int d=1;d<=5;d++)for(int i=0;i<24;i++){
        Set chain=0;
        for(int j=i;j<24;j+=d)line[d][i][j]=chain|=at(j);
    }
    for(int m:{5,6,7})makeSet(1,m-1,1);
    for(int h:{4,5})for(int d=1;(h-1)*d<24;d++)for(int a=0;a+(h-1)*d<24;a++){
        Set row=0;for(int i=0;i<h;i++)row|=at(a+i*d);
        for(int q=0;q<24;q++)if(!(row&at(q))&&q!=a-d&&q!=a+h*d)
            keys[row|at(q)]={d,q%d,q,a};
    }
}
struct Allocation{int x,y;vector<int> eligible;array<int,6> share;};
struct Snapshot {int end[6][24]={};};
static int pivot;static Set X;
static int weight(Set triple){return 3*(1+sizeOf(X&triple));}
static int fee(Set y){
    int f=42;
    for(Set t:privateTriples(y))f-=weight(t);
    return max(0,f);
}
static bool spansPivot(Set x){return leftOf(x)<=pivot&&pivot<=rightOf(x);}
static bool accepts(Set m,Set y){return spansPivot(m)&&sizeOf(m)>=5&&regular(m&X)&&(!y||regular(m&y));}
// Suffix DP for the allocation witnesses. Forward DP (prefix maxima) for all conditioned bounds.
static int optimize(const Cost&cost,int d,Set y,Snapshot*choice,Set other=0){
    int best=-1;
    for(int r=0;r<d;r++){
        int s=(23-r)/d+1;
        int a[24][24];
        for(int i=0;i<s;i++){
            int x=r+d*i;
            a[i][i]=0;
            for(int j=i+1;j<s;j++){
                int z=r+d*j;
                a[i][j]=a[i][j-1]+(accepts(line[d][x][z],y)&&(!other||regular(line[d][x][z]&other))?42*16:0)-cost[d][x][z];
            }
        }
        if(!choice){
            for(int i=1;i<s;i++){
                int v=a[i-1][i-1];
                for(int j=i;j<s;j++){
                    v=max(v,a[i-1][j]);a[i][j]+=v;
                }
            }
            best=max(best,a[s-1][s-1]);
        }else{
            for(int i=s-2;i>=0;i--){
                int v=-10000000;
                for(int j=s-1;j>=i;j--){
                    if(j>i)v=max(v,a[i+1][j]);
                    a[i][j]+=v;
                }
            }
            int u=max_element(a[0],a[0]+s)-a[0];
            if(a[0][u]>best){
                best=a[0][u];
                fill(choice->end[d],choice->end[d]+24,-1);
                choice->end[d][r]=r+d*u;
                for(int i=1;i<s;i++){
                    int k=s-1;
                    for(int j=s-2;j>=max(u,i);j--)if(a[i][j]>a[i][k])k=j;
                    u=k;choice->end[d][r+i*d]=r+d*u;
                }
            }
        }
    }
    return best;
}
static Cost allocate(int&b){
    vector<Allocation> list;b=42*(276+6+1);
    for(Set m:Bad){
        b-=weight(m);
        int l=leftOf(m),r=rightOf(m);
        Allocation z={l,r,{},{}};
        for(int d=1;d<=5;d++){
            int first=l%d;if(first+4*d>23)continue;
            if(!(m&~line[d][first][first+d*((23-first)/d)]))z.eligible.push_back(d);
        }
        z.share[1]=8*weight(m);
        z.share[z.eligible.size()>1?z.eligible[1]:1]+=8*weight(m);
        list.push_back(z);
    }
    int least=10000000;Cost saved{};
    for(int step=0;step<8;step++){
        Cost cost{};
        for(auto&z:list)for(int d:z.eligible)cost[d][z.x][z.y]+=z.share[d];
        int amount=0;Snapshot chosen{};
        for(int d=1;d<=5;d++)amount+=optimize(cost,d,0,&chosen);
        if(amount<least){least=amount;saved=cost;}
        for(auto&z:list){
            vector<int> use;
            for(int d:z.eligible)if(chosen.end[d][z.x]>=z.y)use.push_back(d);
            if(use.empty())continue;
            int moved=0;
            for(int d:z.eligible)if(chosen.end[d][z.x]<z.y){
                int w=min(16,z.share[d]);moved+=w;z.share[d]-=w;
            }
            for(int k=0;k<moved;k++)z.share[use[k%use.size()]]++;
        }
    }
    return saved;
}
struct Candidate{Set m;int w;Key key;vector<int> tuple;array<int,6> g;int total=0;};
using Word=unsigned long long;
using Bits=vector<Word>;
static int id(int k){return k/64;}
static Word bit(int k){return 1ull<<(k%64);}
static void check(int nB,int nL,int j0,int j1,int initial,const Vec&remaining){
    int b=0;Cost z=allocate(b);
    assert(b==nB);
    vector<Candidate> V;
    for(Set m:Input)if(spansPivot(m)&&regular(m&X)){
        int w=fee(m);
        if(w<=0)continue;
        Candidate u{m,w,keys.count(m)?keys[m]:Key{25,0,0,0},points(m),{}};
        for(int d=1;d<=5;d++){u.g[d]=optimize(z,d,m,nullptr);u.total+=u.g[d];}
        u.total/=16;V.push_back(u);
    }
    sort(V.begin(),V.end(),[](const Candidate&a,const Candidate&b){
        if(a.w!=b.w)return a.w>b.w;
        if(a.key!=b.key)return a.key<b.key;
        if((a.tuple.size()==5)!=(b.tuple.size()==5))return b.tuple.size()==5;
        return a.tuple<b.tuple;
    });
    int n=V.size(),words=(n+63)/64;assert(n==nL);
    vector<int> idx(n);iota(idx.begin(),idx.end(),0);
    stable_sort(idx.begin(),idx.end(),[&](int i,int j){return V[i].total>V[j].total;});
    vector<Bits> nbr(n,Bits(words));
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(regular(V[i].m&V[j].m)){
        nbr[i][id(j)]|=bit(j);nbr[j][id(i)]|=bit(i);
    }
    auto upper=[&](Bits potential){
        int total=0;Bits group(words);
        for(int w=0;w<words;w++)while(potential[w]){
            group=potential;total+=V[64*w+__builtin_ctzll(group[w])].w;
            for(int x=w;x<words;x++)while(group[x]){
                int j=64*x+__builtin_ctzll(group[x]);group[x]^=bit(j);potential[x]^=bit(j);
                for(int k=x;k<words;k++)group[k]&=~nbr[j][k];
            }
        }
        return total;
    };
    int S=0;for(Set m:remaining)S+=fee(m);
    int raw=0;for(int d=1;d<=5;d++)raw+=optimize(z,d,0,nullptr);
    auto search=[&](bool deeper){
    int J=max(raw/16,b-initial-1);
    Bits earlier(words);
    for(int i:idx){
        Bits y=nbr[i];for(int k=0;k<words;k++)y[k]&=earlier[k];
        earlier[id(i)]|=bit(i);
        int feeSum=V[i].w+upper(y);
        while(feeSum+V[i].total>J){
            Bits retained(words);
            for(int u=0;u<n;u++)if(y[id(u)]&bit(u)){
                int bound=0;
                for(int d=1;d<=5;d++)bound+=min(V[i].g[d],V[u].g[d]);
                if(bound/16+feeSum>J)retained[id(u)]|=bit(u);
            }
            if(y==retained)break;
            y.swap(retained);
            int newFee=V[i].w+upper(y);
            if(newFee>=feeSum)break;
            feeSum=newFee;
        }
        int simple=V[i].total+feeSum;
        if(deeper&&simple>J){
            int ceiling=max(J,V[i].total+V[i].w);
            vector<pair<int,int>> pairBound;
            for(int u=0;u<n;u++)if(y[id(u)]&bit(u)){
                int v=0;
                for(int d=1;d<=5;d++)v+=min(V[i].g[d],V[u].g[d]);
                pairBound.emplace_back(-(v/16),u);
            }
            sort(pairBound.begin(),pairBound.end());
            Bits pool(words);
            for(auto [neg,u]:pairBound){
                Bits pred=pool;
                for(int k=0;k<words;k++)pred[k]&=nbr[u][k];
                pool[id(u)]|=bit(u);
                int debt=V[i].w+V[u].w+upper(pred);
                if(debt-neg<=ceiling)continue;
                int grid=0;
                for(int d=1;d<=5;d++)grid+=optimize(z,d,V[i].m,nullptr,V[u].m);
                ceiling=max(ceiling,debt+grid/16);
            }
            simple=min(simple,ceiling);
        }
        J=max(J,simple);
    }
    return J;
    };
    int J0=search(false), J1=search(true);
    printf("%2d %8u  %d  %4d  %4d  %4d  %3d  %4d  %4d\n",pivot,X,n,b,J0,J1,S,b-S-J0,b-252-J1);
    assert(J0==j0&&J1==j1&&b>S+J0&&b>252+J1);
}
int main(){
    initialize();
    int p,x,b,h,j0,j1,initial;
    map<int,Vec> cases;map<pair<int,Set>,array<int,5>> fields;
    while(scanf("%d%d%d%d%d%d%d",&p,&x,&b,&h,&j0,&j1,&initial)==7){
        cases[p].push_back(x);fields[{p,x}]={b,h,j0,j1,initial};
    }
    assert(fields.size()==12&&cases[10].size()==6&&cases[11].size()==6);
    for(auto&entry:fields){
        pivot=entry.first.first;X=entry.first.second;
        auto a=entry.second;
        check(a[0],a[1],a[2],a[3],a[4],cases[pivot]);
    }
}
