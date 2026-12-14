// Exhaust all primitive connected exceptions on an interval of 62 positions.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using bits = unsigned __int128;
constexpr int N=61;
bits bit(int x){assert(abs(x)<=N);return (bits)1<<(x+N);}
bits span[2*N+1][2*N+1];
bool gap(bits B,int x,int y){return span[x+N][y+N]&~B;}
long long checked=0;
set<vector<int>> patterns;
void test(int d,int a,int u,const vector<int>& extra,bits run){
    int lo=-a*d,hi=u*d,g=d;
    bits B=run;
    for(int y:extra){
        if(B&bit(y))return;
        lo=min(lo,y);hi=max(hi,y);if(hi-lo>N)return;
        g=gcd(g,y);B|=bit(y);
    }
    if(g>1)return;
    ++checked;
    int r=0;
    for(int y:extra){
        for(int x=-a*d;x<=u*d;x+=d)if(x&&gap(B,x,y)&&++r>5)return;
        for(int x:extra)if(x<y&&gap(B,x,y)&&++r>5)return;
    }
    int m=a+u+1+(int)extra.size();
    if(r>=m-2){
        bool isolated=false;
        for(int y=lo;y<=hi;++y)if(y&&(bit(y)&B)){
            bool adj=false;
            for(int x=lo;x<=hi;++x)if(x&&x!=y&&(bit(x)&B)&&!gap(B,x,y)){adj=true;break;}
            if(!adj){isolated=true;break;}
        }
        if(isolated)return;
    }
    vector<int> X;
    for(int x=lo;x<=hi;++x)if(bit(x)&B)X.push_back(x);
    patterns.insert(X);reverse(X.begin(),X.end());for(int& x:X)x=-x;patterns.insert(X);
}
void choose(int d,int a,int u,const vector<int>& Y,int i,int left,int allowance,const set<int>& even,vector<int>& extra,bits run){
    if(!left){test(d,a,u,extra,run);return;}
    for(int j=i;j+left<=(int)Y.size();++j){
        int charge=even.count(Y[j])?0:1;
        if(charge>allowance)continue;
        extra.push_back(Y[j]);
        choose(d,a,u,Y,j+1,left-1,allowance-charge,even,extra,run);
        extra.pop_back();
    }
}
int main(){
    for(int i=-N;i<=N;++i)for(int j=-N;j<=N;++j)if(i&&j){
        for(int x=min(0,min(i,j));x<=max(0,max(i,j));x+=gcd(i,j))span[i+N][j+N]|=bit(x);
    }
    for(int d=1;d<=N/2;++d)for(int u=2;u<=N/d;++u)for(int a=0;a<=u&&a+u<=N/d;++a){
        bits run=0;
        for(int x=-a*d;x<=u*d;x+=d)run|=bit(x);
        for(int f=1;f<=(a?2:5);++f){
            if(a+u+1+f<6)continue;
            set<int> even;
            vector<int> Y,extra;
            int allowance=5-f*(a?2:1);
            for(int y=u*d-N;y<=N-a*d;++y)if(abs(y)>=d&&!(bit(y)&run)&&y!=-(a+1)*d&&y!=(u+1)*d){
                if(y%(2*d)==0&&y>=-(a+2*f)*d&&y<=(u+2*f)*d)even.insert(y);
                if(allowance||even.count(y))Y.push_back(y);
            }
            choose(d,a,u,Y,0,f,allowance,even,extra,run);
        }
    }
    cerr<<"tested "<<checked<<" primitive candidates, retained "<<patterns.size()<<" signed patterns\n";
    for(auto& X:patterns){for(int x:X)cout<<x<<" ";cout<<"\n";}
}
