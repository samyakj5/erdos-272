// Directional first- and second-layer separations, and directional tails.
static int orderedlayer(int b,int L,int u,int *left,int *right,V S,int d,int r){
    const int gap=2+(u-1)*(L-1);
    int arm[2][96]={},best=0;
    for(int side=0;side<2;side++){
        int base=0,high=0,many=0;
        for(int z=0;z<b;z++){
            int i=side?b-1-z:z;
            int amount=side?right[i]:left[i];
            if(amount<u)continue;
            ++base;
            int tail=0;
            if(u==1){
                high=maxval(high,amount-2);
                many+=amount>=3;
                int geometric=maxval(0,(b-1-z)/(L-1)-1);
                tail=minval(geometric,high+(many>=2));
            }
            arm[side][i]=base+tail;
            best=maxval(best,base+tail);
        }
    }
    int prefix=0;
    for(int i=0;i<b;i++){
        if(i>=gap)prefix=maxval(prefix,arm[0][i-gap]);
        best=maxval(best,prefix+arm[1][i]);
        if(!arm[0][i]||!arm[1][i]||!((S>>(r+d*i))&1))continue;
        int together=arm[0][i]+arm[1][i];
        for(int x=1;x<gap;x++){
            if(i>=x)together-=left[i-x]>=u;
            if(i+x<b)together-=right[i+x]>=u;
        }
        best=maxval(best,together);
    }
    return best;
}
static int separateorder(int L,int d,int r,V on,V S,V *lines,V *inside){
    int b=weight(lines[r]);
    int left[96]={},right[96]={};
    for(int i=0;i<b;i++){
        int y=r+i*d;
        if(!((on>>y)&1))continue;
        int a=0,c=0;
        for(int j=i+2;j<b;j++)a+=(inside[r+j*d]>>y)&1;
        for(int j=0;j+1<i;j++)c+=(inside[r+j*d]>>y)&1;
        int cap=(S>>y)&1?96:1;
        left[i]=minval(cap,maxval(0,a-1)/(L-1));
        right[i]=minval(cap,maxval(0,c-1)/(L-1));
    }
    return orderedlayer(b,L,1,left,right,S,d,r)+orderedlayer(b,L,2,left,right,S,d,r);
}
// Upper bound for labels on their core residue using a weighted hitting set of edges.
static int onlabels(int n,int L,int d,int r,V on,V *lines,V *inside){
    const int b=weight(lines[r]);
    if(!on||b<=L+1)return 0;
    V segments[96]={};
    for(int i=0;i<=L;i++)segments[0]|=(V)1<<(r+d*i);
    for(int i=1;i<b-L;i++)segments[i]=segments[i-1]<<d;
    int dp[96]={};
    // k=0 and k=b are sentinels. k=1,...,b-1 represents edge [k-1,k].
    for(int k=1;k<=b;k++){
        int pay=0;
        if(k<b){
            int y=r+(k-1)*d;
            V both=on&inside[y]&inside[y+d];
            for(int i=maxval(0,k-L);i<=minval(k-1,b-L-1);i++){
                pay=maxval(pay,weight(both&~segments[i]));
            }
        }
        int best=100000000;
        for(int h=maxval(0,k-L+1);h<k;h++)best=minval(best,dp[h]);
        dp[k]=best+pay;
    }
    return dp[b];
}
// Upper bound for labels off their core residue.
static int offlabels(int n,int L,int d,int r,V off,V again,V *lines,V *inside){
    int b=weight(lines[r]),j=b/(L-1);
    int common=0,split=0;
    for(int x=r;x<n;x+=d){
        int i=x/d;
        V fixed=inside[x]&off;
        int cnt=weight(fixed);
        int again_here=0;
        if(i>=L-1&&b-1-i>=L-1)again_here=weight(fixed&again);
        else if(!(d&1)){
            if(i>=L-2&&b-1-i>=L-1)again_here+=int((fixed&again)>>(x+d/2))&1;
            if(i>=L-1&&b-1-i>=L-2)again_here+=int((fixed&again)>>(x-d/2))&1;
        }
        common=maxval(common,cnt+again_here);
        if(b>=2*L&&again&&x+d<n){
            V both=fixed&inside[x+d];
            int extra=(!(d&1)&&((both&again)>>(x+d/2)&1))?1:0;
            split=maxval(split,weight(both)+extra+j);
        }
    }
    return maxval(common,split);
}
static int fixedsupport(int n,int L,int d,int r,V F,V S,V *lines,V *inside){
    int b=weight(lines[r]),j=(b-1)/(L-1),v=b/(L-1);
    V again=S&~lines[r],on=F&lines[r],off=F&~lines[r];
    int sum_on=weight(on)+weight(S&lines[r])*maxval(0,j-1);
    int sum_off=weight(off)+weight(again)+(again?maxval(v-2,0):0);
    if(sum_on)sum_on=minval(sum_on,onlabels(n,L,d,r,on,lines,inside));
    if(sum_on)sum_on=minval(sum_on,separateorder(L,d,r,on,S,lines,inside));
    if(sum_off)sum_off=minval(sum_off,offlabels(n,L,d,r,off,again,lines,inside));
    return sum_on+sum_off;
}
static int allsupport(int n,int L,int H,int d,V *first,V *second,V *lines,V *inside){
    int in[24]={},total[24]={},leaves[96]={},sources[96]={};
    int full=0,triangle[24]={};
    for(int r=0;r<d;r++)if(first[r]){
        int b=weight(lines[r]),j=(b-1)/(L-1),v=b/(L-1);
        total[r]=fixedsupport(n,L,d,r,first[r],second[r],lines,inside);
        full=maxval(full,total[r]);
        for(int t=0;t<d;t++)if(t!=r){
            V f=first[r]&lines[t],s=second[r]&lines[t];
            if(!f)continue;
            in[t]=maxval(in[t],fixedsupport(n,L,d,r,f,s,lines,inside));
            for(int y=t;y<n;y+=d)if((first[r]>>y)&1){
                int z=1;
                if((second[r]>>y)&1)z=(2*(y-r))%d==0?v:j;
                leaves[y]+=z;sources[y]++;
                triangle[t]=maxval(triangle[t],2*z);
            }
        }
    }
    int f=0,g=0,h=0;
    for(int r=0;r<d;r++){
        int b=weight(lines[r]),j=(b-1)/(L-1);
        int single=total[r]+in[r];
        if(b<=2*L-3&&n/d>=L){
            // The direct valuation remains available for two residues.
        }
        full=maxval(full,single);
        for(int y=r;y<n;y+=d)if(sources[y]>=2){
            int occ=(first[r]>>y)&1;
            if((second[r]>>y)&1)occ=j;
            int pos=y/d;
            V c=inside[y];
            V u=((pos<L-2||pos>=b-L+2)?0:(c&second[r]));
            int extra=weight(c)+weight(u);
            int keep=minval(total[r],b<=2*L-2?maxval(occ,extra):occ+extra);
            int v=minval(leaves[y],2*H);
            full=maxval(full,keep+v);
        }
        int top=maxval(in[r],triangle[r]);
        if(top>f){h=g;g=f;f=top;}else if(top>g){h=g;g=top;}else h=maxval(h,top);
    }
    if(d>=3)full=maxval(full,f+g+h);
    return full;
}
