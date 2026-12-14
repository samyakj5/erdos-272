// Maximum number of rows with label in subset Z all based on a fixed core residue.
static int fixedsupport(int n,int L,int d,int r,V F,V S,V *lines){
    int b=weight(lines[r]),j=(b-1)/(L-1),v=b/(L-1);
    V again=S&~lines[r];
    return weight(F)+weight(S&lines[r])*maxval(0,j-1)
            +weight(again)+(again?maxval(v-2,0):0);
}
static int allsupport(int n,int L,int H,int d,V *first,V *second,V *lines,V *inside){
    int in[24]={},total[24]={},leaves[96]={},sources[96]={};
    int full=0,triangle[24]={};
    for(int r=0;r<d;r++)if(first[r]){
        int b=weight(lines[r]),j=(b-1)/(L-1),v=b/(L-1);
        total[r]=fixedsupport(n,L,d,r,first[r],second[r],lines);
        full=maxval(full,total[r]);
        for(int t=0;t<d;t++)if(t!=r){
            V f=first[r]&lines[t],s=second[r]&lines[t];
            if(!f)continue;
            in[t]=maxval(in[t],fixedsupport(n,L,d,r,f,s,lines));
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
