// Bound the measured sum off c from forced small intervals.
// Every actual interval here has length five and contains c.
static int Z0,E0,Q0;
static int exactstar(int x,W omitted){
   int b[4]={},e=pop(omitted);
   for(int y=0;y<n;y++)if(y!=x&&!(omitted&bit(y))){
      auto r=adjust[x][y];
      keep(b,4,r.fee(e)+r.fee(e+1)+r.fee(e+2)+r.fee(e+3));
   }
   int sum=0;for(int i=0;i<4;i++)sum+=b[i];
   return mn(bounds[e][4],sum/4);
}
static int intersect5(W X,W Y,int c){
   W I=X&Y,V=I&~bit(c);int total=0;
   for(W b=V;b;b&=b-1){
       int x=low(b);W omitted=I&~b;
       omitted|=bit(c);
       total+=exactstar(x,omitted);
   }
   int r=pop(I),d=5-r;
   if(!d)return total;
   int tail=0;
   for(W b=X^I;b;b&=b-1)for(W u=Y^I;u;u&=u-1){
      Price pr=adjust[low(b)][low(u)];
      for(int i=0;i<d;i++)for(int j=0;j<d;j++)tail+=pr.fee(r+i+j);
   }
   return total+tail/(d*d);
}
static int mandatory(int h,int x){
   if(a==0)return 10000;
   int E=0,Q=0,count=0;W choices[5];
   for(int i=0;i<a&&i<h;i++)for(int j=0;j<t&&i+j<h-1;j++){
      int len=i+j+1,l=p-i,r=p+j;
      bool none=len<5||x<l||x>r;
      bool active=!i||!j||(a-i)*(t-j)>Z0;
      if(none)E+=active,Q++;
      else if(len==5&&active)choices[count++]=less(r+1)^less(l);
   }
   if(E>E0||Q>Q0)return -10000;
   int need=count-mn(E0-E,Q0-Q);
   if(need<=0)return 10000;
   int solo[5]={},twin[10]={};
   int pairs=need*(need-1)/2;
   for(int j=0;j<count;j++){
       keep(solo,need,intersect5(choices[j],choices[j],x));
       if(pairs)for(int i=0;i<j;i++)keep(twin,pairs,intersect5(choices[j],choices[i],x));
   }
   return pairs?mn(solo[need-1],twin[pairs-1]):solo[need-1];
}
