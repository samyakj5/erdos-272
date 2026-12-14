// A color can be excluded whenever any old occupant would meet
// the proposed row in exactly one or two terms. In groups of 64
// colors, test the first few occupants in parallel. All other
// exclusions still use direct progression tests.
struct Prefilter {
  static constexpr int lanes=4, groups=256;
  W at[groups][lanes][64];
  int posted[groups*64];
  void add(int i, W v, bool fresh) {
     int block=i/64;
     if (block>=groups) __builtin_trap();
     if(fresh) {
       if((i&63)==0)for(int j=0;j<lanes;j++)for(int k=0;k<64;k++)at[block][j][k]=0;
       posted[i]=0;
     }
     int tier=posted[i];
     if(tier<lanes) {
         for(W q=v;q;q&=q-1) at[block][tier][low(q)]|=bit(i&63);
         posted[i]++;
     }
  }
  W possible(int block,W v){
    W out=~W(0);
    for(int j=0;j<lanes && out;j++){
       W one=0,two=0,three=0;
       const W* a=at[block][j];
       for(W q=v;q;q&=q-1){
          W h=a[low(q)];
          three|=two&h;
          two|=one&h;
          one|=h;
       }
       out&=~one|three;
    }
    return out;
  }
};
static Prefilter quick;
