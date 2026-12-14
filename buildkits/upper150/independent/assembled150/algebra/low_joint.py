from low_short import small,high,one_label
from twin import Twin,star,gain,shortgain
def check(n,k,h,br):
    B=Twin(n,n,k,k,h,h,False,br)
    q=(B.budget4()+12)//4
    u=B.cost(1)
    if u<=q:return True
    def off(u,v,j,t):
        a=u-j;b=v-j;r=k-1
        return (j-1)*star(n,t,r)-r*j*(j-1)//2+min(a*star(n,t,b)-b*a*(a+2*j-1)//2,
                    b*star(n,t,a)-a*b*(b+2*j-1)//2)
    def upper(t):
        return max(
                [off(k,k,j,t)-t*gain(B) for j in range(2,k-1)]
                +[off(k-1,k,j,t)-t*(gain(B)-1) for j in range(1,k-1)]
                +[off(k-2,k,j,t) for j in range(1,k-2)]
                +[off(k-1,k-1,j,t)-t*shortgain(B) for j in range(2,k-1)]) if br==1 else max(off(k,k,j,t) for j in (1,k-1))
    R=star(n,1,h)
    if h>k:u=min(u,R+upper(1))
    if u<=q:return True
    L=B.lower()
    for _ in range(15):
        d=u-q-1
        v=u
        if L>=6:v=min(v,(B.cost(2)+one_label(n,L,d))//2)
        if h>k and h>=6:
            v=min(v,R+(upper(2)+one_label(n,h,d))//2)
        if v<=q:return True
        if v==u:return False
        u=v
    return False
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    for n in range(284,300):
        for h in range(6,high(n)):
            assert all(check(n,6,h,br) for br in (1,2)) or small(n,6,h),(n,h)
    print('284 to 299, k = 6 passed')
