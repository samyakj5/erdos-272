from pathlib import Path
import sys,time
sys.path.insert(0,str(Path(__file__).resolve().parent));import wing398
if __name__=='__main__':
 n,h,*rest=map(int,sys.argv[1:]);bad=0
 for A in range((n+1)//2,0,-1):
    T=n+1-A;st=time.monotonic()
    print('start',n,h,A,flush=True)
    ok=wing398.trial(n,A,T,A*T,A*T,0,max(0,A*T-h),3,True,A,T,A*T)
    if ok!=1:bad+=1
    print('pivot',n,h,A,ok,round(time.monotonic()-st,3),flush=True)
    if rest and A<=rest[0]:break
 print('sparse',n,h,'PASS'if not bad else 'miss',bad)
