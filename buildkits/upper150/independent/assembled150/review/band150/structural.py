"""Rebuild all per-board Go inputs, including parameters needing no Go phase."""
import sys,os,subprocess,tempfile,hashlib,re
from pathlib import Path as P
assert __debug__
folder=P(__file__).resolve().parent
root=folder.parent.parent/'structure'
def config():
    return [
        ('pressure_range','report150','150 209 16 40'),
        ('priority_main','priority','150,209,15,15,40 150,192,14,14,20'),
        ('age','age13','193,209,14,14,40 150,176,13,13,30 177,180,13,13,15'),
        ('cases','cases13','181,209,13,13,35'),
        ('tolled','tolled12','150,168,12,12,25'),
        ('stronger','stronger12','169,180,12,12,20'),
        ('push','push12','181,198,12,12,35')]
def inventory(blob):
    records=[]
    for b in blob.decode().splitlines():
        tag,*r=b.split()
        if tag=='start':
            records.append([int(r[0]),int(r[1]),0])
        elif tag=='box':records[-1][2]+=1
        else:assert tag=='end',tag
    return records
def verify(blob,log):
    lines=log.decode().splitlines()
    assert lines[-1]=='Passed'
    data=inventory(blob)
    r=[list(map(int,v)) for v in re.findall(r'board (\d+) (\d+) boxes (\d+) rules \d+ failures 0',log.decode())]
    assert r==data,(r[:2],data[:2],len(r),len(data))
    return len(data),sum(z[2] for z in data)
def main():
    env=dict(os.environ)
    env.update(GOMAXPROCS='1',CGO_ENABLED='0')
    with tempfile.TemporaryDirectory()as d:
        for x in ('pressure','priority'):
            subprocess.run(['go','build','-o',d+'/'+x,x+'.go'],cwd=root,env=env,check=True)
        for x,y,z in config():
            blob=subprocess.check_output([sys.executable,'-I','-B',x+'.py',*z.split()],cwd=root)
            result=subprocess.check_output([d+('/pressure'if x=='pressure_range'else'/priority')],cwd=root,env=env,input=blob)
            details=verify(blob,result)
            assert result==(root/(y+'.log')).read_bytes(),y
            print(y,z,hashlib.sha256(blob).hexdigest(),*details,flush=True)
if __name__=='__main__':main()

