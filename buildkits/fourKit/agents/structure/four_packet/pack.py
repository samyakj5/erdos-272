"""Write a private archive from the saved checksum index. No network or execution."""
from pathlib import Path
import io,gzip,tarfile,hashlib
here=Path(__file__).resolve().parent
root=here.parents[2]
def rel(p):return str(p.relative_to(root))
def members():
    seen={}
    def add(f,digest=None):
        path=f.resolve()
        name=rel(path)
        assert f==path and path.is_file()
        got=hashlib.sha256(f.read_bytes()).hexdigest()
        assert digest is None or got==digest,(name,'source changed')
        seen[name]=got
    for part in ('sources','receipts','notes','tables'):
        path=here/(part+'.sha256')
        add(path)
        for row in path.read_text().splitlines():
            digest,name=row.split('  ',1)
            add(root/name,digest)
    return sorted(seen)
def export():
    files=members()
    path=here/'four-private-v2.tar.gz'
    with path.open('wb')as raw,gzip.GzipFile(filename='',mode='wb',fileobj=raw,mtime=0,compresslevel=6) as gz:
        with tarfile.open(mode='w|',fileobj=gz)as tar:
            for name in files:
                data=(root/name).read_bytes()
                entry=tarfile.TarInfo(name=name)
                entry.size=len(data)
                entry.mode=0o600
                tar.addfile(entry,io.BytesIO(data))
    print('archive',len(files),path.stat().st_size,hashlib.sha256(path.read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    export()
