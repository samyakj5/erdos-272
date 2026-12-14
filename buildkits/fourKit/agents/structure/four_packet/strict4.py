"""Read-only post-run checks for the private E272 mixed v1 k=4 replay.
Run python3 -IBu strict4.py --live /.../agents/structure/four_packet --audit /.../v3-audit.out.
No search, network, file writes or ownership changes. Requires live stage trees to remain present.
"""
import argparse,ast,collections,hashlib,importlib,json,os,re,stat,sys
from pathlib import Path
if not (__debug__ and sys.dont_write_bytecode and sys.flags.isolated):
    raise SystemExit('run with python3 -IBu')
V1={
 'replay.py':'d1d85022d62622d20cec06c3dda1f35d9e53a8fa5f8cc650c3c3bbaa1f4828a0',
 'pack.py':'94806ff6219acdfac46d1806f7667cb9e3c160002e5b6082195c50b284e6ff2c',
 'sources.sha256':'1cb053069b3fb17ec407098580dc23b9ee171826f82596c1a660a97d20e539a6',
 'notes.sha256':'6f04e8a81bab2f7b2d8735277a70c325f0d342ee6f7bea3d6bc3d970310fb507',
 'tables.sha256':'608a5cc883ae23d46d9db43ee671ae1d9e11102666afce9d7825efc5b41c0c3a',
 'receipts.sha256':'011e4e870c5da8725f294eccdb3fddc41a1999b67717808ffd07253001cdc001',
 'runs.tsv':'75a3fb04719527ff699da25614a66d23773eef726cd1d7325ed7c0209c7974b7',
}
TOOLS={
 'grid70audit.py':'81b672fbd48504e4356e0c73df71e8a8eb8af68771c1f2ebd14cc096fee59574',
 'fast4.py':'9001f2a30f93b46b005bda226f2c40c8329022005d289bc9192681fd34753315',
 'fastfern.py':'7421f948069adc45032d913cfd1fdb4c142dbc02c99d111e3811161b021ca6fa',
 'credit4.sha256':'d0b0af573dc4b65e6147e0982fe356aebfbdeb2739798fe8ef5bf120e3c3ccaf',
 'credit4.py':'534a8ddaa8218d50658f820f12bdcf7b68786cd2d35c09c15943603d8184ec4a',
 'creditahead4.py':'b2f90a2591660ce6e03d6178db37c31c9e61a8fc41fcae9eaee2321a57cdfa7c',
 'ramp-split/stairs.cpp':'168bc8eecce0c96c92759eb60e14c39d36fe0ec789a5c4488536cf18cf7a574f',
 'ahead4.py':'5d50a131681495dca89f0df30e064c40379793990b2e62dc17f2e44254819008',
 'axisahead4.py':'6a6d399ac5209be2866aadf451297b1c2af3d912e10e00564def38f4e0b9a4f3',
 'axisindex4.py':'235dd831bfb7c19dacd8a2cb6695c285336db30d752223ff8828eec9a7c83fe7',
 'dualahead4.py':'eb024bb0d5d4b968a33145a12d3d9af74b79f84f9d8e38fe6a83000940a1215c',
 'dualbench4.py':'4c45c375b73ca1c97751f1627532d84f399d139ca9e6877503c3acd393542ab9',
 'native4.py':'2daf62caf22c8523b8a95cd6275cfff0e68f26e7b133c8788998972d1310e1f5',
 'oddahead4.py':'09c9a310ea45ee66657c7f6669b9152b4e222105525004f2b00cd34695d3bf7b',
 'oddbench.py':'fcd2f4c48fca7d9971b3a1cd160c51da1eef2b713d1c95e0900db2dbc73a03ac',
 'orderfast4.py':'be2f817ab484cc4660ad4bb3f48b244f857929ef44f34ccd428ccd87950269b8',
 'packloss4.py':'2fed695cd7c632563d7002bf0f95228c49c6cd20841cfd8b6b49e5b6354a4caf',
 'ramp_fast4.py':'6028ddd2b165670145950dc8ed2e69dbafcf76f817878304e8e5326ce4b3f43c',
 'ramp_index4.py':'ab9bf0a99cb33a9212d9bdb49b3181b6f425f4702a5fc0656f476c3a53a56118',
 'ramphead4.py':'60a7fb202b202190b416f7310739c7cc758fcdfd49d75c3adf5a106a0f7fdae5',
 'rapidahead4.py':'8748a147ea1645902d2bb9bafea6d5e49dffc3c0d3c496703fefa07f76de9857',
 'rapidbench4.py':'a67205ccc4ed3fec01b8c566d4ef17dd6d867f9510ed9b86f9c65cefb2e95aed',
}
PORTABLE={
 '54bc6b3645b07445f662fd76907ca58b26eddef86ceb94dea0850c5512028521',
 '2c7549e46e5b878b766d1d8f899cf77f5f2069cd4a1589460e8785d9ef342155'
}
SMALL={f'{n:05}' for n in (*range(1999,2006),*range(2010,2014),3230)}
MODES=dict(zip('abcdefghi','ahead4 native4 oddahead4 dualahead4 rapidahead4 ramphead4 axisahead4 creditahead4 creditahead4'.split()))
def sha(data):return hashlib.sha256(data).hexdigest()
def regular(p):
    t=p.lstat()
    assert stat.S_ISREG(t.st_mode) and p.resolve()==p.absolute(),p
    return t
def digest(p):
    regular(p)
    return sha(p.read_bytes())
def stamp(p):
    t=regular(p)
    return t.st_dev,t.st_ino,t.st_nlink,t.st_size,t.st_mtime_ns,t.st_ctime_ns
def read(p):
    regular(p)
    text=p.read_text()
    assert text.endswith('\n'),p
    return text.splitlines()
def imported(H,name):
    m=importlib.import_module(name)
    assert Path(m.__file__).resolve()==H/(name+'.py'),name
    return m
BUILD_LOGS={
 'verify.out':'c7325f266a100992adc44dc800d50beafa1a14c9ab4bf24ae854ba25dc5007a8',
 'build.out':'ac0c713d1452fa33972a83eb57df97de2fc60eadfd45c0fa09c17204014bbaba',
 'imports.out':'3103bdeb2b10d8274e7242e9b09b093971d5f6d4a4091cfc0b6b133f2ef8fedf',
 'native4-build.out':'2a0eb1e9dbf1eb0cb6dad56673a49783792a77bd3a1c001c773dc132fea882d0',
 'oddahead4-test.out':'19ff671a85afe2c6c5348e6ab5a798f7e0437b194487363e93ecf08f44145bfc',
 'dualbuild.out':'88d9237d9f2cdd02669d93a57aef9d66f74c4bac60e69cb36124ab72a4414815',
 'rapidbuild.out':'8334ee9b899571d89db236ecccb39c2fe7b8520fabb3ca2b3844af40ba81bed2',
 'rampbuild.out':'55c71af88b4f8abe091e6cb9b04077f3c3ca261a9f46863a7b662fed1366f13d',
 'axisbuild.out':'ec08e368337bdae5029945a82a82b39d10c334c2a852e790951ec87a0c2bbe9a',
 'creditbuild.out':'3cf4b6cb7d902805653854c529434c6b0fa5a95473387f5e23fa946d57864ecf',
}
def build_proof(H,tools,logs):
    # Explicit build transcripts bind today's overlay stamps to the earlier binary hashes.
    for f,d in BUILD_LOGS.items():
        assert digest(logs/f)==d,('build transcript changed',f)
    assert digest(H/'native4-tree/native4.sha256')=='a7a984ce6cc56a870a3401ea5cb88f044d9898c93ae7619cd09261c28aa43f14'
    assert digest(H/'credit4-v2-tree/verified.sha256')=='8bf03369038405536c75d228fa456e3b2017ccc4169f911bc3bbf47ab426d316'
    for s,f in zip('cdeg',['oddahead4-test','dualbuild','rapidbuild','axisbuild']):
        tool=tools[s]
        branch=tool.m.dst if s=='c' else tool.dst
        records=[x.split() for x in read(logs/(f+'.out'))if x.startswith('BUILT ')]
        assert len(records)==len(tool.versions)
        assert {int(x[1]) for x in records}==set(tool.versions)
        for _,v,lib,d in records:
            assert lib==f'libwing{v}.so' and digest(branch/lib)==d,(s,lib)
    records=[x.split()for x in read(logs/'rampbuild.out') if x.startswith('BUILT ')]
    assert len(records)==2 and {x[1]for x in records}=={str(H/'ramptrial'),str(H/'ramptrial/ramp-split')}
    for _,folder,d in records:assert digest(Path(folder)/'libstairs.so')==d
    audittext(logs/'grid70audit.log',False)
    print('Verified build transcripts and Linux stage checksums')
def setup(H,logs):
    for f,d in {**V1,**TOOLS}.items():
        assert digest(H/f)==d,(f,digest(H/f))
    assert digest(H/'portable.py') in PORTABLE
    sys.path.insert(0,str(H))
    pack=imported(H,'pack')
    members=pack.members()
    replay=imported(H,'replay')
    assert replay.H==H
    sys.path.insert(0,str(H))
    portable=imported(H,'portable')
    portable.compare()
    assert digest(H/'ramp-split/check.py')==digest(replay.R/'independent/ramp5/check.py')
    tools={s:imported(H,m) for s,m in MODES.items()}
    for s in 'bcdefgh':
        if s=='b':tools[s].verify(members)
        else:tools[s].verify()
    nt=H/'native4-tree'
    assert digest(nt/'agents/structure/four_packet/ramp-split/stairs.cpp')==TOOLS['ramp-split/stairs.cpp']
    assert digest(nt/'agents/structure/four_packet/ramp-split/check.py')==digest(H/'ramp-split/check.py')
    marker=digest(H/'credit4-v2-tree/verified.sha256')
    assert read(H/'credit4-v2-tree/compared')==[marker]
    for s in 'hi':assert read(H/('quick4'+s)/'credit4-stage')==['carry '+marker]
    build_proof(H,tools,logs)
    jobs=replay.schedule()
    assert len(jobs)==len({j.code for j in jobs})==9814
    assert {j.code for j in jobs if portable.legacy(j)}==SMALL
    return replay,tools,{j.code:(i,j) for i,j in enumerate(jobs,1)}
def counter(s):
    dic=ast.parse(s[s.index('{'):s.rindex('}')+1],mode='eval').body
    assert isinstance(dic,ast.Dict)
    obj=ast.literal_eval(dic)
    assert len(obj)==len(dic.keys) and all(type(k)==str and type(v)==int and v>=0 for k,v in obj.items())
    return tuple(sorted(obj.items()))
def summaries(lines,kind,select):
    out=[]
    for line in lines:
        if not line.startswith(kind+' '):continue
        v=line.split()
        n=4 if kind=='done' else 3 if select=='wing' else 6
        key=tuple(map(int,v[1:n+1]))
        out.append((key,counter(line)))
    return sorted(out)
def compare(j,actual,R):
    # replay.check already verified the successful shape and index of each row.
    f,a=j.family,j.argv
    if f=='centers' or f=='ramp' and a[1]=='splitramp.py':return
    old=(R/j.original).read_text().splitlines()
    assert not any(re.search(r'^(?:FAIL|OPEN|MISS|REJECT|unresolved|Traceback|ERROR|ABORT|limit|TIMEOUT)\b',x)
                   for x in (actual[:-2] if f=='split61' else actual)),j.code
    if f.startswith('wing'):
        n,o,b,e=map(int,a[-4:])
        records=[v for v in summaries(old,'PASS','wing') if v[0][:2]==(n,o) and b<=v[0][-1]<=e]
        assert records and summaries(actual,'PASS','wing')==records,'arm counts differ'
        assert all(x.startswith(('PASS ','part ','total ')) for x in actual)
    elif f.startswith('axes'):
        assert summaries(actual,'done','axes')==summaries(old,'done','axes'),'axis counts differ'
    elif f=='common':
        assert summaries(actual,'PASS','box')==summaries(old,'PASS','box'),'common counts differ'
        assert sum(x.startswith('common ') for x in actual)==1
        assert all(x.startswith(('PASS ','running ','common ','imports ')) for x in actual)
    elif f.startswith(('fern','balcony','sweep','probe','ripple','railing')):
        n,k,hj=map(int,a[-3:]);h,case=divmod(hj,10)
        pre=f'PASS {n} {n} {k} {h} {h} {case} '
        ref=[x for x in old if x.startswith(pre)]
        assert len(ref)==1
        assert summaries(actual,'PASS','box')==summaries(ref,'PASS','box'),'box counts differ'
        assert all(not x.startswith(('leaf ','leaves ')) for x in actual)
    elif f=='split61':
        assert [x for x in actual[:-2] if x.startswith('leaf ')]==[x for x in old if x.startswith('leaf ')]
        assert all(x.startswith(('running ','leaf '))for x in actual[:-2])
        assert counter(actual[-2])==counter(old[-1]) and dict(counter(old[-1]))['unresolved']==15
        assert counter(actual[-1])==(('balcony144',15),),'closure method'
        assert Path(actual[-1].split()[-1]).name==j.code+'.pending','closure path'
        for line in actual:
            if line.startswith('leaf '):
                n,o,z,e,a,case,req=map(int,line.split()[1:8])
                assert n==61 and case==1 and min(o,z,e,a)>=0
                assert o*(2*n+2-o)+4*(z+e)+a*a<req
    elif f=='twinfoil':assert actual==old
    elif f=='onion':assert len(actual)==1 and actual[0].split()[:-1]==old[-1].split()[:-1]
    elif f.startswith('empty'):
        assert [x for x in actual if x.startswith('trial ')]==[x for x in old if x.startswith('trial ')]
    elif f=='weighted':
        assert len(actual)==1 and actual[0] in old
    elif f=='ramp' and a[1]=='ranges.py':
        n,h,c,p,_=map(int,a[2].split(':'))
        assert actual[0].split()[:-1] in [x.split()[:-1]for x in old if x.startswith(f'PIV {n} {h} {c} {p} 1 ')]
def guard(H,g,main,j):
    t=g/'04180.log'
    assert digest(t)==digest(main/t.name) and t.samefile(main/t.name)
    assert not os.path.lexists(g/'04180.pending')
    assert set(inventory(g,{'04180'}))=={'04180'}
    p=g/'04180.json'
    regular(p)
    m=json.loads(p.read_text())
    assert type(m['returncode']) is int and m['returncode']==0 and m['result']==digest(t)
    data=m['inputs']
    assert data['input_checksums']==V1
    assert data['overlay']=='cc5ddb6f727415b6635ca2171ab61789a55e337a7ddc73c44d1c2cd3055986e2'
    assert data['driver']==digest(H.parent/'range390.py')
    assert data['guarded_driver']=='0189fd0216228870e73d14b29d3c62a0d2d7470db536b1d16a7b6b38b27721d4'
    assert data['observation']==digest(H.parent/'j23_31o10.log')
    assert data['binary']==digest(H.parent/'libwing390.so')
    assert data['code']==j.code=='04180' and tuple(data['job_argv'])==j.argv
    assert data['python_path'] and data['python']
def quick(s,i,j,tool):
    if s=='b':
        assert 300<=i<=2049
        assert j.family in ('centers','ramp') or j.family.startswith('axes')
    if s in 'hi':
        assert (75<=i<=299 if s=='h' else 3461<=i<=9814)
        return tool.boost(j,'carry')
    if s=='e':assert 3461<=i<=9814
    else:assert i<=2049
    return tool.boost(j)
def launch(H,tools,i,j,src):
    if src.startswith('quick4'):
        b=quick(src[-1],i,j,tools[src[-1]])
        return b.subdir,b.argv
    if src=='fast12':
        assert j.code in SMALL
        return j.subdir,('-IBu','four_packet/portable.py','_below',*j.argv[1:-3],'--fast84','--fast104',*j.argv[-3:])
    assert src in ('progress','band4a','redo03230')
    if src=='redo03230':assert j.code=='03230'
    if src=='band4a':assert 2050<=i<=3460
    return j.subdir,j.argv
def chunks(lines):
    # CPython -u prints each argument, separator and newline in separate writes.
    # Split only once each open event has seen a newline.
    run=[];n=0
    for line in lines:
        m=len(re.findall(r'START|DONE|LINK(?!ED)',line))
        if not m and not run:continue
        run.append(line+'\n')
        n+=m-1
        if not n:
            yield ''.join(run)
            run=[]
    assert not run,('truncated events',run)
def decode(run,source,jobs,ranks,command):
    # Check exact shuffle of the emits for overlapping print calls. Opaque timing
    # tokens have no proof significance. Each launch command is one atomic string.
    def advance(token,at):
        if token in ('@START','@DONE'):
            m=re.match(r'[0-9]{5}(?:-[acr][0-9]{2})?',run[at:])
            if m and m[0] in jobs:
                code=m[0]
                i,j=jobs[code]
                if token=='@START':
                    try:d,a=command(i,j,source)
                    except (AssertionError,KeyError,FileNotFoundError):return
                    yield code,(' ',j.family,' ',str(j.estimate),' ',d,' ',' '.join(a),'\n'),('START',code)
                else:
                    yield code,(' ',j.family,' ','@TIME','\n'),('DONE',code)
        elif token=='@LINK':
            if not source.startswith('quick4'):return
            for k in range(4,0,-1):
                r=run[at:at+k]
                if r in ranks:
                    code=ranks[r]
                    yield r,(' ',code,' ',jobs[code][1].family,'\n'),('LINK',code)
        elif token=='@TIME':
            for k in range(1,min(16,len(run)-at)+1):
                t=run[at:at+k]
                if re.fullmatch(r'(0|[1-9][0-9]*)\.[0-9]{1,3}',t):yield t,(),None
        elif run.startswith(token,at):yield token,(),None
    failed=set()
    def search(at,state):
        if at==len(run):return () if not state else None
        if (at,state) in failed:return None
        assert len(failed)<200000,('ambiguous transcript',run)
        for tag in ('START','DONE','LINK'):
            if run.startswith(tag,at):
                return search(at+len(tag),tuple(sorted((*state,(' ','@'+tag)))))
        for q,task in enumerate(state):
            if q and state[q-1]==task:continue
            for t,add,event in advance(task[0],at):
                rest=add+task[1:]
                tasks=state[:q]+state[q+1:]+((rest,)if rest else ())
                res=search(at+len(t),tuple(sorted(tasks)))
                if res is not None:return ((event,) if event else ())+res
        failed.add((at,state))
    events=search(0,())
    assert events and len(events)==run.count('\n'),('cannot recover command',source,run)
    return events
def traces(H,tools,jobs,logs,partial=False):
    plan=logs/'plan.out'
    assert digest(plan)=='4a055e8a44237b76344d8cc13d5955831550e179b928d17fc301b8bc8640c395'
    order=read(plan)[1:]
    assert len(order)==len(jobs)==9814
    ranks={}
    for code,(i,j) in jobs.items():
        assert order[i-1]==' '.join((code,j.family,str(j.estimate),j.subdir,*j.argv)),code
        ranks[str(i)]=code
    starts=set();done=set();linked={};rejected=set()
    for source in ['progress','band4a','fast12','redo03230',*('quick4'+s for s in MODES)]:
        p=logs/(source+'.out')
        lines=read(p)
        errors=[x for x in lines if 'REJECT' in x]
        if source in ('progress','redo03230'):
            sig=-4 if source=='progress' else -15
            assert len(errors)==1 and errors[0].startswith(f'REJECT 03230 sweep144 CalledProcessError({sig}, '),(p,errors)
            rejected.add((source,'03230'))
        else:assert not errors,(p,errors)
        if source.startswith('quick4') and not partial:
            assert lines[-1]=='COMPLETE',(source,'missing completion')
        mixed=0
        for run in chunks(lines):
            if run.count('\n')>1:mixed+=1
            for tag,code in decode(run,source,jobs,ranks,lambda i,j,s:launch(H,tools,i,j,s)):
                key=(source,code)
                if tag=='START':
                    assert key not in starts,(source,code,run)
                    starts.add(key)
                elif tag=='DONE':
                    assert key in starts and key not in done and key not in rejected,(source,code,run)
                    assert code not in SMALL or source=='fast12',('unverified legacy driver',code,source)
                    done.add(key)
                elif tag=='LINK':
                    assert key in done and code not in linked,(source,code,run)
                    linked[code]=source
        print('TRACE',source,'started',sum(s==source for s,c in starts),'done',sum(s==source for s,c in done),'links',sum(s==source for s in linked.values()),'interleavings',mixed)
    assert rejected<=starts
    assert {c for s,c in done if s=='fast12'}==SMALL
    assert {c for s,c in done if s=='band4a'}=={c for c,(i,j) in jobs.items() if 2050<=i<=3460}
    if not partial:assert starts==done|rejected,('incomplete jobs',sorted(starts-done-rejected)[:20])
    sources=linked.copy()
    staged=collections.defaultdict(set)
    for s,c in done:
        if s.startswith('quick4'):
            staged[s].add(c)
        else:
            assert c not in sources,('direct and linked copies',c,s,sources.get(c))
            sources[c]=s
    assert '04180' not in sources
    for s in sorted(staged):
        unused=sorted(c for c in staged[s] if linked.get(c)!=s)
        if unused:print('UNLINKED STAGE COPIES',s,len(unused),*unused)
    return sources,linked,staged
def audittext(p,primary):
    lines=read(p)
    assert any(re.fullmatch('PASS 1380 price vectors 171344 supplemental inequalities, minimum slack [0-9]+',x)for x in lines),(p,'grid70audit')
    if primary:
        assert sum(x.startswith('JOBS 9814 of 9814 ') for x in lines)==1,(p,'missing unfiltered audit')
        assert sum(x.startswith("TOTAL {'PASS': 9814} time ") for x in lines)==1,(p,'audit total')
        assert sum(x.startswith('COMPLETE all k4 local arithmetic.')for x in lines)==1,(p,'completion')
        assert not any(x.startswith(('REJECT ','Traceback ','SUBSET '))for x in lines),(p,'negative record')
def inventory(directory,jobs,main=False):
    assert directory.is_dir() and directory.resolve()==directory
    actual={}
    for p in directory.iterdir():
        assert not p.name.endswith('.pending'),('pending',p)
        if p.suffix!='.log':continue
        assert p.stem in jobs,('unknown log',p)
        actual[p.stem]=stamp(p)
    if main:assert set(actual)==set(jobs),('missing logs',len(set(jobs)-actual.keys()))
    return actual
def perform(H,main,logs,g,replay,tools,jobs,index):
    before=inventory(main,jobs,True)
    inode={}
    for code,t in before.items():
        identity=t[:2]
        assert identity not in inode,('aliased jobs',code,inode.get(identity))
        inode[identity]=code
    guard(H,g,main,jobs['04180'][1])
    done,linked,staged=traces(H,tools,jobs,logs)
    done['04180']='guard04180-stage'
    assert set(done)==set(jobs),('incomplete provenance',len(jobs.keys()-done.keys()),sorted(jobs.keys()-done.keys())[:20])
    for s in MODES:
        stage='quick4'+s
        stagefiles=inventory(H/stage,jobs)
        assert set(stagefiles)==staged[stage],('stage inventory',stage)
        for code,t in stagefiles.items():
            if linked.get(code)==stage:
                assert before[code]==t,('stage no longer linked',stage,code)
            else:
                assert t[2]==1 and t[:2] not in inode,('hidden link',stage,code)
                inode[t[:2]]=code
                path=H/stage/(code+'.log')
                replay.check(jobs[code][1],path)
                compare(jobs[code][1],read(path),replay.R)
                assert stamp(path)==t
    rows=[];bad=[]
    for code,(i,j)in jobs.items():
        path=main/(code+'.log')
        try:
            assert before[code][2]==(2 if code in linked or code=='04180' else 1),('unaccounted hard link',code)
            replay.check(j,path)
            actual=read(path)
            compare(j,actual,replay.R)
            if j.family=='split61':
                assert Path(actual[-1].split()[-1])==main/(code+'.pending'),'closure path differs from fresh singleton file'
            rows.append(f'{i}\t{code}\t{j.family}\t{done[code]}\t{digest(path)}')
        except Exception as e:
            bad.append((code,j.family,repr(e)))
    if bad:
        for b in bad[:40]:print('REVIEW',*b)
        raise RuntimeError(f'{len(bad)} result or counter discrepancies. Investigate them before accepting.')
    assert inventory(main,jobs,True)==before,'files changed during audit'
    data='\n'.join(rows)+'\n'
    if index:sys.stdout.write(data)
    print('PASS mixed replay provenance',len(rows),'jobs',len(linked),'quick links plus guarded 04180',dict(collections.Counter(done.values())))
    print('RESULT INDEX SHA256',sha(data.encode()))
def absname(p):return Path(os.path.abspath(p))
def verify_index(p,main):
    log=read(p)
    assert log[-2].startswith('PASS mixed replay provenance 9814 jobs ')
    rows=[r for r in log if '\t' in r]
    assert len(rows)==9814 and log[-9816:-2]==rows
    data='\n'.join(rows)+'\n'
    assert log[-1]=='RESULT INDEX SHA256 '+sha(data.encode())
    jobs={}
    for i,r in enumerate(rows,1):
        rank,c,f,origin,d=r.split('\t')
        assert rank==str(i) and re.fullmatch(r'[0-9]{5}(?:-[acr][0-9]{2})?',c)
        assert c not in jobs and re.fullmatch(r'[0-9a-f]{64}',d)
        assert (c=='04180')==(origin=='guard04180-stage')
        jobs[c]=d
    assert '04180' in jobs
    before=inventory(main,jobs,True)
    for c,d in jobs.items():
        assert digest(main/(c+'.log'))==d,('offline digest differs',c)
    assert inventory(main,jobs,True)==before
    print('PASS offline copy matches all 9814 live job hashes and audit summary')
    print(log[-1])
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--live',type=Path,default=Path.cwd(),help='original v1 four_packet with all overlays')
    ap.add_argument('--results',type=Path,help='defaults to live/fresh4')
    ap.add_argument('--logs',type=Path,help='launcher transcripts, default live')
    ap.add_argument('--guard',type=Path,help='default live/guard04180-stage')
    ap.add_argument('--audit',type=Path,help='output of edition3.py audit --out ABSOLUTE_FRESH4')
    ap.add_argument('--grid',type=Path,action='append',default=[],help='additional grid70audit.py transcripts for other price-generating interpreters')
    ap.add_argument('--index',action='store_true',help='print tab-separated job, origin and SHA256 rows')
    ap.add_argument('--preflight',action='store_true',help='only check static overlays, never certify results')
    ap.add_argument('--live-index-only',action='store_true',help='live stage pass before the separate unfiltered v3 audit')
    ap.add_argument('--verify-index',type=Path,help='offline live-index transcript to match against --results after the v3 audit')
    a=ap.parse_args()
    assert int(a.preflight)+int(a.live_index_only)+int(a.verify_index is not None)<=1
    H=a.live.resolve(strict=True)
    fresh=absname(a.results or H/'fresh4')
    if not a.preflight and not a.live_index_only:
        assert a.audit,'supply --audit after an unfiltered v3 audit'
        audittext(absname(a.audit),True)
        for p in a.grid:audittext(absname(p),False)
    else:assert not a.audit and not a.grid
    if a.verify_index:
        return verify_index(absname(a.verify_index),fresh)
    logs=absname(a.logs or H)
    replay,tools,jobs=setup(H,logs)
    if a.preflight:
        print('STATIC PREFLIGHT ONLY. No credit for results.')
        return
    if a.live_index_only:print('Live provenance check only. A separate unfiltered v3 audit remains mandatory.')
    g=absname(a.guard or H/'guard04180-stage')
    perform(H,fresh,logs,g,replay,tools,jobs,a.index or a.live_index_only)
if __name__=='__main__':main()
