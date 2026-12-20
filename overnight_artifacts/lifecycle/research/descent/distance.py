"""Add shortest-exchange records to temporary copies of two independent censuses.

Both originals and their labelled output tables stay unchanged. The new
rows partition each status by the number of exchanges before deletion.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
from itertools import permutations
from runpy import run_path
from tempfile import TemporaryDirectory
import subprocess
import sys
if not __debug__:
    raise SystemExit('Assertions required.')
here=Path(__file__).resolve().parent
base=here.parent/'cover'
archive=here.parents[1]/'logs'/'cover'

declarations=r'''
#include <fstream>
using Delay=array<int,4>;
map<Delay,uint64_t> untilExit;

ofstream extremal("words.tsv");
template<class T> void witness(int d,int weight,const T& spec){
    const int lower=n==9?1:n==11?2:n==13?4:n==15?7:0;
    assert(d<=lower);
    if(d!=lower||!lower)return;
    extremal<<n<<' '<<d<<' '<<weight;
    for(int i=0;i<n;i++)extremal<<' '<<int(spec[i]);
    extremal<<'\n';
}

void finish(){
    extremal.close();
    assert(extremal.good());
    ofstream file("distance.tsv");
    for(auto& [v,w]:untilExit){
        file<<n;
        for(int k:v)file<<' '<<k;
        file<<' '<<w<<'\n';
    }
    file.close();
    assert(file.good());
}
'''

forward=r'''
// The original search answers "reachable?". Here a queue also records
// shortest distances. At the root examine *all* possible first exits.
void recordLength(Info first,int code,int weight){
    if(code<2){untilExit[{code,-1,-1,0}]+=weight;return;}
    vector<Word> q{p};
    vector<int> distance{0};
    for(size_t i=0;i<q.size();i++){
        int best=n,shortHits=0;
        auto a=i?analyze(q[i]):first;
        for(int t=0;t<a.len;t++){
            auto [x,y]=a.moves[t];
            Word z=q[i];
            for(int j=0;j<n;j++){
                int h=z[j];
                if(h==x||h==y)z[j]=up[h];
                else if(h==up[x]||h==up[y])z[j]=down[h];
            }
            if(!permitted(z)){
                int gap=dist[x][y]-2;
                assert(gap>0&&gap!=2);
                best=min(best,gap);
                shortHits+=gap==1;
            }else if(code==3&&find(q.begin(),q.end(),z)==q.end()){
                q.push_back(z);
                distance.push_back(distance[i]+1);
            }
        }
        if(best<n){
            int d=distance[i]+1;
            witness(d,weight,p);
            assert(d==1?code==2:code==3);
            untilExit[{code,d,d==1?best:-1,d==1?shortHits:0}]+=weight;
            return;
        }
    }
    abort();
}
'''

backward=r'''
// Work on inverse positions. Keep complete, disjoint frontiers, applying
// all literal moves at every height cut. Level one gets a separate count.
void recordLength(const Pos& start,int code,int weight){
    int d=-1,shortHits=0,width=-1;
    if(code==2){
        d=1;
        width=n;
        for(auto [a,b]:exchanges(start)){
            Pos x=start;
            swap(x[a],x[nextPos[a]]);
            swap(x[b],x[nextPos[b]]);
            if(!inA(x)){
                int gap=min(b-a-2,n+a-b-2);
                width=min(width,gap);
                if(gap==1)shortHits++;
            }
        }
        assert(width<n&&width>=1&&width!=2);
    }
    if(code==3){
        set<Pos> current{start},past;
        for(d=1;;++d){
            assert(!current.empty());
            set<Pos> next;
            bool done=false;
            for(auto& x:current){
                for(auto [a,b]:exchanges(x)){
                    Pos y=x;
                    swap(y[a],y[nextPos[a]]);
                    swap(y[b],y[nextPos[b]]);
                    if(!inA(y))done=true;
                    else if(!current.count(y)&&!past.count(y))next.insert(y);
                }
            }
            if(done)break;
            past.insert(current.begin(),current.end());
            current.swap(next);
        }
        assert(d>=2);
    }
    witness(d,weight,start);
    untilExit[{code,d,width,shortHits}]+=weight;
}
'''

def changed(src,old,new):
    assert src.count(old)==1
    return src.replace(old,new)


def extend(name):
    src=(base/(name+'.cpp')).read_text()
    if name=='spectrum':
        mark='void record(){'
        call='int code=status(a);'
        hook='recordLength(a,code,w);'
        proc=forward
    elif name=='inverse':
        mark='void inspect(int period){'
        call='int code=classify(where,bad,label);'
        hook='recordLength(where,code,period);'
        proc=backward
    else:
        raise ValueError(name)
    src=changed(src,mark,declarations+proc+'\n'+mark)
    src=changed(src,call,call+'\n    '+hook)
    assert src.endswith('}\n')
    return src[:-2]+'    finish();\n}\n'


def parse(s,n):
    c=Counter()
    for line in s.splitlines():
        size,status,d,width,short,count=map(int,line.split())
        assert size==n and count>0 and 0<=status<=3
        assert (d>=2 if status==3 else d==1 if status==2 else d==-1)
        assert (0<width<=(n-4)//2 and width!=2 if d==1 else width==-1)
        assert short>=0 and ((short>0)==(width==1))
        key=(status,d,width,short)
        assert key not in c
        c[key]=count
    return c


def verify_sizes(data,verbose=True):
    ran=[]
    for n in range(5,16,2):
        c=parse('\n'.join(
            line for line in data.splitlines() if line.split()[0]==str(n)),n)
        orig=Counter()
        available=Counter()
        for row in (archive/f'inverse1-{n}.tsv').read_text().splitlines():
            fields=list(map(int,row.split()))
            orig[fields[-2]]+=fields[-1]
            if fields[-2]==2:available[fields[3]]+=fields[-1]
        statuses=Counter()
        for k,w in c.items():statuses[k[0]]+=w
        assert statuses==orig
        if n<=9:
            assert direct(n)==c
        size=sum(c.values())
        short=sum(w for (_,_,a,_),w in c.items() if a==1)
        shortWeighted=sum(k*w for (_,_,_,k),w in c.items())
        endpoints=sum(w for (_,_,a,_),w in c.items() if a>=3)
        two=sum(w for (_,d,_,_),w in c.items() if d==2)
        longer=sum(w for (_,d,_,_),w in c.items() if d>=3)
        maximum=max([0]+[d for _,d,_,_ in c])
        assert {k[1] for k in c if k[1]>0}==set(range(1,maximum+1))
        for q in range(1,2+n):
            assert sum(w for k,w in c.items() if k[3]>=q)<=sum(w for k,w in available.items() if k>=q)
        if n<=13:
            row,=[list(map(int,r.split())) for r in (archive.parent/'census2').read_text().splitlines()
                  if r.startswith(str(n)+' ')]
            assert (short,short+endpoints,two+longer)==tuple(row[15:18])
        assert short+endpoints==orig[2] and two+longer==orig[3]
        if verbose:print(n,size,shortWeighted,short,endpoints,two,longer,maximum)
        ran.append((n,size,shortWeighted,short,endpoints,two,longer,maximum))
    assert sum(len(parse('\n'.join(line for line in data.splitlines()
                     if line.split()[0]==str(n)),n)) for n in range(5,16,2))==len(data.splitlines())
    return ran


def direct(n):
    mod=run_path(str(here.parent/'exchanges'/'exchange.py'))
    scan,perform=mod['analyse'],mod['perform']
    out=Counter()
    for p in permutations(range(1,n)):
        p=(0,)+p
        a=scan(p)
        if a.deletions:continue
        assert p[0]==0
        seen={p}
        current={p}
        d=0
        found=[]
        while current and not found:
            d+=1
            future=set()
            for q in current:
                for move in scan(q).moves:
                    r=tuple(perform(q,move))
                    if scan(r).deletions:
                        r1=move.radius
                        found.append(min(2*r1-1,n-2*r1-3))
                    elif r not in seen:
                        seen.add(r)
                        future.add(r)
            current=future
        if not found:out[bool(a.moves),-1,-1,0]+=1
        elif d==1:out[2,1,min(found),found.count(1)]+=1
        else:out[3,d,-1,0]+=1
    return out



def representatives(data,n,name):
    result=set()
    for row in data.splitlines():
        size,d,w,*entries=map(int,row.split())
        assert size==n and sorted(entries)==list(range(n))
        if name=='inverse':
            # Inverse records are positions indexed by height.
            p=[entries.index(i) for i in range(n)]
            orientations=(p,)
        else:
            # A forward representative has also factored out traversal reversal.
            orientations=(entries,entries[::-1])
        orbit=set()
        for order in orientations:
            for c in range(n):
                q=tuple((v+c)%n for v in order)
                first=q.index(0)
                orbit.add((n,d)+q[first:]+q[:first])
        assert len(orbit)==w
        assert not orbit&result
        result.update(orbit)
    return result


def verify_words(data,records):
    rows=[tuple(map(int,r.split())) for r in records.splitlines()]
    assert rows==sorted(set(rows))
    sizes=Counter()
    for n,d,*p in rows:
        assert n in (9,11,13,15) and p[0]==0 and sorted(p)==list(range(n))
        assert all((p[i]-p[i-1])%n not in (1,n-1) for i in range(n))
        sizes[n,d]+=1
    for n in range(9,16,2):
        part=parse('\n'.join(r for r in data.splitlines() if r.split()[0]==str(n)),n)
        best=max(k[1] for k in part)
        assert sizes[n,best]==sum(w for k,w in part.items() if k[1]==best)
        print('Farthest on the finite part',n,best,sizes[n,best])
    assert set(sizes)=={(9,1),(11,2),(13,4),(15,7)}


def pin_words(records):
    assert sha256(records.encode()).hexdigest()=='a14ff6bb13b00ff10682a192792c76f40c614451d750dea0015bba9d36891b31'


def negative_words(records):
    rows=records.splitlines()
    bad='15 7 0 5 1 3 7 12 8 10 13 6 14 2 4 11 9'
    assert bad not in rows and rows[-180]=='15 7 0 2 4 11 9 14 6 1 3 7 12 8 10 13 5'
    search=run_path(str(here/'maximal.py'))['search']
    assert len(search(tuple(map(int,bad.split()[2:])))[1])==6
    replacement=rows.copy()
    replacement[-180]=bad
    replacement.sort(key=lambda x:tuple(map(int,x.split())))
    idle='9 1 0 2 4 6 8 1 3 5 7'
    assert idle not in rows
    blocked=sorted([idle,*rows[1:]],key=lambda x:tuple(map(int,x.split())))
    for group in ([rows[1],rows[0],*rows[2:]], [rows[0],*rows], replacement, blocked):
        try:pin_words('\n'.join(group)+'\n')
        except AssertionError:continue
        raise AssertionError('Uncaught edit to the literal root list.')
    print('Rejected a row swap, an extra root and equal-count replacements by a distance-six word and a blocked word.')


def pin(data):
    assert sha256(data.encode()).hexdigest()=='22f12512251e514d22368954d86930de12e626bef3c9c4fd1f1a6a4060461798'
    assert data==(archive.parent/'descent'/'length1.tsv').read_text()


def negative(data):
    for old,new in (('15 3 7 -1 0 180','15 3 9 -1 0 180'),
                    ('15 3 6 -1 0 1950\n15 3 7 -1 0 180',
                     '15 3 6 -1 0 180\n15 3 7 -1 0 1950'),
                    ('15 2 1 1 4 10890','15 2 1 1 9 10890')):
        altered=changed(data,old,new)
        try:pin(altered)
        except AssertionError:continue
        raise AssertionError('Uncaught status-preserving change')
    print('Rejected three changes preserving the old status counts.')


def examples():
    mod=run_path(str(here.parent/'exchanges'/'exchange.py'))
    scan,perform=mod['analyse'],mod['perform']
    def advance(p):
        return [perform(p,m) for m in scan(p).moves]
    for p in ((0,2,4,9,7,10,6,1,3,8,5),(3,0,6,9,12,4,2,7,10,5,1,8,11)):
        assert not scan(p).deletions
        step=advance(p)
        assert len(step)==2 and not any(scan(q).deletions for q in step)
        assert any(scan(r).deletions for q in step for r in advance(q))
    print('Two examples needing two moves confirmed.')


def full(root,upto=15):
    files=[]
    batches=[]
    for name in ('spectrum','inverse'):
        build=root/name
        build.mkdir()
        src=build/(name+'.cpp')
        src.write_text(extend(name))
        exe=build/name
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror','-pedantic',
                        str(src),'-o',str(exe)],cwd=build,check=True)
        output=b''
        batch=set()
        for n in range(5,upto+1,2):
            dst=build/'distance.tsv'
            if dst.exists():dst.unlink()
            original=subprocess.check_output([str(exe),str(n)],cwd=build)
            assert original==(archive/f'{name}1-{n}.tsv').read_bytes()
            data=dst.read_bytes()
            c=parse(data.decode(),n)
            if n<=9:assert c==direct(n)
            print(name,n,'original census verified, added cells',len(c),flush=True)
            output+=data
            batch.update(representatives((build/'words.tsv').read_text(),n,name))
        files.append(output)
        batches.append(batch)
    assert files[0]==files[1]
    assert batches[0]==batches[1]
    records=''.join(' '.join(map(str,row))+'\n' for row in sorted(batches[0]))
    return files[0].decode(),records



if __name__=='__main__':
    assert len(sys.argv)==3 and sys.argv[1] in ('build','check','small')
    target=Path(sys.argv[2])
    mode=sys.argv[1]
    examples()
    if mode=='check':
        data=(target/'distance.tsv').read_bytes().decode('utf-8')
        records=(target/'words.tsv').read_bytes().decode('utf-8')
    else:
        assert not target.exists()
        with TemporaryDirectory() as tmp:
            data,records=full(Path(tmp),9 if mode=='small' else 15)
    if mode!='small':
        pin(data)
        negative(data)
        pin_words(records)
        negative_words(records)
        print('N A short-with-multiplicity any-short-exit other-immediate exactly-two >=three max-finite-or-zero')
        verify_sizes(data)
        verify_words(data,records)
    if mode!='check':
        target.mkdir()
        (target/'distance.tsv').write_text(data)
        (target/'words.tsv').write_text(records)
    print('[OK] Exact exchange distances, mode',mode)
