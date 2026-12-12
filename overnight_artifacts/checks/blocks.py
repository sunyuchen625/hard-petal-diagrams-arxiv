
def lin(n): return tuple(2*i%n for i in range(n))
def W(k): return (0,*range(3,4*k,2),1,*range(4,4*k+1,2),2)

def reducekey(p):
 n=len(p)
 d=tuple((y-x)%n for x,y in zip(p,p[1:]+p[:1]))
 m=min(d)
 return min(t[i:]+t[:i] for t in [d,d[::-1]] for i,x in enumerate(t) if x==m)
def zc(p):
 j=p.index(0)
 return p[j:]+p[:j]

def insert(p):
 n=len(p)
 for m in range(1,n+1):
    l=tuple(x if x<m else x+2 for x in p)
    for j in range(n):
        for sign, block in [('+',(m,m+1)),('-',(m+1,m))]:
            yield l[:j]+block+l[j:],f'I{sign}({j},{m})'

def delete(p):
 n=len(p)
 for i,a in enumerate(p):
    b=p[(i+1)%n]
    if abs(b-a)==1:
        d=min(a,b)
        yield tuple(x if x<d else x-2 for x in p if x!=a and x!=b),f'D{d}'
    elif abs(b-a)==n-1:
        yield tuple(x-1 for x in p if x!=a and x!=b),'RD0'
def xmove(p):
 n=len(p)
 pos=[0]*n
 for i,v in enumerate(p):pos[v]=i
 q=p+p
 for i,u in enumerate(p):
    v=q[i+1]
    for x,y in [(u,v),(v,u)]:
        if not 3<=(y-x)%n<=n//2+1: continue
        z,w=(x+1)%n,(y-1)%n
        j,h=pos[z],pos[w]
        if (h-j)%n==1: pass
        elif (j-h)%n==1: j=h
        else: continue
        r,s=(i,j) if (j-i)%n%2==0 else (j,i)
        t=s+(n if s<r else 0)
        a=(y-x)%n-3
        def bad(l):return (((q[l]-x-2)%n<a)!=((q[l+1]-x-2)%n<a))
        if any(bad(l) for l in range(r+2,t,2)):continue
        b=r+n-1
        while b>t+2 and not bad(b-1):b-=2
        # Walk back along the odd arc while all new suffix pairs respect the interval.
        if any(bad(l) for l in range(t+2,b,2)):continue
        swaps={x:z,z:x,y:w,w:y}
        out=tuple(swaps.get(l,l) for l in p)
        yield out, f'X({q[b]},{x},{w})'

def reductions(p,ops='IXDD',key=reducekey):
 steps={p:[]}
 for op in ops:
    f={'I':insert,'D':delete,'X':xmove}[op]
    current={}
    for q,tr in steps.items():
        for r,m in f(q):
            if op=='X' and p==r: continue
            current.setdefault(r,tr+[m])
    steps=current
 d={}
 for q,trace in steps.items():d.setdefault(key(q),(zc(q),' '.join(trace)))
 return list(d.values())

def directseq(p,depth=5,stay=True):
    targets={len(p)-2:dict(),len(p):dict()}
    init=reducekey(p)
    layer={}
    for q,m in insert(p):
        for r,x in xmove(q):layer.setdefault(r,[m,x])
    seen=set(layer)
    for i in range(depth):
        todo={}
        for u,seq in layer.items():
            for q,a in delete(u):
                if reducekey(q)!=init and stay:targets[len(p)].setdefault(reducekey(q),(zc(q),' '.join(seq+[a])))
                for v,b in delete(q):targets[len(v)].setdefault(reducekey(v),(zc(v),' '.join(seq+[a,b])))
            for v,x in xmove(u):
                if v not in seen:
                    todo[v]=seq+[x]
                    seen.add(v)
        layer=todo
        if not layer:break
    return tuple(list(l.values()) for l in targets.values())
def pos(k):return (0,*range(6,4*k+1,2),5,3,1,*range(7,4*k,2),4,2)
if __name__=='__main__':
 import random
 ns={}
 exec(open('scripts/verify_all.py').read().split('def verify_lean_transcript')[0],ns)
 rng=random.Random(10)
 for n in range(5,24,2):
    for j in range(100):
        q=tuple(rng.sample(range(n),n))
        assert {zc(t) for t,_ in xmove(q)} == {ns['rot_height'](r,-j) for j in range(n) for r in ns['X_moves_single_fast'](ns['rot_height'](q,j))}
 print('cyclic X finder vs direct rotation check: 1000 words OK')
 for k in range(2,8):
    d={reducekey(W(k)):W(k)}
    sizes=[len(d)]
    for j in range(k-1):
        d={reducekey(q):q for u in d.values() for q,t in reductions(u)}
        sizes.append(len(d))
        if not d:break
    print('W',k,'IXDD orbit counts',sizes)
 p=(0,4,8,6,9,11,1,5,3,7,10,12,2)
 print('k=4 obstruction at length 13:',p,'IXDD',reductions(p))
 assert not reductions(p)
