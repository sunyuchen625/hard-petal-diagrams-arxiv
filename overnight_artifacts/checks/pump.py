exec(open('overnight_artifacts/checks/blocks.py').read().split('if __name__')[0])
from itertools import product, combinations
# t=0 and t=1 shapes have the same free length l on the rising runs.
def fill(shape,l,delta=0):
    A,B=shape
    a=len(A)+len(B)
    n=a+2*l+delta
    return A+tuple(range(a,n,2))+B+tuple(range(a+1,n,2))
def det(p):
    n=len(p)
    colrows=[p[2*i%n] for i in range(n)]
    endrows=[p[(2*i+1)%n] for i in range(n)]
    P=1000003
    d=1
    mat={}
    for i,y in enumerate(endrows):
        z=(i+(n+1)//2)%n
        row={i:1}
        c=1
        s=1 if z>i else -1
        for j in range(i+s,z,s):
            if (y-colrows[j])*(y-endrows[j])<0:
                row[j]=row.get(j,0)-2*c
                c=-c
        row[z]=row.get(z,0)-c
        if i==n-1:break
        row.pop(n-1,None)
        while row:
            a=min(row)
            if not row[a]%P:
                row.pop(a)
                continue
            if a not in mat:
                d=(d*row[a])%P
                r=pow(row[a],-1,P)
                mat[a]={j:v*r%P for j,v in row.items() if j!=a}
                break
            factor=row.pop(a)
            for j,b in mat[a].items():
                row[j]=(row.get(j,0)-factor*b)%P
        else:return 0
    return min(d,P-d)
def grow(A,B,i,j,r,s):
    # Insert labels i,j in output slots r and s. Unprocessed runs marked by -1 separate A from B.
    L=A+(-1,)+B
    def shift(z):return z+(z>=i)+(z>=j-1)
    u=[shift(z) for z in L]
    u.insert(min(r,s),i if r<s else j)
    u.insert(max(r,s),j if r<s else i)
    return tuple(u[:u.index(-1)]),tuple(u[u.index(-1)+1:])
def fit(p,q):
    u=q[0]+(-1,)+q[1]
    for i,j in combinations(range(len(u)-1),2):
        v=i,j,u.index(i),u.index(j)
        if grow(*p,*v)==q:yield v
def rules(p,q,l,d,target,limit=5):
    for u in fit(p,q):
        for slopes in product(range(3),repeat=4):
            cur=q
            for t in range(1,limit+1):
                i,j,r,s=[x+t*y for x,y in zip(u,slopes)]
                if i>=j or (u[2]-u[3])*(r-s)<=0:break
                cur=grow(*cur,i,j,r,s)
                word=fill(cur,l,d)
                if list(delete(word)) or det(word)!=target+2*(t+1):break
            else:yield u,slopes,cur

def pmp(t):
    return ((2,0,4,8+2*t,6,*(z for i in range(t) for z in (7+2*t-i,7+i))),(1,5,3,7+t))
def pump_check(start,targets):
    n=len(start)
    seen={}
    found={}
    def walk(p,t,b):
        if len(p)==n-2:
            k=reducekey(p)
            if k in targets and (k not in found or len(t)<len(found[k][0])):
                found[k]=(t,zc(p))
            return
        if p in seen and seen[p]>=b:return
        seen[p]=b
        if b:
            for q,m in xmove(p): walk(q,t+[m],b-1)
        for q,m in delete(p): walk(q,t+[m],b)
    def upward(p,t,b):
        for w,h in insert(p):
            for r,x in xmove(w):walk(r,t+[h,x],b-1)
        if b>1 and len(t)<4:
            for r,x in xmove(p):
                if len(t)>1 and r==start:continue
                upward(r,t+[x],b-1)
    for v,m in insert(start):
        upward(v,[m],6)
    print('mixed two-insertion search',len(seen),'states, targets',len(targets),'matches',len(found))
    for tr,q in found.values():print(' '.join(tr),q)
    return found
if __name__=='__main__':
    import fractions
    exec("def det_mat"+open("scripts/verify_all.py").read().split("def det_mat")[1].split("def jones_from_petal")[0])
    for k in range(2,8):
        for p in (W(k),pos(k),lin(4*k+3),lin(4*k+1)):
            assert det(p)==knot_det_from_petal(p)==2*k+1
    q=(0,4,8,6,10,14,12,1,5,3,7,11,9,13,2)
    print('period 4,4,-2 extension',q,det(q),knot_det_from_petal(q),'expected',13)
    assert det(q)==knot_det_from_petal(q)==81
    tests=[
        ('negative',pmp(0),pmp(1),4,0),
        ('positive low',((4,2,0),(5,3,1)),((6,3,0),(7,5,2,4,1)),5,1),
        ('positive plateau',((4,2,0),(5,3,1)),((5,7,4,2,0),(6,3,1)),5,1),
        ('positive second',((5,7,4,2,0),(6,3,1)),((7,9,5,2,0),(8,4,6,3,1)),5,1)]
    for name,p,q,l,d in tests:
        target=det(fill(p,l,d))
        records=list(rules(p,q,l,d,target))
        ys={grow(*q,*(x+y for x,y in zip(u,s))) for u,s,_ in records}
        print(name, 'embeddings',len(list(fit(p,q))),'laws tested',len(list(fit(p,q)))*81,'laws surviving',len(records),'possible second shapes',len(ys))
        start=zc(fill(q,l,d))
        targets={reducekey(fill(v,l-2,d)) for v in ys}
        print('source',start)
        for v in sorted(ys): print('target',zc(fill(v,l-2,d)))
        pump_check(start,targets)
