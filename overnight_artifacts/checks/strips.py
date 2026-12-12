exec(open('overnight_artifacts/checks/blocks.py').read().split('if __name__')[0])
from collections import Counter
from heapq import heappush,heappop
from itertools import count
def path(p,goal,maxsteps,limit):
    c=count()
    q=[(len(p),0,next(c),p,[])]
    seen={}
    counts=Counter()
    while q and len(seen)<limit:
        n,cost,_,p,tr=heappop(q)
        if len(p)==goal:return tr,counts
        key=reducekey(p)
        if key in seen and seen[key]<=cost or cost>maxsteps:continue
        seen[key]=cost
        counts[len(p)]+=1
        for r,m in list(delete(p))+list(xmove(p)):
            heappush(q,(len(r),cost+1,next(c),zc(r),tr+[(zc(r),m)]))
        if not list(delete(p)):
            for group in directseq(p,depth=8):
                for r,m in group:
                    if reducekey(r) in seen and seen[reducekey(r)]<=cost+len(m.split()): continue
                    heappush(q,(len(r),cost+len(m.split()),next(c),r,tr+[(r,m)]))
    return None,counts
for k in range(3,8):
    for f in (W,pos):
        p=f(k)
        tr,d=path(p,2*k+3,15*k,500)
        print('k',k,f.__name__, d)
        if tr:
            for x,m in tr:print(m,x)
        else: print('no path found')
