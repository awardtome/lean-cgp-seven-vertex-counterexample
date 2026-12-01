"""Exact verification of the seven-vertex chordal graph counterexample.
Python 3.10+; standard library only. Run `python3 verify.py`.
"""
from itertools import combinations

N=7
PAIRS=list(combinations(range(N),2))
A,B,Z,W,T=(41955, 613396, 555587, 101780, 611380)
GRAPHS=(A,B,Z,W,T)

def bit(x,i):return x>>i&1
def subset_masks():
    for s in range(1<<N):
        yield sum(1<<i for i,(u,v) in enumerate(PAIRS) if bit(s,u) and bit(s,v))
COORDS=list(subset_masks())
def imset(m):
    return tuple(int(bool(s) and m&s==s) for s in COORDS)

def simplicial_order(g):
    A=[set() for _ in range(N)]
    for i,(u,v) in enumerate(PAIRS):
        if bit(g,i):A[u].add(v);A[v].add(u)
    S=set(range(N)); order=[]
    while S:
        vs=[v for v in S if all(x in A[y] for x,y in combinations(A[v]&S,2))]
        if not vs:return None
        v=min(vs);S.remove(v);order.append(v)
    return order

def main():
    assert not A&B
    print("Endpoint and witness perfect elimination orders:")
    for name,g in zip("ABZWT",GRAPHS):
        order=simplicial_order(g)
        assert order is not None
        print(name, order)
    a,b,z,w,t=map(imset,GRAPHS)
    assert all(x+y+v==i+2*j for x,y,v,i,j in zip(z,w,t,a,b))
    assert (a[3],a[65],b[3],b[65],z[3],z[65])==(1,1,0,0,1,0)
    assert a!=b
    wanted=tuple(x+y for x,y in zip(a,b))
    union=A|B
    checked=0
    both_chordal=0
    candidates=[]
    g=union
    while True:
        h=union^g
        if g<h:
            checked+=1
            if simplicial_order(g) is not None and simplicial_order(h) is not None:
                both_chordal+=1
                if all(x+y==v for x,y,v in zip(imset(g),imset(h),wanted)):
                    candidates.append((g,h))
        if g==0:break
        g=(g-1)&union
    assert (checked,both_chordal)==(65536,9820)
    assert candidates==[(A,B)]
    print("Exact incidence identity verified on",len(COORDS),"coordinates.")
    print(f"Of {checked:,} unordered partitions, {both_chordal:,} have two chordal members.")
    print("The only matching unordered pair is {A,B}.")
    print("The off-segment vertex Z and the identity certify a nonedge.")

if __name__=='__main__':main()
