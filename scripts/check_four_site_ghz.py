"""Exact order test for the Schur complement at a generalized GHZ anchor."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product, combinations_with_replacement
from math import lcm, prod

from flint import fmpq_mat, fmpz_mat

PAIRS = tuple(combinations_with_replacement(range(3), 2))
COUNTS = tuple(tuple(pair.count(s) for s in range(3)) for pair in PAIRS)

def groups(n, t):
    """One representative per charge under the site and surviving color permutations."""
    color_actions = []
    for perm in permutations(range(3)):
        if tuple(t[i] for i in perm) == tuple(t):
            color_actions.append([PAIRS.index(tuple(sorted(perm[i] for i in pair))) for pair in PAIRS])
    seen = set()
    for initial in combinations_with_replacement(range(6), n):
        if initial in seen:
            continue
        deltas = [tuple(a-b for a,b in zip(COUNTS[j],COUNTS[initial[0]])) for j in initial]
        classes=[]
        for root in COUNTS:
            shift=[tuple(a+b for a,b in zip(root,delta)) for delta in deltas]
            if all(y in COUNTS for y in shift):
                shifted=tuple(COUNTS.index(y) for y in shift)
                classes.append(shifted)
                for colors in color_actions:
                    seen.add(tuple(sorted(colors[j] for j in shifted)))
        basis=[]
        for pairs in classes:
            for configuration in product(*[tuple(set((PAIRS[i],PAIRS[i][::-1]))) for i in pairs]):
                basis.append(tuple(zip(*configuration)))
        yield initial, sorted(basis)

def forms(n, t):
    pure=[(j,)*n for j in range(3)]
    @lru_cache(None)
    def diagonal(b):
        return sum(x*x*2**(n-b.count(j)) for j,x in enumerate(t))
    sub=fmpq_mat([[diagonal(pure[i]) if i==j else (-1)**n*t[i]*t[j] for j in range(3)] for i in range(3)]).inv()
    scale=lcm(*(diagonal(b) for b in product(range(3),repeat=n) if len(set(b))>1),*(int(x.denominator) for x in sub.entries()))
    scaled_sub=[[int(scale*sub[i,j]) for j in range(3)] for i in range(3)]
    @lru_cache(None)
    def row(a,b):
        vals=defaultdict(int)
        for i,amp in enumerate(t):
            if not amp or any(x!=y and x!=i for x,y in zip(a,b)):
                continue
            u=tuple(y if x==i else i for x,y in zip(a,b))
            vals[u]+=amp*prod(2-int(y==i) if x==i else -1 for x,y in zip(a,b))
        return vals
    def h(a,b,c,d):
        rows=row(c,b); cols=row(a,d); val=0
        for u,weight in rows.items():
            if len(set(u))==1:
                val+=weight*sum(scaled_sub[u[0]][j]*cols.get(pure[j],0) for j in range(3))
            else:
                val+=weight*cols.get(u,0)*(scale//diagonal(u))
        return val
    def r(a,b,c,d):
        return scale*prod(2*int(i==k and j==l)-int(i==l and j==k) for i,j,k,l in zip(a,b,c,d))
    return scale,h,r

def is_psd(mat):
    # For real symmetric integer input the spectrum is real. det(zI+M) has
    # nonnegative coefficients iff all eigenvalues of M are nonnegative.
    cp=(-mat).charpoly()
    return all(x>=0 for x in cp.coeffs())

def main(n,t,both=True,uniform_gap=False):
    if uniform_gap and tuple(t)!=(1,1,1):
        raise ValueError("The gap test uses the normalized uniform GHZ vector.")
    scale,h,r=forms(n,t)
    counts=Counter(); flags=[True,True]
    for initial,basis in groups(n,t):
        dim=len(basis);mats=[fmpz_mat(dim,dim),fmpz_mat(dim,dim)]
        for i,(a,b) in enumerate(basis):
            for j,(c,d) in enumerate(basis[:i+1]):
                x=r(a,b,c,d);y=h(a,b,c,d)
                if uniform_gap:
                    identity=int(i==j)
                    projector_numerator=int(b==d and len(set(a))==len(set(c))==1)
                    values=(48*(x-y)-scale*(3*identity-projector_numerator),16*(x+y)-scale*identity)
                else:
                    values=(x-y,x+y)
                for mat,val in zip(mats,values):
                    mat[i,j]=mat[j,i]=val
        flags[0] &= is_psd(mats[0]); flags[1] &= ((not both) or is_psd(mats[1]));counts[dim]+=1
    assert all(flags), 'The reference-point positivity test failed'
    print('n=',n,'amplitudes=',t,'sector sizes=',dict(sorted(counts.items())),'upper/lower=',flags,'denominator=',scale, flush=True)


from flint import fmpz_mpoly_ctx

def subspaces(initial,basis):
    n=len(initial); slots=[tuple(i for i,s in enumerate(initial) if s==v) for v in sorted(set(initial))];sizes=[len(v) for v in slots]
    for ls in product(*[range(1+m//2) for m in sizes]):
        vectors=defaultdict(list)
        for a,b in basis:
            word=tuple(PAIRS.index(tuple(sorted((a[i],b[i])))) for i in range(n));sgn=1;weights=[]
            for idx,l in zip(slots,ls):
                i=idx[0];p=PAIRS[word[i]]
                if p[0]==p[1]:
                    if l>0:sgn=0;break
                    weights.append(0);continue
                bits=[int(a[j]==p[1]) for j in idx]
                for z in range(l):
                    u,v=bits[2*z:2*z+2]
                    if u==v:sgn=0;break
                    if u:sgn*=-1
                weights.append(sum(bits[2*l:]))
            if sgn:vectors[word,tuple(weights)].append(((a,b),sgn))
        if vectors:yield ls,list(vectors.values())


C=fmpz_mpoly_ctx.get(['x','y']); x,y=C.gens(); ONE=C.constant(1); ZERO=C.constant(0); T=[x,y,ONE]; PURE=[(s,)*4 for s in range(3)];N=4
@lru_cache(None)
def diag(b):return sum((t*t*2**(N-b.count(j)) for j,t in enumerate(T)),ZERO)
G=[[diag(PURE[i]) if i==j else T[i]*T[j] for j in range(3)] for i in range(3)]
def minor(i,j):
    a,b=[s for s in range(3) if s!=i];p,q=[s for s in range(3) if s!=j];return (-1)**(i+j)*(G[a][p]*G[b][q]-G[a][q]*G[b][p])
ADJ=[[minor(j,i) for j in range(3)] for i in range(3)]; DET=sum((G[0][k]*ADJ[k][0] for k in range(3)),ZERO)
DEN={None:ONE,-1:DET};counts_d={}
for b in product(range(3),repeat=N):
    if len(set(b))>1:
        key=tuple(b.count(j) for j in range(3));DEN[key]=diag(b);counts_d[b]=key

def even(p):
    d={}
    for (a,b),v in p.terms():
        assert a%2==0 and b%2==0;d[(int(a)//2,int(b)//2)]=v
    return C.from_dict(d)
DEN_EVEN={d:even(v) for d,v in DEN.items()}
@lru_cache(None)
def row(a,b):
    vals=defaultdict(lambda:ZERO)
    for i,t in enumerate(T):
        if any(x!=y and x!=i for x,y in zip(a,b)):continue
        u=tuple(y if x==i else i for x,y in zip(a,b)); vals[u]+=t*prod(2-int(y==i) if x==i else -1 for x,y in zip(a,b))
    return vals

def entry(left,right):
    a,b=left;c,d=right
    terms=defaultdict(lambda:ZERO);terms[None]=C.constant(prod(2*int(i==k and j==l)-int(i==l and j==k) for i,j,k,l in zip(a,b,c,d)))
    rr=row(c,b);cc=row(a,d)
    for u,w in rr.items():
        if len(set(u))==1:terms[-1]-=w*sum((ADJ[u[0]][j]*cc.get(PURE[j],ZERO) for j in range(3)),ZERO)
        elif u in cc:terms[counts_d[u]]-=w*cc[u]
    return {k:v for k,v in terms.items() if v}

def sym_matrix(vectors):
    vectors=[v for v in vectors if v[0][0][0]!=PURE[2]]
    n=len(vectors);mat=[[None]*n for _ in range(n)]
    for i,v in enumerate(vectors):
        a,b=v[0][0];p0=int((a[0],b[0]).count(0)%2);p1=int((a[0],b[0]).count(1)%2)
        for j,w in enumerate(vectors[:i+1]):
            c,d=w[0][0];q0=int((c[0],d[0]).count(0)%2);q1=int((c[0],d[0]).count(1)%2);sc=x**(p0+q0)*y**(p1+q1)
            terms=defaultdict(lambda:ZERO)
            for va,sgn in v:
                for vb,ss in w:
                    for k,z in entry(va,vb).items():terms[k]+=sgn*ss*z
            mat[i][j]=mat[j][i]={k:even(sc*z) for k,z in terms.items() if z}
    out=[]
    for cells in mat:
        dens=set(k for terms in cells for k in terms if k is not None);full=prod((DEN_EVEN[k] for k in dens),start=ONE);co={k:full//DEN_EVEN[k] for k in dens};co[None]=full
        rows=[sum((v*co[k] for k,v in terms.items()),ZERO) for terms in cells];g=ZERO
        for v in rows:
            if v:g=g.gcd(v)
            if g==ONE:break
        if g and g!=ONE:
            assert min(g.coeffs())>=0;rows=[v//g for v in rows]
        out.append(rows)
    return out

def determinant(a):
    n=len(a);prev=ONE
    for k in range(n-1):
        pivot=a[k][k];assert pivot
        for i in range(k+1,n):
            e=a[i][k]
            for j in range(k+1,n):
                v=pivot*a[i][j]-e*a[k][j]
                q,r=divmod(v,prev);assert not r;a[i][j]=q
        prev=pivot
    return a[-1][-1]

def run(start,stop):
    for g,(cl,ids) in enumerate(groups(N,[2,3,1])):
        if g<start or g>=stop:continue
        for ls,vs in subspaces(cl,ids):
            a=sym_matrix(vs);n=len(a)
            if not n:continue
            ref=fmpz_mat([[int(v(1,1)) for v in row] for row in a]); assert ref.det()>0
            d=determinant(a);cs=d.coeffs();print(g,cl,ls,n,tuple(d.degrees()),len(cs),min(cs)>=0,flush=True)
            assert min(cs) >= 0 and max(cs) > 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int, default=97)
    options = parser.parse_args()
    main(4, (1, 1, 1), both=False, uniform_gap=True)
    run(options.start, options.stop)
