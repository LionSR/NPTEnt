"""Verify integer three-replica certificates for symmetric qutrit Bell-count profiles.

Usage: python3 code/scripts/check_qutrit_bell_distribution.py certificate.json.gz
Dependencies: NumPy. No floating arithmetic, numerical solver or pickle reader.
"""
import collections
import functools
import gzip
import itertools
import json
import math
import sys
from fractions import Fraction
import numpy as np

P=list(itertools.permutations(range(3)))
def compose(i,j):return tuple(i[k] for k in j)
mul=np.array([[P.index(compose(i,j)) for j in P] for i in P])
iv=np.array([P.index(tuple(p.index(i) for i in range(3))) for p in P])
cycles=np.array([3 if p==(0,1,2) else 1 if all(i!=k for i,k in enumerate(p)) else 2 for p in P])
swap=P.index((1,0,2));cross=P.index((2,1,0));rem=P.index((0,2,1))
def orbit(m):
    reps={}
    for c in itertools.combinations_with_replacement(range(6),m):
        for z in range(6):
            q=np.array((*c,z));imgs=[]
            for l,r in itertools.product((0,swap),repeat=2):
                w=mul[mul[l,q],r]
                for v in [w,iv[w]]: imgs.append((*sorted(v[:-1]),v[-1]))
            reps[c,z]=min(imgs)
    reps0=sorted(set(reps.values()));number={val:i for i,val in enumerate(reps0)}
    return {key:number[v] for key,v in reps.items()}, len(reps0)

def site(d,cut):
    # J consists of integer vectors in one local replica module. Closure is checked directly.
    pm=np.array([np.eye(d**3,dtype=np.int64).reshape((d,)*6).transpose(*tuple(p.index(i) for i in range(3)),3,4,5).reshape(d**3,d**3) for p in P])
    eye=np.eye(d**3,dtype=np.int64)
    ket=lambda i,j,k:eye[i*d*d+j*d+k]
    modules=[]
    if cut is None:
        modules.append([ket(0,0,0)])
        if d==3:modules.append([sum((-1)**(3-int(cycles[w]))*ket(*p) for w,p in enumerate(P))])
        modules.append([ket(0,0,1)-ket(0,1,0),ket(0,0,1)-ket(1,0,0)])
    else:
        perm=list(range(6));perm[cut],perm[3+cut]=perm[3+cut],perm[cut]
        pm=pm.reshape((6,)+(d,)*6).transpose(0,*[i+1 for i in perm]).reshape(6,d**3,d**3)
        inds=[i for i in range(3) if i!=cut]+[cut]
        mk=lambda x,y,z: ket(*[[x,y,z][inds.index(i)] for i in range(3)])
        modules.append([mk(0,0,1)])
        if d==3:modules.append([mk(0,1,2)-mk(1,0,2)])
        modules.append([sum(mk(r,0,r) for r in range(d)),sum(mk(0,r,r) for r in range(d))])
    res=[]
    for js in modules:
        J=np.column_stack(js);G=J.T@J;O=J.T@pm@J
        if len(G)==1:adj=np.array([[1]],dtype=int);det=G[0,0]
        else:
            adj=np.array([[G[1,1],-G[0,1]],[-G[1,0],G[0,0]]]);det=G[1,1]*G[0,0]-G[0,1]*G[1,0]
        num=adj@O
        assert np.all(num%det==0)
        act=num//det
        assert np.array_equal(pm@J,J@act)
        res.append((O,act))
    return res
site=functools.lru_cache()(site)
def localtrace(word,p,d):return d**int(cycles[mul[word,p]])

class Checker:
    def __init__(self,m):
        self.m=m;self.on,self.n=orbit(m);self.weights={}
        # The raw trace and swap orbit sums are small (<6^(m+1)*(2*3^m)^3 for m<=5).
        assert m<=5
        w=np.array(list(itertools.product(range(6),repeat=m+1)),dtype=np.int64)
        o=np.array([self.on[tuple(sorted(q[:-1])),q[-1]] for q in w])
        def acc(t):
            X=np.zeros(self.n,dtype=np.int64)
            np.add.at(X,o,t)
            return X
        def ph(s,k):
            a=np.array([s]*k+[0]*(m-k));return np.prod(3**cycles[mul[w[:,:m],a]],axis=1)
        self.tr=acc(ph(0,0)*2**cycles[w[:,m]])
        self.obs=np.array([acc(ph(cross,k)*2**cycles[mul[w[:,m],cross]]) for k in range(m+1)])
        self.st={}
        def drop(a):
            p=P[a];q=p[1]
            if q==0:q=p[0]
            return int(p[0]==0),q-1
        v=np.array([drop(int(a)) for a in w[:,m]])
        for k in range(m+1):
            for a in range(6):
                h,j=drop(a)
                z=2*2**cycles[mul[w[:,m],a]]-2**(v[:,0]+h+2-(v[:,1]!=j))
                self.st[k,a]=acc(ph(rem,k)*z)
        self.ref=np.zeros(self.n,dtype=np.int64)
        D=3**m
        self.ref[self.on[(0,)*m,0]]=D*D
        self.ref[self.on[(0,)*m,swap]]=-D
        self.bl={}
    def block(self,label):
        cut,spec,j=label
        key=(cut,tuple(spec),j)
        if key in self.bl:return self.bl[key]
        O=site(3,cut);Qo=site(2,cut)[j];tab={():np.ones((1,1),dtype=np.int64)}
        for i in spec:
            tab1={}
            for c,v in tab.items():
                for a in range(6):
                    cc=tuple(sorted((*c,a)));u=np.kron(v,O[i][0][a])
                    if cc in tab1:tab1[cc]+=u
                    else:tab1[cc]=u
            tab=tab1
        d=math.prod(O[i][0].shape[1] for i in spec)*Qo[0].shape[1]
        L=np.zeros((d,d,self.n),dtype=np.int64)
        for c,v in tab.items():
            for a in range(6):L[:,:,self.on[c,a]]+=np.kron(v,Qo[0][a])
        assert np.array_equal(L,L.transpose((1,0,2)))
        G=np.zeros((d,d),dtype=np.int64)
        if cut==2:
            for s,t in itertools.combinations(range(self.m),2):
                mats=[O[i][1][cross if k in (s,t) else 0] for k,i in enumerate(spec)]
                G+=functools.reduce(np.kron,mats+[Qo[1][cross]])
        self.bl[key]=L,G
        return L,G
    def form(self,item,p=None):
        kind=item['kind']
        if kind=='trace':return self.tr
        if kind=='count':
            j=item['j'];m=self.m
            assert 0<=j<=m
            return sum(2*(-1)**(k-j)*math.comb(k,j)*math.comb(m,k)*3**(m-k)*self.obs[k] for k in range(j,m+1))
        if kind=='stiefel':return self.st[tuple(item['test'])]
        if kind=='canonical':
            signs=[(-1)**(3-int(x)) for x in cycles];out=np.zeros(self.n,dtype=np.int64)
            for a,s in enumerate(signs):out[self.on[tuple(item['word']),a]]+=s
            return out
        if kind=='norm':return 2*self.obs[0]-self.tr
        if kind=='fixed':
            assert p is not None
            return 2*self.m*p.denominator*self.obs[1]-3*p.numerator*self.tr
        if kind=='twozero':
            assert p is not None and item['j']>=2
            return self.obs[item['j']]
        L,G=self.block(item['label']);d=L.shape[0]
        if kind=='positive':
            u=np.array(item['u'],dtype=object)
            return (u@L.reshape(d,-1)).reshape(d,-1).T@u
        if kind=='haar':
            u=np.array(item['u'],dtype=object)
            assert not np.any((L@self.ref)@u)
        elif kind=='face':
            assert p is not None and item['label'][0]==2
            u=G[:,item['gcol']].astype(object)
        else:raise ValueError(kind)
        return u@L[:,int(item['col']),:]
def primitive(v):
    v=np.asarray(v);ids=np.flatnonzero(v)
    if not len(ids):return tuple(0 for _ in v),0
    g=functools.reduce(math.gcd,map(int,v[ids]));g=g if v[ids[0]]>0 else -g
    return tuple(int(y)//g for y in v),int(g)
def check(path):
    doc=json.load(gzip.open(path,'rt'))
    c=Checker(doc['m']);p=Fraction(*doc['p']) if 'p' in doc else None
    den=int(doc['den'])
    if p is None:
        assert len(doc['h'])==c.m+1
        tot=-den*sum(int(h)*c.form({'kind':'count','j':j}).astype(object) for j,h in enumerate(doc['h']))
    else:tot=c.tr.astype(object)*den
    assert den>0
    for it in doc['terms']:
        mult=int(it['lambda'])
        if it['kind'] in ('positive','count'):assert mult>=0
        row=c.form(it,p)
        tot+=mult*row.astype(object)
    assert not any(tot),'coefficient identity failed'
    target=p if p is not None else doc['h']
    print(f'PASS: {len(doc["terms"])} terms, {c.n} exact coefficients, target={target}')
if __name__=='__main__':check(sys.argv[1])
