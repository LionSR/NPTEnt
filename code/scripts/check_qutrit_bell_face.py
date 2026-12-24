"""Integer check of a Bell-sector Schmidt-number certificate using Schur test vectors.

Usage: python3 code/scripts/check_qutrit_bell_face.py certificate.json.gz.
The companion module check_qutrit_bell_distribution.py supplies the integer local test matrices.
"""
import os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from check_qutrit_bell_distribution import *
def letters(m):
 return list(itertools.combinations_with_replacement(range(6),m))
class Small:
 def __init__(self,m):
  self.m=m;self.mp,self.n=orbit(m);self.cs=[letters(k) for k in range(m+1)]
  self.idx=[{w:i for i,w in enumerate(vs)} for vs in self.cs]
  self.ix=[np.array([[self.idx[k+1][tuple(sorted((*w,a)))] for w in self.cs[k]] for a in range(6)]) for k in range(m)]
  self.keys=np.array([[self.mp[w,a] for a in range(6)] for w in self.cs[m]])
  assert m<=12
  D=3**m;self.ref=np.zeros(self.n,dtype=np.int64);self.ref[self.mp[(0,)*m,0]]=D**2;self.ref[self.mp[(0,)*m,swap]]=-D
  self.syms={};self.bs={}
  self.buildtraces()
 def extend(self,x,t,k,exact=False):
  exact=exact or x.dtype==object
  # last index of x gives the commutative monomial in site letters. Multiplication by a linear polynomial t.
  z=np.zeros((*x.shape[:-1],len(self.cs[k+1])),dtype=object if exact else np.int64)
  for a in range(6):
   if t[a]:z[...,self.ix[k][a]]+=int(t[a])*x
  return z
 def acc(self,z,t,exact=False):
  out=np.zeros((*z.shape[:-1],self.n),dtype=object if exact else np.int64)
  for a in range(6):
   if t[a]:
    # Unsorted orbit map may identify multiple profiles.
    rows=out.reshape(-1,self.n);src=z.reshape(-1,z.shape[-1])
    for row,x in zip(rows,src):np.add.at(row,self.keys[:,a],x*int(t[a]))
  return out
 def buildtraces(self):
  m=self.m;dt=object if m>=9 else np.int64;ratio=np.array([3**int(q) for q in cycles]);ar=np.arange(6)
  def phys(px,k):
   z=np.array([1],dtype=dt)
   for i in range(m):z=self.extend(z,ratio[mul[ar,px if i<k else 0]],i,exact=(dt==object))
   return z
  aux=np.array([2**int(q) for q in cycles]);self.tr=self.acc(phys(0,0),aux,True)
  self.obs=[self.acc(phys(cross,k),aux[mul[ar,cross]],True) for k in range(m+1)]
  def drop(i):
   p=P[i];h=p[1];return int(p[0]==0),(p[0] if h==0 else h)-1
  ps=np.array([drop(i) for i in range(6)]);self.st={}
  for k in range(m+1):
   z=phys(rem,k)
   for a in range(6):
    h,j=drop(a);au=2*aux[mul[ar,a]]-2**(ps[:,0]+h+2-(ps[:,1]!=j))
    self.st[k,a]=self.acc(z,au,True)
 def block(self,lab):
  cut,spec,ell,j=lab;spec=tuple(spec);label=(cut,spec,ell,j)
  if label in self.bs:return self.bs[label]
  O=site(3,cut);qo,ac=site(2,cut)[j];T=O[2][0];nx=spec.count(2);n=nx-2*ell
  k0=(cut,n)
  if k0 not in self.syms:
   V=np.ones((1,1,1),dtype=object)
   for k in range(n):
    sv=k+2;res=np.zeros((sv,sv,len(self.cs[k+1])),dtype=object)
    for x,y in itertools.product((0,1),repeat=2):
     res[x:x+sv-1,y:y+sv-1,:]+=self.extend(V,T[:,x,y],k)
    V=res
   self.syms[k0]=V
  V=self.syms[k0];k=n
  for _ in range(ell):
   V=2*(self.extend(self.extend(V,T[:,0,0],k),T[:,1,1],k+1)-self.extend(self.extend(V,T[:,1,0],k),T[:,0,1],k+1));k+=2
  for i in (0,1):
   for _ in range(spec.count(i)):V=self.extend(V,O[i][0][:,0,0],k);k+=1
  assert k==self.m
  q=qo.shape[1];d=n+1;L=np.zeros((d,q,d,q,self.n),dtype=object)
  for x in range(q):
   for y in range(q):L[:,x,:,y,:]=self.acc(V,qo[:,x,y],exact=True)
  L=L.reshape(d*q,d*q,self.n);assert np.array_equal(L,L.transpose(1,0,2))
  G=self.face(nx,n,ell,O[2][1][cross],ac[cross]) if cut==2 else None
  self.bs[label]=L,G;return L,G
 def face(self,nx,n,ell,A,Z):
  D=np.zeros((2**n,n+1),dtype=np.int64)
  for x in range(2**n):D[x,x.bit_count()]=1
  anti=np.array([[0],[1],[-1],[0]],dtype=np.int64)
  V=functools.reduce(np.kron,[anti]*ell+[D]);straight=V.reshape((2,)*nx+(n+1,))
  def total(z):
   out=np.zeros_like(z)
   for t in range(nx):out+=np.moveaxis(np.tensordot(A,z,axes=(1,t)),0,t)
   return out
  t=total(straight);two=total(t)-3*t;assert not np.any(two%2)
  y=two.reshape(V.shape)//2
  diag=np.sum(V**2,axis=0);num=V.T@y;assert not np.any(num%diag[:,None])
  o=num//diag[:,None];assert np.array_equal(V@o,y)
  return np.kron(o,Z)
 def form(self,it,p):
  kind=it['kind'];m=self.m
  if kind=='norm':return 2*self.obs[0]-self.tr
  if kind=='fixed':return 2*m*p.denominator*self.obs[1]-3*p.numerator*self.tr
  if kind=='obs':return self.obs[it['j']]
  if kind=='st':return self.st[tuple(it['test'])]
  if kind=='can':
   ans=np.zeros(self.n,dtype=int)
   for a,s in enumerate([(-1)**(3-int(x)) for x in cycles]):ans[self.mp[tuple(it['word']),a]]+=s
   return ans
  L,G=self.block(it['label']);d=L.shape[0]
  if kind=='positive':
   v=np.array(it['u'],dtype=object);return (v@L.reshape(d,-1)).reshape(d,-1).T@v
  if kind=='face':v=G[:,it['gcol']].astype(object)
  elif kind=='haar':
   v=np.array(it['u'],dtype=object)
   assert not np.any((L@self.ref.astype(object))@v)
  else:raise ValueError(kind)
  return v@L[:,it['col'],:]
def check(path):
 obj=json.load(gzip.open(path,'rt'));p=Fraction(*obj['p']);m=obj['m'];ck=Small(m);den=int(obj['den']);assert den>0
 tot=den*ck.tr.astype(object)
 for it in obj['terms']:
  w=int(it['lambda'])
  if it['kind']=='positive':assert w>=0
  r=ck.form(it,p)
  if it.get('primitive'):
   assert it['kind']!='positive'
   r=np.array(primitive(r)[0],dtype=object)
  tot+=w*r
 # On every normalized positive moment, minimal-norm orbit coefficients satisfy |c_w| <= 1/(2*6^m).
 # Hence 0=positive multipliers + equalities + trace is impossible as soon as the residual is strictly below 1.
 size=sum(abs(int(x)) for x in tot);bound=2*6**m*den;assert size<bound,(size,bound)
 print('PASS',m,p,'rows',len(obj['terms']),'columns',ck.n,'relative coefficient residual',Fraction(size,bound))
if __name__=='__main__':check(sys.argv[1])
