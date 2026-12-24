from fractions import Fraction as F
from math import comb
def coeff(j,k,mode):
 z=-1 if mode=='C' else -1;fm=-1 if mode=='C' else 4;fz=1 if mode=='C' else -1
 return F(sum(comb(4-j,k-i)*2**(4-j-k+i)*comb(j,i)*fm**(j-i)*fz**i for i in range(max(0,k-4+j),min(j,k)+1)),81)
T=[[coeff(j,k,'T') for j in range(5)] for k in range(5)]
C=[[coeff(j,k,'C') for j in range(5)] for k in range(5)]
def solve(r,h,lam,f,gamma,near=True,theta=0):
 r,h,lam,gamma=map(F,[r,h,lam,gamma]);f=list(map(F,f))
 a=[F(-1,2)**k for k in range(5)];b=[F(-4937,10000)**k-F(2294,10**8) for k in range(5)]
 M=[sum(f[k]*C[k][j] for k in range(5)) for j in range(5)]
 m=max(map(abs,M[1:]));G=(1+max(0,abs(M[0])-m))/2 if near else 0
 E=[F(0),F(5,4),F(14,3),F(5,4),F(28,3)]
 v=lam*h*h*b[0]-r*r+gamma*f[0]**2/2;u=lam*h*b[0]-r-gamma*f[0]/2;d=[1-lam*b[0]]
 for k in range(1,5):
  l=r*r*a[k]-lam*h*h*b[k]-gamma*f[k]**2/2+v;c=r*a[k]-lam*h*b[k]+gamma*f[k]/2+u
  if l<=0:return None
  d.append(a[k]-lam*b[k]-c*c/l)
 V=[sum(T[k][j]*d[k] for k in range(5))-v-gamma*(m+G*E[j])-theta*(3**j-1-F(3,10)) for j in range(5)]
 print('E',list(map(float,V)),flush=True);return V
if __name__=='__main__':
 v=solve('1/4','.29736','.81011',['-.17456','1.04713','.31290','.58394','.37973'],'.02485')
 assert [x*10**6//1 for x in v]==[69,68,7666,286576,801857]
 v=solve('1/4','19/63','122/149',[0]*5,0,False,F(109,10000))
 assert [x*10**6//1 for x in v]==[741,736,2698,14400,66923]
