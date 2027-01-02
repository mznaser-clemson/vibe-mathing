import numpy as np
from numba import njit
from math import sqrt,log
pairs=np.array([(3+i+a,3+j+b,3+i+b,3+j+a) for i,j in [(0,3),(0,6),(3,6)] for a,b in [(0,1),(0,2),(1,2)]],dtype=np.int64)
@njit
def fill(F,x,t,M):
    for i in range(12):
        for j in range(12):M[i,j]=F[i,j]
        M[i,i]-=t
    for h in range(9):
        i,j,k,l=pairs[h]
        M[i,j]+=x[h];M[j,i]=M[i,j]
        M[k,l]-=x[h];M[l,k]=M[k,l]
@njit
def chol(M,L,n):
    for i in range(n):
        for j in range(i+1):
            d=M[i,j]
            for k in range(j):d-=L[i,k]*L[j,k]
            if j==i:
                if not d>1e-16:return False
                L[i,j]=sqrt(d)
            else:L[i,j]=d/L[j,j]
    return True
@njit
def inverse(L,A):
    for i in range(11,-1,-1):
        for j in range(11,i-1,-1):
            d=1/L[i,i] if i==j else 0.
            for k in range(i+1,12):d-=L[k,i]*A[k,j]
            A[i,j]=A[j,i]=d/L[i,i]
@njit
def prod(A,i,j,k,l):
    return 2*(A[i,k]*A[j,l]+A[i,l]*A[j,k])
@njit
def newton(A,H,g,weight):
    tr=0.;n2=0.
    for i in range(12):
        tr+=A[i,i]
        for j in range(12):n2+=A[i,j]*A[i,j]
    for u in range(9):
        i,j,k,l=pairs[u]
        g[u]=2*(A[i,j]-A[k,l])
        for v in range(u+1):
            a,b,c,d=pairs[v]
            H[u,v]=prod(A,i,j,a,b)-prod(A,i,j,c,d)-prod(A,k,l,a,b)+prod(A,k,l,c,d)
        s=0.
        for a in range(12):s+=A[i,a]*A[j,a]-A[k,a]*A[l,a]
        H[9,u]=-2*s
    H[9,9]=n2
    g[9]=weight-tr
    if not chol(H,H,10):return False
    for i in range(10):
        for j in range(i):g[i]-=H[i,j]*g[j]
        g[i]/=H[i,i]
    for i in range(9,-1,-1):
        for j in range(i+1,10):g[i]-=H[j,i]*g[j]
        g[i]/=H[i,i]
    return True
@njit
def sumlog(L):
    val=0.
    for j in range(12):val+=2*log(L[j,j])
    return val
@njit
def sumdiag(A):
    val=0.
    for i in range(12):val+=A[i,i]
    return val
@njit
def solve(F,x,limit):
    M=np.empty((12,12));L=np.empty_like(M);A=np.empty_like(M)
    H=np.empty((10,10));g=np.empty(10);y=np.empty(9)
    goal=2.**-17
    t=goal
    fill(F,x,t,M)
    if chol(M,L,12):return 0
    t=-.001
    for n in range(16):
        fill(F,x,t,M)
        if chol(M,L,12):break
        t*=4
    else:return -1
    t*=2
    fill(F,x,t,M)
    if not chol(M,L,12):return -1
    weight=6/(-t)
    for nit in range(1,limit+1):
        inverse(L,A)
        weight=min(1.7*sumdiag(A),weight*1.35)
        if not newton(A,H,g,weight):return -2
        old=sumlog(L)

        scale=1.
        for kk in range(24):
            for j in range(9):y[j]=x[j]+scale*g[j]
            tt=min(goal,t+scale*g[9])
            fill(F,y,tt,M)
            if chol(M,L,12) and (tt==goal or sumlog(L)-old+weight*(tt-t)>=-1e-9):break
            scale*=.5
        else:return -3
        x[:]=y
        t=tt
        if t==goal:return nit
    return -4
@njit
def verify(F,x):
    # Quantize a Gram witness. All acceptance tests below use exact int64.
    M=np.empty((12,12));L=np.zeros_like(M)
    fill(F,x,2.**-18,M)
    if not chol(M,L,12):return False
    R=np.zeros((12,12),np.int64)
    U=np.zeros((12,12),np.int64)
    for i in range(12):
        for j in range(12):
            if not abs(F[i,j])<128 or not abs(L[i,j])<8:return False
            R[i,j]=int(F[i,j]*2**44)
            if R[i,j]!=F[i,j]*2**44:return False
            U[i,j]=int(round(L[i,j]*2**26))
        R[i,i]-=2**26
    for h in range(9):
        if not abs(x[h])<128:return False
        m=int(x[h]*2**44)
        i,j,k,l=pairs[h]
        R[i,j]+=m;R[j,i]+=m
        R[k,l]-=m;R[l,k]-=m
    # 2^52 scaling; accumulator stays below (257+12*64)*2^52.
    for i in range(12):
        for j in range(i+1):
            if R[i,j]!=R[j,i]:return False
            d=R[i,j]*256
            for k in range(j+1):d-=U[i,k]*U[j,k]
            if abs(d)>=2**30:return False
    return True
@njit
def box(F):
    w,h=F.shape[:2]
    ans=np.zeros((w,h,9))
    cost=0
    for i,j in [(0,0),(0,h-1),(w-1,0),(w-1,h-1)]:
        status=solve(F[i,j],ans[i,j],80)
        if status<0:return status,i,j
        cost+=status
    for i in range(w):
        for j in range(h):
            x=ans[i,j]
            if i!=0 and i!=w-1 or j!=0 and j!=h-1:
                u=i/(w-1);v=j/(h-1)
                for a in range(9):
                    x[a]=(1-u)*((1-v)*ans[0,0,a]+v*ans[0,-1,a])+u*((1-v)*ans[-1,0,a]+v*ans[-1,-1,a])
                status=solve(F[i,j],x,50)
                if status<0:return status,i,j
                cost+=status
            if not verify(F[i,j],x):return -5,i,j
    return cost,0,0





