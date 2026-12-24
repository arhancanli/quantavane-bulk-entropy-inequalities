#!/usr/bin/env python3
"""Theorem 5(b), second program for the state of 268 qudits (numpy; does not use enum_cyclic.c).
Law C_n (n=2k+1): sum_i S(I_i) >= sum_i S(R_i) + S(A_0..A_(n-1)), I_i={i..i+k}, R_i={i+1..i+k} mod n.
1. entropies of every block from ranks of its generator matrix over GF(7) (block state = uniform superposition of the code words);
2. strong subadditivity of the sum table; 3. all cyclic laws of length 3,5,7,9 for all groupings of the 11 bulk sites into nonempty groups
   (laws with an empty group reduce to shorter ones, see the paper); 4. boundary entropies and the violation; 5. controls that must fail."""
import json,itertools,sys,time
import numpy as np
t0=time.time(); st=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'state9.json')); p=st['field']
SITE={**{'A%d'%j:j for j in range(9)},'b':9,'O':10}; NS=11; FULL=2047; b=1<<9; O=1<<10
def rank(M):
    M=[list(r) for r in M]; r=0
    for c in range(len(M[0]) if M else 0):
        q=next((i for i in range(r,len(M)) if M[i][c]%p),None)
        if q is None: continue
        M[r],M[q]=M[q],M[r]; v=pow(M[r][c],-1,p); M[r]=[x*v%p for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]%p: f=M[i][c]; M[i]=[(x-f*y)%p for x,y in zip(M[i],M[r])]
        r+=1
    return r
def generator(kind,w):
    if kind=='GHZ' or w==2: return [[1]*w]                       # GHZ state, Bell pair
    k=w//2; pts=list(range(p))+['inf']; assert w<=p+1            # Reed-Solomon code with the point at infinity, length w, dimension floor(w/2)
    return [[(1 if e==k-1 else 0) if x=='inf' else pow(x,e,p) for x in pts[:w]] if w<=p else [(1 if e==k-1 else 0) if x=='inf' else pow(x,e,p) for x in pts] for e in range(k)]
cache={}
def block(kind,w):                                               # entropies of all subsets of legs, in units log p
    if (kind,w) not in cache:
        G=generator(kind,w); K=rank(G); e=[]
        for s in range(1<<w):
            col=lambda s:[[r[i] for i in range(w) if s>>i&1] for r in G]
            e.append((rank(col(s)) if s else 0)+(rank(col((1<<w)-1-s)) if s!=(1<<w)-1 else 0)-K)
        cache[kind,w]=np.array(e)
    return cache[kind,w]
allm=np.arange(FULL+1)
def table(blocks):
    S=np.zeros(FULL+1,dtype=np.int64)
    for kind,legs in blocks:
        ix=np.zeros(FULL+1,dtype=np.int64)
        for i,l in enumerate(legs): ix|=((allm>>SITE[l])&1)<<i
        S+=block(kind,len(legs))[ix]
    return S
def partitions(N,parts):                                         # restricted growth strings
    def rec(a,g,m):
        if m+N-a<parts: return
        if a==N: yield tuple(g); return
        for j in range(min(m+1,parts)): yield from rec(a+1,g+[j],max(m,j+1))
    return rec(1,[0],1)
PART={}
def cyclic_min(S,n):
    """min of C_n over all groupings into n+1 nonempty groups; odd-cycle form: groups on the edges of an n-cycle, M_v = edges v+1,v+3,..,v+n-2"""
    k=(n-1)//2
    if n not in PART:
        g=np.array(list(partitions(NS,n+1))); B=np.zeros((len(g),n+1),dtype=np.int64)
        for a in range(NS): B[np.arange(len(g)),g[:,a]]+=1<<a
        PART[n]=B
    B=PART[n]; orders=np.array([(0,)+q for q in itertools.permutations(range(1,n)) if q[0]<q[-1]]); best=10**9; tot=0; zero=0
    for z in range(n+1):
        rest=np.array([j for j in range(n+1) if j!=z]); Z=B[:,z]
        if len(orders)<=len(B): jobs=[(slice(None),o[None,:]) for o in orders]
        else: jobs=[(slice(i,i+1),orders) for i in range(len(B))]
        for sl,o in jobs:
            v=-S[Z[sl]]; BB=B[sl]
            for vv in range(n):
                X=0
                for t in range(k): X=X+(BB[:,rest[o[:,(vv+1+2*t)%n]]] if len(o)==1 else BB[0,rest[o[:,(vv+1+2*t)%n]]])
                X=X[:,0] if X.ndim==2 else X
                z0=Z[sl] if len(o)==1 else Z[sl][0]
                v=v+S[X|z0]-S[X]
            m=int(v.min()); best=min(best,m); tot+=len(v); zero+=int((v==0).sum())
    return best,tot,zero
def law(T,part,n):                                               # original form, parties = list of masks
    k=(n-1)//2; u=lambda i,a,c:sum(part[(i+t)%n] for t in range(a,c))
    return int(sum(T[u(i,0,k+1)]-T[u(i,1,k+1)] for i in range(n))-T[sum(part)])
ghz=[('GHZ',l) for l in st['GHZ']]; ame=[('AME',l) for l in st['AME']]; bell=[('AME',l) for l in st['bell']]*st['bell_copies']
for kd,l in ame+bell:                                            # perfect tensors: S = min(|X|,|rest|)
    w=len(l); assert all(block(kd,w)[s]==min(bin(s).count('1'),w-bin(s).count('1')) for s in range(1<<w))
S0=table(ghz+ame); S1=S0+table(bell); sites=lambda B:sum(len(l) for _,l in B)
print('qudits (dimension %d): core %d, with Bell pairs %d'%(p,sites(ghz+ame),sites(ghz+ame+bell)))
def ssa(S):
    r=10**9
    for i in range(NS):
        for j in range(i):
            K=allm[((allm>>i)&1)+((allm>>j)&1)==0]; r=min(r,int((S[K|1<<i]+S[K|1<<j]-S[K|1<<i|1<<j]-S[K]).min()))
    return r
A=[1<<j for j in range(9)]
def boundary(S,area):                                            # area: weights of edges from b to parties; b free, the other sites glued to their labels
    cut=np.zeros(FULL+1,dtype=np.int64)
    for l,w in area.items(): cut+=w*((((allm>>9)&1)!=((allm>>SITE[l])&1)))
    U=S+cut; return np.minimum(U,U[allm^b])
T1=boundary(S1,{}); T2=boundary(S0,{'A2':11,'A5':11,'A8':11}); assert (T1==T2).all()
v=law(T1,A,9); i9=lambda i,a,c:sum(1<<((i+t)%9) for t in range(a,c))
print('boundary: S(I_i)',[int(T1[i9(i,0,5)]) for i in range(9)],'S(R_i)',[int(T1[i9(i,1,5)]) for i in range(9)],'S(all)',int(T1[511]),'law C_9 =',v)
print('site b joins I_i for i in',[i for i in range(9) if S1[i9(i,0,5)|b]<S1[i9(i,0,5)]])
ok=(v==-1)
q=A[:]                                                           # n > 9: C_(n+2)(0, A_0..A_k, 0, A_(k+1)..A_2k) = C_n
while len(q)<21: k=(len(q)-1)//2; q=[0]+q[:k+1]+[0]+q[k+1:]; w=law(T1,q,len(q)); print('law C_%d with %d empty parties ='%(len(q),len(q)-9),w); ok&=(w==-1)
print('strong subadditivity, least value',ssa(S0),ssa(S1)); ok&=ssa(S0)>=0 and ssa(S1)>=0
for name,S in (('core',S0),('with Bell pairs',S1)):
    for n in (3,5,7,9):
        m,tot,zero=cyclic_min(S,n); print(name,'C_%d'%n,'groupings',tot,'least value',m,'equalities',zero,'%.0fs'%(time.time()-t0),flush=True); ok&=m>=0
# controls
c=[cyclic_min(table(ghz),3)[0],cyclic_min(table(ghz),9)[0]]; print('control, GHZ state alone:',c); ok&=c==[-1,-1]
bad=0
for i in range(0,len(ame),7): bad+=min(cyclic_min(table(ghz+ame[:i]+ame[i+1:]),n)[0] for n in (3,9))<0
print('control, one perfect tensor left out: violated in',bad,'of',len(range(0,len(ame),7))); ok&=bad>0
print('time %.0f s'%(time.time()-t0)); print('RESULT ALL CHECKS PASSED' if ok else 'RESULT CHECKS FAILED'); sys.exit(0 if ok else 1)
