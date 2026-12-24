#!/usr/bin/env python3
"""Section 6.4, last paragraph (cyclic inequality for nine parties), with numpy. Exact rank of the star graphs on the face of the extended cyclic inequality.   check_rank.py N G1 G2 ...   (gaps of P around the N-cycle)
Sites: edges e_0..e_(N-1) of an odd cycle, b, O.  M_m = {e_(m+1), e_(m+3), .., e_(m+N-2)}.
Form  J = sum_(m not in P) [S(M_m O)-S(M_m)] + sum_(m in P) [S(M_m b O)-S(M_m b)] - S(O).
Star with leg weights w: S(X) = min(w(X), w(rest)) (perfect tensor with w(all) legs, or a minimal cut).
Finds stars with J=0 whose tables have rank 2^(N+1)-3 modulo the prime 32749, so at least that rank over the rationals; checks that J and I(b:O)
vanish on all of them and are independent. Then every linear form that vanishes on these stars is a combination of J and I(b:O). Exact integers only."""
import sys,time
import numpy as np
t0=time.time(); n=int(sys.argv[1]); gaps=[int(x) for x in sys.argv[2:]]; assert sum(gaps)==n and n%2; k=(n-1)//2
P=[sum(gaps[:i]) for i in range(len(gaps))]; b=1<<n; F=(1<<(n+1))-1; D=F; q=32749; target=D-2; rng=np.random.default_rng(20261224)
M=[sum(1<<((m+1+2*t)%n) for t in range(k)) for m in range(n)]; X=[M[m]|(b if m in P else 0) for m in range(n)]
bits=((np.arange(F+1)[:,None]>>np.arange(n+1))&1).astype(np.int32); XB=bits[X]
def J(W):
    tot=W.sum(1); a=W[:,:n+1]@XB.T; o=W[:,-1:]; S=lambda a:np.minimum(a,tot[:,None]-a); return (S(a+o)-S(a)).sum(1)-np.minimum(o[:,0],tot-o[:,0])
def batch(c,mx):
    p=0.35+0.65*rng.random((c,1)); W=np.where(rng.random((c,n+2))<p,rng.integers(1,mx+1,(c,n+2)),0).astype(np.int32); W[:,-1]=np.maximum(W[:,-1],rng.integers(0,2,c)); return np.unique(W,axis=0)
def tables(W): a=W[:,:n+1]@bits.T; return np.minimum(a,W.sum(1)[:,None]-a)[:,1:]
form=np.zeros(F+1,dtype=np.int64)
for x in X: form[F^x]+=1; form[x]-=1                              # S(xO)=S(rest)
form[F]-=1; mi=np.zeros(F+1,dtype=np.int64); mi[b]+=1; mi[F]+=1; mi[F^b]-=1   # I(b:O)=S(b)+S(O)-S(bO)
# reduced row echelon form modulo q, enlarged batch by batch; products of two residues, summed over D < 2^14 terms, stay below 2^44, exact in float64
R=np.zeros((0,D)); piv=np.zeros(0,dtype=int); low=0; used=0; ok=True; limit=14*D
def push(W):
    global R,piv,ok
    B=tables(W).astype(np.int64); ok&=not (B@form[1:]).any() and not (B@mi[1:]).any()
    B=B.astype(np.float64)%q
    if len(R): B=(B-B[:,piv]@R)%q
    np_=[]; r=0
    for i in range(len(B)):                                       # elimination inside the batch
        nz=np.nonzero(B[i])[0]
        if len(nz)==0: continue
        c=nz[0]; B[i]=B[i]*pow(int(B[i,c]),-1,q)%q; f=B[:,c].copy(); f[i]=0; t=np.nonzero(f)[0]
        B[t]=(B[t]-f[t,None]*B[i])%q; np_.append((i,c))
    if not np_: return
    idx=[i for i,_ in np_]; cs=np.array([c for _,c in np_]); N=B[idx]
    if len(R): R=(R-R[:,cs]@N)%q
    R=np.concatenate([R,N]); piv=np.concatenate([piv,cs])
seen=set(); BS=384 if n<=11 else 768
W=np.array([[1 if a in(i,j) else 0 for a in range(n+2)] for i in range(n+2) for j in range(i)],dtype=np.int32); push(W[J(W)==0]); mxs=(1,2,3,4,5,6,8); rd=0; pool=np.zeros((0,n+2),np.int32); last=t0
while len(R)<target and used<limit:
    while len(pool)<BS:
        W=batch(30000,mxs[rd%len(mxs)]); rd+=1; v=J(W); low=min(low,int(v.min())); z=W[v==0]; z=z[rng.permutation(len(z))[:BS//2]]
        z=np.array([w for w in z if tuple(w) not in seen],dtype=np.int32).reshape(-1,n+2); seen.update(map(tuple,z)); pool=np.concatenate([pool,z])
    push(pool[:BS]); used+=BS; pool=pool[BS:]
    if time.time()-last>20: last=time.time(); print('stars',used,'rank',len(R),'%.0fs'%(last-t0),flush=True)
rk=len(R); ok&=(rk==target) and low>=0
i=int(np.nonzero(mi)[0][0]); assert mi[X[0]]==0 and form[X[0]]!=0     # J and I(b:O) are independent
G=np.ones(F+1,dtype=np.int64); G[0]=0; print('n',n,'P',P,'stars used',used,'least J seen',low,'| J on GHZ',int(G@form),'I(b:O) on GHZ',int(G@mi))
print('n=%d P=%s rank %d of %d, wanted %d, %s %.0fs'%(n,P,rk,D,target,'ok' if ok else 'not reached',time.time()-t0))
print('RESULT ALL CHECKS PASSED' if ok else 'RESULT CHECKS FAILED'); sys.exit(0 if ok else 1)
