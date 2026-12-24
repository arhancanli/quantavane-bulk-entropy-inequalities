#!/usr/bin/env python3
"""Theorem 10 and Section 6 of the paper: tests of the identities on random integer tables (n = 5, 7, 9), of the boundary law with
contact areas, of the combinatorics of independent sets (n = 3, .., 19), and of the rule for empty parties. The proofs are by hand."""
import itertools,sys
import numpy as np
rng=np.random.default_rng(3); ok=True
def setup(n):
    k=(n-1)//2; M=[sum(1<<((m+1+2*t)%n) for t in range(k)) for m in range(n)]; return k,M
for n in (5,7,9):
    k,M=setup(n); b=1<<n; F=(1<<(n+1))-1; E=b-1; al=np.arange(F+1); bits=((al[:,None]>>np.arange(n+1))&1)
    for trial in range(60):
        S=np.zeros(F+1,dtype=np.int64); S+=rng.integers(0,3)*((al!=0))                       # GHZ on all sites (complement contains O)
        for r in range(rng.integers(1,12)):
            w=rng.integers(0,4,n+2)*(rng.random(n+2)<rng.random()); a=bits@w[:-1]; S+=np.minimum(a,w.sum()-a)
        SO=lambda X:S[F^X]                                                                     # S(X u O), X without O
        T=np.minimum(S,S[al^b]); N=[E^x for x in M]
        s=[S[x|b]-S[x] for x in N]; p=[S[x|b]-S[x] for x in M]; t=S[E|b]-S[E]
        I=[S[x|b]+SO(x)-S[x]-SO(x|b) for x in M]; W=sum(SO(x)-S[x] for x in M)-SO(0)
        c=[max(x,0)-max(-y,0) for x,y in zip(s,p)]
        ok&=all(i==x+y and i>=0 for i,x,y in zip(I,s,p)); ok&=sum(T[x] for x in N)-sum(T[x] for x in M)-T[E]==W-sum(c)+max(t,0)
        ok&=sum(S[x] for x in N)-sum(S[x] for x in M)-S[E]==W-sum(s)+t
        ok&=all(p[m]>=max(s[(m+1)%n],s[m-1]) and s[m]>=t for m in range(n))
        for e in range(n):                                                                     # instance b -> e_e is J_P with P = {m: e in M_m}
            g=lambda X:S[X|b] if X>>e&1 else S[X]
            P=[m for m in range(n) if M[m]>>e&1]; ok&=len(P)==k and all((m+1)%n not in P for m in P)
            ok&=sum(g(x) for x in N)-sum(g(x) for x in M)-g(E)==W-sum(I[m] for m in P)
        # proof of the first half: Delta - J_P as a sum of terms >= 0, for the independent set P built from the arcs of {m: s_m >= 0}
        G=[x>=0 for x in s]; Delta=sum(T[x] for x in N)-sum(T[x] for x in M)-T[E]
        if not all(G):
            P=[]
            for a in range(n):
                if G[a] and not G[a-1]:
                    P+=[(a+2*i)%n for i in range(n) if 2*i<next(L for L in range(n) if not G[(a+L)%n])]
            ok&=all((m+1)%n not in P for m in P); JP=W-sum(I[m] for m in P); rest=[m for m in range(n) if G[m] and m not in P]
            ok&=Delta-JP==sum(max(p[m],0) for m in P)+sum(max(-p[m],0) for m in range(n) if m not in P)-sum(s[m] for m in rest); ok&=all((m-1)%n in P and s[m]<=p[m-1] for m in rest) and Delta>=JP
        # second half: contact areas L from b to the parties e_m without an end in P
        L=10**6
        for P in ([0,2],[1],[0,3] if n>5 else [2],[0,3,6] if n==9 else [0]):
            area=[L if m not in P and (m+1)%n not in P else 0 for m in range(n)]; w=sum(((al>>m)&1)*area[m] for m in range(n)); H=np.minimum(S+w,S[al^b]+sum(area)-w)   # used for X without b only
            ok&=sum(H[x] for x in N)-sum(H[x] for x in M)-H[E]<=W-sum(I[m] for m in P)
print('identities and inequalities on random tables:',ok)
for n in range(3,20,2):                                                                        # maximal independent sets and the Bell pairs
    k,M=setup(n); sizes=set()
    for L in range(1,k+1):
        for g in itertools.product((2,3),repeat=L):
            if sum(g)!=n: continue
            P=[sum(g[:i]) for i in range(L)]; mid=[(P[i]+1)%n for i in range(L) if g[i]==3]; sizes.add(L)
            for m in P: ok&=sum(1 if M[m]>>e&1 else -1 for e in mid)==1
    print('n',n,'k',k,'sizes of maximal independent sets',sorted(sizes)); ok&=(sizes=={k})==(n<=7)
for n in (5,7,9,11):                                                                           # Lemma 0
    k,M=setup(n); f=rng.integers(0,100,1<<n)
    q=[1<<a for a in range(n)]; q[0]=0; mk=lambda n,q:sum(f[sum(q)-sum(q[(m+1+2*t)%n] for t in range((n-1)//2))]-f[sum(q[(m+1+2*t)%n] for t in range((n-1)//2))] for m in range(n))-f[sum(q)]
    r=[q[1]|q[n-1]]+q[2:n-1]; f[0]=0; ok&=mk(n,q)==mk(n-2,r)
def law(f,part): n=len(part); k=(n-1)//2; u=lambda i,a,c:sum(part[(i+t)%n] for t in range(a,c)); return int(sum(f[u(i,0,k+1)]-f[u(i,1,k+1)] for i in range(n))-f[sum(part)])
q=[1<<j for j in range(9)]; f=rng.integers(0,1000,512); f[0]=0; v=law(f,q); good=True                       # rule for n > 9, original form
while len(q)<21: k=(len(q)-1)//2; q=[0]+q[:k+1]+[0]+q[k+1:]; good&=law(f,q)==v
wrong=[1<<j for j in range(9)]; wrong=[0,0]+wrong; ok&=good; print('C_(n+2)(0,A_0..A_k,0,A_(k+1)..A_2k) = C_n for n = 9, .., 19:',good); ok&=law(f,wrong)!=v; print('control: two empty parties side by side do not give C_9:',law(f,wrong)!=v)
print('RESULT ALL CHECKS PASSED' if ok else 'RESULT CHECKS FAILED'); sys.exit(0 if ok else 1)
