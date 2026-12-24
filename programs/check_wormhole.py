#!/usr/bin/env python3
"""Section 7 (a geometry for the state of Theorem 5(b), at order G^0) and the contact areas of Section 6.3. Standard library only, exact integers.
Graph: the 202 qudits of state9.json without the Bell pairs; b is joined to the labels 2, 5, 8 by edges of weight a2, a5, a8 (areas in units log 7);
H(X) = min(S(X) + a(X), S(Xb) + a(the rest of 2, 5, 8)).
This is the arithmetic of the argument in Section 7, not a test of its physical assumptions."""
import itertools,json,random,sys
failed=0
def check(name,good):
    global failed
    print(('ok      ' if good else 'FAILED  ')+name,flush=True); failed+=not good
st=json.load(open('state9.json')); SITE={**{'A%d'%j:j for j in range(9)},'b':9,'O':10}; b=1<<9; FULL=2047
legs=[sum(1<<SITE[x] for x in l) for l in st['AME']]
pc=lambda x:bin(x).count('1')
S=[(1 if 0<X<FULL else 0)+sum(min(pc(X&l),pc(l)-pc(X&l)) for l in legs) for X in range(2048)]
I=lambda i,a,c:sum(1<<((i+t)%9) for t in range(a,c))
def boundary(S,a):                                       # a = {2:..,5:..,8:..}; returns H and the set of X for which b is used
    H={}; used=set()
    for X in range(512):
        w=sum(v for j,v in a.items() if X>>j&1); x,y=S[X]+w,S[X|b]+sum(a.values())-w; H[X]=min(x,y)
        if y<x: used.add(X)
    return H,used
C9=lambda H:sum(H[I(i,0,5)]-H[I(i,1,5)] for i in range(9))-H[511]
three=lambda X:(X>>2&1)+(X>>5&1)+(X>>8&1)
check('sum of the qudits is 202',sum(map(pc,legs))+11==202)
vals=[C9(boundary(S,{2:L,5:L,8:L})[0]) for L in (0,5,8,9,10,11,12,1000,10**9)]
check('equal areas 0, 5, 8, 9, 10 give C_9 = 29, 17, 8, 5, 2; areas 11, 12, 1000, 10^9 give -1',vals==[29,17,8,5,2,-1,-1,-1,-1])
ok=True
for a in ((3,4,5),(5,5,9),(2,7,8)):
    A=dict(zip((2,5,8),(x*10**6 for x in a))); H,u=boundary(S,A); ok&=C9(H)==-1 and u=={X for X in range(512) if three(X)>=2}
check('unequal areas with strict triangle inequalities, times 10^6: C_9 = -1, and b is used exactly if X contains two or three of 2, 5, 8',ok)
Z=[0]*2048; H,_=boundary(Z,{2:3,5:4,8:5}); check('areas alone: C_9 = 0, and N_m = I_i and its complement in {0..8} have the same area',C9(H)==0 and all(H[X]==H[511^X] for X in range(512)))
P={0,3,6}; check('I_i contains one of 2, 5, 8 for i in {0,3,6}, two for the other i; R_i is the complement of I_(i+5)',all(three(I(i,0,5))==(1 if i in P else 2) for i in range(9)) and all(I(i,1,5)==511^I((i+5)%9,0,5) for i in range(9)))
rng=random.Random(5); ok=True                            # fields: any pure state on the four regions b, 2, 5, 8 (random symmetric functions)
for _ in range(200):
    f={}
    for T in range(16):
        if T not in f: f[T]=f[15^T]=rng.randrange(-1000,1000) if T not in (0,15) else 0
    g=lambda X:(X>>2&1)|(X>>5&1)<<1|(X>>8&1)<<2|(X>>9&1)<<3
    U=[S[X]+f[g(X)] for X in range(2048)]; ok&=C9(boundary(U,{2:3*10**6,5:4*10**6,8:5*10**6})[0])==-1
check('200 random tables of a pure state on b, 2, 5, 8 added in the bulk: C_9 is still -1',ok)
pt=1<<2|1<<5|1<<8|b; q=lambda X:min(pc(X&pt),4-pc(X&pt)); A2,A5,A8=1<<2,1<<5,1<<8
check('perfect tensor on b, 2, 5, 8: -I_3 = 2',q(A2|A5)+q(A2|A8)+q(A5|A8)-q(A2)-q(A5)-q(A8)-q(A2|A5|A8)==2)
check('control: areas 3, 4, 8 (no triangle), times 10^6, give no violation',C9(boundary(S,{2:3*10**6,5:4*10**6,8:8*10**6})[0])==3)
print('RESULT ALL CHECKS PASSED' if not failed else 'RESULT %d CHECKS FAILED'%failed); sys.exit(1 if failed else 0)
