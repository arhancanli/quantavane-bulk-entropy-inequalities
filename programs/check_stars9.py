#!/usr/bin/env python3
"""Section 6.4, last paragraph (cyclic inequality for nine parties): the stars of stars9.json. Standard library only, exact.
Sites A0..A8, b, O. Star with weights w: S(X) = min(w(X), w(rest)). Form J = sum_(m=1,2,4,5,7,8) [S(M_m O) - S(M_m)] + sum_(m=0,3,6) [S(M_m b O) - S(M_m b)] - S(O),
M_m = {e_(m+1), e_(m+3), e_(m+5), e_(m+7)}, party A_j = edge e_(2j) of the nine-cycle.
Checks: 1021 weight vectors; J = 0 and I(b:O) = 0 on every star; the 1021 tables are linearly independent modulo the prime 1000003, hence over the rationals;
J and I(b:O) are linearly independent. So the forms that vanish on all stars are exactly the combinations of J and I(b:O).
Elimination: rows are packed into long integers with 64 bits for each residue; the columns are taken from the last to the first."""
import json,random,sys,time
t0=time.time(); q=1000003; D=1023; BITS=64; MASK=(1<<BITS)-1; failed=0
def check(name,good):
    global failed
    print(('ok      ' if good else 'FAILED  ')+name,flush=True); failed+=not good
stars=json.load(open('stars9.json')); pos=[(2*j)%9 for j in range(9)]+[9,10]          # bit of A_j, b, O
M=[sum(1<<((m+1+2*t)%9) for t in range(4)) for m in range(9)]; b=1<<9; O=1<<10; P=(0,3,6)
def table(w):                                                                        # entropies of all subsets of the ten sites other than O; O at the end
    val=[0]*11
    for s,x in enumerate(w): val[pos[s]]=x
    a=[0]
    for i in range(11): a+=[y+val[i] for y in a]
    t=a[-1]; return [min(y,t-y) for y in a]
def J(S): return sum(S[M[m]|O|(b if m in P else 0)]-S[M[m]|(b if m in P else 0)] for m in range(9))-S[O]
def I(S): return S[b]+S[O]-S[b|O]
def rank(tabs):                                                                      # entries stay below q + 1021 q^2 < 2^51
    rows=[]; r=0
    for T in tabs:
        x=int.from_bytes(b''.join((v%q).to_bytes(8,'little') for v in T[1:1024]),'little')
        for c,p in rows:
            f=((x>>(BITS*c))&MASK)%q
            if f: x+=(q-f)*p
        by=x.to_bytes(8*D+8,'little'); v=[int.from_bytes(by[8*i:8*i+8],'little')%q for i in range(D)]
        c=next((i for i in range(D-1,-1,-1) if v[i]),None)
        if c is None: continue
        inv=pow(v[c],-1,q); rows.append((c,int.from_bytes(b''.join((y*inv%q).to_bytes(8,'little') for y in v),'little'))); r+=1
    return r
check('1021 different vectors of 11 nonnegative integers, largest total weight %d'%max(map(sum,stars)),len(stars)==1021==len({tuple(w) for w in stars}) and all(len(w)==11 and all(type(x) is int and x>=0 for x in w) for w in stars))
tabs=[table(w) for w in stars]
check('J = 0 on every star',all(J(S)==0 for S in tabs)); check('I(b:O) = 0 on every star',all(I(S)==0 for S in tabs))
G=[0]+[1]*2046+[0]; bell=table([0]*9+[1,1]); check('J and I(b:O) are independent: values (-1, 1) on the GHZ state, (2, 2) on a Bell pair b-O',(J(G),I(G),J(bell),I(bell))==(-1,1,2,2))
r=rank(tabs); check('rank modulo %d is %d, wanted 1021 = 1023 - 2'%(q,r),r==1021)
# controls: things that have to be rejected
sub=tabs[:60]; mix=[2*x+3*y for x,y in zip(sub[3],sub[7])]
check('control: a sum of two of the tables does not raise the rank',rank(sub)==60==rank(sub+[mix]))
check('control: the GHZ table and the Bell pair b-O raise it',rank(sub+[G,bell])==62)
w=[1]*11; check('control: the star with all weights 1 has J = %d'%J(table(w)),J(table(w))!=0)
rng=random.Random(1); neg=0
for _ in range(2000): neg+=J(table([rng.randrange(4) for _ in range(11)]))<0
check('J >= 0 on 2000 random stars',neg==0)
print('time %.0f s'%(time.time()-t0)); print('RESULT ALL CHECKS PASSED' if not failed else 'RESULT %d CHECKS FAILED'%failed); sys.exit(1 if failed else 0)
