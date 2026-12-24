#!/usr/bin/env python3
"""Theorem 5(b), bulk side, first program: reads state9.json, takes S = min(|X|,|rest|) for every perfect tensor, and calls enum_cyclic.c,
which evaluates the cyclic inequalities for 3, 5, 7 and 9 parties on all 58 808 464 groupings of the 11 sites into nonempty groups. Compile first:
cc -O3 -shared -fPIC -o libenum.so enum_cyclic.c"""
import json,ctypes,sys,numpy as np
st=json.load(open('state9.json')); L=ctypes.CDLL('./libenum.so'); ip=ctypes.POINTER(ctypes.c_int); T=np.arange(2048)
# enum_cyclic.c: bits 0..8 = edges e_c = party A_(5c mod 9), 9 = b, 10 = O
pos={**{'A%d'%(5*c%9):c for c in range(9)},'b':9,'O':10}; S=((T!=0)&(T!=2047)).astype(np.int64)
for l in st['AME']: a=sum((T>>pos[x])&1 for x in l); S+=np.minimum(a,len(l)-a)
S1=S.copy()
for x,y in st['bell']: S1+=st['bell_copies']*(((T>>pos[x])&1)!=((T>>pos[y])&1))
ok=True; want={3:583000,5:12923064,7:34214400,9:11088000}
ghz=((T!=0)&(T!=2047)).astype(np.int64)
for name,U in (('202 qudits',S),('268 qudits',S1),('control, GHZ state alone',ghz)):
    U=np.ascontiguousarray(U,dtype=np.int32); o=np.zeros((1,12),np.int32); r=np.zeros(4,np.int32)
    for n in (3,5,7,9):
        L.run(U.ctypes.data_as(ip),n,0,o.ctypes.data_as(ip),0,r.ctypes.data_as(ip)); print(name,'C_%d'%n,'groupings',r[2],'least value',r[0],'equalities',r[1]); ok&=int(r[2])==want[n] and ((r[0]==-1) if name[0]=='c' else r[0]>=0)
print('RESULT ALL CHECKS PASSED' if ok else 'RESULT CHECKS FAILED'); sys.exit(0 if ok else 1)
