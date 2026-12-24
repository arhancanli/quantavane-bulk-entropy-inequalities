// all cyclic instances (lengths 3,5,7,9) on 11 atoms: 0..8 = e_c, 9 = b, 10 = O. T[2048] symmetric table. returns min of Q, collects violated ones.
#include <string.h>
typedef int I; static const I*T; static I best,cnt0,cap,nout; static long tot; static I*out; static I perm[6][11]; static I useSym;
static I sgn(const I*bl,I nb,const I*p){ // compare image partition with original (as restricted growth string): return 1 if image is smaller
  I lab[11],im[11]; for(I a=0;a<11;a++)for(I j=0;j<nb;j++)if(bl[j]>>a&1)lab[a]=j;
  I map[11],nx=0; for(I j=0;j<11;j++)map[j]=-1;
  for(I a=0;a<11;a++){I l=lab[p[a]]; if(map[l]<0)map[l]=nx++; im[a]=map[l]; if(im[a]!=lab[a])return im[a]<lab[a];} return 0;}
static void leaf(const I*c,I m,I Z){ I k=(m-1)/2,w=0,v=0,E=2047^Z; for(I t=1;t<=k;t++)w|=c[t];
  for(I i=0;i<m;i++){ v+=T[w|c[i]]-T[w]; w=(w&~c[(i+1)%m])|c[(i+1+k)%m]; } v-=T[E]; tot++; if(v<best)best=v; if(v==0)cnt0++;
  if(v<0&&nout<cap){I*o=out+12*nout++; o[0]=m; o[1]=Z; for(I i=0;i<m;i++)o[2+i]=c[i]; o[11]=(m==9)?c[8]:v;} }
static void arr(I*c,I m,I pos,I*rest,I nr,I Z){ if(!nr){ if(c[1]<c[m-1])leaf(c,m,Z); return;}
  for(I i=0;i<nr;i++){ c[pos]=rest[i]; I r[11]; for(I j=0,q=0;j<nr;j++)if(j!=i)r[q++]=rest[j]; arr(c,m,pos+1,r,nr-1,Z);} }
static void part(I a,I*bl,I nb,I want){ if(nb+11-a<want)return; if(a==11){ if(nb!=want)return;
    if(useSym)for(I s=1;s<6;s++)if(sgn(bl,nb,perm[s]))return;
    for(I z=0;z<nb;z++){ I r[11],q=0,c[11]; for(I j=0;j<nb;j++)if(j!=z)r[q++]=bl[j]; c[0]=r[0]; arr(c,nb-1,1,r+1,nb-2,bl[z]); } return;}
  for(I j=0;j<nb;j++){bl[j]|=1<<a; part(a+1,bl,nb,want); bl[j]^=1<<a;}
  if(nb<want){bl[nb]=1<<a; part(a+1,bl,nb+1,want);} }
I run(const I*t,I m,I sym,I*o,I c,I*res){ T=t;best=1<<30;cnt0=0;tot=0;nout=0;cap=c;out=o;useSym=sym;
  for(I s=0;s<6;s++){ for(I e=0;e<9;e++){ I r=(e+3*(s%3))%9; perm[s][e]=s<3?r:(8-r+9)%9; } perm[s][9]=9;perm[s][10]=10; }
  I bl[11]; bl[0]=1; part(1,bl,1,m+1); res[0]=best;res[1]=cnt0;res[2]=(I)(tot);res[3]=nout; return best; }
