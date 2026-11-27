// General-K check (K = n+1 arbitrary, gcd(K,p)=1) of the Prop-4.4-style kill of all lifts of (1..n) mod p to level Kp:
// for every v in Z_K^n (= u mod K) that is (i) nonzero, (ii) has a zero coordinate, (iii) NOT proper by the gcd condition
// and NOT ext-proper via a few-exception prime q | K (CompositeElim.hasFewExceptionPrime), require
//   exists s in Z_K, pattern pi in r_n(Z/p):  s*v_i + pi_i  not in {0, K-1} mod K  for all i.
// (u' with no zero coordinate: s=1,r=0 works; u'=0: gcd condition.)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXW 90
int n,K,p,NP,NPAIR,W; int pat[1100][24];
uint64_t KILL[24][24][MAXW];
int NQ, Q[8], THR[8]; // primes q|K and min #non-multiples needed to escape exclusion
int divq[8][24];
long nodes=0, fails=0; double est=0; int EXT=1;
unsigned long long rng=88172645463325252ULL; static inline unsigned long long xr(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
static inline int pc(const uint64_t*a){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a[i]);return c;}
static inline int pcand(const uint64_t*a,const uint64_t*b){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a[i]&b[i]);return c;}
int val[24]; int isdivrep[24];
typedef struct { int nz, haszero, m[8]; } St;
int feasible(const St*s,int nrem){ // exists completion that is a valid (non-excluded) vector?
  int z = s->haszero ? 0 : 1; if(z>nrem) return 0; int u=nrem-z;
  if(s->nz+u==0) return 0;
  for(int a=0;a<NQ;a++) if(s->m[a]+u < THR[a]) return 0;
  return 1; }
int examine(const uint64_t*C,int rem,const St*s,int*status){
  int nrem=__builtin_popcount(rem);
  if(!feasible(s,nrem)){*status=0;return -1;}
  int cC=pc(C); if(cC==0){*status=1;return -1;}
  if(nrem==0){*status=0;return -1;}
  long sum=0; int best=-1,bmx=-1;
  for(int j=0;j<n;j++) if(rem>>j&1){ int mx=0; for(int x=0;x<K;x++){int c=pcand(C,KILL[j][x]); if(c>mx)mx=c;} sum+=mx; if(mx>bmx){bmx=mx;best=j;} }
  if(sum<cC){*status=0;return -1;}
  *status=2; return best; }
void child(const St*s,St*t,int x){ *t=*s; t->nz+=(x!=0); t->haszero|=(x==0); for(int a=0;a<NQ;a++) t->m[a]+=divq[a][x]?0:1; }
void dfs(const uint64_t*C,int rem,const St*s){
  nodes++; int st; int j=examine(C,rem,s,&st);
  if(st==1){fails++; if(fails<=4){printf("  FAIL partial:");for(int i=0;i<n;i++) if(!(rem>>i&1)) printf(" v%d=%d",i+1,val[i]); else printf(" v%d=*",i+1); printf("\n");} return;}
  if(st==0) return;
  uint64_t D[MAXW]; St t;
  for(int x=0;x<K;x++){ if(s->nz==0 && x!=0 && !isdivrep[x]) continue;
    val[j]=x; for(int w=0;w<W;w++) D[w]=C[w]&~KILL[j][x][w]; child(s,&t,x); dfs(D,rem&~(1<<j),&t); }
}
void probe(const uint64_t*C,int rem,const St*s,double w){
  est+=w; int st; int j=examine(C,rem,s,&st); if(st!=2) return;
  int opts[24],no=0; for(int x=0;x<K;x++){ if(s->nz==0 && x!=0 && !isdivrep[x]) continue; opts[no++]=x; }
  int x=opts[xr()%no]; uint64_t D[MAXW]; for(int ww=0;ww<W;ww++) D[ww]=C[ww]&~KILL[j][x][ww]; St t; child(s,&t,x);
  probe(D,rem&~(1<<j),&t,w*no); }
int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  n=atoi(argv[1]); K=n+1; int plo=atoi(argv[2]), phi=atoi(argv[3]); int S=argc>4?atoi(argv[4]):0; if(argc>5) EXT=atoi(argv[5]);
  NQ=0; int k=K; for(int q=2;q<=k;q++) if(k%q==0){ Q[NQ]=q; while(k%q==0)k/=q;
      // excluded if m_q <= 1 (gcd cond) or (EXT and 1<=m_q<n and m_q*((2q-1)/(n+1)+1) < q)
      int thr=2; if(EXT){ int f=(2*q-1)/(n+1)+1; for(int m=1;m<n;m++) if(m*f<q && m+1>thr) thr=m+1; }
      THR[NQ]=thr; NQ++; }
  for(int a=0;a<NQ;a++) for(int x=0;x<K;x++) divq[a][x]=(x%Q[a]==0);
  for(int x=1;x<K;x++) isdivrep[x]=(K%x==0);
  printf("K=%d primes:",K); for(int a=0;a<NQ;a++) printf(" q=%d(need m_q>=%d)",Q[a],THR[a]); printf("\n");
  for(p=plo;p<=phi;p++){ int pr=p>2; for(int d=2;d*d<=p;d++) if(p%d==0) pr=0; if(!pr||gcd(p,K)!=1) continue;
    NP=0;
    for(int r=0;r<p;r++){ int pt[24]; for(int i=1;i<=n;i++){ long num=(long)K*(((long)r*i)%p); pt[i-1]=num/p; }
      int dup=0; for(int j=0;j<NP&&!dup;j++){int e=1;for(int i=0;i<n;i++) if(pat[j][i]!=pt[i]){e=0;break;} if(e)dup=1;}
      if(!dup){memcpy(pat[NP],pt,sizeof(int)*n);NP++;} }
    NPAIR=K*NP; W=(NPAIR+63)/64; if(W>MAXW){printf("too many pairs\n");return 1;}
    memset(KILL,0,sizeof(KILL));
    for(int i=0;i<n;i++) for(int x=0;x<K;x++) for(int s=0;s<K;s++) for(int j=0;j<NP;j++){
      int y=(s*x+pat[j][i])%K; if(y==0||y==K-1){ int b=s*NP+j; KILL[i][x][b>>6]|=1ULL<<(b&63);} }
    uint64_t C[MAXW]; memset(C,0,sizeof(C)); for(int b=0;b<NPAIR;b++) C[b>>6]|=1ULL<<(b&63);
    St s0; memset(&s0,0,sizeof s0);
    nodes=fails=0; int rem=(1<<n)-1;
    if(S){ est=0; for(int t=0;t<S;t++) probe(C,rem,&s0,1.0); printf("n=%d K=%d p=%d KNUTH est nodes=%.3e\n",n,K,p,est/S); fflush(stdout); continue; }
    dfs(C,rem,&s0);
    printf("n=%d K=%d p=%d ext=%d patterns=%d nodes=%ld FAILURES=%ld -> %s\n",n,K,p,EXT,NP,nodes,fails,fails?"FAILS":"HOLDS (all lifts of tight orbit proper at level Kp)"); fflush(stdout);
  }
}
