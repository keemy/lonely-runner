// Toner Prop C.2 hypothesis for K=n+1: enumerate lifts u_i = i + p*t_i (t_i in [0,2^j)) of (1..n) to modulus M=2^j p,
// find those IMPROPER at level M (every a in 1..M-1 has some i with K*||a u_i/M|| < 1, i.e. no time witness),
// exclude gcd condition (<=1 odd coordinate) and Toner C.3 weighted shift for d=4,8,..,2^j;
// report how many remaining improper lifts are NOT unit multiples b*(1..n) mod M (b odd, b==1 mod p).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int n,K,p,j,M,W,L; uint64_t *B[24][64], *ANY[24]; long improper=0, unitmult=0, other=0, gcdx=0, wsx=0, nodes=0; int t[24];
static int gcd(int a,int b){while(b){int c=a%b;a=b;b=c;}return a;}
int excluded(){ int odd=0; for(int i=0;i<n;i++){ long u=(i+1)+(long)p*t[i]; if(u%2) odd++; } if(odd<=1){gcdx++;return 1;}
  for(int d=4; d<=L; d*=2){ int e=0,sp=0; for(int i=0;i<n;i++){ long u=(i+1)+(long)p*t[i]; int r=u%d; if(r){ e++; int g=gcd(r,d); sp+=g*((2*d+K*g-1)/(K*g)); } } if(e>=2 && sp<d){wsx++;return 1;} }
  return 0; }
int isunit(){ // u_i == b*i mod L for odd b, all i
  for(int b=1;b<L;b+=2){ int ok=1; for(int i=0;i<n&&ok;i++){ long u=(i+1)+(long)p*t[i]; if(((u-(long)b*(i+1))%L+L)%L) ok=0; } if(ok) return 1; } return 0; }
void dfs(int i,const uint64_t*U){ nodes++;
  // feasibility: uncovered must be within union of ANY of remaining
  { int ok=1; for(int w=0;w<W&&ok;w++){ uint64_t r=0; for(int k=i;k<n;k++) r|=ANY[k][w]; if(U[w]&~r) ok=0; } if(!ok) return; }
  if(i==n){ improper++; if(excluded()) return; if(isunit()) unitmult++; else { other++; if(other<=3){ printf("  non-unit improper lift t="); for(int k=0;k<n;k++) printf("%d ",t[k]); printf("\n"); } } return; }
  uint64_t D[W]; for(int c=0;c<L;c++){ t[i]=c; for(int w=0;w<W;w++) D[w]=U[w]&~B[i][c][w]; dfs(i+1,D); } }
int main(int argc,char**argv){ n=atoi(argv[1]); p=atoi(argv[2]); j=atoi(argv[3]); K=n+1; L=1<<j; M=L*p; W=(M+63)/64;
  for(int i=0;i<n;i++){ ANY[i]=calloc(W,8); for(int c=0;c<L;c++){ B[i][c]=calloc(W,8); long u=(i+1)+(long)p*c; for(long a=1;a<M;a++){ long y=a*u%M; long z=y<M-y?y:M-y; if(K*z<M) B[i][c][a>>6]|=1ULL<<(a&63);} for(int w=0;w<W;w++) ANY[i][w]|=B[i][c][w]; } }
  uint64_t U[W]; memset(U,0,sizeof U); for(int a=1;a<M;a++) U[a>>6]|=1ULL<<(a&63);
  dfs(0,U);
  printf("n=%d p=%d j=%d M=%d nodes=%ld improper=%ld gcd=%ld wshift=%ld unitmult=%ld NONUNIT=%ld -> %s\n",n,p,j,M,nodes,improper,gcdx,wsx,unitmult,other, other?"C.2 FAILS at this j":"C.2 hypothesis HOLDS");
}
