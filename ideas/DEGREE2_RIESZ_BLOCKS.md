# Degree-two Riesz blocks: a forced cross-block relation

**Follow-up:** The block shortcut hit none of the archived fixtures. See
[the tested replacement](DEGREE2_RIESZ_RANK_REPLAY.md) for an exact
5.728-nat reduction on one active k=18 cell (not the global bound).

**Status (2026-12-16):** proved sufficient criterion over integer speeds; exact
small-block census replayed. **No measured log-B improvement or solver
speedup.** The direct block prune cannot fire on the current k=21, p=79
dyadic grids. The candidate application is the integer relation search, not
that modular search.

Here n counts moving speeds (so project k=n+1). The paper behind the
degree-one test is [Yi, Gill, Kim, and Bu, *Barely lonely runners*,
§16–18](https://arxiv.org/abs/2610.40694v3). This note uses degree two and
a blockwise factorization.

## Statement

Let v be n distinct positive integer speeds, with n ≥ 15. Partition the
coordinates into blocks of size at most four. Assume that every relation
m·v=0 with m in {-2,-1,0,1,2}^n decomposes across the blocks: for each block
B, m_B·v_B=0. Then there is a time t with ||t v_i|| > 1/(n+1) for all i.

Equivalently, any counterexample (indeed any non-strict instance) must
have at least one degree-two relation that fails to vanish separately on
the blocks. If the partition came from a block-local row space, this
mixed relation is linearly independent of that space. Note that a
vector supported on two blocks is not necessarily mixed: a sum of two
independent block-local relations does not count.

## Proof

Write y_i(t)=sin²(π v_i t), δ=1/(n+1), and w=tan²(πδ). Define

    Z = integral_0^1 product_i y_i² dt
    H = sum_i integral_0^1 (1-y_i)y_i product_(j!=i) y_j² dt.

The polynomial with integral Z-wH is nonpositive at any time when some
||v_i t|| ≤ δ: that coordinate contributes
w(1-y_i)/y_i ≥ 1 after dividing by the product. At a zero y_i use
continuity (or evaluate the polynomial directly). Since Z>0, H/Z<1/w
certifies a strict witness.

Each factor has frequencies -2 through 2 in its own coordinate. After
multiplying both kinds of factors by 16, the integer Fourier coefficient
vectors are

    y²:       ( 1, -4, 6, -4,  1 )
    (1-y)y:   (-1,  0, 2,  0, -1 ).

Integration retains just the frequencies satisfying m·v=0. By the
decomposition hypothesis, the retained set is the Cartesian product of
the block-local retained sets. Thus Z=product_B Z_B and
H/Z=sum_B H_B/Z_B.

Exact maxima for strictly increasing positive integer speeds in a block:

| Block size | Maximum H_B/Z_B | Attained at |
| --- | ---: | --- |
| 1 | 1/3 | any positive speed |
| 2 | 8/7 | (1,2) |
| 3 | 105/37 | (1,2,3) |
| 4 | 13/2 | (1,4,5,6) |

Each row is at most (13/8) times the block size. For n≥15,
(13/8)n tan²(π/(n+1)) < 1: at n=15, tan(π/16)<1/5, and both
n/(n+1)² and tan(π/(n+1))/(π/(n+1)) decrease thereafter.

### Reproducing the finite table

The standalone Node checker at the end of this note has no dependencies.
Extract the JavaScript block and run it with `node`. The census is finite for the
following reasons; it is not sampling speed magnitudes.

1. Enumerate the signed frequency vectors in the five-point box. Group
   by the real span of the surviving vectors. The block score only
   depends on that span.
2. Rank zero is the constant coefficient. Rank one is indexed by
   primitive rows. Rank two in four dimensions is indexed by pairs
   of independent rows, deduplicated by their primitive wedge.
   Use positive speed gaps to test whether a subspace meets the strictly
   increasing positive cone. In rank two, a positive gap vector exists
   iff every coordinate occurs in the support of some nonnegative
   kernel vertex after normalizing gaps to sum one. Such vertices
   use at most three columns.
3. At maximal rank the primitive speed vector is proportional to the
   cofactor normal. Its largest entry is at most 8 for a triple or 32
   for a quadruple. For the 3×3 minors, multilinearity reduces the
   maximum to the ±2 corners; a ±1 3×3 determinant is a multiple of
   four and has absolute value ≤sqrt(27), hence ≤4. Sweep the resulting
   finite primitive tuples.
4. Sum integer coefficients over retained frequencies and compare
   H/Z by cross-products. In size four the replay checked 81 feasible
   rank-one spaces, 975 feasible rank-two spaces, and 33,919 primitive
   tuples with largest speed ≤32, plus the generic span.

Sanity fixture: take five copies of (1,4,5,6) scaled by 33^j for
j=0,...,4. Each block contribution to a degree-two relation has
absolute value ≤32 before scaling. Reduction mod 33 and induction prove
factorization. The degree-one Riesz score is 50; degree two gives 65/2,
below the n=20 cutoff cot²(π/21)≈44.017. This demonstrates additional
certificate strength on an explicit family, not on live gate work.

## Why not use this at p=79?

Fourier orthogonality on a finite Q-grid changes “zero” to “zero mod Q.”
For a proof on that grid you also need valid block-local scores modulo Q;
integer local scores cannot simply be copied across.

More importantly, the decomposition condition itself is impossible
on the known p=79 grid for n=20. Suppose p divides Q and all speeds are
nonzero mod p. For each block B consider sums with coefficients 0,1,2.
The block sumset already has at least min(p,2|B|+1) residues mod p:
adding {0,v_i} increases any nonempty proper set until it fills the
prime cyclic group, and each {0,v_i,2v_i} is two such additions. If
degree-two relations modulo Q decomposed across the blocks, adding one
residue from each block sumset mod Q would be injective: any collision
gives a degree-two relation, and decomposition would make every block
residue equal separately. Consequently

    Q >= product_B min(p, 2|B|+1).

For n=20, p=79 and block sizes ≤4, the product is minimized by five
blocks of four, giving 9^5=59,049. The archived k=21 p=79 maximum grid
is Q=79·128=10,112. There is no point benchmarking this sufficient
condition as a prune on those grids. This is not a no-go result for
other uses of Fourier weights or other modular stages.

## How I would test it in the integer relation search

1. In the actual low-W k=18..21 binding-cell census, log the fraction of
   candidates whose known relation span splits into disjoint supports
   of size ≤4. Build blocks from a row-space direct sum, not from the
   support of every linear combination: summing two local rows falsely
   looks like a crossing relation.
2. On those candidates only, use the theorem to require a mixed row
   m in {-2,-1,0,1,2}^n. It is independent of the known block-local
   rows. If the cell already accounts for all ternary crossings,
   m uses a ±2 entry. With only the rows you know, do not claim that
   the missing row uses ±2.
3. In a prototype, quotient the possible mixed rows by the known
   lattice and measure the shortest needed residuals. For an existing
   basis A and a proposed independent row m, the determinant multiplier
   is ||P_(ker A) m||², before saturation. The new row has
   ||m||² ≤ 4n, but it is **not** necessarily odd or ternary.
   Do not feed it into existing odd-ternary caps without a new proof.
   Compare the actual improved dimension/rank bound with this determinant
   cost and the cost of branching over residue classes of the new row.
4. Only port if a real binding slice passes and a full rerun changes the
   maximum under the reduced prime floor. Then re-run the prime
   selection, including the cheap skipped gates. For compute instead,
   require matching verdicts and a wall-clock gain on genuine hard work
   already in the ledger. A synthetic certificate alone is not a win.

**Stop rule:** if the live binding relation spaces are already connected
on five or more coordinates, or the extra row makes the bound no
stronger, shelve this variant. Keep the proved criterion as a constraint
for future relation searches. No claim of a general proof.

## Standalone checker

```javascript
"use strict";

function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){let t=a%b;a=b;b=t}return a}
function calc(n){
 const r=2, C=[1,-4,6,-4,1], D=[-1,0,2,0,-1];
 let all=[], rows=[];
 function gen(v){if(v.length===n){if(!v.some(x=>x))return;
 let z=1,h=0;for(let x of v){h=h*C[x+2]+z*D[x+2];z*=C[x+2]}
 let j=v.find(x=>x);if(j<0)return;
 all.push([v,z*2,h*2]);if(v.reduce(gcd,0)===1)rows.push(v);return;}
 for(let b=-r;b<=r;b++)gen(v.concat(b));}
 gen([]);
 let z0=6**n,h0=2*n*6**(n-1);
 let best=[h0/z0,"generic",h0,z0], counts=[1,0,0,0];
 function consider(z,h,label){if(z<=0)throw Error("nonpositive "+JSON.stringify(label));if(h*best[3]>best[2]*z)best=[h/z,label,h,z]}
 let suf=v=>v.map((_,i)=>v.slice(i).reduce((a,b)=>a+b,0));
 for(let u of rows){let c=suf(u);if(!c.some(x=>x>0)||!c.some(x=>x<0))continue;
 counts[1]++;let z=z0,h=h0;for(let [w,a,b] of all){let k=u.findIndex(x=>x);if(u.every((x,j)=>x*w[k]===w[j]*u[k])){z+=a;h+=b}}consider(z,h,["rank1",u]);}
 if(n===4){
 const seen=new Set;const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]], triples=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]];
 for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++){
 let u=rows[i],v=rows[j];
 let p=pairs.map(([a,b])=>u[a]*v[b]-u[b]*v[a]);let g=p.reduce(gcd,0);if(!g)continue;g*=Math.sign(p.find(x=>x));
 let pk=p.map(x=>x/g).join(",");if(seen.has(pk))continue;seen.add(pk);
 let U=suf(u),V=suf(v),M=(a,b)=>U[a]*V[b]-U[b]*V[a];let mask=0;
 for(let a=0;a<4;a++)if(!U[a]&&!V[a])mask|=1<<a;
 for(let [a,b] of pairs)if(M(a,b)===0&&U[a]*U[b]+V[a]*V[b]<0)mask|=(1<<a)|(1<<b);
 for(let [a,b,c] of triples){let A=M(b,c),B=-M(a,c),C=M(a,b);if(A*B>0&&B*C>0)mask|=(1<<a)|(1<<b)|(1<<c);}
 if(mask!==15)continue;counts[2]++;
 let z=z0,h=h0;for(let [w,x,y] of all){
  if(p[0]*w[2]-p[1]*w[1]+p[3]*w[0]||p[0]*w[3]-p[2]*w[1]+p[4]*w[0]||p[1]*w[3]-p[2]*w[2]+p[5]*w[0]||p[3]*w[3]-p[4]*w[2]+p[5]*w[1])continue;z+=x;h+=y;}
 consider(z,h,["rank2",u,v]);}
 }
 if(n===4||n===3){
 let vmax=n===4?32:8;
 function enumv(v,t){if(v.length===n){if(v.reduce(gcd,0)!==1)return;counts[n-1]++;let z=z0,h=h0;for(let [w,x,y] of all){if(w.reduce((a,b,i)=>a+b*v[i],0))continue;z+=x;h+=y;}consider(z,h,["actual",v]);return}
 for(let b=t;b<=vmax-(n-v.length)+1;b++)enumv(v.concat(b),b+1)}
 enumv([],1);
 }
 return {n,best,counts,rows:rows.length,all:all.length};
}

const targets=[[1,3],[8,7],[105,37],[13,2]];
for (let n=1;n<=4;n++) {
  const out=calc(n), [p,q]=targets[n-1];
  if (out.best[2]*q!==out.best[3]*p) throw new Error("unexpected block maximum");
  console.log("block",n,"max",p+"/"+q,JSON.stringify(out));
}
const shares = (n,p) => (Math.min(p,9))**Math.floor(n/4) * (n%4 ? Math.min(p,2*(n%4)+1) : 1);
if (shares(20,79)!==59049 || 79*128>=shares(20,79)) throw new Error("wrong obstruction");
console.log("20-speed exact score comparison: five blocks [1,4,5,6] scaled by powers of 33");
console.log("degree one: 5*10 = 50; degree two: 5*(13/2) = 65/2.");
console.log("p=79 required grid size 59049; actual maximum 10112.");
```
