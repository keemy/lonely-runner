# R23 — Track A: a uniform-in-p argument (barrier analysis)

## Exact lemma that would be needed
"For n=17 (resp. 18) there is an explicit P0 and H0 such that every level-1 cover mod a prime p>P0
lifts from an integer speed vector of height <= H0." Combined with the finite real check (all vectors of
height <= H0 with ML >= 1/(n+1)), this would close all p > P0 at once.

## What is effective and what isn't
- Trakulthongchai's spectra/structure argument: Lemma 2.4 is effective (d_f(H_λ) − δ_f <= α/(2‖λ‖)).
  The only ineffective step is compactness: the Giri–Kravitz finite list of subtori and the "∃R" in Lemma 2.5.
  It is also a statement about real subtori, not residues mod p, so it does not transfer directly.
- Elementary effective fact (proved, easy): an integer u of height H with ML(u) >= 1/K + δ has a lonely
  interval of length ~2δ/H, so it gives a proper cover-free time mod p once p > ~H/(2δ).
  So at large p, the covers that survive are small-height near-tight real vectors, plus whatever the
  missing inverse theorem would exclude.
- The barrier is that inverse theorem ("covers mod large p have bounded height"). It is Freiman/Bilu/
  flatness-type and quantitatively vacuous at n=17.

## Data (p0scan, level-1 covers, non-tight survivors, p up to 887)
- n=5: survivors at every prime to 887 (other tight families; not separated).
- n=6: last survivors 569, 599, 619, 757. The 619 one is (1,5,6,11,16,17), real ML = 5/33 = 1/7 + 2/231.
  Its lonely interval (~0.00102) is shorter than 1/619, so the mod-p grid misses it. It dies at lift [2,2].
- n=7: survivors at every prime to 887.
- n=8: survivors to the scan end (p=569), e.g. 433, 461, 509, 523.
So "no non-tight level-1 covers past a small P0" is **false** empirically. Near-tight real vectors keep
producing level-1 survivors at large p, as the H/(2δ) fact predicts. Any uniform argument has to go
through lifting, not level 1.

## Verdict
No uniform-in-p proof is in reach. Useful byproduct: a predictor for level-1 survivors at large p.
Run a real near-tight search (ML in (1/K, 1/K + δ], height H), then flag p < H/(2δ). Not pursued further.
