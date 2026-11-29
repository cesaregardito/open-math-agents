# Parity of the residual prime set in Erdős 1052

Let `R` be an admissible residual set in the 23-adic branch, and put `a = twoExp R` and `e = oddExp R`. Both exponents are even. Every member of `R` is a prime congruent to 1 modulo 3 and exceeds 127045. Let `F` be the twelve fixed simple primes 3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461 and 16927.

The parity calculation has a [standalone Lean certificate](ResidualParity.lean). The other sections give direct mathematical arguments. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/106673)

## The residual set has odd cardinality

The unitary divisor-sum equation is

$$
(2^a+1)(23^e+1)\prod_{p\in F}(p+1)\prod_{r\in R}(r+1)
=2^{a+1}23^e\prod_{p\in F}p\prod_{r\in R}r.
$$

Divide both sides by 3. On the left, the factor supplying 3 is `5 + 1 = 6`. On the right, it is the simple fixed prime 3. The factors have the following residues modulo 3.

| Factors | Residues modulo 3 |
| --- | --- |
| Left, two exceptional successors | `2^a + 1 ≡ 2` and `23^e + 1 ≡ 2` |
| Left, fixed primes 3 and 5 | `3 + 1 ≡ 1` and `(5 + 1)/3 ≡ 2` |
| Left, fixed primes 7, 13, 103, 367, 733, 823, 4231, 8191, 8461 and 16927 | Each successor is 2 |
| Left, residual primes | Each successor is 2 |
| Right, exceptional prime powers and initial 2 | `2^(a+1) ≡ 2` and `23^e ≡ 1` |
| Right, remaining fixed primes | `5 ≡ 2` and each of the other ten is 1 |
| Right, residual primes | Every prime is 1 |

Consequently `2^(13 + R.card) ≡ 1 (mod 3)`. The multiplicative order of 2 modulo 3 is 2, so `R.card` is odd.

## A residual prime has a larger residual supplier

The valuation identity `a = 40 + ∑ r ∈ R, v₂(r+1)` makes the sum of the valuations even. It has an odd number of summands, so at least one summand is even. Choose the corresponding `r`. Every residual prime is odd, which gives `v₂(r+1) ≥ 1`. The chosen valuation is therefore at least 2, and `r ≡ 3 (mod 4)`.

The prime `r` divides the right-hand side of the divisor-sum equation, hence also the left-hand side. Its divisibility cannot come from either exceptional successor. Both successors are squares plus one because `a` and `e` are even, and any odd prime divisor of a square plus one is 1 modulo 4. All fixed successors are at most 16928, below `r`. Thus `r` divides `s+1` for some `s ∈ R`. The odd prime `r` and 2 are coprime, and `s+1` is even. Hence `2r ∣ s+1` and `s ≥ 2r−1 > r`.

The set `R` contains at least two distinct primes. Its odd cardinality gives `R.card ≥ 3`. The same argument yields `max R > 254089`.

## A residual prime exceeds 50 million

Suppose every `r ∈ R` is at most `M = 50,000,000`. Since `r+1 ≤ M+1 < 23^6 = 148,035,889`, each `v₂₃(r+1)` is at most 5. The condition `e ≡ 2048 (mod 4096)` gives `e ≥ 2048`. Thus

$$
2048\le e=5+\sum_{r\in R}v_{23}(r+1)\le 5+5|R|,
$$

so `|R| ≥ 409`. Expanding a product of nonnegative terms and retaining only its constant and linear terms gives

$$
\prod_{r\in R}\left(1+\frac1r\right)
\ge 1+\sum_{r\in R}\frac1r
\ge 1+\frac{409}{50{,}000{,}000}.
$$

On the other hand, divide the balance equation by `2^a · 23^e · ∏(p+1) · ∏r`, where the first product is over `F` and the second over `R`. Both exceptional abundancy factors exceed 1, so

$$
\prod_{r\in R}\left(1+\frac1r\right)
<\frac{2\prod_{p\in F}p}{\prod_{p\in F}(p+1)}.
$$

The fixed numerator product `P = ∏p` is `154497476670865730957225625045`, and the fixed successor product `S = ∏(p+1)` is `308992521207713736920383094784`. Direct multiplication gives `S(M+409) − 2PM = 4771240287705214992671385766656 > 0`. The two inequalities contradict each other. At least one residual prime therefore exceeds 50,000,000.

## At least seven residual primes occur

Suppose `|R| ≤ 5`. Write `2P/S` as the product of all the factors `(d+1)/d` where the list of positive denominators consists of every prime in `R`, together with `2^a` and `23^e`. There are at most seven denominators, counting multiplicity. Sort them in increasing order.

After removing any initial segment, the remaining product is a rational `A/B` with positive integer numerator and denominator. We may use `B = S · ∏(d+1)`, where the product is over the removed prefix. If a factor remains, then `A>B` and so `A/B ≥ 1+1/B`. If `d` is the smallest remaining denominator, every remaining factor is at most `1+1/d`. Since `0 < 1/d ≤ 1`, the binomial theorem gives

$$
1+\frac1B\le \frac AB\le\left(1+\frac1d\right)^7\le 1+\frac{2^7-1}{d}.
$$

It follows that `d ≤ 127B`. Including this factor in the prefix gives the next denominator `B′ = B(d+1) ≤ 128B²`. Equivalently, `128B′ ≤ (128B)²`. Starting with `B = S`, the denominator in position `j` therefore satisfies

$$
d_j < (128 S)^{2^{j-1}}.
$$

The explicit integer `S` above is less than `2^98`, so `128S < 2^105`. For `j ≤ 7` this gives `d_j < 2^(105·64) = 2^6720`. Yet `23^e` occurs among the denominators and `23^e ≥ 23^2048 > 16^2048 = 2^8192`. This contradiction proves `|R| ≥ 6`. Its odd cardinality then gives `|R| ≥ 7`.
