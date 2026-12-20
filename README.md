# A limit for sets with distinct products

Jesse Geneson · [ResearchGate preprint, December 2026](https://www.researchgate.net/publication/419611400_A_limit_for_sets_with_distinct_products)

Choose rows and columns of the multiplication table on $1,\ldots,N$ so that the entries at their intersections are distinct. How many entries can we keep? For example, keeping rows 2 and 3 and columns 1, 2 and 4 gives six distinct entries. Adding column 3 would give two copies of 6.

Let $M(N)$ be the largest possible number of entries. In 1972 [Erdős](https://users.renyi.hu/~p_erdos/1972-05.pdf#page=2) asked whether $M(N)\log N/N^2$ tends to a limit and what the limit is. We prove in Lean that **the limit exists and is positive**. We do not determine its value.

[Solution.lean](Solution.lean) proves `Erdos490.erdos_490.variants.limit`, the [limit question in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/490.lean#L62-L73). The adjacent theorem `erdos_490` concerns the upper bound proved by [Szemerédi](https://doi.org/10.1016/0022-314X(76)90003-2). Our proof of convergence uses both an upper bound and a construction that carries a good choice of rows and columns over to every sufficiently large table.

## Checking the proof

Install [elan](https://github.com/leanprover/elan) and Git. From this directory run

```sh
sh verify.sh --replay
```

The project uses Lean 4.35.0 and pins Mathlib and its dependencies in [lake-manifest.json](lake-manifest.json). The first run needs internet access for any missing dependencies and the Mathlib cache. The script checks for placeholders, builds the proof and runs [Checks.lean](Checks.lean). It prints the main statements and checks every declaration in the proof modules, including private declarations, for axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The `--replay` option also rechecks the compiled proofs with Lean’s kernel.

The library and [Solution.lean](Solution.lean) have no placeholders. [Challenge.lean](Challenge.lean) is Palomar’s independent copy of the question. It imports only Mathlib and has one deliberate `sorry` for the statement. The proof never imports it. Expect a warning about this one placeholder when the script builds the question. To build and replay only the proof, use `sh verify.sh --proof-only --replay`.

The [Comparator configuration](comparator.json) selects the limit statement and enables NanoDa. To run the separate comparison on a Linux installation with Bubblewrap and the required permissions, run

```sh
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config comparator.json
```

The [project metadata](formalization.yaml) lists the sources, review and correspondence with the paper.

## How the proof works

Start with [Passage](Erdos490/Passage.lean). Its theorem `positive_limit` gives Theorem 1 of the paper. [Maximum](Erdos490/Maximum.lean) shows that the finite maximum agrees with the real supremum in Formal Conjectures for every $N$. We allow all pairs of sets satisfying the distinct product condition.

The key step is Lemma 12, `transfers`. Fix $K\ge 2$ and a positive error tolerance. At any sufficiently large size $N$, start with any coloring of the primes and ratios described below. Let $S_1$ and $S_2$ be the maximum numbers of rows and columns allowed by the colors and put $V(N)=S_1S_2\log N/N^2$. At every sufficiently large size $X$ we can keep the ratio colors and recolor the primes so that $V(X)$ is at least $V(N)$ minus the tolerance. The threshold for $X$ can depend on $N$ and the coloring. This is why [Comparison](Erdos490/Comparison.lean) takes the limit inferior in $X$ before the limit superior in $N$.

### Separating and counting

Start with a pair attaining $M(N)$. By [deleting a fraction of each set](Erdos490/Blocks.lean) that tends to zero as $K$ grows, we can arrange that no prime greater than $K$ divides numbers on both sides. Color the primes in $(K,N]$ red for rows and blue for columns, choosing either color for unused primes. Call a number smooth if all its prime factors are at most $K$. Color each ratio of distinct smooth numbers according to which side may have two numbers in that ratio. A ratio and its reciprocal get the same color.

Write a number as $dm$, where $m$ is smooth and the prime factors of $d$ exceed $K$. On each side we allow $d$ if all its prime factors have the color of that side. We can maximize the number of choices of $m$ separately for each allowed $d$. [Fibers](Erdos490/Fibers.lean) does this on both sides. [Comparison](Erdos490/Comparison.lean) shows how close we can get to the unrestricted maximum, as in Lemma 3.

For each color $i$, let $f_i(x)$ be the largest number of smooth integers up to $x$ with all ratios of distinct members of color $i$. In [FibersProfile](Erdos490/FibersProfile.lean), `fiberJump` is the increase in this maximum at an integer $m$. It equals 1 on the set $J_i$ in Section 3.2 and 0 elsewhere. The identity `fiberMass_eq` gives $H_i=\sum_{m\in J_i}1/m$.

Since $f_i(x)$ counts the increases up to $x$, $S_i$ counts pairs $(m,d)$ with $m\in J_i$, $d$ allowed on side $i$ and $md\le N$.

### Giving each pair the same weight

We sample $m\in J_i$ and an allowed $d$ independently with weights proportional to $1/m$ and $1/d$. Put $L=\log N$. We add an independent exponential variable to $\log(md)/L$. Its density is $k_L(t)=Le^{-Lt}$ for $t\ge0$ and zero otherwise. At 1 the translated density has value $Lmd/N$ if $md\le N$ and zero otherwise. This cancels the weight $1/(md)$, so every pair we want to count contributes equally.

Lean sums over $m$ first. For fixed $d$ the resulting density is

$$
\frac1{H_i}\sum_{m\in J_i}\frac1m k_L\left(t-\frac{\log(md)}L\right)
=\frac{L}{H_i}F_i(Lt-\log d),\qquad F_i(y)=e^{-y}f_i(e^y).
$$

This is the expansion `fiberProfile_tsum` after scaling and translation. Averaging over $d$ gives $h_i$. [FibersDensity](Erdos490/FibersDensity.lean) proves the exact identities of Lemma 4, including the contribution when $md=N$. With the ratio colors fixed, it suffices to compare two densities at 1.

### From primes to intervals

Give $p$ the coordinate $\log p/L$. The prime exponents of $d$ are independent geometric variables. Choose a cutoff $a$ tending to zero. To form the small shift $W_i$, start with the exponential variable and $\log m/L$. Add the coordinate of each prime factor of $d$ whose coordinate is at most $a$, counting multiplicities. Let $w_i$ be the density of $W_i$.

For the other primes, [FibersGeometric](Erdos490/FibersGeometric.lean) replaces each exponent by a Poisson variable of mean $1/p$. The two laws share at least $1-1/p^2$ of their mass at 0 and 1 alone. [FibersUniform](Erdos490/FibersUniform.lean) sums the errors.

To compare two sums of jumps we first compare their [distribution functions](Erdos490/CDFPoisson.lean). If the functions differ by at most $\Delta$, the probabilities of any interval $(c,d]$ differ by at most $2\Delta$. Lemma 6 uses the exponential variable $U$ to write the density as $L$ times the probability of such an interval, averaged over the endpoints. Lean uses a more general argument. It bounds the [total variation of the density](Erdos490/FibersVariation.lean) by $2L$ and [integrates over levels](Erdos490/CDFVariation.lean). Both give the [pointwise bound](Erdos490/CDF.lean) $2L\Delta$, including at jumps.

In Lemma 7 we take the primes above the cutoff in decreasing order. Starting at 1, [IntervalTransport](Erdos490/IntervalTransport.lean) assigns each successive prime $p$ an interval of its color with mass $1/p$ for the measure $du/u$. If we reach $a$, we stop there, shortening the last interval if necessary. If we run out of primes first, we fill the gap with one color. In the other direction [IntervalColors](Erdos490/IntervalColors.lean) reads prime colors from a fixed partition. The error bound in this direction may depend on the number of intervals.

### Choosing the targets

For a color occupying a set $E$ of intervals, let $T_E$ be the sum of the Poisson jumps of that color, with intensity $du/u$ on $E$. Write $q_E(t)$ for the probability that $t-T_E$ belongs to $E$. The approximation in Lemma 7 gives $h_i(1)$ as the average of $w_i(1-T_E)$ up to an error tending to zero.

In Lemma 8 we multiply $w_i(1-T_E)$ by $T_E$. This lets us count one jump at a time. The size $u$ of the jump cancels the denominator in $du/u$.

[FourierPoisson](Erdos490/FourierPoisson.lean) distinguishes one jump to compute the weighted law of the sum. [FourierDensity](Erdos490/FourierDensity.lean) identifies the resulting density as $q_E(t)$. In [Completion](Erdos490/Completion.lean), `completion_identity` integrates $w_i(1-t)$ against this weighted law. The result is the average of $q_E(1-W_i)$. Since $w_i(1-t)$ is small away from $t=1$, `completion_bounds` shows that weighting by $t$ changes the original average by a quantity tending to zero.

In the paper the interval of possible targets shrinks with $N$. In Lean we first fix a tolerance $\delta>0$. [TransferWindow](Erdos490/TransferWindow.lean) and [TargetEstimates](Erdos490/TargetEstimates.lean) then give, for all sufficiently large sizes, two targets $s,t$ in $[1-\delta,1]$ such that

$$
h_i(1)\le q_E(s)+\delta,\qquad q_E(t)\le h_i(1)+\delta.
$$

At the old size we use the first inequality to choose a target whose probability is at least the old density up to the allowed error. At the new size we use the second to turn a lower bound for the probability into a lower bound for the density.

### Choosing a common scale

A small change of target can make a large difference to $q_E$. We need to control this change for only one color. [Majority](Erdos490/Majority.lean) gives a subsequence and a color, say blue, with the following property. For infinitely many dyadic intervals near zero, blue occupies at least half of the interval at all sufficiently late terms of the subsequence. The threshold can depend on the interval. [FourierDecay](Erdos490/FourierDecay.lean) gives the high frequency estimate of Lemma 9. [FourierContinuity](Erdos490/FourierContinuity.lean) uses it to prove Lemma 10 for blue.

Now we can choose the scale to suit red. [TransferColors](Erdos490/TransferColors.lean) dilates both colors to take the old red target to 1. If the old red target is already 1, this is the identity. Once the new red intervals are fixed, left continuity at 1 suffices. For blue, Lemma 10 controls the change of target.

After dilation the intervals cover $(b,1]$, where $b$ is the old cutoff divided by the red target. We give $(0,b]$ to blue. Lemma 11 bounds the probability that the extra blue jumps above the new cutoff have sum greater than $\sqrt b$ by $\sqrt b$. [TransferShift](Erdos490/TransferShift.lean) uses the same argument with a threshold chosen from the continuity estimate. [Transfer](Erdos490/Transfer.lean) combines these estimates to prove the comparison by contradiction.

## Differences in the estimates

* [Lower](Erdos490/Lower.lean) uses primes above $N/32$ and integers up to $N/32$. Chebyshev’s estimates give an eventual lower bound of $1/256$ for the normalized maximum. The construction in the introduction of the paper gives $1-o(1)$.
* In Lemma 2 the paper counts pairs of quotients in blocks $(P,2P]$. [Blocks](Erdos490/Blocks.lean) uses $(P,16P]$ and a count for sets closed under taking divisors. The fraction deleted is $O(K^{-1/4})$ in Lean and $O(K^{-1/2})$ in the paper. Either tends to zero.
* [Primes](Erdos490/Primes.lean) proves that $\prod_{p\le N}(1-1/p)^{-1}/\log N$ tends to a positive constant. We can leave the constant unevaluated since it is the same at both sizes.
* Put $L=\log N$. The paper uses Dusart’s estimates and takes $a=1/\sqrt L$. A [Tauberian argument](Erdos490/PrimesTauberian.lean) and [partial summation](Erdos490/Primes.lean) give a qualitative estimate for sums of reciprocals of primes. [PrimesFinal](Erdos490/PrimesFinal.lean) allows a real lower endpoint. [PrimeCutoff](Erdos490/PrimeCutoff.lean) chooses $a$ tending to zero slowly enough that $aL\ge\sqrt L$ and the error in every uncolored upper tail is at most $a/L$. The same bound works for each color when we assign intervals to primes. When we read colors from a fixed partition, the bound is $Ba/L$ for a constant $B$ depending on the partition. In both directions the error still tends to zero after multiplication by $2L$.
* The logarithmic cutoff $r$ in [FibersTail](Erdos490/FibersTail.lean) is $\sqrt L$ for the choice of $a$ in the paper. The formal proof uses the stronger estimate in [CDFTail](Erdos490/CDFTail.lean) with $r=aL$. It gives $w_i(t)\le C_K e^{-t/a}/t$ for $t>0$, so the density tends to zero uniformly on every interval bounded away from zero.

## Sources and review

Jesse Geneson, [*A limit for sets with distinct products*](https://www.researchgate.net/publication/419611400_A_limit_for_sets_with_distinct_products), ResearchGate preprint, December 2026.

The paper and the Lean proof were developed together. The separation argument uses the count of quotient pairs of [Erdős and Szemerédi](https://doi.org/10.1017/S144678870001925X).

[Burntgogi](https://lefttosolve.com/p/Erdos490.erdos_490.variants.limit) proposed [separating the large prime factors](https://lefttosolve.com/p/Erdos490.erdos_490.variants.limit.R1.H1) and [transferring the resulting pairs](https://lefttosolve.com/p/Erdos490.erdos_490.variants.limit.R1.H2) to all sufficiently large tables with arbitrarily small loss in the normalized count. This earlier reduction also asks for a bound on the smooth part of each remaining integer, independent of the table size. Our proof allows arbitrarily large smooth parts.

For the reciprocal weights see [Pinsky, Proposition 1](https://arxiv.org/pdf/1606.02965#page=5). For the comparison of geometric and Poisson variables and the assignment of intervals to primes see [Arratia, Section 3.4.1](https://arxiv.org/pdf/1305.0941#page=22). The identity for the weighted sum of jumps is a case of the [Mecke equation](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf#page=39).

The statement from Formal Conjectures is copyright 2026 The Formal Conjectures Authors and is used under the [Apache License 2.0](LICENSE).

Codex assisted with exploring and developing proofs, searching the literature, writing and checking Lean code, and preparing the manuscript. Separate Codex agents reviewed the paper, the code and their agreement. No external peer review or human review of the Lean code is claimed.
