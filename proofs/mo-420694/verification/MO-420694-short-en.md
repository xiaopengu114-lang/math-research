# Arbitrarily long runs of crowded dyadic intervals

A short proof for [MathOverflow 420694](https://mathoverflow.net/questions/420694), including the cosine variant in [the questioner's comment](https://mathoverflow.net/questions/420694#comment1080860_420694).

Let $I_k=(2^{-k-1},2^{-k})$. Given any positive integers $r$ and $L$, there are arbitrarily large $k$ such that **each** of
$$
               I_k,I_{k+1},\ldots,I_{k+L-1}
$$
contains at least $r$ distinct numbers of the form $2^{-n}\sin^2 n$ with $n>0$, and also at least $r$ distinct numbers of the form $2^{-n}\cos^2 n$ with $n>0$. In fact the gaps between such starting points $k$ are bounded for fixed $r,L$.

This implies unboundedness for the closed intervals and integer indices of the question. No estimate for the irrationality measure of $\pi$ is needed.

## Proof

Work on the circle $\mathbb R/\pi\mathbb Z$. Fix any finite list of pairs $(f_i,J_i)$ in which $f_i$ is sine or cosine and $J_i$ is a nonempty open subinterval of $(0,1)$. There are distinct nonnegative integer offsets $d_i$ and a nonempty open arc $V$ such that
$$
             2^{d_i} f_i(x-d_i)^2\in J_i
                \qquad(x\in V,\ \text{all }i).
$$

Start with any open arc. Given an arc on which the earlier conditions hold, let $\beta$ be $0$ for a new sine condition and $\pi/2$ for a new cosine condition. Choose a new, arbitrarily large $d$ for which $d-\beta$ lies in the middle third of the arc. This is possible by density of the irrational rotation by $1$ modulo $\pi$. If $s$ is any interior point of the new interval, then
$$
         x=d-\beta+\arcsin\!\left(2^{-d/2}\sqrt{s}\right)
$$
gives $2^d f(x-d)^2=s$. For sufficiently large $d$ the added angle is smaller than a third of the length of the old arc. Continuity now gives a smaller nonempty open arc on which all the conditions hold. Repeat for the finite list.

For each $0\le j<L$ and each of sine and cosine, take $r$ pairwise disjoint open subintervals of $(2^{-j-1},2^{-j})$ as the $J_i$. For any integer $k$ in the final arc with $k>\max_i d_i$, use $n_i=k-d_i$. Then
$$
       2^{-n_i}f_i(n_i)^2
        =2^{-k}\left(2^{d_i} f_i(k-d_i)^2\right)\in 2^{-k}J_i.
$$
The disjoint subintervals ensure distinct values, so even a possible equality between two terms would cause no difficulty.

Finally, the sets $V-m$ for positive integers $m$ cover the circle by density. A finite subcover gives a bound on how many steps one must wait from any phase to hit $V$. This proves the claim. Equidistribution gives positive lower density as well.

## Scope

The [Left to Solve formal statement](https://lefttosolve.com/p/mo-420694) asks for the negation of a strict upper bound of five. [Aryan-Poonacha](https://github.com/lefttosolve2/open-math-agents/pull/96923) had already given the five-point witness. [evstki](https://github.com/lefttosolve2/open-math-agents/pull/146793) had already proved the unbounded sine case, including an arbitrary lower cutoff on the indices, using open dense sets. The argument above applies that idea to both functions in consecutive bins. See [the provenance note](README.md) for other proofs and the role of AI.

The attached Lean files use a related perturbation induction. [DyadicBlocks.lean](DyadicBlocks.lean) proves the simultaneous finite-block statement at arbitrarily late times. The bounded-gap conclusion above is a separate compactness argument.
