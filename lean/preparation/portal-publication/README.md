# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Entanglement invariants of equal-dimensional maximally entangled states

## Original statement

    Let $n$ and $d$ be integers with $n\ge 2$ and $d\ge 2$, and write $D=(d,\ldots,d)$ for the local dimensions of a complex $n$-partite system. Let $C_D$ be the maximally entangled class defined by simultaneous minimization of all the algebraic entanglement invariants. The conjecture asserts that every $v\in C_D$ satisfies
    $$
    n_{D,i}(v)=0\quad(1\le i\le n),
    \qquad
    N_D(v)=\max\{0,d^n-nd^2+n-1\}.
    $$
    The conjecture specifies these invariants even when the full list has more entries. The sole invariant in the bipartite case has minimum zero, in agreement with the formula.

## Source or original work

    Roman V. Buniy, Robert P. Feger and Thomas W. Kephart, Decoherence and the Classes of Maximally Entangled States. First arXiv version, page ten, section Three, subsection A, Conjecture Three dot One.

## Definitions and assumptions

    Use complex tensor coordinates in fixed bases. For an index tuple $x=(x_1,\ldots,x_n)\in\{1,\ldots,d\}^n$, write $x[i\leftarrow a]$ for replacement of its $i$th entry by $a$. The invariant $n_{D,i}(v)$ is the dimension of the kernel of the flattening that sends $u\in\mathbb C^d$ to the array with entries
    $$
    \sum_{a=1}^{d} v_{x[i\leftarrow a]}u_a,
    $$
    indexed by the coordinates of $x$ other than $x_i$. In the multipartite case the principal invariant $N_D(v)$ is the complex dimension of the space of tensors $z$ satisfying
    $$
    \sum_{x:\,x_i=a} v_x z_{x[i\leftarrow b]}=0
    \qquad (1\le i\le n,\ 1\le a,b\le d).
    $$
    These equations impose the lifted kernel condition for every complement of a single factor. The contractions are bilinear in the coordinates. For $n=2$, the principal invariant is the sole bipartite nullity. The two one-factor flattenings then have the same nullity.
    
    The Lean target expresses the formula as a minimum over all tensors, attained by a tensor whose specified one-factor nullities are all zero. To see the equivalence with the class formulation, each invariant in the full list is a nullity of a matrix of linear forms in the tensor coordinates. To intersect lifted kernels, stack their systems of equations. The minimum of each nullity is attained on a nonempty Zariski-open set, so all minima are attained simultaneously. The diagonal tensor already shows that the least possible one-factor nullities are zero.
