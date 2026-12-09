# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Benjamini–Kozma–Tzalik Question 9 on counting tiles among powers of two

## Original statement

    Let $T(n)$ be the number of subsets of $A_n=\{2^i:0\le i\le n\}$ that tile $\mathbb Z$ by translations. For every $n\in\mathbb N$, prove the exact formula below, with the graphs and labels defined in the assumptions.
    
    $$
    T(n)=(n+1)+\binom{n+1}{2}+
    \sum_{\substack{3\le k\le n+1\\ k\ {\rm odd}}}
    \ \sum_{\substack{\varnothing\ne F\subseteq L_{k,n}\\
    k\,\alpha(G_{k,F})=|V(G_{k,F})|}}
    \ \sum_{U\subseteq F}(-1)^{|F|-|U|}c_k(H_{k,n,U}).
    $$

## Source or original work

    Itai Benjamini, Gady Kozma, Elad Tzalik. The Number of Tiles of ℤᵈ. arXiv:2303.07956v2, posted 8 July 2026. Section 3, Question 9, first sentence (p. 6). Translational tiling is defined in Section 1 (p. 1).

## Definitions and assumptions

    The integer $n\ge 0$ is the largest allowed exponent, so $A_n$ has $n+1$ elements. A subset $S$ tiles $\mathbb Z$ if some set $T\subseteq\mathbb Z$ makes the translates $S+t$, $t\in T$, a partition of $\mathbb Z$. This excludes the empty set. Count each subset once regardless of its translation sets.
    
    For odd $k\ge 3$, let $P_k$ be the set of prime divisors of $k$. For $t\ge 1$, put $\ell_k(t)=(v_p(2^t-1))_{p\in P_k}$, where $v_p$ is the prime valuation. Put $L_{k,n}=\{\ell_k(t):1\le t\le n\}$. For each nonempty $F\subseteq L_{k,n}$ and $p\in P_k$, put $D_p(F)=\{f_p:f\in F\}$ and define $\rho_p(d)=|\{a\in D_p(F):a<d\}|$.
    
    A vertex of $G_{k,F}$ chooses, for each $p\in P_k$, a word of length $|D_p(F)|$ over an alphabet of size $p$. Two distinct vertices are adjacent when their vector of common prefix lengths is $(\rho_p(f_p))_{p\in P_k}$ for some $f\in F$. Write $\alpha(G_{k,F})$ for its independence number and $|V(G_{k,F})|=\prod_{p\in P_k}p^{|D_p(F)|}$ for its number of vertices.
    
    For $U\subseteq F$, the graph $H_{k,n,U}$ has vertex set $\{0,\ldots,n\}$ and joins distinct $i,j$ when $\ell_k(|i-j|)\in U$. Write $c_k(H)$ for the number of $k$-element cliques in $H$. An empty sum is zero.
