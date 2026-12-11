# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is there a linear threshold for total conformal rigidity?

## Original statement

    Is there a constant $C < 1$ such that if a graph is $k$-conformally rigid for all $k \le Cn$, then it is totally conformally rigid?

## Source or original work

    Henrique Assumpção, Gabriel Coutinho, and Chris Godsil. Total Conformal Rigidity in Graphs. arXiv:2605.08508v2 (2026). DOI 10.48550/arXiv.2605.08508. Section 9, printed page 20, first paragraph, third question.

## Definitions and assumptions

    Let $G=(V,E)$ be any finite simple connected undirected graph with $n=|V|$ vertices and at least one edge. The real constant $C$ is chosen uniformly for all such $n$ and $G$. The orders $k$ in the hypothesis range over the integers with $1\le k\le n-1$ and $k\le Cn$.
    
    Count each undirected edge once. The admissible weights belong to the closed simplex
    $$
    \Delta_E=\{w\in\mathbb R^E : w_e\ge 0\ \text{for every } e\in E,\quad \sum_{e\in E}w_e=|E|\}.
    $$
    Write $e_a$ for the standard basis vector at vertex $a$. Use the unnormalized weighted Laplacian
    $$
    L(w)=\sum_{\{a,b\}\in E}w_{\{a,b\}}(e_a-e_b)(e_a-e_b)^{\mathsf T}.
    $$
    List its eigenvalues with multiplicity as $0=\lambda_1(w)\le\cdots\le\lambda_n(w)$. The nontrivial spectrum consists of $\lambda_2(w),\ldots,\lambda_n(w)$, including any further zeros. For $1\le k\le n-1$, let $s_k(w)$ and $S_k(w)$ be the sums of the smallest and largest $k$ entries of this spectrum, respectively.
    
    The graph is $k$-conformally rigid if
    $$
    s_k(w)\le s_k(\mathbf 1)\quad\text{and}\quad S_k(\mathbf 1)\le S_k(u)
    $$
    for every $w,u\in\Delta_E$, where $\mathbf 1$ is the all-ones edge weighting. It is totally conformally rigid if this holds for every integer $1\le k\le n-1$.
