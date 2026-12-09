# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Campbell’s classification conjecture for irreducible group–graph reciprocal pairs

## Original statement

    Let $\Gamma$ be a finite simple graph with $n$ vertices, and let $G\le \operatorname{Aut}(\Gamma)$ act on its vertices. Campbell conjectures that every irreducible reciprocal pair $(\Gamma,G)$ has one of the following forms.
    
    1. $\Gamma$ is edgeless and every element of $G$ is even, or $\Gamma$ is complete and $G$ is the full symmetric group on its vertices.
    2. $\Gamma$ is a $4$-cycle and $G$ is its full automorphism group.
    3. $\Gamma$ is a $k$-star and $G$ has the form in Theorem 1. There are $k\ge 1$ centre vertices forming a clique. The other vertices form an independent set and are adjacent to every centre vertex. For some $r\ge 1$, the $n-k=r(k+1)$ outer vertices split into $r$ blocks of size $k+1$. The group acts as $S_k$ on the centre, with an independent action $\overline G$ on the outer vertices. For odd $k$, $(S_{k+1})^r\le \overline G\le S_{k+1}\wr S_r$. For even $k$, $(S_{k+1})^r\le \overline G\le S_{k+1}\wr A_r$. Here $A_r$ is the alternating group on the blocks.

## Source or original work

    Kirsty Campbell, Group-Graph Reciprocal Pairs, arXiv:2005.13566v1, 27 May 2020. §1, p. 3, Definition and unnumbered Conjecture following the Magma search. The k-star case refers to Theorem 1 on p. 2.

## Definitions and assumptions

    For $g\in G$, let $c(g)$ count its vertex cycles, including fixed points. Define
    $$
    F_G(x)=\sum_{g\in G}x^{c(g)},\qquad P_{\Gamma,G}(x)=\sum_{g\in G}P_{\Gamma/g}(x).
    $$
    Here $P_{\Gamma/g}(q)$ counts the proper colourings of $\Gamma$ fixed by $g$ from a palette of $q$ labelled colours. It vanishes if a cycle of $g$ contains the endpoints of an edge. The pair is reciprocal when $P_{\Gamma,G}(x)=(-1)^n F_G(-x)$, equivalently when the equality holds at every positive integer.
    
    A pair is irreducible if there is no partition of the vertices into at least two nonempty induced subgraphs with no edges between parts and with either of the following decompositions.
    
    - The group is the direct product of groups supported on the respective parts, and each part with its own group is reciprocal.
    - The parts are copies of a common graph $\Delta$, and, under these identifications, the vertex action of $G$ is the wreath product $B\wr H$, with $B\le\operatorname{Aut}(\Delta)$ and $H$ a permutation group on the parts.
