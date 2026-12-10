# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lee–Lee–Kjos-Hanssen conjecture on the quantum Černý complexity of the Thue–Morse prefix 01101001

## Original statement

    For each integer $d\ge 1$, an instance consists of two quantum channels $A_0,A_1$ (completely positive trace-preserving linear maps on complex $d\times d$ matrices) and a starting density matrix $\rho_0$. For a binary word $u=u_1\cdots u_k$, set $A_u=A_{u_k}\circ\cdots\circ A_{u_1}$ and $A_{\varepsilon}=\mathrm{id}$ for the empty word. Let $R=\{A_u(\rho_0):u\in\{0,1\}^*\}$. A word $v$ synchronizes the instance if there is a density matrix $\rho_1$ such that $A_v(\rho)=\rho_1$ for every $\rho\in R$.
    
    For a nonempty binary word $w$, let $\mathrm{qc}(w)$ be the least $d\ge 1$ for which some instance of dimension $d$ has $w$ as its unique shortest synchronizing word. Thus $w$ synchronizes, and every other word of length at most $|w|$ fails to synchronize. Is $\mathrm{qc}(01101001)=2$ for the eight-letter Thue–Morse prefix $01101001$?

## Source or original work

    Pui Hang Lee, Pui Yee Lee and Bjørn Kjos-Hanssen, Quantum Černý complexity of binary words, arXiv:2609.40154v1 (2026). §6, Open problem 1 (Thue–Morse prefix), opening sentence, p. 8. The underlying definition is Definition 1.1, pp. 1–2.

## Definitions and assumptions

    Density matrices are positive semidefinite with trace one. The empty word belongs to the words used to form the reachable set and to the words tested for minimality. The target density matrix may be pure or mixed.
