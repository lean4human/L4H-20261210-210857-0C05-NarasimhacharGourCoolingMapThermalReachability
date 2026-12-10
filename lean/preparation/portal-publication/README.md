# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Narasimhachar–Gour Conjecture 1 on cooling-map state transitions

## Original statement

    For every finite-dimensional system satisfying the energy assumptions below and all density matrices $\rho,\sigma$, is every transition $\rho\mapsto\sigma$ admitted by a cooling map also attainable by an exact low-temperature thermal operation with a finite ancilla?
    
    Observation S2.1 gives the reverse inclusion. This is the state-transition equivalence conjectured in Supplementary Section S2.F, with the ancilla prepared in the normalized projector onto its full ground eigenspace.

## Source or original work

    Varun Narasimhachar and Gilad Gour, Low-temperature thermodynamics with quantum coherence, Nature Communications 6, 7689 (2015), doi:10.1038/ncomms8689. arXiv:1409.7740v3, Supplementary Section S2.F, Cooling maps and thermal operations, Conjecture 1, p. S11 (PDF p. 18).

## Definitions and assumptions

    Work in the system energy eigenbasis with $E_1<\cdots<E_d$ and pairwise distinct positive gaps $E_j-E_i$ for $i<j$. A density matrix is positive semidefinite and has trace one.
    
    A cooling map admits a finite family of Kraus operators $K_a$, each diagonal or of the form $c|j\rangle\langle k|$ with $c\in\mathbb C$ and $j<k$. The family must satisfy
    $$
    \sum_a K_a^\dagger K_a=I,\qquad \sum_a K_a\rho K_a^\dagger=\sigma.
    $$
    
    A thermal realization may choose any positive finite ancilla dimension $m$ and any real ancilla energies $e_1,\dots,e_m$. Let $G=\{a:e_a=\min_b e_b\}$, and let $P_G$ project onto the span of the ground energy eigenvectors. With $H_S=\operatorname{diag}(E)$ and $H_A=\operatorname{diag}(e)$, the realization uses a unitary $U$ satisfying
    $$
    [U,H_S\otimes I+I\otimes H_A]=0,\qquad
    \operatorname{Tr}_A\!\left(U\left(\rho\otimes\frac{P_G}{|G|}\right)U^\dagger\right)=\sigma.
    $$
    The equality uses the full ground eigenspace, with arbitrary ground-state degeneracy. It takes the ground-space approximation in Eq. (S2.1) as an exact input state.
