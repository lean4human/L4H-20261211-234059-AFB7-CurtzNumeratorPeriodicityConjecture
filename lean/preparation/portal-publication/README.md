# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The six-period numerator conjecture for Curtz’s rational array

## Original statement

    Let $B(m,n)$ be the upper triangular array of rational numbers indexed by $0\le m\le n$. Its entries are defined by
    $$
    \begin{aligned}
    B(m,m)&=0,\\
    B(m,m+1)&=\frac{(-1)^m}{m+1},\\
    B(m,n)&=B(m+1,n-1)+B(m,n-1)\qquad(n\ge m+2).
    \end{aligned}
    $$
    
    Let $u(n)$ be the signed numerator of $B(0,n)$ in lowest terms with positive denominator. In particular, zero has numerator $0$. Prove that for every nonnegative integer $k$,
    $$
    (u(6k),u(6k+1),u(6k+2),u(6k+3),u(6k+4),u(6k+5))
    =(0,1,1,1,0,-1).
    $$

## Source or original work

    Paul Curtz, The On-Line Encyclopedia of Integer Sequences, A189733. The conjecture is in the last paragraph of the Comments section. The entry is dated 23 May 2011.

## Definitions and assumptions

    All indices are nonnegative integers. The recurrence applies at entries at least two columns to the right of the diagonal.
