# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sagan and Sundaram’s question on two Möbius formulas

## Original statement

    Fix \(d\ge 1\). For each \(m\ge1\), take the ordered and unordered partition posets of \([dm]=\{1,\ldots,dm\}\) in which every block has size divisible by \(d\). Coarsening an ordered partition merges adjacent blocks. Coarsening an unordered partition can merge any blocks. In each poset adjoin a fresh minimum below all partitions. The one-block partition is the maximum. Write \(o_m\) and \(u_m\) for their respective bottom-to-top Möbius numbers.
    
    Let \(A_m\) count permutations of \([dm]\), and \(B_m\) count permutations of \([dm-1]\), with descent set exactly \(\{d,2d,\ldots,(m-1)d\}\) in each case. A descent at position \(k\) means \(1\le k<n\) and \(\pi(k)>\pi(k+1)\) for a permutation of \([n]\). The required set is empty for \(m=1\).
    
    Prove both implications for this fixed \(d\).
    \[
      \bigl(\forall m\ge1,\ o_m=(-1)^m A_m\bigr)
      \quad\Longleftrightarrow\quad
      \bigl(\forall m\ge1,\ u_m=(-1)^m B_m\bigr).
    \]
    
    Question 2.5 describes the counts up to sign. Theorem 2.2(b) of arXiv:2506.23355v3 prints \((-1)^n\) for the ordered count. Equation (6) gives the exponent \(m\) when \(n=dm\), as the case \(d=2,m=1\) already shows. Both formulas here use \((-1)^m\), as in the cited formal equivalence.

## Source or original work

    Bruce E. Sagan and Sheila Sundaram, Ordered set partition posets, arXiv:2506.23355v3, Question 2.5, p. 9.

## Definitions and assumptions

    The block size \(d\) is a positive integer fixed for both implications. Every quantified index \(m\) is positive. The permutation of the empty set is allowed. The requested descent positions are taken literally even if a requested position cannot occur in the shorter permutation.
