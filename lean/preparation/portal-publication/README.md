# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bhargava’s recovery question for odd-dimensional face-magic hypercubes

## Original statement

    Let $n\ge 3$ be odd and let $E\subseteq\mathbb{R}$ have $2^n$ distinct elements. Put $a=\min E$. For $b=(b_0,\ldots,b_n)\in\mathbb{R}^{n+1}$ define
    $$
    C(b)=\left\{\sum_{i\in S} b_i : S\subseteq\{1,\ldots,n\},\ |S|\text{ is even}\right\},
    \qquad b_0+C(b)=\{b_0+x:x\in C(b)\}.
    $$
    A tuple $b$ realizes $E$ if $E=a+\bigl(C(b)\cup(b_0+C(b))\bigr)$, where adding $a$ translates every element of the union.
    
    For every such $n$ and $E$, if two tuples $b$ and $c$ both realize $E$, must there be a permutation $\pi$ of $\{0,\ldots,n\}$ such that $b_i=c_{\pi(i)}$ for every $i$?

## Source or original work

    Manjul Bhargava, The existence and uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect magic squares, cubes, and hypercubes, version one of the arXiv preprint, 2026. Section Six, subsection Two, page twenty-nine, the reference to Lemma Seventeen in the third and final question.

## Definitions and assumptions

    The real entry set has cardinality $2^n$, and both representations use its least entry as the common additive offset. The sum over the empty subset is $0$. The permutation compares the entire parameter list, including the index $0$.
