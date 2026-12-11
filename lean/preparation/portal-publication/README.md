# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Multiple orbits of odd-dimensional face-magic hypercubes with prescribed entries

## Original statement

    For which sets of entries \(E\) are there at least two orbits of face-magic hypercubes under \(W(B_n)\)? Establish the following criterion in terms of the entries.
    
    Write \([n]=\{1,\ldots,n\}\). A labeling \(f\) assigns one entry to each subset of \([n]\), with every element of \(E\) used exactly once. It is face-magic if there is a common sum \(C\in R\) such that every \(S\subseteq[n]\) and every pair of distinct \(i,j\in[n]\setminus S\) satisfy
    \[
    f(S)+f(S\cup\{i\})+f(S\cup\{j\})+f(S\cup\{i,j\})=C.
    \]
    The group \(W(B_n)\) acts by permuting the coordinates and independently flipping them. Thus \(f\) and \(g\) belong to the same orbit exactly when \(g(S)=f(T\mathbin{\triangle}\sigma(S))\) for every \(S\subseteq[n]\), for some \(T\subseteq[n]\) and permutation \(\sigma\) of \([n]\). Here \(\triangle\) denotes symmetric difference.
    
    Fix any \(a\in E\). For \(n\)-element subsets \(B\subseteq E\setminus\{a\}\), take candidate constants \(C=a+u+v+d\) with distinct \(u,v\in B\) and \(d\in E\). Keep a pair \((B,C)\) exactly when
    \[
    E=\left\{(-1)^{|U|}\left((1-|U|)a-\sum_{b\in U} b+
      \left\lfloor\frac{|U|}{2}\right\rfloor C\right)\ \middle|\ U\subseteq B\right\}.
    \]
    Integer coefficients act by repeated addition and negation. Prove that \(E\) admits at least two \(W(B_n)\)-orbits if and only if \(n\ge 3\) and, for every \(a\in E\), the test keeps at least two distinct pairs \((B,C)\).

## Source or original work

    Manjul Bhargava, The existence and uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect magic squares, cubes, and hypercubes, arXiv preprint 2609.26762, version one (2026). Section Six, subsection Two, printed page twenty-nine, the final sentence of the second item in the closing list of questions.

## Definitions and assumptions

    Let \(R\) be any unital ring, let \(n\) be a positive odd integer, and let \(E\subseteq R\) be a finite set with \(|E|=2^n\).
