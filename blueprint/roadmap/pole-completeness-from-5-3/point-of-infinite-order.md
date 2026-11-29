---
article_id: af_59a0d9aa56e9c860c15210a1
declaration: theorem
origin: bridged
statement: formalized
proof: formalized
lean: ZInQ.Manuscript.PoleS12.HRankV1.hRankV1Target_of_rows, ZInQ.Manuscript.PoleS12.HRankV1.HRankV1Target
---

# A point of infinite order from analytic rank one

Let $\ell$ be a positive squarefree integer with $\ell\equiv11\pmod{12}$, and write
$E_\ell:y^2=x(x-\ell)(x+3\ell)$. If $L(E_\ell,s)$ vanishes to order exactly $1$ at $s=1$, then
$E_\ell(\mathbb Q)$ has a point of infinite order.

This is the part of the manuscript's Lemma 5.5 that the derivation of Theorem 5.2 uses. It is proved from
[the seven printed inputs](printed-rank-inputs.md),
[Serre's Frobenius polynomial at primes of good reduction](serre-trace-from-tate.md), which is proved from
one of them, and [Carayol's theorem on the conductor](../height-decomposition/modular-galois/carayol-conductor.md), one
of the open statements of the height decomposition.

**Proof sketch.** Modularity gives a newform $g$ of weight $2$ and trivial character whose coefficients
$a_p(g)$ agree with $a_p(E_\ell)$ outside a finite set of primes. At each prime $p$, Carayol's theorem for
$g$, the Tate module of $E_\ell$ and Darmon–Diamond–Taylor's Theorem 3.1 give conjugate $\ell'$-adic
representations for an auxiliary prime $\ell'\ne p$, and the reduction type of $E_\ell$ at $p$ (computed
and proved) fixes the level of $g$ and $a_p(g)$ there:
- at $p\nmid6\ell$ (good reduction), Serre's Frobenius polynomial and Tate's point counts make $p$ prime to
  the level and give $a_p(g)=a_p(E_\ell)$;
- at $p=2$ and $p\mid\ell$ (additive reduction), Serre's §5.6 a) and Theorem 3.1(e) force $p^2$ to divide
  the level, and Atkin–Lehner gives $a_p(g)=0=a_p(E_\ell)$;
- at $p=3$ (split multiplicative reduction), Proposition 2.12(a) and Theorem 3.1(e) give exponent $1$
  and $a_3(g)=1=a_3(E_\ell)$.

So the coefficients agree at every prime, hence for every $n\ge1$ by Atkin–Lehner and the Euler product
of $L(E_\ell,s)$, and Gross–Zagier at the level of $g$ gives the point.

## Depends on

- [The seven printed inputs for a point of infinite order](printed-rank-inputs.md)
- [Serre's Frobenius polynomial at primes of good reduction, from Tate's theorem](serre-trace-from-tate.md)
- [Carayol's theorem on the conductor](../height-decomposition/modular-galois/carayol-conductor.md)

## Sources

- [Lemma 5.5](../../sources/manuscript.md#lemma-55)
