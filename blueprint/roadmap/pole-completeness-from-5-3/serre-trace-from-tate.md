---
article_id: af_006624138f53c4295282e261
declaration: theorem
origin: bridged
statement: formalized
proof: formalized
lean: ZInQ.SerreTate.TraceB.traceB_serre1972Sec41Rem2_of_tateThm2, ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec41Rem2
---

# Serre's Frobenius polynomial at primes of good reduction, from Tate's theorem

Let $E$ be an elliptic curve over $\mathbb Q$, given by an equation with integer coefficients
$a_1,\dots,a_6$ that is minimal at every prime. Let $p$ be a prime of good reduction, $\tilde E_p$ the
reduction of the equation modulo $p$, and $\ell\ne p$ a prime. Then:
- at every place of $\bar{\mathbb Q}$ above $p$, inertia acts trivially on the Tate module $T_\ell(E)$;
- for an arithmetic Frobenius $\sigma$ at such a place,
  $\det(1-T\rho_\ell(\sigma))=1-\mathrm{Tr}(\sigma_p\mid T_\ell(\tilde E_p))\,T+p\,T^2$, where $\sigma_p$ is
  the automorphism $x\mapsto x^p$ of an algebraic closure of $\mathbb F_p$.

This is Serre, Invent. Math. 15 (1972), §4.1, Remarques 2), over $\mathbb Q$. The
[point of infinite order](point-of-infinite-order.md) uses it at the primes of good reduction. It is
proved from Tate's Theorem 2, one of [the seven printed inputs](printed-rank-inputs.md). The proof uses
only that $\tilde E_p$ is an elliptic curve, not the minimality of the equation.

**Proof sketch.** Fix a place $v$ of $\bar{\mathbb Q}$ above $p$. Its residue field is an algebraic
closure of $\mathbb F_p$, and the integral model of $E$ at $v$ reduces to $\tilde E_p$. Reduction is
injective on $\ell^n$-torsion: a nonzero torsion point in its kernel would have a non-integral
$x$-coordinate, while that coordinate is a root of the squared division polynomial, whose leading
coefficient is a unit. Both $\ell^n$-torsion groups have $\ell^{2n}$ elements, so reduction gives a
$\mathbb Z_\ell$-linear bijection $T_\ell(E)\cong T_\ell(\tilde E_p)$. Inertia acts trivially on
reductions, hence on $T_\ell(E)$; this part does not use Tate's theorem. An arithmetic Frobenius acts on
the residue field as $x\mapsto x^p$, so the bijection carries $\rho_\ell(\sigma)$ to $\sigma_p$ acting on
$T_\ell(\tilde E_p)$. The two reversed characteristic polynomials therefore agree, and Tate's identity
$\det(1-\pi X)=1-(\mathrm{Tr}\,\pi)X+qX^2$ over $\mathbb F_p$ evaluates the right-hand side.

## Depends on

- [The seven printed inputs for a point of infinite order](printed-rank-inputs.md)

## Sources

- [Lemma 5.5](../../sources/manuscript.md#lemma-55)
