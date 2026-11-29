---
article_id: af_095c27de41c3a3a60de425ba
declaration: def
origin: cited
statement: formalized
lean: HDec.HSyn.OpenResearchLeaves89.afConradThm514
---

# Frobenius on the Tate module of Shimura's abelian variety

The *Frobenius statement on $A_f$* is the following assertion. Let $f\in S_2(\Gamma_1(N))$ be a
newform with character $\chi$, $N\ge2$; let $X$, $P_0$ and $J$ be as in the
[introduction](README.md), $T_p$ ($p$ prime) and $\langle d\rangle$ ($d\in(\mathbb Z/N)^\times$)
Hecke operators on $J$ in the sense there, and $I_f$ the set of endomorphisms
$h(T_p,\langle d\rangle)$ of $J$, for $h$ a polynomial with integer coefficients in noncommuting
variables, one for each prime $p$ and each $d$, such that $h(a_p(f),\chi(d))=0$; a homomorphism
$\phi$ from $J$ *kills $I_fJ$* when $\phi\circ u=0$ for every $u\in I_f$. Let $A$ be an abelian
variety over $\mathbb Q$ with a surjective homomorphism $\pi:J\to A$ that kills $I_fJ$ and through
which every homomorphism from $J$ to an abelian variety killing $I_fJ$ factors uniquely, and let
$\theta:K_f\to\operatorname{End}^0(A)$ be a ring homomorphism such that, for every prime $p$,
$\theta(a_p(f))$ is an endomorphism $e$ of $A$ with $\pi\circ T_p=e\circ\pi$, and, for every $d$,
$\chi(d)$ lies in $K_f$ and $\theta(\chi(d))$ is an endomorphism $e$ of $A$ with
$\pi\circ\langle d\rangle=e\circ\pi$. Suppose that $K_f$ is a number field, and let $\ell$ be a
prime and $V_\ell(A)$ the rational Tate module of $A$, a module over
$\mathbb Q_\ell\otimes_{\mathbb Q}K_f$ through $\theta$. Then $V_\ell(A)$ is free of rank $2$ over
$\mathbb Q_\ell\otimes_{\mathbb Q}K_f$, and for every prime $p\nmid N\ell$, $\chi(p)$ lies in $K_f$
and every arithmetic Frobenius at $p$ acts on $V_\ell(A)$ with characteristic polynomial
$X^2-(1\otimes a_p(f))X+1\otimes p\,\chi(p)$ over $\mathbb Q_\ell\otimes_{\mathbb Q}K_f$.

It is a published statement: the printed theorem, or a direct instance of it that needs no argument.
Its reading against the print or its review is not complete, and until both are the project's strict
count does not count it as published. It is Theorem 5.14 (Shimura) of Conrad's appendix to Ribet and
Stein's lectures, without its first clause $\dim A_f=[K_f:\mathbb Q]$, asked of every
$(A,\pi,\theta)$ with these properties of $A_f$. That $K_f$ is a number field is an input, which
Conrad asserts, and his standing $N\ge5$ is no restriction, since $S_2(\Gamma_1(N))=0$ for $N<5$.
Through the decomposition of $\mathbb Q_\ell\otimes_{\mathbb Q}K_f$ over the places of $K_f$ above
$\ell$ and Mumford's theorem on torsion points, both proved here, the statement is equivalent to the
form at each place $\lambda$ that the proof uses. That $(A,\pi)$ is unique up to unique isomorphism,
and $\theta$ determined by it, is proved here; that the operators given in the sense of the
introduction are Conrad's $(T_p)_*$ and $\langle d\rangle_*$ was checked by the readers on lattices,
not proved here. Conrad omits the proofs of several compatibilities (his Theorem 5.1, and
verifications he refers to his [18, Ch. 3]). The theorem was read in the authors' revised version of
2010 and checked against their version of April 2003, which agree; its number in the 2001 print is
confirmed only by these two versions. It is a hypothesis, not proved here.

## Depends on

None.

## Sources

- [Conrad 5.14 on Af](../../../sources/height-decomposition-locators.md#conrad-514-on-af)
