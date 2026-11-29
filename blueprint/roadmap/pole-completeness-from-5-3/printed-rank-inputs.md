---
article_id: af_dfd9a46f8c8fe67e38176f9b
declaration: def
origin: cited
statement: formalized
lean: ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted, ZInQ.Manuscript.PoleS12.HRankTwist.GZThm73NonTorsionAtLevel, ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a, ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a, ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae, ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3, ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec41Rem2, ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2
---

# The eight printed inputs for a point of infinite order

The point of infinite order on the curves $E_\ell:y^2=x(x-\ell)(x+3\ell)$ of analytic rank one is proved
from eight printed theorems, each stated as it is printed and taken as a hypothesis:

- **Modularity.** Breuil, Conrad, Diamond and Taylor, J. Amer. Math. Soc. 14 (2001), Theorem A, read with
  condition (2) of the Introduction: every elliptic curve over $\mathbb Q$ has the L-function of an
  eigenform of weight $2$. The Lean statement asks for some positive level, not the conductor.
- **Gross–Zagier.** Invent. Math. 84 (1986), Theorem 7.3 of Chapter I, clause 1), in the form proved in
  Chapter V for a newform of weight $2$ and any level: if $L(E,s)=L(f,s)$ and $L(E,s)$ vanishes to order
  $1$ at $s=1$, then $E(\mathbb Q)$ has a point of infinite order.
- **Multiplicative reduction.** Darmon, Diamond and Taylor, *Fermat's Last Theorem* (2007 revision),
  Proposition 2.12(a): the shape of the $\ell$-adic representation at a prime of multiplicative
  reduction, and its conductor exponent $1$ there.
- **Potentially good reduction.** Serre, Invent. Math. 15 (1972), §5.6 a): at a prime of additive
  reduction with integral $j$, inertia acts on the torsion through a nontrivial finite quotient, faithfully
  on $E_n$ for $n\ge3$.
- **Representations of newforms.** Darmon, Diamond and Taylor, Theorem 3.1(a) and (e): the $\ell$-adic
  representation of a newform of weight $2$ is unramified at $p\nmid N\ell$ with the characteristic
  polynomial of Frobenius given by $a_p$, and has the stated local form at $p\parallel N$.
- **Atkin–Lehner.** Math. Ann. 185 (1970), Theorem 3: the eigenvalues of a newform on $\Gamma_0(m)$ under
  $T_p$, $U_q$ and $W_q$, and the coefficient $a(q)$ at the primes dividing the level.
- **Frobenius traces.** Serre, Invent. Math. 15 (1972), §4.1, Remarques 2): at a prime of good reduction
  the $\ell$-adic representation is unramified and the characteristic polynomial of Frobenius is
  $1-\mathrm{Tr}(F_v)T+Nv\,T^2$.
- **Point counts.** Tate, Invent. Math. 23 (1974), Theorem 2 with display (28): over a finite field with
  $q$ elements, $|E(k)|=1-\mathrm{Tr}\,\pi+q$, and $\det(1-\pi X)=1-(\mathrm{Tr}\,\pi)X+qX^2$.

None is proved here. `ZInQ.OneProof.frozenTarget` takes the eight as hypotheses, outside the open
statements of the height decomposition. `docs/one-proof/OPEN.md` gives each one's reading steps and
rating.

## Depends on

None.

## Sources

- [Lemma 5.5](../../sources/manuscript.md#lemma-55)
