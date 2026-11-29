---
article_id: af_3ff1aab671ea18a5f43ec95a
declaration: def
origin: cited
statement: formalized
lean: HDec.HSyn.OpenResearchLeaves89.moduliMapHolomorphic
---

# The moduli map of the level-three Shimura curve is holomorphic

Let $Y$ be a proper smooth curve over $\mathbb Q$ whose points with values in every field
$K\supseteq\mathbb Q$ are in bijection, compatibly with extension of fields, with the isomorphism
classes of abelian surfaces over $K$ with an action of $\mathcal O$ and a full level-$3$ structure,
carrying a universal family through which every such family over a proper smooth curve over
$\mathbb Q$ is classified. For $(z,g)\in\mathbb H^\pm\times(B\otimes\mathbb A_f)^\times$ let
$\Psi(z,g)\in Y(\mathbb C)$ be the point of the level-$3$ QM surface of $[z,g]$. Then for every $g$
the map $\tau\mapsto\Psi(\tau,g)$ from the upper half-plane to $Y(\mathbb C)$ is holomorphic: the
preimage of every Zariski open set is open, and every regular function on such a set pulls back to a
holomorphic function on its preimage.

It is not printed in this form but follows from published theorems; reaching it from the print takes
further theorems, which are not proved here. It is what the proof of the canonical model takes from
two statements that it no longer uses separately: Boutot and Carayol's 1.4, that the level-$3$
moduli problem is representable over $\mathbb Q$ by a proper smooth curve, and the family of QM
surfaces over the complex Shimura curve, with a holomorphic uniformization, that Milne constructs in
his existence proof for canonical models (his Theorem 14.8, which is Deligne's Rappel (4.4.3) in
*Théorie de Hodge II*, with Baily–Borel). The two give it in Lean: the classifying map of that
family, composed with the uniformization and with the isomorphism between two fine moduli curves, is
the moduli map. It is not printed as such. Milne's Corvallis paper proves the pointwise description:
a bijection between $B^\times\backslash(\mathbb H^\pm\times(B\otimes\mathbb A_f)^\times)/K_3$ and
the isomorphism classes, with the surface, its $\mathcal O$-action and its level structure explicit
(Lemma 1.1 and Theorem 1.2); the analytic family over the quotient is outlined there, and its
algebraicity and the comparison of the moduli scheme with the analytic quotient are asserted. The
compatibility of the algebraic model with the analytic quotient (Baily–Borel, or GAGA), the level
structure as global sections at level $3$, and the relative dimension are derived steps, not
printed. It is a hypothesis, not proved here.

## Depends on

None.

## Sources

- [Milne 14.8, Boutot–Carayol III 1.4](../../../sources/height-decomposition-locators.md#milne-148-boutotcarayol-iii-14)
