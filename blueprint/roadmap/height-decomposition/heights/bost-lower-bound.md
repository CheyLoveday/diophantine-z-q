---
article_id: af_c8b49eabbe55128e11c3f65c
declaration: def
origin: cited
statement: formalized
lean: HDec.HSyn.OpenResearchLeaves89.gaudronRemondDuke163Bost
---

# The lower bound for the Faltings height

The *lower bound statement* is the following assertion. Let $A$ be an abelian variety of dimension
$g\ge1$ over a number field $K$. Then every height $h_F(A)$ of a semi-abelian model of $A$, in
Faltings' normalization, satisfies $h_F(A)\ge-\tfrac32\,g$. Here such a height is a real number of
the form
$$h_F(A)=\frac1{[L:\mathbb Q]}\Bigl(\log\#\bigl(\omega/\mathcal O_L\eta\bigr)-\frac12\sum_{\tau:L\to\mathbb C}\log\|\eta\|_\tau^2\Bigr),$$
where $L\supseteq K$ is a number field, $\mathcal A$ is a semi-abelian model of $A_L$ over
$\mathcal O_L$ (a smooth separated group scheme of finite type over $\mathcal O_L$, with an
isomorphism of group schemes from its generic fibre to $A_L$, whose fibre at every maximal ideal is
connected and an extension of an abelian variety by a torus, over the residue field and over its
algebraic closure), $\omega$ is the lattice of invariant differentials of top degree on $\mathcal A$
along its zero section, $\eta\in\omega$ is nonzero with $\omega/\mathcal O_L\eta$ finite, and
$\|\eta\|_\tau^2=2^{-g}\int_{A_\tau(\mathbb C)}|\eta\wedge\overline\eta|$, integrated over the
complex manifold $A_\tau(\mathbb C)$.

It is a published statement: the printed theorem, or a direct instance of it that needs no argument.
Gaudron and Rémond state this inequality in the proof of the main theorems of *Polarisations et
isogénies* (p. 2101), for the abelian variety of their introduction, any abelian variety of
dimension $g\ge1$ over a number field (p. 2058), and attribute it to Bost; they use it again on pp.
2098 and 2102, and on p. 2098 they cite for it Corollaire 8.4 of their *Théorème des périodes et
degrés minimaux d'isogénies*. That corollary states $h(A)\ge-\frac g2\log(2\pi)$ for their height
$h=h_F+\frac g2\log\pi$ of a semi-abelian model, that is $h_F(A)\ge-\frac g2\log(2\pi^2)$, and
$\frac12\log(2\pi^2)<\frac32$, a weakening they make on p. 352. The statement is thus printed, and
its proof is in the cited corollary, which Gaudron and Rémond prove in the appendix of that paper
from their Théorème 8.1, Bost's theorem, of which they give the first published proof. Its proof
states one choice of theta coordinates too strongly; the repair, by a two-torsion translation, is a
reader's and is not printed. The bound is now read instead from Corollary (1.7) of de Jong and
Shokrieh (*Faltings height and Néron–Tate height of a theta divisor*, Compositio Math. 158 (2022),
p. 4), for principally polarized abelian varieties, applied to the principally polarized
$Z(A)=A^4\times\hat A^4$ through Bost's reduction (Sém. Bourbaki exp. 795, p. 155, with (2.7) and
Raynaud's Corollaire 2.1.3), the height of a semi-abelian model being independent of the model (p.
351 of the cited paper); so the appendix proof of the corollary, with its choice of theta
coordinates, is no longer used. The case $g=0$, which the print leaves out, is proved here (the
height is then $0$), so the statement is equivalent to the bound for every $g$, the form the proof
uses. They print no formula for the normalized Arakelov degree, and the standard one is used here.
The model is not required to be commutative; that it is, is proved in Lean, and so are the passage
from stalks to global sections, one identity of wedges in the Hodge line, and the identification of
the stalk formula and the global sections used here with those of the sheaf of relative
differentials. With the constructibility statement of EGA IV (9.7.7), the statement implies the same
bound for the stable Faltings heights of this section, built from Néron models, and this implication
is proved in Lean; the converse is not proved here. It is a hypothesis, not proved here.

## Depends on

None.

## Sources

- [Gaudron-Remond lower bound](../../../sources/height-decomposition-locators.md#gaudron-remond-lower-bound)
