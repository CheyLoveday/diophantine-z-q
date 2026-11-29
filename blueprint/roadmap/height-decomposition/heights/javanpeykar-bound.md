---
article_id: af_9795dfc6482d108fba24362b
declaration: def
origin: cited
statement: formalized
lean: HDec.HSyn.OpenResearchLeaves89.vonKanelLemma41Print
---

# Von Känel's bound for the heights of modular Jacobians

The *von Känel statement* is the following assertion. Let $N\ge1$ be an integer, $E_j$ a fixed
Weierstrass model over $\mathbb Q(j)$ of the elliptic curve with $j$-invariant $j$, $x$ its
$x$-coordinate and $P$ a point of order $N$ of $E_j$ over an algebraic closure of $\mathbb Q(j)$. A
*model of $X_1(N)$* over $\mathbb Q$ is a proper smooth geometrically connected integral curve over
$\mathbb Q$ whose function field is isomorphic to $\mathbb Q(j)(x(P))$; a *model of $X_0(N)$* is the
same with $\mathbb Q(j)$ and the coefficients of $\prod_{0<k<N,\,kP\ne0}(T-x(kP))$ in place of
$\mathbb Q(j)(x(P))$; and a *model of $X(N)$* over a number field $K$ is such a curve over $K$ whose
function field is isomorphic to $\mathbb Q(j)(x(E_j[N]))$. Let $J$ be a Jacobian, with its
Abel–Jacobi map at a rational point, of such a model, and $h$ a stable Faltings height of $J$, in
the sense of the [introduction](README.md), with semistable reduction read on the fibres over an
algebraic closure of the residue fields. Then $h\le7\cdot10^7(N\log N)^6$ for a model of $X_0(N)$,
$h\le17\cdot10^3N^{12}$ for a model of $X_1(N)$, and $h\le17\cdot10^3N^{18}$ for a model of $X(N)$,
where $\log$ is the natural logarithm.

It is a published statement: the printed theorem, or a direct instance of it that needs no argument.
Its reading against the print or its review is not complete, and until both are the project's strict
count does not count it as published. It is Lemma 4.1 of von Känel's paper, all three bounds, with
the stable height $h_F$ of its §2.1, built from the Néron model over a field where the abelian
variety has semistable reduction, with the metric $(i/2)^g\int\alpha\wedge\overline\alpha$ and
$h_F(0)=0$. The paper takes the curves over $\overline{\mathbb Q}$ and
$J(\Gamma)=\operatorname{Pic}^0(X(\Gamma))$, and notes that the stable height makes
$h_F(\operatorname{Pic}^0(X))$ well defined; the statement takes models over $\mathbb Q$, or over a
number field for $X(N)$, characterized by their function fields, with the Albanese form of the
Jacobian, which restricts when it applies and does not strengthen it. Von Känel proves the lemma
from Javanpeykar's Theorem 1.1.1, the bound for curves with a Belyi map that this statement
replaces, and the index and genus formulas of Diamond and Shurman, through his (4.2). His proof
leaves two steps implicit: that Javanpeykar's height has the normalization of §2.1, which a reading
of Javanpeykar's definitions confirms, and the arithmetic of the step for $J_0(N)$, which is proved
in Lean from the formulas he cites. No lawful copy of the published version was found, and the only
lawful text, a 2014 preprint, numbers the lemma 5.2 and lacks those details, so the strictest count
does not count the statement as published. Javanpeykar's theorem thus implies the statement
mathematically, which is not proved here; the statement covers only the three modular families and
does not imply Javanpeykar's. The proof reads only the bound for models of $X_1(N)$: with the
existence of Néron models, Faltings' invariance of the height of a semistable Néron model under
extension of the base field and the semistable reduction theorem, it gives the bound
$13\cdot10^6N^{12}$ for the stable Faltings height of a Jacobian of positive dimension that the
proof uses, and that step is proved here. It is a hypothesis, not proved here.

## Depends on

None.

## Sources

- [von Kanel bound](../../../sources/height-decomposition-locators.md#von-kanel-bound)
