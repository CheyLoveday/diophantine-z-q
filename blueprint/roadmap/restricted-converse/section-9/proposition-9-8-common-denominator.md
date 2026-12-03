# Proposition 9.8: a common denominator for the corrected coordinate

Assume:

- height-one regularity, $\widetilde u_x\in\Lambda[1/2]$ at every address of every final family,
  which the reduction of Theorem 5.3 proves using the common coordinate
  [(4.7)](../section-8/equation-4-7-unused-prime-comparison.md) of [Lemma
  8.10](../section-8/lemma-8-10-common-coordinate.md);
- the clearing inputs: a number field $K$ and constants fixed before the family, and at every final
  family an identification of the remaining complex with the full-condition triangle (5.6) (ELLIOT for
  the cancellation core: the lifted family model with the new local blocks, $B_0=\operatorname{diag}(A_q)$,
  $T_0=0$, the central Smith form and the counts of (5.7); GLUE for the Galois comparisons), the actual
  cycle, closed functional and correction $\eta$ over $\mathscr O[G]$ (data), and the coordinate
  identification (ELLIOT): where $\Delta_x\ne0$, $\widetilde u_x$ is $\eta_x$ times the
  determinant coordinate of the cycle and functional in the complex before cancellation.

Then there are $c_{\det}$ and $d_K$ such that for every precision $M$ and every final family of
[(3.9)](../section-7/proposition-7-17-final-family.md) there are $f$ and $d$, given by their
group-basis Laurent coefficients, and $c\le c_{\det}$ with:

- the coefficients of $f$ tending to zero at $-\infty$, so that $f\in\mathscr O[G]$ (no such condition
  is asked of $d$);
- $f_x\widetilde u_x=d_x$ at every sign character $x$, as a convergent convolution of coefficients;
- $f_0\in\Lambda$, $f_0(0)\ne0$ and $v_2f_0(0)=c$;
- $2^M$ divides $[t^i]f_x$ for every $x$ and every $i<-L_T(M)$, where $L_T(M)=16(d_K+5)M$.

The last two clauses are the manuscript's two clearing bounds: with $f_0=2^a\Delta_0^4\in\Lambda$ the
augmentation of $f$,
$$c=v_2f_0(0)\le c_{\det}:=a+4(h_K+2c_E+2t_K),\qquad L_T(M)=16(d_K+5)M,\tag{5.9}$$
where the second means that, modulo $2^M$, no $f_x$ has Laurent terms below degree $-L_T(M)$, uniformly in
the sign character $x$. The conclusion of the theorem states both bounds.

The manuscript fixes $f=2^a\Delta^4$ and $d=\eta\Delta Q$ once, with $c_{\det}=a+4(h_K+2c_E+2t_K)$, and bounds
their poles for every $M$; the Lean statement chooses the data for each $M$, leaves $c_{\det}$ existential
and omits the formula $\widetilde u_x=2^{-a}\eta_xQ_x/\Delta_x^3$. In the reduction the paired-functional
exponent is $a=0$. The field $K$ of the hypothesis is existential, and $d_K$, $h_K$, $c_E$ and $t_K$
are free numbers tied only by the counts of the identification; so $c_{\det}$ and $L_T(M)$ are not the
manuscript's constants built from $\dim_{\mathbb F_2}\mathrm{Sel}_2(E/K)$, the torsion lengths of $C_K$
and the constant of the moving character.

Lean proves the two bounds of (5.9) separately, for the central Smith data of the remaining old
complex: blocks $A_i$ whose augmentations over $\Lambda$ have constant terms the diagonal matrices of the
nonzero Smith entries, $\Delta=\prod_i\det A_i$ and $f=2^a\Delta^4$. One lemma gives $f_0(0)\ne0$, the
exact value $v_2f_0(0)=a+4h_1$, with $h_1$ the sum of the valuations of the Smith entries, and, from the
torsion count $h_1\le h_K+2c_E+2t_K$ of [(5.7)](equation-5-7-fixed-field-budget.md), the first bound.
Another gives the pole bound at one sign character, for any ring with pole data, from the disk count
$m\le d_K+5$ of (5.7) and the pole bound $4M$ modulo $2^M$ on the sign-evaluated entries of every block,
from [(5.8)](equation-5-8-inverse-blocks.md). The proof of this proposition uses both, with
$a=0$.

The reduction of Theorem 5.3 takes this statement from the theorem.

**Proof sketch.** From the identification the Lean proof derives the Smith model, the entry poles from
[(5.8)](equation-5-8-inverse-blocks.md) and the counts $m\le d_K+5$ and $h_1\le h_K+2c_E+2t_K$ of
[(5.7)](equation-5-7-fixed-field-budget.md). Cancelling the new local blocks and the Smith blocks
expresses $\widetilde u_x$ through $\Delta_x$ wherever $\Delta_x\ne0$; with $f=\Delta^4$ and $d=\eta\Delta Q$
the identity $f_x\widetilde u_x=d_x$ then holds at every character, also where $\Delta_x=0$. For (5.9): the
constant term of $\Delta_0$ is the product of the Smith entries, so $v_2f_0(0)=a+4h_1$; and $f$ is a
polynomial of degree $4m$ in the entries of the blocks, each of pole at most $4M$ modulo $2^M$ at a sign
character, so a product of $4m$ of them has pole at most $16mM$, and $m\le d_K+5$.

## Lean

Height-one regularity is the hypothesis `HeightOneTarget`. The clearing inputs are
`ClearingInputsG3Q2`, with the coordinate identification `OrigCoordLink3`. The proof uses the two
bounds of (5.9) through `fixed_field_clearing`.

## Depends on

- [The remaining hypotheses](../remaining-hypotheses.md)
- [Proposition 7.17: one family for the two coefficient tests (3.9)](../section-7/proposition-7-17-final-family.md)

## Proof depends on

- [(5.7): the fixed-field budget](equation-5-7-fixed-field-budget.md)
- [(5.8): the inverse new local blocks](equation-5-8-inverse-blocks.md)

## Sources

- [Section 9](../../../sources/manuscript.md#section-9)
