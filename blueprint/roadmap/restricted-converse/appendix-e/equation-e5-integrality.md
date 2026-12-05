# (E.5): the uniform clearing of the even scalar

Assume nothing: the Lean theorems take no named input.

Let $\Lambda=\mathbb Z_2[[t]]$, let $A=\Lambda[1/2]$ be its localization at $2$, and let $\mathscr O$ be the
completion of $\Lambda$ localized at $(2)$, realized as $\varprojlim_n(\mathbb Z/2^n)((t))$. An element of $A$
whose image in the fraction field of $\mathscr O$ lies in $\mathscr O$ lies in $\Lambda$, and conversely. Hence,
if $u\in A$ and $2^cu\in\mathscr O$, then $2^cu\in\Lambda$ with the same $c$, and coefficientwise in the group
basis of a finite group $G$,
$$A\cap\mathscr O=\Lambda,\qquad 2^{c_E}u^{\rm ev}\in\Lambda[G],\tag{E.5}$$
with no term $v_2|G|$ in the exponent.

In the manuscript the two memberships $u^{\rm ev}\in A[G]$, from (E.4a) and Fourier inversion, and
$2^{c_E}u^{\rm ev}\in\mathscr O[G]$, from the free rank-two model (E.3) and the integral wedge, come from Kato's
class; in Lean they are hypotheses. The outputs of Appendix E (see [the overview](README.md)) record
the second membership as power series over $\mathbb Z_2$: every coefficient of $2^{c_E}u_g$ lies in
$\mathbb Z_2$, which is already the membership $2^{c_E}u^{\rm ev}\in\Lambda[G]$. So the coefficientwise
clause of (E.5), that $u^{\rm ev}\in A[G]$ and $2^{c_E}u^{\rm ev}\in\mathscr O[G]$ give
$2^{c_E}u^{\rm ev}\in\Lambda[G]$, is immediate from that output and does not use
$A\cap\mathscr O=\Lambda$. The genuine theorem here is $A\cap\mathscr O=\Lambda$; it enters a further
Lean theorem, which produces that output from characterwise bounded denominators and membership in
the actual $\mathscr O$, and which the proof of Proposition 7.2 does not use.

**Proof sketch.** Write $u=g/2^e$ with $g\in\Lambda$. If $g/2^e=y\in\mathscr O$, then $g=2^ey$ reduces to zero in
$(\mathbb Z/2^e)((t))$, so $2^e$ divides every coefficient of $g$ and $u\in\Lambda$.

The Lean proof of [Proposition 7.2](../section-7/proposition-7-2-even-scalar.md) uses the coefficientwise
clause for the clearing clause of (3.2). In the Lean proof of Theorem 5.3 none of these theorems is used.

## Lean

The outputs of Appendix E are the structure `EvenFamilyOutput`, and the second membership is its
field `outer`.

## Depends on

- [Appendix E: the rings](README.md)

## Sources

- [Appendix E](../../../sources/manuscript.md#appendix-e)
