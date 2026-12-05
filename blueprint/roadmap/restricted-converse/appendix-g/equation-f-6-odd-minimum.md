# (F.6): the attained odd minimum

Let $\mathcal U$ be an ultrafilter on the stages $\theta\in\mathbb N$, with precisions $M_\theta$, odd
coefficients $a_{M_\theta}(D)$ and an admissible set at each stage. Assume:

- (F.5) at every stage, with one constant $C_{\rm coarse}$;
- a fixed visible witness (ELLIOT, with PRINT Bump–Friedberg–Hoffstein, Cai–Shu–Tian and Serre, and
  GLUE Chebotarev): an index $D_w$ and an integer $c$ such that, for $\mathcal U$-many $\theta$, $D_w$
  is admissible and $v_2a_{M_\theta}(D_w)=c<M_\theta$.

Then the depth set of [the overview](README.md) has a least element $\delta_o$, and for every $W$, for
$\mathcal U$-many $\theta$,
$$v_2a_{M_\theta}(D)\ge\omega(D)+\delta_o\quad\text{for every visible admissible }D\text{ with }
\omega(D)\le W.\tag{F.6}$$

(F.6) follows from (F.5) at any least element of the depth set. Over the interface data of
[the remaining hypotheses](../remaining-hypotheses.md), the depth set has a least element, from (3.3)
and (3.4) at the companions, (3.5), (O.8), the GLUE that admissible theta parameters are prepared, and
the fixed witness. The manuscript has the witness at every stage with $M_\theta>c$,
from (3.7), (O.2) and (O.7); the Lean statement needs it only on a set in $\mathcal U$, and does not use
$M_\theta\to\infty$.

In the reduction of Theorem 5.3 the odd minimum $\delta_o$ is the least element given over the
interface data, which applies this theorem. In the proof of (3.9), (F.6) at $\delta_o$ is derived from
(F.5) at the least element, as in the previous paragraph; that proof also applies
[Proposition G.7](proposition-g-7-final-stage.md) and [(F.5)](equation-f-5-coarse-bound.md).

**Proof sketch.** On a visible coefficient (F.5) gives $v_2a_{M_\theta}(D)-\omega(D)\ge-C_{\rm coarse}$,
so the depth set is bounded below, and the witness puts $c-\omega(D_w)$ in it; so it has a least element
$\delta_o$. If (F.6) failed for some $W$, choose a violating $D_\theta$ at $\mathcal U$-many stages. Its
depth is one of the finitely many integers from $-C_{\rm coarse}$ to $\delta_o-1$, so one of them occurs
on a set in $\mathcal U$ and lies in the depth set, below $\delta_o$.

## Lean

The fixed witness is the hypothesis `WitnessLeaf`. In the reduction, the proof of (3.9) is
`finalFamilyField_proof`, which applies `finalFamily39_proof` and `coarseF5_proof`.

## Depends on

- [Appendix G: visible coefficients and the odd minimum](README.md)
- [(F.5): the coarse lower bound on the odd coefficients](equation-f-5-coarse-bound.md)
- [The remaining hypotheses](../remaining-hypotheses.md)

## Sources

- [Appendix G](../../../sources/manuscript.md#appendix-g)
