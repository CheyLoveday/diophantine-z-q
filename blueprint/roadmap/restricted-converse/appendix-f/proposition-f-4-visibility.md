# Proposition F.4: visibility and the genus index (O.8)

Let $M_\theta$ be the stage precisions, $a_\theta(D)$ the phase-removed integer coefficients,
$\lambda_\theta(D)$ integers, $j_{\rm gen}$ the genus index, $\omega=\omega(N)$ and $C$ a constant, and
call $D$ a simple zero if $\operatorname{ord}_{s=1}L(E^{(D)},s)=1$. Assume, at every stage $\theta$ and
admissible $D$ (named inputs, not proved):

- (O.7) after phase removal, as in [(3.8)](../section-7/equation-3-8-theta-coefficients.md):
  $a_\theta(D)\equiv c_0\,2^{\omega}\zeta\,\lambda_\theta(D)\pmod{2^{M_\theta}}$ for an odd $\zeta$;
- the native-index bound: if $D$ is a simple zero, $2^k\mid\lambda_\theta(D)$ for every
  $k\le\min(M_\theta,\,j_{\rm gen}(D)-C)$;
- the torsion clause: if $D$ is not a simple zero, $2^{M_\theta}\mid\lambda_\theta(D)$.

Then at every stage and admissible $D$: if $D$ is a simple zero,
$v_2a_\theta(D)\ge\min\{M_\theta,\,j_{\rm gen}(D)-C\}$; if not, $v_2a_\theta(D)\ge M_\theta$; and there
is a constant $C_{\rm det}$, independent of the stage and of $D$, such that at every stage and
admissible $D$
$$v_2a_\theta(D)<M_\theta\ \Longrightarrow\ \operatorname{ord}_{s=1}L(E^{(D)},s)=1,\quad
j_{\rm gen}(D)\le v_2a_\theta(D)+C_{\rm det}.\tag{O.8}$$

In the Lean proof of Theorem 5.3, $\lambda_\theta(D)$ is the integer lift of
$\lambda_{M_\theta}(\overline{LP_D})$ and $j_{\rm gen}(D)$ is the index valuation of $P_D$ in its native
lattice, the $\chi$-eigensubgroup of $E(H_1)$; the Kummer map is applied in that lattice, so the
index-two comparison with the rational line that the manuscript absorbs into $C_{\rm det}$ is not
needed, and $C=0$. The manuscript's torsion clause is for admissible $D$ of odd sign; in the reduction
every admissible $D$ has odd sign.

The reduction of Theorem 5.3 uses the implication (O.8). Its inputs are supplied there: the
native-index bound is proved from the fixed multiplier $L$ killing the torsion of every native lattice;
the torsion clause is proved from Cai, Shu and Tian's Theorem 1.1
among [the cited results](../printed-results.md), the Artin factorization (derived from modularity) and
the odd sign of admissible parameters; and (O.7) is [Proposition F.3](proposition-f-3-theta-comparison.md)
applied to the comparison argument.

**Proof sketch.** By (O.7), if $k\le M_\theta$ and $2^k\mid\lambda_\theta(D)$ then
$2^k\mid a_\theta(D)$. This gives the two lower bounds. If $v_2a_\theta(D)<M_\theta$, the second
excludes a non-simple zero, and taking $k=v_2a_\theta(D)+1\le M_\theta$ in the first shows
$j_{\rm gen}(D)-C<v_2a_\theta(D)+1$.

## Lean

The integer lift $\lambda_\theta(D)$ is `lamOf`. The inputs of the implication are given by
`visibilityInputs_of_oddInstance`, and the statement that $L$ kills the torsion of every native
lattice is `MultiplierKillsNativeTorsion`.

## Depends on

- [(O.1): the conductor-one point](equation-o-1-genus-point.md)
- [(3.8): the odd theta coefficients](../section-7/equation-3-8-theta-coefficients.md)
- [Proposition F.3: the unaveraged theta comparison (O.7)](proposition-f-3-theta-comparison.md)

## Sources

- [Appendix F](../../../sources/manuscript.md#appendix-f)
