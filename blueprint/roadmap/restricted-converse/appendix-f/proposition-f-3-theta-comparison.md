# Proposition F.3: the unaveraged theta comparison (O.7)

Fix a stage of precision $M$ with detecting prime $\ell_0$, the coefficient ring $\mathcal O$,
$m=|h_*|$, $\omega=\omega(N)$, and a positive squarefree $D$ in the odd filter with $(D/\ell_0)=1$, so
that $\ell_0$ is inert in $F=\mathbb Q(\sqrt{Dh_*})$; this is the manuscript's setting, and in Lean $m$
and $D$ are arbitrary integers. Let a finite model of (O.4) be given (the
model of the reduction's theta side, not the finite model of
[Proposition F.2](proposition-f-2-odd-theta-form.md)), over the quaternion algebra
$(a,b)_{\mathbb Q}$ with arbitrary rational $a,b$, so that nothing forces it to be definite or
ramified at $\ell_0$: a finite set $X$ of classes $z$ (GLUE), unit groups $R_z^\times$ of order
dividing $c_0$ (GLUE), weights $f(z^{-1}xz)$ invariant under $R_z^\times$ (ELLIOT), the values
$\chi_{h_*}(\mathrm{Nrd}\,z)$, well defined on $X$ (ELLIOT), integers $P(z)$, arbitrary and linked to
$\lambda_M$ only by the reduction identity below, and weights of finite support on each norm sphere
(ELLIOT and GLUE). Let $\lambda$ be an integer. Assume the comparison argument at $(M,D)$
(named inputs, not proved):

- $2^{\omega+1}$ local orientation tuples, and a parametrization of the $R_z^\times$-orbits of the
  trace-zero $x$ with $Q_B(x)=mD$ and nonzero weight, over all classes $z$, by pairs of a tuple and a
  class of $\operatorname{Pic}(\mathcal O_F)$ (ELLIOT);
- the weights along it: a phase $\zeta_0(t)$ of the tuple times the genus character
  $\chi_F([\mathfrak a])=\chi_{h_*}(\mathrm N\mathfrak a)$ (ELLIOT);
- at the reference tuple $t_0$, the reduction identity
  $\sum_{c}\chi_F(c)P(z_{t_0,c})\equiv\lambda\pmod{2^M}$ (PRINT and ELLIOT: Theorem 3.1 of Cornut and
  Jetchev, a printed result that is not one of [the cited results](../printed-results.md), with
  Elliot's argument);
- the orientation changes: after its phase, the class-group sum of each tuple is congruent to that of
  $t_0$ modulo $2^M$ (ELLIOT);
- stabilizers of order two (ELLIOT and GLUE);
- $\zeta=\zeta_0(t_0)$.

Then, with $c_0=|\mathrm{GL}_4(\mathbb F_3)|$,
$$H_M(mD)\equiv c_0\,2^{\omega(N)}\,\zeta\,\lambda\pmod{2^M\mathcal O}.\tag{O.7}$$

In the manuscript $\lambda$ is $\lambda_M(\overline{LP_D})$, with $P_D$ the point
[(O.1)](equation-o-1-genus-point.md), and $\zeta$ is a $2$-power root of unity in the field of the
characters at the primes of $N$; the Lean phase is the reference tuple's, with no condition, and the
theta side of the reduction asks only that it be a unit. The condition $(D/\ell_0)=1$ is not a
hypothesis; it enters through the orbit parametrization.

In the reduction of Theorem 5.3, at every admissible $(\theta,D)$, $\lambda$ is the integer lift
of $\lambda_{M_\theta}(\overline{LP_D})$ and (O.7) is this theorem; with the phase removed by
the theta side's integer representative it is [(3.8)](../section-7/equation-3-8-theta-coefficients.md).
The theta side's models are identified with the finite model of Proposition F.2 only through a lifting
relation, which the reduction does not use. In the reduction (O.6) and (O.7) therefore concern
unrelated models.

**Proof sketch.** Group the sum over $x$ at each class into $R_z^\times$-orbits: with stabilizers of
order two each orbit carries the integer $c_0/2$. Reindex the orbits by tuples and classes and insert
the weights. The reference tuple's class-group sum is $\lambda$ modulo $2^M$ by the reduction identity,
and each other tuple's sum, after its phase, is congruent to it. The $2^{\omega+1}$ tuples, each worth
$c_0/2$, give $c_0\,2^{\omega(N)}$; no class number is divided out.

## Lean

The finite model here is `Visibility.ThetaStage`, not the `AppF.ThetaStage` of Proposition F.2. In the
reduction, $\lambda$ is the integer lift `lamOf`, and the phase-removed form (3.8) is
`thetaComparison_of_core`. The lifting relation between the two models is `ThetaCoeff.Lift`
(`Lift.H_reduce`).

## Depends on

- [(O.1): the conductor-one point](equation-o-1-genus-point.md)
- [Proposition F.2: the odd theta form, with (O.4)](proposition-f-2-odd-theta-form.md)

## Sources

- [Appendix F](../../../sources/manuscript.md#appendix-f)
