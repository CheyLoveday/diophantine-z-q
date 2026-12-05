# Lemma 8.8: central specialization keeps the same class

Assume, for the ordinary compact central Kummer complex $C_K$ of the twist $E^{(h)}$ over $K$ with finitely
generated cohomology:

- its cohomology shape: rank one in degrees one and two, torsion in degree three, nothing elsewhere
  (a hypothesis of the theorem; the shape is derived separately from statements of Milne and other
  inputs, among them a Kummer coefficient comparison, Selmer corank one over $K$ and the integral
  self-duality below);
- its integral self-duality, a homotopy equivalence of the retained free model with its shifted dual;
  it is derived separately from statements of Milne and Nekovář (PRINT and GLUE), which are not inputs
  of the reduction of Theorem 5.3;
- point data: the fixed multiplier $L\ne0$, the point $P$, a free generator of the
  rank-one lattice with $P\equiv n_P\cdot{\rm gen}$ modulo torsion, $n_P\ne0$ and $v_2n_P=j$, the Kummer map carrying
  the generator to a generator of the free line of $H^1(C_K)$ (GLUE: the Kummer sequence with finite Ш),
  and an involutive conjugate-dual transport $c_K$. In the cited theorems $\kappa$ is any additive map
  carrying the generator to a generator of the free line.

For $m\ne0$, let $z_0$ be a cycle of class $\kappa(LmP)$ and $\lambda_0$ the image under the duality of a
cycle of class $c_K(\kappa(LmP))$. Then the class and functional coefficients of $z_0$ and $\lambda_0$ in
the retained free lines both have valuation $j+v_2L+v_2m$.

In the manuscript $z_0=i(LmP)$ and $(\lambda_z)_0(ix)=\operatorname{PD}_K(x,c_K(LmP))$ are proved from the
retained class and paired functional by derived base change and (4.5). In Lean they are the definitions
of the central class and functional; only the valuation consequence is proved.
The first clause of the lemma, (4.5) for the finite classes, is [(4.5)](equation-4-5-retained-boundary.md),
stated there only at the base.

**Proof sketch.** The class coefficient of $z_0$ is $Ln_Pm$ times a unit, since $\kappa$ carries the
generator to a free-line generator, so its valuation is $v_2L+j+v_2m$. The duality equivalence identifies
the degree-two free line with the dual of the degree-one free line, and $c_K$ is an involutive
automorphism of a rank-one lattice, so it acts by $\pm1$ and the functional coefficient has the same
valuation.

## Lean

The cohomology shape is `CalibrationCohomologyShape`, a hypothesis to which its docstring gives no
kind; `calibrationShape_of_arithmetic` derives it. The self-duality is `IntegralCentralKummerDuality`,
which `bookDuality` derives from `CalibrationBookProps`. The point data are `RetainedPointData`, whose
field `RetainedPointData.hκ` is the generator condition on $\kappa$. The genuine Kummer map is
`centralKummer`, with the point data `CentralPointData`. The reduction of Theorem 5.3 does not use this
theorem: the valuations of the class and functional are part of the triangular Kummer model assumed in
[Proposition 8.9](proposition-8-9-central-calibration.md).

## Depends on

- [Section 8: actual classes, local conditions and central comparison](README.md)

## Sources

- [Section 8](../../../sources/manuscript.md#section-8)
