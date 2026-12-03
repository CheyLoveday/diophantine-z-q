# Sources of this directory

This directory proves one statement,

```lean
theorem ZInQ.Contrib.HeckeCM.analyticRankOne_curve_five :
    ZInQ.Manuscript.AnalyticRankOne (⟨0, 0, 0, -25, 0⟩ : WeierstrassCurve ℚ)
```

(`Witness.lean`): the L-series of `C_5 : y² = x³ − 25x` vanishes to order exactly one at `s = 1`.
`C_5` is not one of the curves `E_ℓ` of the manuscript; the theorem is an instance of the predicate
`AnalyticRankOne`, not a step of the proof.

## Origin

The files come from [`patunz/hecke-cm`](https://github.com/patunz/hecke-cm), commit
`cb80791140655e7697d0e500a5a381fe3c416519`, Apache License 2.0 (reproduced in [`LICENSE`](LICENSE)).
No Lake dependency is added. The files that depend on `anthropics/fermats-last-theorem` in that
repository are not used here.

| File | Status |
|---|---|
| `ThetaKernel.lean` | new: the Fricke relation of the theta series from the kernels of `ZInQKernel/Contrib/HeckeFE/Basic.lean` |
| `ThetaCurve.lean` | rewritten: the theta relation for `C_5` now comes from `ThetaKernel.lean`, `deuringCd_of_gaussPointCount` and `cdFourier_of_oddGauss`, instead of the functional equation and a growth bound in vertical strips |
| `AnalyticRankFive.lean` | `hasDerivAt_curve_five` reproved without an entire completed L-function; the other declarations unchanged |
| `ThetaDerivative.lean` | one hypothesis of `hasDerivAt_of_thetaSeries_inversion` weakened (`Λ` differentiable on `Re s > 0` instead of entire); import reduced to `ThetaSeries` |
| `CurveModel.lean` | the `UIntegral` section removed, since Mathlib `v4.35.0` has it (`port-435/heckecm-435.patch` of the source repository); `WeierstrassCurve.Affine.variableChange_equation` and `WeierstrassCurve.integralModel_eq_of_baseChange_eq` removed and imported from `ZInQKernel/Contrib/TauCeti/` instead, where main already has them under the same names |
| `Witness.lean` | new: the statement above |
| the other 26 files | unchanged, except for the module paths of their imports and the two file names in their licence headers |

## Third-party code

Three files contain code copied, with modifications, from Tau Ceti
([`TauCetiProject/TauCeti`](https://github.com/TauCetiProject/TauCeti), commit `b608709b`, Apache
License 2.0). Their original copyright notices are reproduced at the top of the files:
"Copyright (c) 2026 The Tau Ceti contributors. All rights reserved. Released under Apache 2.0
license as described in the file LICENSE. Authors: The Tau Ceti contributors".

| File | Origin in Tau Ceti | What |
|---|---|---|
| `CurveModel.lean` | `TauCeti/AlgebraicGeometry/EllipticCurve/`: `PointCount.lean`, `IntegralModel.lean`, `MinimalModel/Basic.lean`, `CurveX3SubX.lean` | the whole file |
| `JacobiQuartic.lean` | `TauCeti/NumberTheory/JacobiSum/Quartic.lean`, `NumberTheory/NumberField/Cyclotomic/Four/Basic.lean`, `NumberTheory/MulChar/Basic.lean` | the three main theorems and their helper lemmas |
| `CurveLSeries.lean` | `TauCeti/AlgebraicGeometry/EllipticCurve/LFunction/Basic.lean` | `isMultiplicative_localEulerFactor` and `isMultiplicative_LFunction` |

`CurveModel.lean` also carries the notice of the Mathlib file
`Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean` ("Copyright (c) 2025 Bryan Wang"), from
which its `UIntegral` section was copied in the source repository; that section is removed here.

Changes made to the Tau Ceti originals in the source repository: ported to Lean 4.33.1, module-system
keywords removed, names adapted where Mathlib changed, several files merged into one, and the curve
placed in the namespace `CMPoints.CurveX3SubX`. Tau Ceti ships no `NOTICE` file (checked on
2026-11-23).
