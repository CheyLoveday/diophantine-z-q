import ZInQKernel.Contrib.OneProof.GenusData.Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.GenusData.Leaves`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.GenusData

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open AlgebraicGeometry CategoryTheory MonObj PkgI3
open scoped Classical
/-- **The printed leaves of the genus instance** (each field with its printed form and locator;
the kinds are those of the statements' own docstrings):

* `P`: the blueprint's prints; only `P.bcdt` (BCDT, Theorem A) is read by the analytic fields;
* `shimuraEmbeddings`, `carayolEulerFactors`, `faltingsRigidity`: the three print fields of
  `RCLeaves` (Shimura 1973, Theorem 1, pp. 525–526; Carayol 1986, §0.8 Corollaire, p. 411;
  Faltings 1983, §5, Korollar 2, p. 361), giving modularity in newform form; here
  `shimuraEmbeddings` asks only what is read of Shimura's theorem, the rationality of the
  coefficients of the matching newforms (`G3a.ShimuraMatchingRational`);
* `shimuraRational`: Shimura 1973, Theorem 1, at a rational normalized `Γ₀(M)` eigenform: an
  elliptic curve `A/ℚ`, a modular point of `A` over `ℚ((q))` pulling back `ω_A` to a multiple of
  `2πi g dτ`, and agreement of Euler factors at almost all primes; here asked only at the
  eigenforms with the coefficients of `E_ℓ` (`G3a.ShimuraThm1AtCurve`);
* `faltingsIsogeny`: Faltings 1983, §5, Korollar 2 (iii ⇒ i), p. 361: elliptic curves over `ℚ`
  with almost all `L`-coefficients equal are isogenous over `ℚ`;
* `elkik`: Elkik, *Le théorème de Manin–Drinfeld*, Astérisque 183 (1990), Théorème p. 59: for a
  congruence subgroup `Γ`, the class of every degree-zero cuspidal divisor of `X_Γ` is torsion in
  `Pic⁰(X_Γ)`, at `Γ = Γ₀(N)` and the classes `[c(r)] − [∞]`;
* `cmField`: the field of definition of the CM points on the split modular curve (GLUE, unread;
  candidate Gross, *Heegner points on X₀(N)* (1984), §1);
* `cmJ`: rational CM `j`-invariants are integers (GLUE, Milne MF v1.31, Corollary 12.15, p. 125).
-/
structure GenusLeavesG4 where
  P : Prints
  shimuraEmbeddings : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  faltingsRigidity :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  shimuraRational : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraThm1AtCurve
  faltingsIsogeny : ZInQ.Contrib.RC53Assist.NewformPeriods.Faltings1983Kor2EllipticQ
  elkik : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N (J0Cusps.algebraicCuspClass N)
  cmField : ∀ (N : ℕ) [NeZero N], CMScope.CMFieldOfDefinitionScoped (X0Branch.model N)
  cmJ : PrintsArith.CMjInteger

namespace GenusLeavesG4

/-- Modularity in newform form (PROVED from BCDT and the three print fields). -/
theorem modularNewform (L : GenusLeavesG4) : PrintsAnalytic.ModularNewform :=
  ZInQ.Contrib.OneProof.Ms7Mx.G3a.modularNewform_of_matching L.P.bcdt L.shimuraEmbeddings
    L.carayolEulerFactors L.faltingsRigidity

end GenusLeavesG4

/-- The curve data exist (PROVED from BCDT, Shimura's rows at `E_ℓ` and Faltings' isogeny
theorem: `G3a.curve_scale_of_rows`). -/
theorem nonempty_curveDataG4 (L : GenusLeavesG4) {ℓ : ℕ} (hℓ : 0 < ℓ) : Nonempty (CurveData ℓ) := by
  obtain ⟨f, Lat, κ, hf, hLat, hκ⟩ := ZInQ.Contrib.OneProof.Ms7Mx.G3a.curve_scale_of_rows L.P
    L.shimuraEmbeddings L.shimuraRational L.faltingsIsogeny L.carayolEulerFactors
    L.faltingsRigidity hℓ
  exact ⟨⟨f, hf, Lat, hLat, κ, hκ⟩⟩

/-- **The chosen curve data** (a choice). -/
def curveDataG4 (L : GenusLeavesG4) {ℓ : ℕ} (hℓ : 0 < ℓ) : CurveData ℓ :=
  Classical.choice (nonempty_curveDataG4 L hℓ)

/-- **`hElkikMD` at a genus partner** (PROVED from Elkik's theorem and modularity in newform form,
at the rational scale): `L_*(d)` over the lattice's `Ω⁻` is a nonzero rational. -/
theorem hElkikMD_of_leavesG4 (L : GenusLeavesG4) {ℓ : ℕ} (hℓ : 0 < ℓ) (C : CurveData ℓ) {d : ℤ}
    (hgp : GenusPartner (Ecurve ℓ) d) :
    ∃ q : ℚ, q ≠ 0 ∧ (q : ℂ) = Lstar (Ecurve ℓ) C.Lat d := by
  let _ : (Ecurve ℓ).IsElliptic := Gz34Instance.curve_elliptic hℓ
  let _ : NeZero (newformLevel (Ecurve ℓ)) := ⟨(Gz34Instance.curve_form L.P hℓ).1.ne'⟩
  obtain ⟨g, hg, hfg⟩ := ElkikMD.curveNewform_eq_assemblyForm L.modularNewform C.f C.hf
  have hκ : IsParamScale (newformLevel (Ecurve ℓ)) g.toCuspForm C.Lat (C.κ : ℂ) := by
    have := C.hκ
    rwa [hfg] at this
  exact J0Cusps.hElkikMD_atScale (L.elkik (newformLevel (Ecurve ℓ))) hg hgp C.hLat hκ ⟨C.κ, rfl⟩

/-- The lattice of the curve data is non-CM (PROVED from `j(E_ℓ) = 35152/9`, without the leaves;
the leaves argument is kept for the existing call sites). -/
theorem CurveData.hNCG4 (_L : GenusLeavesG4) {ℓ : ℕ} (hℓ : 0 < ℓ) (C : CurveData ℓ) :
    IsNonCMLattice C.Lat :=
  ZInQ.Contrib.OneProof.Ms7Mx.R6b.isNonCMLattice_Ecurve_proved hℓ C.hLat

end ZInQ.Manuscript.RC.GenusData
