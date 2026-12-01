import ZInQKernel.Contrib.OneProof.RC.CMScope.Selector
import ZInQKernel.Contrib.OneProof.RC.KappaRational2.Consumers
import ZInQKernel.Contrib.OneProof.RC.ElkikMD.Reduction
import ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves
import ZInQKernel.Contrib.RC53Assist.NewformGlues.AllPrints
import ZInQKernel.Contrib.OneProof.Ms7Mx.R6b.Ecurve

/-!
# The printed leaves of the genus instance and the curve data they give

The analytic fields of `GenusOddInstance` (the form `f`, the lattice `Lat`, its non-CM property,
the scale `κ`, the Manin–Drinfeld rationality `hElkikMD`) and the inputs of the conductor-one and
ring-class selectors are obtained here from printed statements:

* **the form**: Theorem A of Breuil–Conrad–Diamond–Taylor (`Prints.bcdt`) gives a cusp form on
  `Γ₀(newformLevel E_ℓ)` with the coefficients of `L(E_ℓ, s)` at the least level
  (`ModularWeil.exists_form_at_newformLevel`, through `Gz34Instance.curve_form`);
* **the lattice**: uniformization (`ModularWeil.exists_isLatticeOf`, PROVED);
* **the scale**: the periods of the form are rational multiples of lattice vectors
  (`NewformPeriodsRational`), from Shimura 1973, Theorem 1, Faltings 1983, Korollar 2, and the
  four printed corollaries of the newform glue (`newformPeriodsRational_of_printed`); the scale is
  then rational by construction;
* **modularity in newform form**: BCDT with the three print fields of `RCLeaves`
  (`modularNewform_of_printed`);
* **non-CM**: `j(E_ℓ) = 35152/9` is not an algebraic integer, so every period lattice of `E_ℓ` is
  non-CM (`R6b.isNonCMLattice_Ecurve_proved`, PROVED); the analytic dictionary
  `LatticeMultiplierNoCM` below is kept, but it is no longer a field of the leaves;
* **`hElkikMD`**: Elkik's theorem (`ElkikPrint.ManinDrinfeldTorsion`, Astérisque 183 (1990),
  Théorème p. 59) at the rational scale (`J0Cusps.hElkikMD_atScale`); no Birch–Manin input is
  used for this field;
* **the selectors**: the field of definition of the CM points on the split modular curve
  (`CMScope.CMFieldOfDefinitionScoped`, GLUE, unread) feeds the existing conductor-one and
  ring-class value families.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.GenusData

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open AlgebraicGeometry CategoryTheory MonObj PkgI3
open scoped Classical

/-! ## The analytic non-CM dictionary -/

/-- **GLUE (textbook, translation): an elliptic curve without CM has a lattice without nonintegral
multipliers.** If `Lat` is a period lattice of `E/ℚ` and `α ∈ ℂ` satisfies `α Lat ⊆ Lat`, then
multiplication by `α` induces an endomorphism of `E_ℂ = ℂ/Lat`; every endomorphism of `E_ℂ` is
defined over `ℚ̄`; so if `E_ℚ̄` has only the multiplications `[n]`, then `α ∈ ℤ`. Readings:
Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Theorem VI.4.1 and Theorem VI.5.3 (the
analytic description of isogenies of `ℂ/Λ`), with the descent of endomorphisms to `ℚ̄` (pages not
checked here). Kind: GLUE input; not a print. -/
def LatticeMultiplierNoCM : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (Lat : PeriodPair),
    IsLatticeOf E Lat → PrintsArith.HasNoCM E → IsNonCMLattice Lat

/-- **Every period lattice of `E_ℓ` is non-CM** (PROVED from `CMjInteger` and the dictionary):
`j(E_ℓ) = 35152/9 ∉ ℤ`. -/
theorem isNonCMLattice_Ecurve (hCM : PrintsArith.CMjInteger) (hD : LatticeMultiplierNoCM)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {Lat : PeriodPair} (hLat : IsLatticeOf (Ecurve ℓ) Lat) :
    IsNonCMLattice Lat := by
  have hℓ' : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne'
  let _ := ZInQ.Manuscript.PoleRC.curve_isElliptic hℓ'
  exact hD (Ecurve ℓ) Lat hLat (PrintsArith.curve_hasNoCM hCM hℓ')

/-! ## The printed leaves -/

/-- **The printed leaves of the genus instance** (each field with its printed form and locator;
the kinds are those of the statements' own docstrings):

* `P`: the blueprint's prints; only `P.bcdt` (BCDT, Theorem A) is read by the analytic fields;
* `shimuraEmbeddings`, `carayolEulerFactors`, `faltingsRigidity`: the three print fields of
  `RCLeaves` (Shimura 1973, Theorem 1, pp. 525–526; Carayol 1986, §0.8 Corollaire, p. 411;
  Faltings 1983, §5, Korollar 2, p. 361), giving modularity in newform form;
* `shimuraRational`: Shimura 1973, Theorem 1, at a rational normalized `Γ₀(M)` eigenform: an
  elliptic curve `A/ℚ`, a modular point of `A` over `ℚ((q))` pulling back `ω_A` to a multiple of
  `2πi g dτ`, and agreement of Euler factors at almost all primes;
* `faltingsIsogeny`: Faltings 1983, §5, Korollar 2 (iii ⇒ i), p. 361: elliptic curves over `ℚ`
  with almost all `L`-coefficients equal are isogenous over `ℚ`;
* `elkik`: Elkik, *Le théorème de Manin–Drinfeld*, Astérisque 183 (1990), Théorème p. 59: for a
  congruence subgroup `Γ`, the class of every degree-zero cuspidal divisor of `X_Γ` is torsion in
  `Pic⁰(X_Γ)`, at `Γ = Γ₀(N)` and the classes `[c(r)] − [∞]`;
* `cmField`: the field of definition of the CM points on the split modular curve (GLUE, unread;
  candidate Gross, *Heegner points on X₀(N)* (1984), §1);
* `cmJ`: rational CM `j`-invariants are integers (GLUE, Milne MF v1.31, Corollary 12.15, p. 125).
-/
structure GenusLeaves where
  P : Prints
  shimuraEmbeddings : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  faltingsRigidity :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  shimuraRational : ZInQ.Contrib.RC53Assist.NewformPeriods.Shimura1973Thm1RationalGamma0
  faltingsIsogeny : ZInQ.Contrib.RC53Assist.NewformPeriods.Faltings1983Kor2EllipticQ
  elkik : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N (J0Cusps.algebraicCuspClass N)
  cmField : ∀ (N : ℕ) [NeZero N], CMScope.CMFieldOfDefinitionScoped (X0Branch.model N)
  cmJ : PrintsArith.CMjInteger

namespace GenusLeaves

/-- Modularity in newform form (PROVED from BCDT and the three print fields). -/
theorem modularNewform (L : GenusLeaves) : PrintsAnalytic.ModularNewform :=
  PrintsAnalytic.modularNewform_of_printed L.P.bcdt
    (ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973ConjugateEigenforms.of_embedded
      L.shimuraEmbeddings)
    ZInQ.Contrib.RC53Assist.NewformGlueG0.li1975StrongMultiplicityOneWeightTwo_proved
    L.carayolEulerFactors L.faltingsRigidity

/-- The rational period statement (PROVED from the printed fields). -/
theorem newformPeriodsRational (L : GenusLeaves) : ModularWeil.NewformPeriodsRational :=
  ZInQ.Contrib.RC53Assist.NewformGlues.newformPeriodsRational_of_printed L.shimuraRational
    L.faltingsIsogeny
    (ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973ConjugateEigenforms.of_embedded
      L.shimuraEmbeddings)
    ZInQ.Contrib.RC53Assist.NewformGlueG0.li1975StrongMultiplicityOneWeightTwo_proved
    L.carayolEulerFactors L.faltingsRigidity

end GenusLeaves

/-! ## The curve data -/

/-- **The analytic data of `E_ℓ`**: the form at the least level with the coefficients of
`L(E_ℓ, s)`, a period lattice and a rational scale. -/
structure CurveData (ℓ : ℕ) : Type where
  f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) : Subgroup (GL (Fin 2) ℝ)) 2
  hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = ((Ecurve ℓ).LFunction n : ℂ)
  Lat : PeriodPair
  hLat : IsLatticeOf (Ecurve ℓ) Lat
  κ : ℚ
  hκ : IsParamScale (newformLevel (Ecurve ℓ)) f Lat (κ : ℂ)

/-- The curve data exist (PROVED from BCDT and the rational period statement). -/
theorem nonempty_curveData (L : GenusLeaves) {ℓ : ℕ} (hℓ : 0 < ℓ) : Nonempty (CurveData ℓ) := by
  obtain ⟨f, Lat, κ, hf, hLat, hκ⟩ := Gz34Instance.curve_scale L.P L.newformPeriodsRational hℓ
  exact ⟨⟨f, hf, Lat, hLat, κ, hκ⟩⟩

/-- **The chosen curve data** (a choice). -/
def curveData (L : GenusLeaves) {ℓ : ℕ} (hℓ : 0 < ℓ) : CurveData ℓ :=
  Classical.choice (nonempty_curveData L hℓ)

/-- **`hElkikMD` at a genus partner** (PROVED from Elkik's theorem and modularity in newform form,
at the rational scale): `L_*(d)` over the lattice's `Ω⁻` is a nonzero rational. -/
theorem hElkikMD_of_leaves (L : GenusLeaves) {ℓ : ℕ} (hℓ : 0 < ℓ) (C : CurveData ℓ) {d : ℤ}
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
theorem CurveData.hNC (_L : GenusLeaves) {ℓ : ℕ} (hℓ : 0 < ℓ) (C : CurveData ℓ) :
    IsNonCMLattice C.Lat :=
  ZInQ.Contrib.OneProof.Ms7Mx.R6b.isNonCMLattice_Ecurve_proved hℓ C.hLat

end ZInQ.Manuscript.RC.GenusData
