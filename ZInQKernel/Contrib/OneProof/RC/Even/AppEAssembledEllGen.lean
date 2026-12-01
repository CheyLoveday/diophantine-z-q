import ZInQKernel.Contrib.OneProof.RC.Even.ConstituentOutputEll
import ZInQKernel.Contrib.OneProof.RC.Even.LamHalfKrullNative
import ZInQKernel.Contrib.OneProof.RC.Even.AppELocalRestLength
import ZInQKernel.Contrib.OneProof.RC.Even.AppEWedgeRest
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterLamHalf

/-!
# Theorem 5.3, App E: the height-one inputs with the manuscript's fixed `F₂` and `F_bad`

The manuscript (tex 7280–7297) fixes, before the family, one integral `F₂` divisible over `A` by the
characteristic elements of `𝐇²_loc(Tχ)` for the finitely many local types at two, and one `F_bad`,
the product of the old bad determinants over the finitely many local twisting types;
`F_E = F₂ F_bad`. The receivers' `E4aRest` (PR 1) already takes a general `F₂` (with
`ℓ_R 𝐇²_loc ≤ ℓ_R(R/F₂)`) and a general `F_bad` (with `Σ_{old bad} ℓ_R(R/det φ_q) ≤ ℓ_R(R/F_bad)`).
The convenience constructors `E4aRest.ofLocal` / `ofLength` and `E4aRestInputs` specialise to
`F₂ = aⁿ` (an annihilator of `𝐇²_loc` and a generator count) and `F_bad = ∏_q det φ_q`. Those
specialisations need not match the manuscript's fixed elements, and the localized two-term model
pins `F · e(y)` up to a unit (`hπb`). So the assembly uses the general forms below (all PROVED):

* `E4aRest.ofLocalG`, `E4aRest.ofLengthG`: `E4aRest` from local inputs with general `F₂`, `F_bad`;
* `restOfWedgeModelG`: `E4aRest` from the (K16) cone, the general factors, the localized two-term
  model `L` at `F = F₂ F_bad ∏_{inactive good} E_q`, and `hrep`;
* `k2_addVal_of_cone`: (K2) at one prime in the valuation form `ℓ H² ≤ v(F · e y)` (for `hrep`);
* `inLamHalf_ux_of_restG`, `outer_of_restG`: `u_x ∈ A` and the outer field from the same `E4aRest`;
* `EllFamilyInputsG` and `evenScalar32_EcurveG`: (3.2) for `E_ℓ` from the general family inputs.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.Assembled

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.CloudB3RC53

section Local

variable {𝔭 : Ideal lamHalf} [𝔭.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime 𝔭)]

/-- **`E4aRest` from local inputs, general `F₂` and `F_bad`** (PROVED: assembly). -/
def E4aRest.ofLocalG {ux : PowerSeries ℚ_[2]} (C : K16ConeData (Localization.AtPrime 𝔭))
    [Module.Finite (Localization.AtPrime 𝔭) C.Mj]
    [NoZeroSMulDivisors (Localization.AtPrime 𝔭) C.Mj]
    (hrank : Module.finrank (Localization.AtPrime 𝔭) C.Mj = 1)
    (y : C.Mj) (hy : y ≠ 0)
    (H2loc : Type) [AddCommGroup H2loc] [Module (Localization.AtPrime 𝔭) H2loc]
    (loc : C.H2j →ₗ[Localization.AtPrime 𝔭] H2loc)
    (hK15 : ∀ e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
      Module.length (Localization.AtPrime 𝔭) (LinearMap.ker loc) ≤
        Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {e y}))
    (F₂ : Localization.AtPrime 𝔭) (hF₂0 : F₂ ≠ 0)
    (hF₂ : Module.length (Localization.AtPrime 𝔭) H2loc ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {F₂}))
    (type : C.ι → OddPrimeType) (E : C.ι → Localization.AtPrime 𝔭)
    (hactive : ∀ q, type q = .activeGood → IsUnit (LinearMap.det (C.φ q)))
    (hinactive : ∀ q, type q = .inactiveGood → LinearMap.det (C.φ q) = E q)
    (Fbad : Localization.AtPrime 𝔭) (hFbad0 : Fbad ≠ 0)
    (hFbad : ∑ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
      Module.length (Localization.AtPrime 𝔭)
        (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det (C.φ q)}) ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {Fbad}))
    (z : C.Mfull)
    (hE1 : z = C.f₁ ((F₂ * Fbad *
      ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) • y))
    (F1 F2 : Type) [AddCommGroup F1] [Module (Localization.AtPrime 𝔭) F1] [AddCommGroup F2]
    [Module (Localization.AtPrime 𝔭) F2] (d : F1 →ₗ[Localization.AtPrime 𝔭] F2)
    (κ : Type) [Fintype κ] (bF : Module.Basis κ (Localization.AtPrime 𝔭) F2)
    (hd : Module.finrank (Localization.AtPrime 𝔭) (LinearMap.range d) =
      Module.finrank (Localization.AtPrime 𝔭) F2)
    (eH2 : C.H2full ≃ₗ[Localization.AtPrime 𝔭] (F2 ⧸ LinearMap.range d))
    (num den : lamHalf) (den_ne : den ≠ 0) (hfrac : (den : PowerSeries ℚ_[2]) * ux = num)
    (hdet : ∀ e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
      ∃ w : (Localization.AtPrime 𝔭)ˣ, algebraMap lamHalf (Localization.AtPrime 𝔭) num *
          ∏ i, Submodule.smithNormalFormCoeffs bF hd i =
        2 * ((F₂ * Fbad *
          ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) * e y) * w *
          algebraMap lamHalf (Localization.AtPrime 𝔭) den) :
    E4aRest 𝔭 ux C :=
  let e := Classical.choice (nonempty_linearEquiv_of_torsionFree_finrank_one hrank)
  { H2loc := H2loc
    loc := loc
    e := e
    y := y
    hy := hy
    hK15 := hK15 e
    F₂ := F₂
    hF₂0 := hF₂0
    hF₂ := hF₂
    type := type
    E := E
    hactive := hactive
    hinactive := hinactive
    hE0 := fun q hq => (hinactive q hq) ▸ det_ne_zero_of_injective (C.φ q) (C.hφ q)
    Fbad := Fbad
    hFbad0 := hFbad0
    hFbad := hFbad
    z := z
    hE1 := hE1
    F1 := F1
    F2 := F2
    d := d
    κ := κ
    bF := bF
    hd := hd
    eH2 := eH2
    num := num
    den := den
    den_ne := den_ne
    hfrac := hfrac
    w := Classical.choose (hdet e)
    hdet := Classical.choose_spec (hdet e) }

/-- **`E4aRest` from local inputs with (E.4a) in valuation form, general `F₂` and `F_bad`**
(PROVED: assembly). The free model is `exists_freeModel`; the Smith identity is
`exists_unit_of_addVal`. -/
def E4aRest.ofLengthG {ux : PowerSeries ℚ_[2]} (C : K16ConeData (Localization.AtPrime 𝔭))
    [Module.Finite (Localization.AtPrime 𝔭) C.Mj]
    [NoZeroSMulDivisors (Localization.AtPrime 𝔭) C.Mj]
    (hrank : Module.finrank (Localization.AtPrime 𝔭) C.Mj = 1)
    (y : C.Mj) (hy : y ≠ 0)
    (H2loc : Type) [AddCommGroup H2loc] [Module (Localization.AtPrime 𝔭) H2loc]
    (loc : C.H2j →ₗ[Localization.AtPrime 𝔭] H2loc)
    (hK15 : ∀ e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
      Module.length (Localization.AtPrime 𝔭) (LinearMap.ker loc) ≤
        Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {e y}))
    (F₂ : Localization.AtPrime 𝔭) (hF₂0 : F₂ ≠ 0)
    (hF₂ : Module.length (Localization.AtPrime 𝔭) H2loc ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {F₂}))
    (type : C.ι → OddPrimeType) (E : C.ι → Localization.AtPrime 𝔭)
    (hactive : ∀ q, type q = .activeGood → IsUnit (LinearMap.det (C.φ q)))
    (hinactive : ∀ q, type q = .inactiveGood → LinearMap.det (C.φ q) = E q)
    (Fbad : Localization.AtPrime 𝔭) (hFbad0 : Fbad ≠ 0)
    (hFbad : ∑ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
      Module.length (Localization.AtPrime 𝔭)
        (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det (C.φ q)}) ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {Fbad}))
    (z : C.Mfull)
    (hE1 : z = C.f₁ ((F₂ * Fbad *
      ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) • y))
    [Module.Finite (Localization.AtPrime 𝔭) C.H2full]
    (hH2 : Module.IsTorsion (Localization.AtPrime 𝔭) C.H2full)
    (num den : lamHalf) (den_ne : den ≠ 0) (hfrac : (den : PowerSeries ℚ_[2]) * ux = num)
    (hval : ∀ e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
      IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔭)
          (algebraMap lamHalf (Localization.AtPrime 𝔭) num) +
        Module.length (Localization.AtPrime 𝔭) C.H2full =
      IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔭)
        (2 * ((F₂ * Fbad *
          ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) * e y) *
          algebraMap lamHalf (Localization.AtPrime 𝔭) den)) :
    E4aRest 𝔭 ux C :=
  let hfm := exists_freeModel C.H2full hH2
  let κ := Classical.choose hfm
  let hfm1 := Classical.choose_spec hfm
  let _fκ : Fintype κ := Classical.choose hfm1
  let hfm2 := Classical.choose_spec hfm1
  let d := Classical.choose hfm2
  let hfm3 := Classical.choose_spec hfm2
  let hd := Classical.choose hfm3
  let eH2 := Classical.choice (Classical.choose_spec hfm3)
  E4aRest.ofLocalG C hrank y hy H2loc loc hK15 F₂ hF₂0 hF₂ type E hactive hinactive Fbad hFbad0
    hFbad z hE1 (κ → Localization.AtPrime 𝔭) (κ → Localization.AtPrime 𝔭) d κ
    (Pi.basisFun (Localization.AtPrime 𝔭) κ) hd eH2 num den den_ne hfrac
    (fun e => exists_unit_of_addVal d (Pi.basisFun (Localization.AtPrime 𝔭) κ) hd eH2 _ _ _
      (hval e))

/-- **`E4aRest` from the wedge model, general `F₂` and `F_bad`** (PROVED: assembly). `z` is
`f₁(F • y)` with `F = F₂ F_bad ∏_{inactive good} E_q`; `num`, `den` come from `hrep`; (E.4a) in
valuation form is `EvenLocalModel.hval_of_hfrac` at that `F`. -/
def restOfWedgeModelG {nb cE : ℕ} (M : EvenWedgeModel lamHalf nb cE) (x : Fin nb → ZMod 2)
    (C : K16ConeData (Localization.AtPrime 𝔭))
    (finMj : Module.Finite (Localization.AtPrime 𝔭) C.Mj)
    (tfMj : NoZeroSMulDivisors (Localization.AtPrime 𝔭) C.Mj)
    (hrank : Module.finrank (Localization.AtPrime 𝔭) C.Mj = 1)
    (y : C.Mj) (hy : y ≠ 0)
    (H2loc : Type) [AddCommGroup H2loc] [Module (Localization.AtPrime 𝔭) H2loc]
    (loc : C.H2j →ₗ[Localization.AtPrime 𝔭] H2loc)
    (hK15 : ∀ e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
      Module.length (Localization.AtPrime 𝔭) (LinearMap.ker loc) ≤
        Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {e y}))
    (F₂ : Localization.AtPrime 𝔭) (hF₂0 : F₂ ≠ 0)
    (hF₂ : Module.length (Localization.AtPrime 𝔭) H2loc ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {F₂}))
    (type : C.ι → OddPrimeType) (E : C.ι → Localization.AtPrime 𝔭)
    (hactive : ∀ q, type q = .activeGood → IsUnit (LinearMap.det (C.φ q)))
    (hinactive : ∀ q, type q = .inactiveGood → LinearMap.det (C.φ q) = E q)
    (Fbad : Localization.AtPrime 𝔭) (hFbad0 : Fbad ≠ 0)
    (hFbad : ∑ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
      Module.length (Localization.AtPrime 𝔭)
        (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det (C.φ q)}) ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {Fbad}))
    (finH2j : Module.Finite (Localization.AtPrime 𝔭) C.H2j)
    (torH2j : Module.IsTorsion (Localization.AtPrime 𝔭) C.H2j)
    (L : EvenLocalModel M x (Localization.AtPrime 𝔭) C.Mj y
      (F₂ * Fbad * ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) C.H2full)
    (hrep : ∃ w, IsPowerSeriesRep lamHalf (M.scalar x) w) :
    E4aRest 𝔭 (charEval M.u x) C :=
  letI := finMj
  letI := tfMj
  letI := finH2j
  letI : Module.Finite (Localization.AtPrime 𝔭) C.H2full := C.finite_H2full
  let hnd := exists_num_den_of_rep M x hrep
  let num := Classical.choose hnd
  let hnd1 := Classical.choose_spec hnd
  let den := Classical.choose hnd1
  let hnd2 := Classical.choose_spec hnd1
  E4aRest.ofLengthG C hrank y hy H2loc loc hK15 F₂ hF₂0 hF₂ type E hactive hinactive Fbad
    hFbad0 hFbad _ rfl (C.isTorsion_H2full' torH2j) num den hnd2.1 hnd2.2.1
    (fun e => L.hval_of_hfrac hrep (by rw [← M.charEval_u]; exact hnd2.2.1) e)

/-- **(K2) at one prime in valuation form** (PROVED): from the (K16) cone data,
`ℓ H²(C_{S,x})_𝔭 ≤ v(F · e y)` and `F · e y ≠ 0`, for `F = F₂ F_bad ∏_{inactive good} E_q`. -/
theorem k2_addVal_of_cone (C : K16ConeData (Localization.AtPrime 𝔭))
    (e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭) (y : C.Mj) (hy : y ≠ 0)
    {H2loc : Type} [AddCommGroup H2loc] [Module (Localization.AtPrime 𝔭) H2loc]
    (loc : C.H2j →ₗ[Localization.AtPrime 𝔭] H2loc)
    (hK15 : Module.length (Localization.AtPrime 𝔭) (LinearMap.ker loc) ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {e y}))
    (F₂ : Localization.AtPrime 𝔭) (hF₂0 : F₂ ≠ 0)
    (hF₂ : Module.length (Localization.AtPrime 𝔭) H2loc ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {F₂}))
    (type : C.ι → OddPrimeType) (E : C.ι → Localization.AtPrime 𝔭)
    (hactive : ∀ q, type q = .activeGood → IsUnit (LinearMap.det (C.φ q)))
    (hinactive : ∀ q, type q = .inactiveGood → LinearMap.det (C.φ q) = E q)
    (Fbad : Localization.AtPrime 𝔭) (hFbad0 : Fbad ≠ 0)
    (hFbad : ∑ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
      Module.length (Localization.AtPrime 𝔭)
        (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det (C.φ q)}) ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {Fbad})) :
    Module.length (Localization.AtPrime 𝔭) C.H2full ≤
        IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔭)
          ((F₂ * Fbad * ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) *
            e y) ∧
      (F₂ * Fbad * ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) * e y ≠ 0 := by
  classical
  have hE0 : ∀ q, type q = .inactiveGood → E q ≠ 0 := fun q hq =>
    (hinactive q hq) ▸ det_ne_zero_of_injective (C.φ q) (C.hφ q)
  set F := F₂ * Fbad * ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q with hFdef
  have hF0 : F ≠ 0 := mul_ne_zero (mul_ne_zero hF₂0 hFbad0)
    (Finset.prod_ne_zero_iff.mpr fun q hq => hE0 q (Finset.mem_filter.mp hq).2)
  have hey : e y ≠ 0 := fun h => hy (e.injective (h.trans (map_zero e).symm))
  have hne : F * e y ≠ 0 := mul_ne_zero hF0 hey
  refine ⟨?_, hne⟩
  have hK2 := K16ConeData.appE_K2 C e y hy loc hK15 F₂ hF₂ type E hactive hinactive hE0 Fbad
    hFbad0 hFbad (C.f₁ (F • y)) rfl
  -- `ℓ(Mfull / f₁(F y)) = ℓ(R / F e y) = v(F e y)`
  have hbij : Function.Bijective C.f₁ := by
    have hsub : ∀ v : (∀ q, LinearMap.ker (C.φ q)), v = 0 := fun v => funext fun q =>
      Subtype.ext (C.hφ q (((LinearMap.mem_ker).mp (v q).2).trans (map_zero _).symm))
    exact ⟨C.hf₁, fun w => (C.h₁ w).mp (hsub _)⟩
  let g : C.Mfull ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭 :=
    (LinearEquiv.ofBijective C.f₁ hbij).symm.trans e
  have hg : g (C.f₁ (F • y)) = F * e y := by
    simp [g, LinearEquiv.ofBijective_symm_apply_apply, map_smul, smul_eq_mul]
  have hq : Module.length (Localization.AtPrime 𝔭)
      (C.Mfull ⧸ Submodule.span (Localization.AtPrime 𝔭) {C.f₁ (F • y)}) =
      Module.length (Localization.AtPrime 𝔭)
        (Localization.AtPrime 𝔭 ⧸ Ideal.span {F * e y}) := by
    rw [← hg]
    exact (Submodule.Quotient.equiv _ _ g (by
      rw [Submodule.map_span, Set.image_singleton]; rfl)).length_eq
  rw [hq, length_quotient_eq_addVal hne] at hK2
  exact hK2

end Local

/-- **`u_x ∈ A` from the general height-one data** (PROVED; tex 7591–7592): (E.4a) at every
height-one prime, then Krull's intersection. This is lane (c)'s `inLamHalf_ux_of_rest`, over
`E4aRest` instead of `E4aRestInputs`. -/
theorem inLamHalf_ux_of_restG {nb cE : ℕ} (M : EvenWedgeModel lamHalf nb cE)
    (hD : HeightOneDVR) (hK : KrullIntersection) (x : Fin nb → ZMod 2)
    (cone : ∀ (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 → K16ConeData (Localization.AtPrime 𝔭))
    (rest : ∀ (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1),
      @E4aRest 𝔭 _ (hD 𝔭 h) (charEval M.u x) (cone 𝔭 h)) :
    InLamHalf (M.ux x) := by
  rw [← M.charEval_u x]
  exact hK _ fun 𝔭 _ h => @E4aPrimeData.mem 𝔭 _ (hD 𝔭 h) _
    (@E4aPrimeData.ofCone 𝔭 _ (hD 𝔭 h) _ (cone 𝔭 h) (rest 𝔭 h))

/-- **The outer field from the general height-one data** (PROVED): lane (e)'s `outer_lamHalf`
with `hhalf` from `inLamHalf_ux_of_restG`. -/
theorem outer_of_restG {nb cE : ℕ} {M : EvenWedgeModel lamHalf nb cE}
    (O : Outer.EvenOuterModel M Outer.coeLam_mem_lamHalf) (hD : HeightOneDVR)
    (hK : KrullIntersection)
    (cone : ∀ (_ : Fin nb → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      K16ConeData (Localization.AtPrime 𝔭))
    (rest : ∀ (x : Fin nb → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1),
      @E4aRest 𝔭 _ (hD 𝔭 h) (charEval M.u x) (cone x 𝔭 h))
    (hrep : ∀ x, ∃ v, IsPowerSeriesRep lamHalf (M.scalar x) v) :
    ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
      ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • M.u g) :=
  O.outer_lamHalf (fun x => inLamHalf_ux_of_restG M hD hK x (cone x) (rest x)) hrep

/-- **The Appendix E family inputs for `E_ℓ` with general height-one data.** -/
structure EllFamilyInputsG (ℓ N : ℕ) (L : CentralNormalization (Ecurve ℓ)) (cE : ℕ)
    (CE Cg Cr Ce : ℤ) (fam : BinaryFamily N)
    (cone : ∀ (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      K16ConeData (Localization.AtPrime 𝔭)) where
  u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2]
  rest : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1),
    @E4aRest 𝔭 _ (heightOneDVR 𝔭 h) (charEval u x) (cone x 𝔭 h)
  outer : ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
    ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • u g)
  const : ∀ x, CorankZero (Ecurve ℓ) (fam.h x) → L.Lstar (fam.h x) ≠ 0 →
    ∃ O : ConstituentOutputConcrete ℓ (fam.h x) (activePrimes (fam.h x) N)
      (unusedPrimes fam.support (fam.h x)) (2 * N).primeFactors CE Cg Cr Ce,
      O.len.v2u = (central (charEval u x)).valuation ∧
      O.v2L = padicValRat 2 (L.Lstar (fam.h x)) ∧ O.len.s = shaLen (Ecurve ℓ) (fam.h x)
  zero_iff : ∀ x, CorankZero (Ecurve ℓ) (fam.h x) →
    (central (charEval u x) = 0 ↔ L.Lstar (fam.h x) = 0)

/-- **The general family inputs give the split family output** (PROVED: assembly). -/
def EllFamilyInputsG.toH2 {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N) (hM : MilneEC2Cor42bAll)
    {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ} {CE Cfix Cg Cr Ce : ℤ} {fam : BinaryFamily N}
    {cone : ∀ (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      K16ConeData (Localization.AtPrime 𝔭)}
    (hF : ∀ (x : Fin fam.b → ZMod 2), ∀ v ∈ (2 * N).primeFactors,
      (ellLocalTorsLen (qtwist (Ecurve ℓ) (fam.h x)) v : ℤ) ≤ Cfix)
    (I : EllFamilyInputsG ℓ N L cE CE Cg Cr Ce fam cone) :
    EvenFamilyOutputH2 heightOneDVR (Ecurve ℓ) N L cE CE Cfix Cg Cr Ce fam where
  u := I.u
  cone := cone
  rest := I.rest
  outer := I.outer
  const x hcz hL := by
    obtain ⟨O, h1, h2, h3⟩ := I.const x hcz hL
    exact ⟨O.toAbstractEll hℓ hN hM fam x (hF x), h1, h2, h3⟩
  zero_iff := I.zero_iff

/-- **(3.2) for `E_ℓ` from the general family inputs** (PROVED: assembly). -/
theorem evenScalar32_EcurveG {ℓ N : ℕ} (hℓ : ℓ ≠ 0) (hN : EllPinnedN ℓ N)
    (hM : MilneEC2Cor42bAll) {L : CentralNormalization (Ecurve ℓ)}
    (cone : ∀ (fam : BinaryFamily N) (_ : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      𝔭.height = 1 → K16ConeData (Localization.AtPrime 𝔭))
    (h : ∃ (cE : ℕ) (CE Cg Cr Ce : ℤ), 0 ≤ CE ∧ 0 ≤ Cg ∧ 0 ≤ Cr ∧ 0 ≤ Ce ∧
      ∀ fam : BinaryFamily N, Nonempty (EllFamilyInputsG ℓ N L cE CE Cg Cr Ce fam (cone fam))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨cE, CE, Cg, Cr, Ce, h1, h3, h4, h5, hfam⟩ := h
  obtain ⟨Cfix, hCfix, hF⟩ := ellFixBound ℓ N
  exact evenScalar32_of_H2 (hD := heightOneDVR) krullIntersection hN.ne_zero
    ⟨cE, CE, Cfix, Cg, Cr, Ce, h1, hCfix, h3, h4, h5,
      fun fam => (hfam fam).map (EllFamilyInputsG.toH2 hℓ hN hM (hF fam))⟩

end ZInQ.Manuscript.RC.Even.Assembled
