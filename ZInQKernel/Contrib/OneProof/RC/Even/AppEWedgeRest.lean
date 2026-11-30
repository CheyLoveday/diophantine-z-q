import ZInQKernel.Contrib.OneProof.RC.Even.AppERestInputs
import ZInQKernel.Contrib.OneProof.RC.Even.AppEWedgeModel
import ZInQKernel.Contrib.OneProof.RC.Even.LamHalfKrull

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): `hfrac` and `hval` of `E4aRestInputs` from the
wedge model

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, tex 7545–7589. The receiver
`E4aRestInputs ux C` (`AppERestInputs.lean`) asks at one height-one prime `𝔭` of `A = lamHalf`,
with `R = A_𝔭` and the (K16) cone `C`, for

* `num`, `den`, `den_ne`, `hfrac`: `u_x = num/den` with `num, den ∈ A`;
* `hval`: (E.4a) in valuation form, `v(num) + ℓ_R H²(C_{S,x})_𝔭 = v(2 · (aⁿ ∏ det φ_q ∏ E_q) · e y · den)`
  for every trivialization `e` of `Mj`.

This file supplies these five fields for `ux = charEval u x`, with `u = EvenWedgeModel.u` the single
definition of `u^{ev}` (`AppEWedgeModel.lean`). Everything here is PROVED from:

* the rational (E.4) data `M : EvenWedgeModel lamHalf nb cE` (labelled inputs);
* the localized (E.4) data `L : EvenLocalModel M x R C.Mj y F C.H2full` at the factor
  `F = aⁿ ∏_{old bad} det φ_q ∏_{inactive good} E_q` (labelled inputs);
* `hrep`: `scalar x` has a power-series representative (integrality at `(t)`, supplied by the
  assembly from (E.4a) and (K2) at `(t)` through `exists_rep_of_constantCoeff_ne_zero`).

The other fields of `E4aRestInputs` are passed through unchanged (`restInputsOfWedgeModel`).

`hrep_of_tIdeal` (PROVED) discharges `hrep` from the same localized (E.4) data at the height-one
prime `(t) = tIdeal` together with (K2) there: `v_{(t)}(u_x) = v(2 F e y) − ℓ H² ≥ 0`, so `u_x` has a
denominator with nonzero central value, which is a power series.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.Even

variable {𝔭 : Ideal lamHalf} [𝔭.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime 𝔭)]

/-- **A fraction for `u_x`** (PROVED): if `scalar x` has a power-series representative, there are
`num, den ∈ A`, `den ≠ 0`, with `den · u_x = num` and `scalar x = num/den`. -/
theorem exists_num_den_of_rep {nb cE : ℕ} (M : EvenWedgeModel lamHalf nb cE)
    (x : Fin nb → ZMod 2) (hrep : ∃ v, IsPowerSeriesRep lamHalf (M.scalar x) v) :
    ∃ num den : lamHalf, den ≠ 0 ∧ (den : PowerSeries ℚ_[2]) * charEval M.u x = num ∧
      M.scalar x * algebraMap lamHalf (FractionRing lamHalf) den =
        algebraMap lamHalf (FractionRing lamHalf) num := by
  obtain ⟨n, d, hd, -, hsd⟩ := toPowerSeries_spec hrep
  refine ⟨n, d, hd, ?_, hsd⟩
  rw [M.charEval_u]
  exact M.ux_hfrac x hrep hsd

/-- **`hval` from the wedge model** (PROVED from the labelled inputs; tex 7545–7589): the field
`hval` of `E4aRestInputs`, verbatim in shape, for `ux = charEval u x`. -/
theorem hval_of_wedgeModel {nb cE : ℕ} (M : EvenWedgeModel lamHalf nb cE) (x : Fin nb → ZMod 2)
    (C : K16ConeData (Localization.AtPrime 𝔭)) (y : C.Mj) (a : Localization.AtPrime 𝔭) (n : ℕ)
    (type : C.ι → OddPrimeType) (E : C.ι → Localization.AtPrime 𝔭)
    (L : EvenLocalModel M x (Localization.AtPrime 𝔭) C.Mj y
      (a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad), LinearMap.det (C.φ q)) *
        ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) C.H2full)
    (hrep : ∃ v, IsPowerSeriesRep lamHalf (M.scalar x) v) {num den : lamHalf}
    (hfrac : (den : PowerSeries ℚ_[2]) * charEval M.u x = num) :
    ∀ e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
      IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔭)
          (algebraMap lamHalf (Localization.AtPrime 𝔭) num) +
        Module.length (Localization.AtPrime 𝔭) C.H2full =
      IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔭)
        (2 * ((a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
            LinearMap.det (C.φ q)) *
          ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) * e y) *
          algebraMap lamHalf (Localization.AtPrime 𝔭) den) :=
  fun e => L.hval_of_hfrac hrep (by rwa [M.charEval_u] at hfrac) e

/-- **`E4aRestInputs` from the wedge model** (PROVED: assembly). The fields `num`, `den`, `den_ne`,
`hfrac` and `hval` come from `M`, `L` and `hrep`; every other field is passed through unchanged. -/
def restInputsOfWedgeModel {nb cE : ℕ} (M : EvenWedgeModel lamHalf nb cE) (x : Fin nb → ZMod 2)
    (C : K16ConeData (Localization.AtPrime 𝔭))
    (finMj : Module.Finite (Localization.AtPrime 𝔭) C.Mj)
    (tfMj : NoZeroSMulDivisors (Localization.AtPrime 𝔭) C.Mj)
    (hrank : Module.finrank (Localization.AtPrime 𝔭) C.Mj = 1)
    (y : C.Mj) (hy : y ≠ 0)
    (H2loc : Type) [AddCommGroup H2loc] [Module (Localization.AtPrime 𝔭) H2loc]
    (loc : C.H2j →ₗ[Localization.AtPrime 𝔭] H2loc)
    (n : ℕ) (v : Fin n → H2loc) (hv : Submodule.span (Localization.AtPrime 𝔭) (Set.range v) = ⊤)
    (a : Localization.AtPrime 𝔭) (ha : a ≠ 0) (hkill : ∀ m : H2loc, a • m = 0)
    (hK15 : ∀ e : C.Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
      Module.length (Localization.AtPrime 𝔭) (LinearMap.ker loc) ≤
        Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {e y}))
    (type : C.ι → OddPrimeType) (E : C.ι → Localization.AtPrime 𝔭)
    (hactive : ∀ q, type q = .activeGood → IsUnit (LinearMap.det (C.φ q)))
    (hinactive : ∀ q, type q = .inactiveGood → LinearMap.det (C.φ q) = E q)
    (z : C.Mfull)
    (hE1 : z = C.f₁ ((a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
        LinearMap.det (C.φ q)) *
      ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) • y))
    (finH2j : Module.Finite (Localization.AtPrime 𝔭) C.H2j)
    (torH2j : Module.IsTorsion (Localization.AtPrime 𝔭) C.H2j)
    (L : EvenLocalModel M x (Localization.AtPrime 𝔭) C.Mj y
      (a ^ n * (∏ q ∈ Finset.univ.filter (fun q => type q = .oldBad), LinearMap.det (C.φ q)) *
        ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) C.H2full)
    (hrep : ∃ w, IsPowerSeriesRep lamHalf (M.scalar x) w) :
    E4aRestInputs (charEval M.u x) C :=
  let hnd := exists_num_den_of_rep M x hrep
  let num := Classical.choose hnd
  let hnd1 := Classical.choose_spec hnd
  let den := Classical.choose hnd1
  let hnd2 := Classical.choose_spec hnd1
  { finMj := finMj
    tfMj := tfMj
    hrank := hrank
    y := y
    hy := hy
    H2loc := H2loc
    loc := loc
    n := n
    v := v
    hv := hv
    a := a
    ha := ha
    hkill := hkill
    hK15 := hK15
    type := type
    E := E
    hactive := hactive
    hinactive := hinactive
    z := z
    hE1 := hE1
    finH2j := finH2j
    torH2j := torH2j
    num := num
    den := den
    den_ne := hnd2.1
    hfrac := hnd2.2.1
    hval := hval_of_wedgeModel M x C y a n type E L hrep hnd2.2.1 }

/-- Cancellation in `ℕ∞` (PROVED): `a + l = b + c`, `l ≤ b < ⊤` give `c ≤ a`. -/
theorem enat_le_of_add_eq_add {a l b c : ℕ∞} (h : a + l = b + c) (hl : l ≤ b) (hb : b ≠ ⊤) :
    c ≤ a := by
  lift b to ℕ using hb
  have hl' : l ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top b) hl
  lift l to ℕ using hl'
  induction a using ENat.recTopCoe with
  | top => exact le_top
  | coe a =>
    induction c using ENat.recTopCoe with
    | top =>
      exfalso
      rw [add_top] at h
      exact ENat.natCast_ne_top _ (by exact_mod_cast h)
    | coe c =>
      have h' : a + l = b + c := by exact_mod_cast h
      have hl'' : l ≤ b := by exact_mod_cast hl
      exact_mod_cast (show c ≤ a by omega)

/-- **`hrep` from (E.4a) and (K2) at `(t)`** (PROVED from the labelled inputs; tex 7545–7592 at the
height-one prime `(t)`). Take the localized (E.4) data at `(t)` and (K2) there,
`ℓ H² ≤ v(F e y)` with `F e y ≠ 0`. Then `scalar x` has a power-series representative. -/
theorem hrep_of_tIdeal {nb cE : ℕ} (M : EvenWedgeModel lamHalf nb cE) (x : Fin nb → ZMod 2)
    [IsDiscreteValuationRing (Localization.AtPrime tIdeal)] {Mj : Type} [AddCommGroup Mj]
    [Module (Localization.AtPrime tIdeal) Mj] {y : Mj} {F : Localization.AtPrime tIdeal}
    {H2 : Type} [AddCommGroup H2] [Module (Localization.AtPrime tIdeal) H2]
    (L : EvenLocalModel M x (Localization.AtPrime tIdeal) Mj y F H2)
    (e : Mj ≃ₗ[Localization.AtPrime tIdeal] Localization.AtPrime tIdeal)
    (hK2 : Module.length (Localization.AtPrime tIdeal) H2 ≤
      IsDiscreteValuationRing.addVal (Localization.AtPrime tIdeal) (F * e y))
    (hne : F * e y ≠ 0) :
    ∃ v, IsPowerSeriesRep lamHalf (M.scalar x) v := by
  obtain ⟨num, den, hden, hfr⟩ :=
    IsFractionRing.div_surjective (A := lamHalf) (K := FractionRing lamHalf) (M.scalar x)
  have hdenK : algebraMap lamHalf (FractionRing lamHalf) den ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hden
  have hs : M.scalar x * algebraMap lamHalf (FractionRing lamHalf) den =
      algebraMap lamHalf (FractionRing lamHalf) num := by
    rw [← hfr, div_mul_cancel₀ _ hdenK]
  have hv := L.hval hs e
  have h2 : IsUnit (2 : Localization.AtPrime tIdeal) := by
    have := ZInQ.Manuscript.RC.Even.isUnit_two_lamHalf.map
      (algebraMap lamHalf (Localization.AtPrime tIdeal))
    rwa [map_ofNat] at this
  obtain ⟨u2, hu2⟩ := h2
  have hv2 : IsDiscreteValuationRing.addVal (Localization.AtPrime tIdeal)
      (2 : Localization.AtPrime tIdeal) = 0 := by
    rw [← hu2]
    exact IsDiscreteValuationRing.addVal_eq_zero_of_unit u2
  rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul, hv2,
    zero_add] at hv
  have hFy : IsDiscreteValuationRing.addVal (Localization.AtPrime tIdeal) (F * e y) ≠ ⊤ := by
    rw [ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]
    exact hne
  have hle := enat_le_of_add_eq_add hv hK2 hFy
  rw [IsDiscreteValuationRing.addVal_le_iff_dvd] at hle
  obtain ⟨r, hr⟩ := hle
  have hsr : M.scalar x = algebraMap (Localization.AtPrime tIdeal) (FractionRing lamHalf) r := by
    apply mul_right_cancel₀ hdenK
    rw [hs, IsScalarTower.algebraMap_apply lamHalf (Localization.AtPrime tIdeal)
      (FractionRing lamHalf) num, hr, map_mul, ← IsScalarTower.algebraMap_apply, mul_comm]
  obtain ⟨⟨n', d'⟩, hnd⟩ := IsLocalization.mk'_surjective tIdeal.primeCompl r
  change IsLocalization.mk' (Localization.AtPrime tIdeal) n' d' = r at hnd
  have hspec := IsLocalization.mk'_spec (Localization.AtPrime tIdeal) n' d'
  rw [hnd] at hspec
  have hK : M.scalar x * algebraMap lamHalf (FractionRing lamHalf) d' =
      algebraMap lamHalf (FractionRing lamHalf) n' := by
    rw [hsr, IsScalarTower.algebraMap_apply lamHalf (Localization.AtPrime tIdeal)
      (FractionRing lamHalf) (d' : lamHalf), IsScalarTower.algebraMap_apply lamHalf
      (Localization.AtPrime tIdeal) (FractionRing lamHalf) n', ← map_mul, hspec]
  have hd0 : PowerSeries.constantCoeff ((d' : lamHalf) : PowerSeries ℚ_[2]) ≠ 0 := by
    intro h0
    apply d'.2
    show (d' : lamHalf) ∈
      RingHom.ker ((PowerSeries.constantCoeff (R := ℚ_[2])).comp lamHalf.subtype)
    exact RingHom.mem_ker.mpr h0
  exact exists_rep_of_constantCoeff_ne_zero hd0 hK

end ZInQ.Manuscript.RC.Even.AppE
