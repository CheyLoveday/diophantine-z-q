import ZInQKernel.Contrib.OneProof.RC.Even.EvenSource
import ZInQKernel.Contrib.OneProof.RC.Even.K2Length

/-!
# Theorem 5.3, Lane RC11-even: `charEval_mem` from (E.4a) at the height-one primes

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, proof of Proposition
`ex:app-even-scalar` (tex 7545–7592). In `EvenFamilyOutput` (`EvenSource.lean`) the field
`charEval_mem` ("every constituent `u_x` lies in `A = Λ[1/2]`: (E.4a) from (K2) at every
height-one prime, then the intersection of the height-one valuation rings of the normal domain
`A`") is part of the ELLIOT step. This file proves it from:

* `HeightOneDVR` and `KrullIntersection`: two facts of commutative algebra about the Noetherian
  normal domain `A`. The localizations at height-one primes are DVRs, and `A` is the intersection
  of these localizations. `LamHalfKrull.lean` proves the first (`heightOneDVR`). It derives the
  second from the general statement for Noetherian normal domains (`KrullNoetherianNormal`,
  `krullIntersection_of_noetherianNormal`).
* `E4aPrimeData` (ELLIOT, one for each constituent and each height-one prime): over `R = A_𝔭`,
  the inputs of the ¶8 length calculation and of (E.4a) (`appE_E4a_of_cone`), and the
  determinant identity `(∏_i a_i) u_x = 2 α w` with `w ∈ R^×` (tex 7578–7583). It also records
  that `u_x` lies in the fraction field of `A`.

`EvenFamilyOutputH1` is `EvenFamilyOutput` with `charEval_mem` replaced by the height-one data.
`appEOutputs_of_H1` and `evenScalar32_of_H1` (PROVED) recover `AppEOutputs` and (3.2) from it
and these two statements. This is a count-neutral refinement inside Lane RC11-even. One ELLIOT
field becomes the ELLIOT height-one data, two statements of commutative algebra and proved steps.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open PowerSeries

attribute [local instance] Nat.fact_prime_two

/-! ## `A = Λ[1/2]` as a subring of `ℚ₂[[t]]` -/

theorem InLamHalf.zero : InLamHalf (0 : PowerSeries ℚ_[2]) :=
  ⟨0, fun n => by simp⟩

theorem InLamHalf.one : InLamHalf (1 : PowerSeries ℚ_[2]) :=
  ⟨0, fun n => by
    rw [pow_zero, one_mul, coeff_one]
    split_ifs <;> simp⟩

theorem InLamHalf.mul {u v : PowerSeries ℚ_[2]} (hu : InLamHalf u) (hv : InLamHalf v) :
    InLamHalf (u * v) := by
  obtain ⟨e, he⟩ := hu
  obtain ⟨e', he'⟩ := hv
  refine ⟨e + e', fun n => ?_⟩
  rw [coeff_mul, Finset.mul_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun p _ => ?_)
  have h : (2 : ℚ_[2]) ^ (e + e') * (coeff p.1 u * coeff p.2 v) =
      ((2 : ℚ_[2]) ^ e * coeff p.1 u) * ((2 : ℚ_[2]) ^ e' * coeff p.2 v) := by
    rw [pow_add]
    ring
  rw [h, norm_mul]
  calc ‖(2 : ℚ_[2]) ^ e * coeff p.1 u‖ * ‖(2 : ℚ_[2]) ^ e' * coeff p.2 v‖ ≤ 1 * 1 :=
        mul_le_mul (he _) (he' _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `A = Λ[1/2]`: power series over `ℚ₂` with bounded denominators. -/
def lamHalf : Subring (PowerSeries ℚ_[2]) where
  carrier := {u | InLamHalf u}
  mul_mem' := InLamHalf.mul
  one_mem' := InLamHalf.one
  add_mem' := InLamHalf.add
  zero_mem' := InLamHalf.zero
  neg_mem' := InLamHalf.neg

theorem mem_lamHalf {u : PowerSeries ℚ_[2]} : u ∈ lamHalf ↔ InLamHalf u := Iff.rfl

/-! ## Two facts of commutative algebra about `A` -/

/-- **The height-one localizations of `A` are DVRs** (proved as `heightOneDVR` in
`LamHalfKrull.lean`). -/
def HeightOneDVR : Prop :=
  ∀ (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
    IsDiscreteValuationRing (Localization.AtPrime 𝔭)

/-- **Krull's intersection for `A`** (derived from `KrullNoetherianNormal` in
`LamHalfKrull.lean`). A power series that lies in
every height-one localization of `A` lies in `A`. Here "`u ∈ A_𝔭`" means `s u ∈ A` for some
`s ∈ A` outside `𝔭`. -/
def KrullIntersection : Prop :=
  ∀ u : PowerSeries ℚ_[2],
    (∀ (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      ∃ s : lamHalf, s ∉ 𝔭 ∧ InLamHalf ((s : PowerSeries ℚ_[2]) * u)) →
    InLamHalf u

/-! ## (E.4a) at one height-one prime -/

/-- The valuation of a finite product in a DVR is the sum of the valuations (PROVED). -/
theorem addVal_prod {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R) :
    IsDiscreteValuationRing.addVal R (∏ i ∈ s, f i) = ∑ i ∈ s, IsDiscreteValuationRing.addVal R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, IsDiscreteValuationRing.addVal_mul, ih]

/-- **(E.4a) at one height-one prime** (ELLIOT; tex 7545–7589). Over `R = A_𝔭`:
the inputs of `appE_E4a_of_cone`, namely the ¶8 length calculation (`appE_K2_of_cone`) and the
free model `[F¹ → F²]` of `C^+_x ⊗ R`, together with `u_x = num/den` in the fraction field of
`A` and the determinant identity `num · ∏_i a_i = 2 α w · den` in `R` with `w ∈ R^×`, where `a_i`
are the Smith coefficients of the free model and `α = F_2 F_bad Q_χ (e y)`. -/
structure E4aPrimeData (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime 𝔭)] (ux : PowerSeries ℚ_[2]) where
  Mj : Type
  Mfull : Type
  H2j : Type
  H2full : Type
  H2loc : Type
  [acgMj : AddCommGroup Mj]
  [modMj : Module (Localization.AtPrime 𝔭) Mj]
  [acgMfull : AddCommGroup Mfull]
  [modMfull : Module (Localization.AtPrime 𝔭) Mfull]
  [acgH2j : AddCommGroup H2j]
  [modH2j : Module (Localization.AtPrime 𝔭) H2j]
  [acgH2full : AddCommGroup H2full]
  [modH2full : Module (Localization.AtPrime 𝔭) H2full]
  [acgH2loc : AddCommGroup H2loc]
  [modH2loc : Module (Localization.AtPrime 𝔭) H2loc]
  ι : Type
  [finι : Fintype ι]
  W : ι → Type
  [acgW : ∀ q, AddCommGroup (W q)]
  [modW : ∀ q, Module (Localization.AtPrime 𝔭) (W q)]
  [freeW : ∀ q, Module.Free (Localization.AtPrime 𝔭) (W q)]
  [finW : ∀ q, Module.Finite (Localization.AtPrime 𝔭) (W q)]
  φ : ∀ q, W q →ₗ[Localization.AtPrime 𝔭] W q
  hφ : ∀ q, Function.Injective (φ q)
  e : Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭
  y : Mj
  hy : y ≠ 0
  f₁ : Mj →ₗ[Localization.AtPrime 𝔭] Mfull
  hf₁ : Function.Injective f₁
  π₁ : Mfull →ₗ[Localization.AtPrime 𝔭] (∀ q, LinearMap.ker (φ q))
  h₁ : Function.Exact f₁ π₁
  f₂ : H2j →ₗ[Localization.AtPrime 𝔭] H2full
  c₂ : H2full →ₗ[Localization.AtPrime 𝔭] (∀ q, W q ⧸ LinearMap.range (φ q))
  hex : Function.Exact f₂ c₂
  loc : H2j →ₗ[Localization.AtPrime 𝔭] H2loc
  hK15 : Module.length (Localization.AtPrime 𝔭) (LinearMap.ker loc) ≤
    Module.length (Localization.AtPrime 𝔭)
      (Localization.AtPrime 𝔭 ⧸ Ideal.span {e y})
  F₂ : Localization.AtPrime 𝔭
  hF₂0 : F₂ ≠ 0
  hF₂ : Module.length (Localization.AtPrime 𝔭) H2loc ≤
    Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {F₂})
  type : ι → OddPrimeType
  E : ι → Localization.AtPrime 𝔭
  hactive : ∀ q, type q = .activeGood → IsUnit (LinearMap.det (φ q))
  hinactive : ∀ q, type q = .inactiveGood → LinearMap.det (φ q) = E q
  hE0 : ∀ q, type q = .inactiveGood → E q ≠ 0
  Fbad : Localization.AtPrime 𝔭
  hFbad0 : Fbad ≠ 0
  hFbad : ∑ q ∈ Finset.univ.filter (fun q => type q = .oldBad),
    Module.length (Localization.AtPrime 𝔭)
      (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det (φ q)}) ≤
    Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {Fbad})
  z : Mfull
  hE1 : z = f₁ ((F₂ * Fbad *
    ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) • y)
  F1 : Type
  F2 : Type
  [acgF1 : AddCommGroup F1]
  [modF1 : Module (Localization.AtPrime 𝔭) F1]
  [acgF2 : AddCommGroup F2]
  [modF2 : Module (Localization.AtPrime 𝔭) F2]
  d : F1 →ₗ[Localization.AtPrime 𝔭] F2
  κ : Type
  [finκ : Fintype κ]
  bF : Module.Basis κ (Localization.AtPrime 𝔭) F2
  hd : Module.finrank (Localization.AtPrime 𝔭) (LinearMap.range d) =
    Module.finrank (Localization.AtPrime 𝔭) F2
  eH2 : H2full ≃ₗ[Localization.AtPrime 𝔭] (F2 ⧸ LinearMap.range d)
  /-- `u_x = num/den` with `num, den ∈ A`, `den ≠ 0` -/
  num : lamHalf
  den : lamHalf
  den_ne : den ≠ 0
  hfrac : (den : PowerSeries ℚ_[2]) * ux = num
  /-- the determinant identity of (E.4)/(E.4a) -/
  w : (Localization.AtPrime 𝔭)ˣ
  hdet : algebraMap lamHalf (Localization.AtPrime 𝔭) num *
      ∏ i, Submodule.smithNormalFormCoeffs bF hd i =
    2 * ((F₂ * Fbad * ∏ q ∈ Finset.univ.filter (fun q => type q = .inactiveGood), E q) *
      e y) * w * algebraMap lamHalf (Localization.AtPrime 𝔭) den

attribute [instance] E4aPrimeData.acgMj E4aPrimeData.modMj E4aPrimeData.acgMfull
  E4aPrimeData.modMfull E4aPrimeData.acgH2j E4aPrimeData.modH2j E4aPrimeData.acgH2full
  E4aPrimeData.modH2full E4aPrimeData.acgH2loc E4aPrimeData.modH2loc E4aPrimeData.finι
  E4aPrimeData.acgW E4aPrimeData.modW E4aPrimeData.freeW E4aPrimeData.finW
  E4aPrimeData.acgF1 E4aPrimeData.modF1 E4aPrimeData.acgF2 E4aPrimeData.modF2
  E4aPrimeData.finκ

/-- **(E.4a) gives `u_x ∈ A_𝔭`** (PROVED): the ¶8 length calculation gives (K2), hence
`Σ_i v(a_i) ≤ v(α)` (`appE_E4a_of_cone`). So `∏_i a_i` divides `α` in the DVR `R`, and the
determinant identity writes `u_x = num/den` as an element of `R = A_𝔭`. -/
theorem E4aPrimeData.mem {𝔭 : Ideal lamHalf} [𝔭.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime 𝔭)] {ux : PowerSeries ℚ_[2]}
    (D : E4aPrimeData 𝔭 ux) :
    ∃ s : lamHalf, s ∉ 𝔭 ∧ InLamHalf ((s : PowerSeries ℚ_[2]) * ux) := by
  classical
  set R := Localization.AtPrime 𝔭
  set c := D.F₂ * D.Fbad *
    ∏ q ∈ Finset.univ.filter (fun q => D.type q = .inactiveGood), D.E q with hc
  set a := Submodule.smithNormalFormCoeffs D.bF D.hd with ha
  set P := ∏ i, a i with hP
  set α := c * D.e D.y with hα
  -- (E.4a): `Σ v(a_i) ≤ v(α)`
  have hE4a := appE_E4a_of_cone D.φ D.hφ D.e D.y D.hy D.f₁ D.hf₁ D.π₁ D.h₁ D.f₂ D.c₂ D.hex
    D.loc D.hK15 D.F₂ D.hF₂0 D.hF₂ D.type D.E D.hactive D.hinactive D.hE0 D.Fbad D.hFbad0
    D.hFbad D.z D.hE1 D.d D.bF D.hd D.eH2 _ rfl
  have hle : ∑ i, ((IsDiscreteValuationRing.addVal R (a i)).toNat : ℤ) ≤
      ((IsDiscreteValuationRing.addVal R α).toNat : ℤ) := sub_nonneg.mp hE4a.2
  have ha0 : ∀ i, a i ≠ 0 := fun i => Submodule.smithNormalFormCoeffs_ne_zero D.bF D.hd i
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha0 i)
  have hey : D.e D.y ≠ 0 := fun h => D.hy (D.e.injective (h.trans D.e.map_zero.symm))
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero (mul_ne_zero D.hF₂0 D.hFbad0) ?_
    rw [Finset.prod_ne_zero_iff]
    intro q hq
    exact D.hE0 q (by simpa using hq)
  have hα0 : α ≠ 0 := mul_ne_zero hc0 hey
  -- `∏ a_i ∣ α`
  have hvP : IsDiscreteValuationRing.addVal R P =
      ∑ i, IsDiscreteValuationRing.addVal R (a i) := by
    rw [hP]
    exact addVal_prod _ _
  have hdvd : P ∣ α := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hvP]
    have hfin : ∀ i, IsDiscreteValuationRing.addVal R (a i) =
        ((IsDiscreteValuationRing.addVal R (a i)).toNat : ℕ∞) :=
      fun i => (ENat.natCast_toNat (addVal_ne_top' (ha0 i))).symm
    have hfinα : IsDiscreteValuationRing.addVal R α =
        ((IsDiscreteValuationRing.addVal R α).toNat : ℕ∞) :=
      (ENat.natCast_toNat (addVal_ne_top' hα0)).symm
    rw [Finset.sum_congr rfl (fun i _ => hfin i), hfinα, ← Nat.cast_sum]
    exact_mod_cast hle
  obtain ⟨β, hβ⟩ := hdvd
  -- cancel `∏ a_i` in the determinant identity: `num = (2 β w) den` in `R`
  have hdet := D.hdet
  rw [← hc, ← hα, hβ] at hdet
  have hnum : algebraMap lamHalf R D.num =
      (2 * β * (D.w : R)) * algebraMap lamHalf R D.den := by
    have h' : algebraMap lamHalf R D.num * P =
        ((2 * β * (D.w : R)) * algebraMap lamHalf R D.den) * P := by
      rw [hdet]
      ring
    exact mul_right_cancel₀ hP0 h'
  -- write `2 β w = r / s` with `s ∉ 𝔭`
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl (2 * β * (D.w : R))
  have hinj : Function.Injective (algebraMap lamHalf R) :=
    IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors 𝔭)
  have hcross : D.num * (s : lamHalf) = r * D.den := by
    apply hinj
    rw [map_mul, map_mul, hnum, ← hrs]
    calc IsLocalization.mk' R r s * algebraMap lamHalf R D.den * algebraMap lamHalf R (s : lamHalf)
        = (IsLocalization.mk' R r s * algebraMap lamHalf R (s : lamHalf)) *
            algebraMap lamHalf R D.den := by ring
      _ = algebraMap lamHalf R r * algebraMap lamHalf R D.den := by
        rw [IsLocalization.mk'_spec]
  refine ⟨s, s.2, ?_⟩
  -- in `ℚ₂[[t]]`: `den · (s u_x − r) = 0`, so `s u_x = r ∈ A`
  have hden : (D.den : PowerSeries ℚ_[2]) ≠ 0 := fun h => D.den_ne (Subtype.ext h)
  have hps : (D.den : PowerSeries ℚ_[2]) * (((s : lamHalf) : PowerSeries ℚ_[2]) * ux) =
      (D.den : PowerSeries ℚ_[2]) * (r : PowerSeries ℚ_[2]) := by
    have h1 := congrArg (fun t : lamHalf => (t : PowerSeries ℚ_[2])) hcross
    simp only [Subring.coe_mul] at h1
    rw [← D.hfrac] at h1
    calc (D.den : PowerSeries ℚ_[2]) * (((s : lamHalf) : PowerSeries ℚ_[2]) * ux)
        = (D.den : PowerSeries ℚ_[2]) * ux * ((s : lamHalf) : PowerSeries ℚ_[2]) := by ring
      _ = (r : PowerSeries ℚ_[2]) * (D.den : PowerSeries ℚ_[2]) := h1
      _ = (D.den : PowerSeries ℚ_[2]) * (r : PowerSeries ℚ_[2]) := by ring
  have heq := mul_left_cancel₀ hden hps
  rw [heq]
  exact r.2

/-! ## The refined family output -/

/-- **`EvenFamilyOutput` with `charEval_mem` refined** (ELLIOT; tex 6846–7787): the same
fields, except that the membership of every constituent in `A` is replaced by the height-one
data `heightOne`, one `E4aPrimeData` for each constituent and each height-one prime. -/
structure EvenFamilyOutputH1 (hD : HeightOneDVR) (E : WeierstrassCurve ℚ) (N : ℕ)
    (L : CentralNormalization E) (cE : ℕ) (CE Cfix Cg Cr Ce : ℤ) (fam : BinaryFamily N) where
  u : (Fin fam.b → ZMod 2) → PowerSeries ℚ_[2]
  heightOne : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (h : 𝔭.height = 1), @E4aPrimeData 𝔭 _ (hD 𝔭 h) (charEval u x)
  outer : ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
    ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • u g)
  const : ∀ x, CorankZero E (fam.h x) → L.Lstar (fam.h x) ≠ 0 →
    ∃ O : ConstituentOutput (activePrimes (fam.h x) N) (unusedPrimes fam.support (fam.h x))
      (2 * N).primeFactors CE Cfix Cg Cr Ce,
      O.len.v2u = (central (charEval u x)).valuation ∧
      O.v2L = padicValRat 2 (L.Lstar (fam.h x)) ∧ O.len.s = shaLen E (fam.h x)
  zero_iff : ∀ x, CorankZero E (fam.h x) → (central (charEval u x) = 0 ↔ L.Lstar (fam.h x) = 0)

/-- **`charEval_mem` from the height-one data** (PROVED): (E.4a) at every height-one prime,
then Krull's intersection. -/
theorem EvenFamilyOutputH1.charEval_mem {hD : HeightOneDVR} {E : WeierstrassCurve ℚ} {N : ℕ}
    {L : CentralNormalization E} {cE : ℕ} {CE Cfix Cg Cr Ce : ℤ} {fam : BinaryFamily N}
    (O : EvenFamilyOutputH1 hD E N L cE CE Cfix Cg Cr Ce fam) (hK : KrullIntersection) :
    ∀ x, InLamHalf (charEval O.u x) := fun x =>
  hK _ (fun 𝔭 _ h => @E4aPrimeData.mem 𝔭 _ (hD 𝔭 h) _ (O.heightOne x 𝔭 h))

/-- The refined output gives the original one (PROVED). -/
def EvenFamilyOutputH1.toEvenFamilyOutput {hD : HeightOneDVR} {E : WeierstrassCurve ℚ}
    {N : ℕ} {L : CentralNormalization E} {cE : ℕ} {CE Cfix Cg Cr Ce : ℤ} {fam : BinaryFamily N}
    (O : EvenFamilyOutputH1 hD E N L cE CE Cfix Cg Cr Ce fam) (hK : KrullIntersection) :
    EvenFamilyOutput E N L cE CE Cfix Cg Cr Ce fam where
  u := O.u
  charEval_mem := O.charEval_mem hK
  outer := O.outer
  const := O.const
  zero_iff := O.zero_iff

/-- **Appendix E with the height-one refinement** (ELLIOT): `AppEOutputs` with
`EvenFamilyOutputH1` in place of `EvenFamilyOutput`. -/
def AppEOutputsH1 (hD : HeightOneDVR) (E : WeierstrassCurve ℚ) (N : ℕ)
    (L : CentralNormalization E) : Prop :=
  ∃ (cE : ℕ) (CE Cfix Cg Cr Ce : ℤ), 0 ≤ CE ∧ 0 ≤ Cfix ∧ 0 ≤ Cg ∧ 0 ≤ Cr ∧ 0 ≤ Ce ∧
    ∀ fam : BinaryFamily N, Nonempty (EvenFamilyOutputH1 hD E N L cE CE Cfix Cg Cr Ce fam)

/-- **`AppEOutputs` from the refined outputs and Krull** (PROVED). -/
theorem appEOutputs_of_H1 {hD : HeightOneDVR} (hK : KrullIntersection) {E : WeierstrassCurve ℚ}
    {N : ℕ} {L : CentralNormalization E} (h : AppEOutputsH1 hD E N L) : AppEOutputs E N L := by
  obtain ⟨cE, CE, Cfix, Cg, Cr, Ce, h1, h2, h3, h4, h5, hfam⟩ := h
  exact ⟨cE, CE, Cfix, Cg, Cr, Ce, h1, h2, h3, h4, h5,
    fun fam => (hfam fam).map (fun O => O.toEvenFamilyOutput hK)⟩

/-- **(3.2) from the refined Appendix E output** (PROVED). -/
theorem evenScalar32_of_H1 {hD : HeightOneDVR} (hK : KrullIntersection) {E : WeierstrassCurve ℚ}
    {N : ℕ} (hN : N ≠ 0) {L : CentralNormalization E} (h : AppEOutputsH1 hD E N L) :
    EvenScalar32 E N L :=
  evenScalar32_of_appE hN (appEOutputs_of_H1 hK h)

end ZInQ.Manuscript.RC.Even
