import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.FrobeniusDet

/-!
# The two moving places: conjugacy of the Tate-module Frobenius matrices

Manuscript `diophantine_zq.tex`, the moving prime `r_i` split in `K` with its two places
(tex 4066–4072). The leaf asks for `hFrGal` and `hFrGal'`: the same integral Frobenius `FrZ` is
conjugate to the Tate-module Frobenius at both places above `r`. This file proves the conjugacy
from the Néron–Ogg–Shafarevich criterion only.

* `integersEquiv_smul`, `zPrime`, `zPrime_isPrime`, `intCast_mem_zPrime`, `under_zPrime`,
  `zPrime_isMaximal`, `card_int_quot`, `isArithFrobAt_zPrime` (definitions, PROVED): transport of
  a local Frobenius lift at a degree-one place to an arithmetic Frobenius over `ℤ` in `Gal(ℚ̄/ℚ)`.
* `TateInertiaTrivialPrint` (PRINT, UNREAD): Silverman AEC, Theorem VII.7.1.
* **`localTate_conj_of_inertia`** (PROVED from the print).
* **`secondPlaceFrobeniusConj_of_inertia`** (PROVED): the isolated gap `SecondPlaceFrobeniusConj`
  of file `Frobenius` follows from the print.

Kinds: one PRINT leaf (UNREAD), definitions and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Blocks

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.AddressGenuine (Zbar coe_smul_Zbar exists_smul_eq_of_isMaximal)
open ZInQ.Contrib.RC53Assist.FrobeniusMatch (integersEquiv localPrime localPrime_under
  localPrime_isPrime decompMap_isArithFrobAt)
open ZInQ.Manuscript.RC.KummerMaps (tateGalToQ tateAlgEquiv tateGalToQ_apply)
open ZInQ.Manuscript.RC.SelmerComplex (Places Gloc urRes decompMap)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr frobElt_eUr)
open ZInQ.Contrib.RC53Assist.Calibration (localTateMatrix)
open ZInQ.Manuscript.RC.TateWiring (tateMatrix tateMatrix_mul tateMatrix_one)
open ZInQ.Contrib.CloudB3RC53.Calibration (E0Z)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

/-- The integers comparison `𝓞(K̄) ≃ ℤ̄` intertwines `τ` and `tateGalToQ τ`. PROVED. -/
theorem integersEquiv_smul {K : Type} [Field K] [NumberField K] (τ : Gal(AlgebraicClosure K/K))
    (y : 𝓞 (AlgebraicClosure K)) :
    integersEquiv (tateAlgEquiv K) (τ • y) =
      tateGalToQ (tateAlgEquiv K) τ • (integersEquiv (tateAlgEquiv K) y : Zbar) := by
  apply Subtype.ext
  erw [coe_smul_Zbar]
  have hc : ∀ z : 𝓞 (AlgebraicClosure K), ((integersEquiv (tateAlgEquiv K) z : Zbar) :
      ZInQ.Manuscript.RC.PrintsArith.Qbar) = tateAlgEquiv K (z : AlgebraicClosure K) :=
    fun z => by unfold integersEquiv; exact RingOfIntegers.mapRingEquiv_apply (tateAlgEquiv K).toRingEquiv z
  erw [hc, hc, tateGalToQ_apply, AlgEquiv.symm_apply_apply]
  rfl


/-- The prime of `ℤ̄` corresponding to the local prime of `𝓞(K̄)` at a place `w`. Definition. -/
noncomputable def zPrime {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : Ideal Zbar :=
  (localPrime w).comap
    ((integersEquiv (tateAlgEquiv K)).symm : ZInQ.Contrib.ChebFD.C10.Zbar →+* 𝓞 (AlgebraicClosure K))

/-- It is prime. PROVED. -/
theorem zPrime_isPrime {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    (zPrime w).IsPrime := by
  have := localPrime_isPrime w
  exact Ideal.comap_isPrime _ _

/-- It contains every rational prime lying in `w`. PROVED. -/
theorem intCast_mem_zPrime {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    (r : ℕ) (hw : ((r : ℕ) : 𝓞 K) ∈ w.asIdeal) : (((r : ℤ) : Zbar)) ∈ zPrime w := by
  rw [zPrime, Ideal.mem_comap, RingHom.coe_coe, map_intCast]
  have h : ((r : ℕ) : 𝓞 K) ∈ (localPrime w).under (𝓞 K) := by rw [localPrime_under]; exact hw
  rw [Ideal.under, Ideal.mem_comap, map_natCast] at h
  exact_mod_cast h

/-- Its contraction to `ℤ` is `(r)`. PROVED. -/
theorem under_zPrime {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    (r : ℕ) (hr : r.Prime) (hw : ((r : ℕ) : 𝓞 K) ∈ w.asIdeal) :
    (zPrime w).under ℤ = Ideal.span {((r : ℕ) : ℤ)} := by
  have hmax : (Ideal.span {((r : ℕ) : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hr).irreducible
  have hp := zPrime_isPrime w
  symm
  apply hmax.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _))
  rw [Ideal.span_le, Set.singleton_subset_iff]
  show _ ∈ Ideal.comap _ _
  rw [Ideal.mem_comap, map_natCast]
  exact_mod_cast intCast_mem_zPrime w r hw

/-- It is maximal. PROVED. -/
theorem zPrime_isMaximal {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    (r : ℕ) (hr : r.Prime) (hw : ((r : ℕ) : 𝓞 K) ∈ w.asIdeal) : (zPrime w).IsMaximal := by
  have hp := zPrime_isPrime w
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap ℤ Zbar)
    (fun x => Algebra.IsIntegral.isIntegral x) _ ?_
  have := under_zPrime w r hr hw
  rw [Ideal.under] at this
  rw [this]
  exact PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hr).irreducible

/-- `|ℤ/(r)| = r`. PROVED. -/
theorem card_int_quot (r : ℕ) (hr : r.Prime) : Nat.card (ℤ ⧸ Ideal.span {((r : ℕ) : ℤ)}) = r := by
  have : NeZero r := ⟨hr.ne_zero⟩
  rw [Nat.card_congr (Int.quotientSpanNatEquivZMod r).toEquiv, Nat.card_zmod]

/-- **The image in `Gal(ℚ̄/ℚ)` of a Frobenius lift at a degree-one place is an arithmetic
Frobenius over `ℤ` at the corresponding prime of `ℤ̄`.** PROVED. -/
theorem isArithFrobAt_zPrime {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    (φ : Gloc K w) (hφ : urRes K w φ = frobElt (eUr K w)) (r : ℕ) (hr : r.Prime)
    (hw : ((r : ℕ) : 𝓞 K) ∈ w.asIdeal) (hres : Nat.card (𝓞 K ⧸ w.asIdeal) = r) :
    IsArithFrobAt ℤ (tateGalToQ (tateAlgEquiv K) (decompMap K w φ)) (zPrime w) := by
  have hlift : TauCeti.IsArithFrobeniusLift (w.adicCompletion K) φ := by
    unfold TauCeti.IsArithFrobeniusLift
    rw [← frobElt_eUr]
    exact hφ
  have hF := decompMap_isArithFrobAt w φ hlift
  intro x
  rw [under_zPrime w r hr hw, card_int_quot r hr]
  have hx := hF ((integersEquiv (tateAlgEquiv K)).symm x)
  rw [localPrime_under, hres] at hx
  show (integersEquiv (tateAlgEquiv K)).symm _ ∈ localPrime w
  have hs : (integersEquiv (tateAlgEquiv K)).symm
      (tateGalToQ (tateAlgEquiv K) (decompMap K w φ) • x) =
      (@id Gal(AlgebraicClosure K/K) (decompMap K w φ)) • (integersEquiv (tateAlgEquiv K)).symm x := by
    apply (integersEquiv (tateAlgEquiv K)).injective
    rw [RingEquiv.apply_symm_apply, integersEquiv_smul, RingEquiv.apply_symm_apply]
    rfl
  simp only [MulSemiringAction.toAlgHom_apply, map_sub, map_pow] at hx ⊢
  rw [hs]
  exact hx

/-- **PRINT (UNREAD)**: Néron–Ogg–Shafarevich (Silverman AEC, 2nd ed., Theorem VII.7.1): if
`r ∤ Δ(E_ℤ)` (good reduction) then the inertia group at any prime of `ℤ̄` above `r` acts
trivially on `E[2^n]` for all `n` (`r` odd), hence on the `2`-adic Tate module. Definition
(Prop). -/
def TateInertiaTrivialPrint : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (Ez : WeierstrassCurve ℤ),
    Ez.map (Int.castRingHom ℚ) = E →
    ∀ (r : ℕ), r.Prime → r ≠ 2 → ¬ (r : ℤ) ∣ Ez.Δ →
    ∀ (Q : Ideal Zbar), Q.IsPrime → Q.under ℤ = Ideal.span {((r : ℕ) : ℤ)} →
    ∀ g ∈ Ideal.inertia ZInQ.Manuscript.RC.PrintsArith.GalQ Q, tateMatrix E g = 1

/-- **The Tate-module Frobenius matrices at two degree-one places above `r` are
`GL₂(ℤ₂)`-conjugate**, from the inertia print: the two primes of `ℤ̄` are `Gal(ℚ̄/ℚ)`-conjugate
(`exists_smul_eq_of_isMaximal`), conjugate Frobenius elements differ by inertia
(`IsArithFrobAt.mul_inv_mem_inertia`), and inertia acts trivially. PROVED. -/
theorem localTate_conj_of_inertia (hI : TateInertiaTrivialPrint) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (Ez : WeierstrassCurve ℤ) (hEz : Ez.map (Int.castRingHom ℚ) = E)
    {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hΔ : ¬ (r : ℤ) ∣ Ez.Δ)
    (w w' : Places K S) (φ : Gloc K w.1) (φ' : Gloc K w'.1)
    (hw : ((r : ℕ) : 𝓞 K) ∈ w.1.asIdeal) (hw' : ((r : ℕ) : 𝓞 K) ∈ w'.1.asIdeal)
    (hres : Nat.card (𝓞 K ⧸ w.1.asIdeal) = r) (hres' : Nat.card (𝓞 K ⧸ w'.1.asIdeal) = r)
    (hφ : urRes K w.1 φ = frobElt (eUr K w.1)) (hφ' : urRes K w'.1 φ' = frobElt (eUr K w'.1)) :
    ∃ P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
      localTateMatrix E w φ = (P : Matrix (Fin 2) (Fin 2) ℤ_[2]) * localTateMatrix E w' φ' *
        ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2]) := by
  set σ := tateGalToQ (tateAlgEquiv K) (decompMap K w.1 φ) with hσ
  set σ' := tateGalToQ (tateAlgEquiv K) (decompMap K w'.1 φ') with hσ'
  have hF := isArithFrobAt_zPrime w.1 φ hφ r hr hw hres
  have hF' := isArithFrobAt_zPrime w'.1 φ' hφ' r hr hw' hres'
  obtain ⟨g, hg⟩ := exists_smul_eq_of_isMaximal (zPrime_isMaximal w.1 r hr hw)
    (zPrime_isMaximal w'.1 r hr hw') hr (intCast_mem_zPrime w.1 r hw) (intCast_mem_zPrime w'.1 r hw')
  have h1 := hF.conj g
  rw [← hg] at h1
  have h2 := hF'.mul_inv_mem_inertia h1
  have h3 := hI E Ez hEz r hr hr2 hΔ (zPrime w'.1) (zPrime_isPrime w'.1)
    (under_zPrime w'.1 r hr hw') _ h2
  have key : tateMatrix E σ' = tateMatrix E g * tateMatrix E σ * tateMatrix E g⁻¹ := by
    have : σ' = (σ' * (g * σ * g⁻¹)⁻¹) * (g * σ * g⁻¹) := by group
    rw [this, tateMatrix_mul, h3, Matrix.one_mul, tateMatrix_mul, tateMatrix_mul]
  have hu1 : tateMatrix E g⁻¹ * tateMatrix E g = 1 := by
    rw [← tateMatrix_mul, inv_mul_cancel, tateMatrix_one]
  have hu2 : tateMatrix E g * tateMatrix E g⁻¹ = 1 := by
    rw [← tateMatrix_mul, mul_inv_cancel, tateMatrix_one]
  refine ⟨⟨tateMatrix E g⁻¹, tateMatrix E g, hu1, hu2⟩, ?_⟩
  show tateMatrix E σ = tateMatrix E g⁻¹ * tateMatrix E σ' * tateMatrix E g
  rw [key]
  simp only [← Matrix.mul_assoc]
  rw [hu1, Matrix.one_mul, Matrix.mul_assoc, hu1, Matrix.mul_one]

/-- **The second-place gap from the inertia print.** PROVED. -/
theorem secondPlaceFrobeniusConj_of_inertia (hI : TateInertiaTrivialPrint) (ℓ : ℕ)
    [(Ecurve ℓ).IsElliptic] : SecondPlaceFrobeniusConj ℓ := by
  intro K _ _ S r hr hΔ w w' φ φ' hw hw' hres hres' hφ hφ'
  have hr2 : r ≠ 2 := by
    rintro rfl
    apply hΔ
    rw [discriminant_E0Z]
    exact dvd_mul_of_dvd_left (by norm_num) _
  exact localTate_conj_of_inertia hI (Ecurve ℓ) (E0Z ℓ 1) (E0Z_map ℓ) r hr hr2 hΔ w w' φ φ'
    hw hw' hres hres' hφ hφ'

end ZInQ.Contrib.OneProof.Ms2Calibration.Blocks
