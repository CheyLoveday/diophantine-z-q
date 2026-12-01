import ZInQKernel.Contrib.OneProof.K16CoeffSheaf

/-! # Inertia at a deleted odd place fixes the `2`-power roots of unity

Let `v` be a deleted odd place, `D_v ⊆ Gal(Ω'/Frac O_v)` the decomposition group of the
valuation ring `O_{Ω'}` (the integral closure of the strict henselization in `Ω'`) and
`I_v ⊆ D_v` its inertia subgroup.

* `eq_one_of_residue_eq_one_of_pow_two_pow`: in a local domain in which `2` is a unit, an
  element `w` with `w ^ (2 ^ k) = 1` and residue `1` equals `1`.
* `katoOddPlaceI_fix_twoPowRoot`: every `δ ∈ I_v` fixes every `z ∈ Ω'` with `z ^ (2 ^ k) = 1`.
  Proof: `z` and `δ z` lie in `O_{Ω'}`; `w = δ z · z^(2^k - 1)` satisfies `w ^ (2 ^ k) = 1` and
  `w ≡ 1` modulo the maximal ideal (as `δ` acts trivially on the residue field), and `2` is a unit
  in `O_{Ω'}` because it is a unit in the strict henselization (`v` is odd). Hence `w = 1`, so
  `δ z = z`.
* `katoOddPlaceDecompEquiv_symm_apply`: the element of `Gal(Ω'/Frac O^h_v)` corresponding to
  `δ ∈ D_v` acts on `Ω'` as `δ` does; `katoOddPlaceDecompEquiv_symm_fix_twoPowRoot` is the
  resulting form of the main lemma.
* `OddPlaceEmbedding.ρ_fix_twoPowRoot`: for embedding data `E`, `ρ_v(δ)` fixes the `2`-power
  roots of unity of `Ω_K`, for `δ ∈ I_v` (from `ε ∘ ρ_v(δ) = δ ∘ ε` and injectivity of `ε`).
-/

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.KatoSupport

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section Roots

/-- In a local domain in which `2` is a unit, an element with residue `1` whose `2 ^ k`-th power
is `1` equals `1`. -/
theorem eq_one_of_residue_eq_one_of_pow_two_pow {A : Type*} [CommRing A] [IsDomain A]
    [IsLocalRing A] (h2 : IsUnit (2 : A)) {w : A} (hw : residue A w = 1) :
    ∀ k : ℕ, w ^ (2 ^ k) = 1 → w = 1
  | 0, h => by simpa using h
  | k + 1, h => by
    have hu : w ^ 2 ^ k * w ^ 2 ^ k = 1 := by
      rw [← pow_add, ← two_mul, ← pow_succ']
      exact h
    rcases mul_self_eq_one_iff.mp hu with h1 | h1
    · exact eq_one_of_residue_eq_one_of_pow_two_pow h2 hw k h1
    · exfalso
      have hr : residue A (w ^ 2 ^ k) = 1 := by rw [map_pow, hw, one_pow]
      rw [h1, map_neg, map_one] at hr
      have h2r : residue A 2 = 0 := by
        rw [map_ofNat]
        linear_combination -hr
      exact (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff 2).mp h2r) h2

end Roots

section OddPlace

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω] in
/-- **Inertia fixes the `2`-power roots of unity of `Ω'`.** -/
theorem katoOddPlaceI_fix_twoPowRoot (δ : katoOddPlaceD K v Ω Ω')
    (hδ : δ ∈ katoOddPlaceI K v Ω Ω') (k : ℕ) (z : Ω') (hz : z ^ (2 ^ k) = 1) :
    (δ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) z = z := by
  have hzO : z ∈ StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω' := by
    rw [StrictHenselizationGalois.mem_integralClosureValuationSubring_iff]
    refine IsIntegral.of_pow (pow_pos two_pos k) ?_
    rw [hz]
    exact isIntegral_one
  obtain ⟨zO, hzO_def⟩ : ∃ zO : StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω',
      (zO : Ω') = z := ⟨⟨z, hzO⟩, rfl⟩
  have h2 : IsUnit (2 : StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω') := by
    have h := (katoOddPlaceStrict_two_isUnit K v Ω).map (StrictHenselizationGalois.toO
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω')
    rwa [map_ofNat, map_ofNat] at h
  have hg : MulSemiringAction.toRingAut (katoOddPlaceD K v Ω Ω')
      (ResidueField (StrictHenselizationGalois.integralClosureValuationSubring
        (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω')) δ = 1 := hδ
  have hres : ∀ x : StrictHenselizationGalois.integralClosureValuationSubring
      (katoOddPlaceLocalRing K v) Ω (FractionRing (katoOddPlaceStrict K v Ω)) Ω',
      residue _ (δ • x) = residue _ x := by
    intro x
    rw [ResidueField.residue_smul]
    exact congrArg (fun e : RingAut _ => e (residue _ x)) hg
  have hn : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hzk : zO ^ 2 ^ k = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, hzO_def, hz]
    rfl
  have hdk : (δ • zO) ^ 2 ^ k = 1 := by
    rw [← smul_pow', hzk, smul_one]
  have hw : residue _ (δ • zO * zO ^ (2 ^ k - 1)) = 1 := by
    rw [map_mul, hres, ← map_mul, ← pow_succ', Nat.sub_add_cancel hn, hzk, map_one]
  have hwk : (δ • zO * zO ^ (2 ^ k - 1)) ^ 2 ^ k = 1 := by
    rw [mul_pow, hdk, one_mul, ← pow_mul, mul_comm, pow_mul, hzk, one_pow]
  have hw1 := eq_one_of_residue_eq_one_of_pow_two_pow h2 hw k hwk
  have hfix : δ • zO = zO := by
    calc δ • zO = δ • zO * zO ^ 2 ^ k := by rw [hzk, mul_one]
      _ = (δ • zO * zO ^ (2 ^ k - 1)) * zO := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
      _ = zO := by rw [hw1, one_mul]
  rw [← hzO_def]
  exact congrArg Subtype.val hfix

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω] in
/-- The element of `Gal(Ω'/Frac O^h_v)` corresponding to `δ ∈ D_v` acts on `Ω'` as `δ`. -/
theorem katoOddPlaceDecompEquiv_symm_apply (δ : katoOddPlaceD K v Ω Ω') (x : Ω') :
    (katoOddPlaceDecompEquiv K v Ω Ω').symm δ x =
      (δ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) x := by
  have h := congrArg (fun g : katoOddPlaceD K v Ω Ω' =>
    (g : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) x)
    ((katoOddPlaceDecompEquiv K v Ω Ω').apply_symm_apply δ)
  exact h

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω] in
/-- **Inertia fixes the `2`-power roots of unity**, in the form used by `OddPlaceEmbedding`. -/
theorem katoOddPlaceDecompEquiv_symm_fix_twoPowRoot (δ : katoOddPlaceD K v Ω Ω')
    (hδ : δ ∈ katoOddPlaceI K v Ω Ω') (k : ℕ) (z : Ω') (hz : z ^ (2 ^ k) = 1) :
    (katoOddPlaceDecompEquiv K v Ω Ω').symm δ z = z := by
  rw [katoOddPlaceDecompEquiv_symm_apply]
  exact katoOddPlaceI_fix_twoPowRoot v Ω Ω' δ hδ k z hz

variable {v Ω Ω'} {ΩK : Type} [Field ΩK] [Algebra K ΩK]

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω] in
/-- **`ρ_v(δ)` fixes the `2`-power roots of unity of `Ω_K`** for `δ` in the inertia group. -/
theorem OddPlaceEmbedding.ρ_fix_twoPowRoot (E : OddPlaceEmbedding v Ω Ω' ΩK)
    (δ : katoOddPlaceD K v Ω Ω') (hδ : δ ∈ katoOddPlaceI K v Ω Ω') (k : ℕ) (y : ΩK)
    (hy : y ^ (2 ^ k) = 1) : E.ρ δ y = y := by
  apply E.ε.injective
  rw [E.hρε]
  exact katoOddPlaceDecompEquiv_symm_fix_twoPowRoot v Ω Ω' δ hδ k (E.ε y)
    (by rw [← map_pow, hy, map_one])

end OddPlace

end ZInQ.Contrib.K16CoeffSheaf
