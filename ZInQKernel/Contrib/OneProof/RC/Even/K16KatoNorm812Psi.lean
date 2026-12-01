import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Cyc
import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Coind
import ZInQKernel.Contrib.OneProof.K16KatoSpLvlN
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9KC2
import ZInQKernel.HDecomp.Objects

/-! # `K_n = ℚ(ζ_{2^{n+2}})` inside `ℚ(μ_{2^{n+2} D})`, and the Galois group of the extension

For `D` odd and `m = 2^{n+2} D`:
* `katoKnCycEmb n m h` : `K_n →ₐ[ℚ] ℚ(μ_m)` (the world's embedding `katoGTEmb n` lands in `ℚ(μ_m)`),
  and the induced algebra / scalar-tower instances (`katoKnCycAlgebra`, local).
* `katoPsiQ D n = κ_D ∘ res : Gal(Ω/K_n) →* (ℤ/D)ˣ` : continuous, surjective, with kernel
  `Gal(Ω/ℚ(μ_m))` (PROVED: `katoPsiQ_continuous`, `katoPsiQ_surjective`, `katoPsiQ_ker`).
-/

open Polynomial
open NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

/-- The `σ`-fixed points of `Ω`, as an intermediate field over `ℚ`. -/
def katoFixIF (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) : IntermediateField ℚ katoGTOmega where
  carrier := {x | σ x = x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb]
  algebraMap_mem' r := σ.commutes r
  inv_mem' x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [map_inv₀, hx]

/-- An element of `Gal(Ω/ℚ)` fixing every `m`-th root of unity fixes `ℚ(μ_m)`. -/
theorem katoCycF_le_fix {m : ℕ} (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (h : ∀ ζ : katoGTOmega, ζ ^ m = 1 → σ ζ = ζ) : katoCycF m ≤ katoFixIF σ := by
  refine IntermediateField.adjoin_le_iff.mpr fun x hx => h x ?_
  rw [mem_rootSet] at hx
  have := hx.2
  simpa [sub_eq_zero] using this

/-- `m`-th roots of unity lie in `ℚ(μ_m)` (`m ≠ 0`). -/
theorem katoCycF_mem_of_pow {m : ℕ} (hm : m ≠ 0) {ζ : katoGTOmega} (hζ : ζ ^ m = 1) :
    ζ ∈ katoCycF m := by
  refine IntermediateField.subset_adjoin _ _ ?_
  rw [mem_rootSet]
  refine ⟨X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) 1, ?_⟩
  simp [hζ]

variable (n : ℕ)

/-- `katoGTEmb n ζ` is a primitive `2^{n+2}`-th root of unity. -/
theorem katoGTEmb_zeta_prim :
    IsPrimitiveRoot (katoGTEmb n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) (2 ^ (n + 2)) :=
  (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).map_of_injective (katoGTEmb n).injective

/-- Every `2^{n+2}`-th root of unity of `Ω` lies in the image of `K_n`. -/
theorem katoGTEmb_root {ξ : katoGTOmega} (hξ : ξ ^ (2 ^ (n + 2)) = 1) :
    ∃ x : Kn n, katoGTEmb n x = ξ := by
  obtain ⟨i, -, hi⟩ := (katoGTEmb_zeta_prim n).eq_pow_of_pow_eq_one hξ
  exact ⟨IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n) ^ i, by rw [map_pow, hi]⟩

/-- An element of `Gal(Ω/ℚ)` fixing every `2^{n+2}`-th root of unity fixes the image of `K_n`. -/
theorem katoGTEmb_fix (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (h : ∀ ξ : katoGTOmega, ξ ^ (2 ^ (n + 2)) = 1 → σ ξ = ξ) (x : Kn n) :
    σ (katoGTEmb n x) = katoGTEmb n x := by
  let S : Subalgebra ℚ (Kn n) := (katoFixIF σ).toSubalgebra.comap (katoGTEmb n)
  have hS : Algebra.adjoin ℚ {b : Kn n | ∃ k ∈ ({2 ^ (n + 2)} : Set ℕ), k ≠ 0 ∧ b ^ k = 1} ≤ S := by
    refine Algebra.adjoin_le fun b hb => ?_
    obtain ⟨k, hk, -, hbk⟩ := hb
    rw [Set.mem_singleton_iff] at hk
    subst hk
    show σ (katoGTEmb n b) = katoGTEmb n b
    exact h _ (by rw [← map_pow, hbk, map_one])
  exact hS (IsCyclotomicExtension.adjoin_roots x)

variable (m : ℕ) (hm : 2 ^ (n + 2) ∣ m) (hm0 : m ≠ 0)

include hm hm0 in
/-- The world's embedding `K_n ⟶ Ω` lands in `ℚ(μ_m)`. -/
theorem katoGTEmb_mem_cycF (x : Kn n) : katoGTEmb n x ∈ katoCycF m := by
  let S : Subalgebra ℚ (Kn n) := (katoCycF m).toSubalgebra.comap (katoGTEmb n)
  have hS : Algebra.adjoin ℚ {b : Kn n | ∃ k ∈ ({2 ^ (n + 2)} : Set ℕ), k ≠ 0 ∧ b ^ k = 1} ≤ S := by
    refine Algebra.adjoin_le fun b hb => ?_
    obtain ⟨k, hk, -, hbk⟩ := hb
    rw [Set.mem_singleton_iff] at hk
    subst hk
    show katoGTEmb n b ∈ katoCycF m
    obtain ⟨c, rfl⟩ := hm
    refine katoCycF_mem_of_pow hm0 ?_
    rw [← map_pow, pow_mul, hbk, one_pow, map_one]
  exact hS (IsCyclotomicExtension.adjoin_roots x)

/-- `K_n →ₐ[ℚ] ℚ(μ_m)`. -/
def katoKnCycEmb : Kn n →ₐ[ℚ] katoCycF m :=
  (katoGTEmb n).codRestrict (katoCycF m).toSubalgebra (katoGTEmb_mem_cycF n m hm hm0)

/-- The algebra `K_n ⟶ ℚ(μ_m)` (not an instance). -/
abbrev katoKnCycAlgebra : Algebra (Kn n) (katoCycF m) :=
  (katoKnCycEmb n m hm hm0).toRingHom.toAlgebra

theorem katoKnCyc_isScalarTower :
    letI := katoKnCycAlgebra n m hm hm0
    IsScalarTower (Kn n) (katoCycF m) katoGTOmega := by
  let := katoKnCycAlgebra n m hm hm0
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem katoKnCyc_isScalarTowerQ :
    letI := katoKnCycAlgebra n m hm hm0
    IsScalarTower ℚ (Kn n) (katoCycF m) := by
  let := katoKnCycAlgebra n m hm hm0
  exact IsScalarTower.of_algebraMap_eq fun r => ((katoKnCycEmb n m hm hm0).commutes r).symm

section PsiQ

variable (D : ℕ) [NeZero D]

/-- `κ_D ∘ res : Gal(Ω/K_n) →* (ℤ/D)ˣ`. -/
def katoPsiQ : (katoGTOmega ≃ₐ[Kn n] katoGTOmega) →* (ZMod D)ˣ :=
  (katoCycD D).comp (katoLCPhi ℚ (Kn n) katoGTOmega)

theorem katoPsiQ_continuous : Continuous (katoPsiQ n D) :=
  (katoCycD_continuous D).comp (katoLCPhi_continuous ℚ (Kn n) katoGTOmega)

/-- Elements of `Gal(Ω/K_n)` fix every `2^{n+2}`-th root of unity. -/
theorem katoKn_fix_root (τ : katoGTOmega ≃ₐ[Kn n] katoGTOmega) {ξ : katoGTOmega}
    (hξ : ξ ^ (2 ^ (n + 2)) = 1) : τ ξ = ξ := by
  obtain ⟨x, rfl⟩ := katoGTEmb_root n hξ
  exact τ.commutes x

/-- `κ_D` is surjective on `Gal(Ω/K_n)` (`D` odd). -/
theorem katoPsiQ_surjective (hodd : Odd D) : Function.Surjective (katoPsiQ n D) := by
  intro a
  have hN : NeZero (2 ^ (n + 2) * D) := ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) (NeZero.ne D)⟩
  obtain ⟨σ, hσ⟩ := katoCycD_surjective (2 ^ (n + 2) * D) (katoCrtEN _ D n rfl hodd (1, a))
  have hcrt := katoCycD_crtN (2 ^ (n + 2) * D) D n rfl hodd σ
  rw [hσ] at hcrt
  have hpair := (katoCrtEN _ D n rfl hodd).injective hcrt
  simp only [Prod.mk.injEq] at hpair
  have hfix : ∀ ξ : katoGTOmega, ξ ^ (2 ^ (n + 2)) = 1 → σ ξ = ξ := by
    intro ξ hξ
    rw [katoCycD_spec (2 ^ (n + 2)) σ hξ, ← hpair.1]
    have : (1 : ZMod (2 ^ (n + 2))).val = 1 := by
      have : Fact (1 < 2 ^ (n + 2)) := ⟨Nat.one_lt_two_pow (by omega)⟩
      exact ZMod.val_one _
    rw [Units.val_one, this, pow_one]
  let τ : katoGTOmega ≃ₐ[Kn n] katoGTOmega :=
    { σ with commutes' := fun x => katoGTEmb_fix n σ hfix x }
  exact ⟨τ, by rw [katoPsiQ, MonoidHom.comp_apply, hpair.2]; rfl⟩

variable (hodd : Odd D)

include hodd in
/-- **The kernel of `κ_D` on `Gal(Ω/K_n)` is `Gal(Ω/ℚ(μ_{2^{n+2} D}))`.** -/
theorem katoPsiQ_ker :
    letI := katoKnCycAlgebra n (2 ^ (n + 2) * D) (dvd_mul_right _ _)
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) (NeZero.ne D))
    haveI := katoKnCyc_isScalarTower n (2 ^ (n + 2) * D) (dvd_mul_right _ _)
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) (NeZero.ne D))
    (katoPsiQ n D).ker = (katoLCPhi (Kn n) (katoCycF (2 ^ (n + 2) * D)) katoGTOmega).range := by
  have hm0 : 2 ^ (n + 2) * D ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) (NeZero.ne D)
  let _ := katoKnCycAlgebra n (2 ^ (n + 2) * D) (dvd_mul_right _ _) hm0
  have _ := katoKnCyc_isScalarTower n (2 ^ (n + 2) * D) (dvd_mul_right _ _) hm0
  have hN : NeZero (2 ^ (n + 2) * D) := ⟨hm0⟩
  ext τ
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hτ
    -- `τ` fixes every `m`-th root of unity
    have h2 : katoCycD (2 ^ (n + 2)) (katoLCPhi ℚ (Kn n) katoGTOmega τ) = 1 :=
      katoCycD_eq_one_of_fix _ _ (katoKn_fix_root n τ (katoZetaRoot_spec _).pow_eq_one)
    have hm : katoCycD (2 ^ (n + 2) * D) (katoLCPhi ℚ (Kn n) katoGTOmega τ) = 1 := by
      rw [katoCycD_crtN (2 ^ (n + 2) * D) D n rfl hodd, h2]
      rw [katoPsiQ, MonoidHom.comp_apply] at hτ
      rw [hτ, ← Prod.one_eq_mk, map_one]
    have hfix : ∀ ζ : katoGTOmega, ζ ^ (2 ^ (n + 2) * D) = 1 → τ ζ = ζ := by
      intro ζ hζ
      have := katoCycD_spec (2 ^ (n + 2) * D) (katoLCPhi ℚ (Kn n) katoGTOmega τ) hζ
      rw [hm] at this
      have h1 : (1 : ZMod (2 ^ (n + 2) * D)).val = 1 := by
        have : Fact (1 < 2 ^ (n + 2) * D) := ⟨by
          have := Nat.one_lt_two_pow (n := n + 2) (by omega)
          have hD : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
          nlinarith⟩
        exact ZMod.val_one _
      rw [Units.val_one, h1, pow_one] at this
      exact this
    have hle := katoCycF_le_fix (katoLCPhi ℚ (Kn n) katoGTOmega τ) hfix
    refine ⟨{ τ with commutes' := fun x => hle x.2 }, ?_⟩
    rfl
  · rintro ⟨ρ', rfl⟩
    rw [katoPsiQ, MonoidHom.comp_apply]
    refine katoCycD_eq_one_of_fix _ _ ?_
    have hmem : katoZetaRoot D ∈ katoCycF (2 ^ (n + 2) * D) :=
      katoCycF_mem_of_pow hm0 (by rw [mul_comm, pow_mul, (katoZetaRoot_spec D).pow_eq_one, one_pow])
    exact ρ'.commutes ⟨_, hmem⟩

end PsiQ

end ZInQ.Manuscript.RC.KatoSupport
