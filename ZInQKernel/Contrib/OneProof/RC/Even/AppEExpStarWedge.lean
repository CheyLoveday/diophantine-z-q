import ZInQKernel.Contrib.OneProof.RC.Even.AppEWedgeSaturation

/-!
# App E, lane (d): the wedge field of `CentralLengthInput` and the central zero criterion

Tex (E.4) at the center (7644–7654, 7741–7750): `u_h^{ev}(0) · θ₀ = 2^{−c_E} a ∧ b`, with `a = a(t₀)` the
image of the generator of `T⁺ = H⁰(ℝ, T)`, `b ∈ P = H¹(C_h⁺)` a lift of `2^{c_E+1} F_E Z_F = 2 z_int`
(`z_int = 2^{c_E} z` integral), and `θ₀` the determinant generator of the positive cone. In coordinates on
`P / P_tors` with a volume form `D` (determinant in a basis `e₁, e₂`) and `θ₀ = c₀ · (e₁ ∧ e₂)`:
`u₀ · c₀ = 2^{−c_E} · D(a(t₀), b)` (`spec`), and the determinant of the perfect complex `C_h⁺` over the
DVR `ℤ₂` gives `v₂ c₀ = ℓ H²(C_h⁺) − ℓ P_tors` (`detLattice`, "the inverse determinant conversion
`p₀ − ℓ H²(C_h⁺)`", tex 7653–7654).

PROVED here from `wedge_saturation` (the saturation bookkeeping "the wedge in (E.4) adds
`a_s + 1 + v_free(z) − m`"):
* `wedge_value`: `v₂ u₀ = (a_s + 1 + v_free(z) − m) + (p₀ − ℓ H²(C_h⁺))` with `v_free(z) = v_free(z_int) − c_E`
  — exactly the `wedge` field of `CentralLengthInput`;
* `central_eq_zero_iff`: `u₀ = 0 ↔ z_int` is torsion.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open Submodule

variable {M HR1 Tp P : Type u} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup HR1]
  [Module ℤ_[2] HR1] [AddCommGroup Tp] [Module ℤ_[2] Tp] [AddCommGroup P] [Module ℤ_[2] P]

/-- If `π b` is torsion, the volume of `a(t₀) ∧ b` vanishes (PROVED). -/
theorem volume_eq_zero_of_torsion (ρ : M →ₗ[ℤ_[2]] HR1) (a : Tp →ₗ[ℤ_[2]] P)
    (π : P →ₗ[ℤ_[2]] ↥(LinearMap.ker ρ)) (exaπ : Function.Exact a π) (t₀ : Tp)
    (ht₀ : Submodule.span ℤ_[2] {t₀} = ⊤) (D : P →ₗ[ℤ_[2]] P →ₗ[ℤ_[2]] ℤ_[2])
    (hDalt : ∀ x, D x x = 0) (b : P) (hb : π b ∈ torsion ℤ_[2] ↥(LinearMap.ker ρ)) :
    D (a t₀) b = 0 := by
  obtain ⟨⟨c, hc⟩, hcb⟩ := (mem_torsion_iff _).mp hb
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hcb' : π (c • b) = 0 := by rw [map_smul]; exact hcb
  obtain ⟨t, ht⟩ := (exaπ (c • b)).mp hcb'
  have htm : t ∈ Submodule.span ℤ_[2] {t₀} := by rw [ht₀]; exact Submodule.mem_top
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp htm
  have h1 : c * D (a t₀) b = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← ht, map_smul, map_smul, hDalt, smul_zero]
  exact (mul_eq_zero.mp h1).resolve_left hc0

/-- **The wedge field** (PROVED): from `spec` and `detLattice`,
`v₂ u₀ = (a_s + 1 + (v_free(z_int) − c_E) − m) + (p₀ − ℓ H²(C_h⁺))`. -/
theorem wedge_value (ρ : M →ₗ[ℤ_[2]] HR1) (a : Tp →ₗ[ℤ_[2]] P)
    (π : P →ₗ[ℤ_[2]] ↥(LinearMap.ker ρ)) (exa : Function.Injective a) (exaπ : Function.Exact a π)
    (exπ : Function.Surjective π) (torsFree : Submodule.torsion ℤ_[2] Tp = ⊥) (aₛ m : ℕ)
    (lenSat : Module.length ℤ_[2] (↥((Submodule.torsion ℤ_[2] ↥(LinearMap.ker ρ)).comap π) ⧸
      (LinearMap.range a ⊔ Submodule.torsion ℤ_[2] P).comap
        ((Submodule.torsion ℤ_[2] ↥(LinearMap.ker ρ)).comap π).subtype) = aₛ)
    (lenFree : Module.length ℤ_[2] (M ⧸ (LinearMap.ker ρ ⊔ Submodule.torsion ℤ_[2] M)) = m)
    (t₀ : Tp) (ht₀ : Submodule.span ℤ_[2] {t₀} = ⊤)
    (hcyc : ∃ g : M, ∀ x : M, ∃ c : ℤ_[2], x - c • g ∈ Submodule.torsion ℤ_[2] M)
    (D : P →ₗ[ℤ_[2]] P →ₗ[ℤ_[2]] ℤ_[2]) (hDalt : ∀ x, D x x = 0)
    (hDtors : ∀ x y, x ∈ Submodule.torsion ℤ_[2] P → D x y = 0)
    (e₁ e₂ : P) (hDe : D e₁ e₂ = 1)
    (hbasis : ∀ x : P, ∃ c₁ c₂ : ℤ_[2], x - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] P)
    (z : M) (hz : z ∉ Submodule.torsion ℤ_[2] M) (b : P)
    (hb : ((π b : ↥(LinearMap.ker ρ)) : M) = (2 : ℤ_[2]) • z)
    (p₀ lH2p cE : ℕ) (u₀ c₀ : ℚ_[2]) (hc₀ : c₀ ≠ 0)
    (detLattice : c₀.valuation = (lH2p : ℤ) - p₀)
    (spec : u₀ * c₀ = ((2 : ℚ_[2]) ^ cE)⁻¹ * ((D (a t₀) b : ℤ_[2]) : ℚ_[2])) :
    u₀.valuation = ((aₛ : ℤ) + 1 + (vfreeOf z - cE) - m) + ((p₀ : ℤ) - lH2p) := by
  obtain ⟨hD0, hDv⟩ := wedge_saturation ρ a π exa exaπ exπ torsFree aₛ m lenSat lenFree t₀ ht₀
    hcyc D hDalt hDtors e₁ e₂ hDe hbasis z hz b hb
  have hDq : ((D (a t₀) b : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
    rw [Ne, PadicInt.coe_eq_zero]; exact hD0
  have h2k : ((2 : ℚ_[2]) ^ cE)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ two_ne_zero)
  have hu₀ : u₀ ≠ 0 := by
    rintro rfl
    rw [zero_mul] at spec
    exact mul_ne_zero h2k hDq spec.symm
  have h2v : (2 : ℚ_[2]).valuation = 1 := by
    have := Padic.valuation_p (p := 2)
    rwa [Nat.cast_ofNat] at this
  have hv2k : (((2 : ℚ_[2]) ^ cE)⁻¹).valuation = -(cE : ℤ) := by
    rw [Padic.valuation_inv, Padic.valuation_pow, h2v, mul_one]
  have hv := congrArg Padic.valuation spec
  rw [Padic.valuation_mul hu₀ hc₀, Padic.valuation_mul h2k hDq, hv2k, hDv, detLattice] at hv
  linarith

/-- **The central zero criterion** (PROVED): under `spec`, `u₀ = 0` exactly when `z_int` is torsion. -/
theorem central_eq_zero_iff (ρ : M →ₗ[ℤ_[2]] HR1) (a : Tp →ₗ[ℤ_[2]] P)
    (π : P →ₗ[ℤ_[2]] ↥(LinearMap.ker ρ)) (exa : Function.Injective a) (exaπ : Function.Exact a π)
    (exπ : Function.Surjective π) (torsFree : Submodule.torsion ℤ_[2] Tp = ⊥) (aₛ m : ℕ)
    (lenSat : Module.length ℤ_[2] (↥((Submodule.torsion ℤ_[2] ↥(LinearMap.ker ρ)).comap π) ⧸
      (LinearMap.range a ⊔ Submodule.torsion ℤ_[2] P).comap
        ((Submodule.torsion ℤ_[2] ↥(LinearMap.ker ρ)).comap π).subtype) = aₛ)
    (lenFree : Module.length ℤ_[2] (M ⧸ (LinearMap.ker ρ ⊔ Submodule.torsion ℤ_[2] M)) = m)
    (t₀ : Tp) (ht₀ : Submodule.span ℤ_[2] {t₀} = ⊤)
    (hcyc : ∃ g : M, ∀ x : M, ∃ c : ℤ_[2], x - c • g ∈ Submodule.torsion ℤ_[2] M)
    (D : P →ₗ[ℤ_[2]] P →ₗ[ℤ_[2]] ℤ_[2]) (hDalt : ∀ x, D x x = 0)
    (hDtors : ∀ x y, x ∈ Submodule.torsion ℤ_[2] P → D x y = 0)
    (e₁ e₂ : P) (hDe : D e₁ e₂ = 1)
    (hbasis : ∀ x : P, ∃ c₁ c₂ : ℤ_[2], x - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] P)
    (z : M) (b : P) (hb : ((π b : ↥(LinearMap.ker ρ)) : M) = (2 : ℤ_[2]) • z)
    (cE : ℕ) (u₀ c₀ : ℚ_[2]) (hc₀ : c₀ ≠ 0)
    (spec : u₀ * c₀ = ((2 : ℚ_[2]) ^ cE)⁻¹ * ((D (a t₀) b : ℤ_[2]) : ℚ_[2])) :
    u₀ = 0 ↔ z ∈ Submodule.torsion ℤ_[2] M := by
  constructor
  · intro hu
    by_contra hz
    obtain ⟨hD0, -⟩ := wedge_saturation ρ a π exa exaπ exπ torsFree aₛ m lenSat lenFree t₀ ht₀
      hcyc D hDalt hDtors e₁ e₂ hDe hbasis z hz b hb
    have hDq : ((D (a t₀) b : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
      rw [Ne, PadicInt.coe_eq_zero]; exact hD0
    have h2k : ((2 : ℚ_[2]) ^ cE)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ two_ne_zero)
    rw [hu, zero_mul] at spec
    exact mul_ne_zero h2k hDq spec.symm
  · intro hz
    -- `π b = 2 z` is torsion in `ker ρ`
    have hbt : π b ∈ torsion ℤ_[2] ↥(LinearMap.ker ρ) := by
      obtain ⟨⟨c, hc⟩, hcz⟩ := (mem_torsion_iff _).mp hz
      refine (mem_torsion_iff _).mpr ⟨⟨c, hc⟩, ?_⟩
      apply Subtype.ext
      have hcz' : c • z = 0 := hcz
      show ((c • π b : ↥(LinearMap.ker ρ)) : M) = 0
      rw [Submodule.coe_smul, hb, smul_comm, hcz', smul_zero]
    have hD := volume_eq_zero_of_torsion ρ a π exaπ t₀ ht₀ D hDalt b hbt
    rw [hD, PadicInt.coe_zero, mul_zero] at spec
    exact (mul_eq_zero.mp spec).resolve_right hc₀

end ZInQ.Manuscript.RC.Even.ExpStar
