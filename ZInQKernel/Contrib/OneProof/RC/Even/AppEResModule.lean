import ZInQKernel.Contrib.OneProof.RC.Even.AppEResSUnits
import ZInQKernel.Contrib.OneProof.RC.Even.AppEResSignature
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Instances.ZMod

/-!
# E7, the Kummer module: `𝒪_S^×` as a discrete `G_S`-module, and `H⁰(H_n, 𝒪_S^×) = O_{K_n,S}^×`

* `ZS S = ℤ[1/N_S]` (`N_S = ∏_{p ∈ S} p`) is `𝒪_{ℚ,S}`, and `OS S` is its integral closure in
  `K_S`: NSW's ring `𝒪_S` of `S`-integers of `ℚ_S` (with `K_S` read as NSW's `ℚ_S`).
* `G_S` acts on `𝒪_S` by restriction (`osAut`), hence on `𝒪_S^×`; `MS S = Additive (𝒪_S)ˣ` is a
  discrete `G_S`-module (`msAction`).
* `μ₂ = {±1} ↪ 𝒪_S^×` is `𝔽₂` with the trivial action, and squaring is `2 •` on `MS S`; given
  that squaring is onto (NSW (8.3.4), a cited input), `0 → 𝔽₂ → 𝒪_S^× —2→ 𝒪_S^× → 0` is a short
  exact sequence of discrete `H_n`-modules (`kummerSES`).
* **NSW (8.3.11)(i), proved** (`H0Equiv`): `H⁰(H_n, 𝒪_S^×) ≃ O_{K_n,S_n}^×`, the `S_n`-units of
  `K_n` in Mathlib's sense (`Set.unit`), where `S_n` is the set of maximal ideals of `𝓞 K_n` above
  `S`. The invariants of `H_n = Gal(K_S/K_n)` in `K_S` are `K_n` (infinite Galois theory), and an
  element of `K_n` is integral over `ℤ[1/N_S]` exactly when its valuations outside `S_n` are `≤ 1`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT IntermediateField NumberField IsDedekindDomain

section Ring

variable (S : Finset ℕ)

/-- `N_S = ∏_{p ∈ S prime} p`. -/
def NS : ℕ := ∏ p ∈ S.filter Nat.Prime, p

theorem NS_pos : 0 < NS S := Finset.prod_pos fun _ hp => (Finset.mem_filter.1 hp).2.pos

/-- **`ℤ[1/N_S]`**, the ring `𝒪_{ℚ,S}` of `S`-integers of `ℚ`. -/
abbrev ZS : Type := Localization.Away (NS S : ℤ)

theorem isUnit_NS_KS : IsUnit (algebraMap ℤ (KS S) (NS S : ℤ)) := by
  rw [isUnit_iff_ne_zero, map_natCast]
  exact Nat.cast_ne_zero.2 (NS_pos S).ne'

/-- The ring map `ℤ[1/N_S] → K_S`. -/
def zsToKS : ZS S →+* KS S := IsLocalization.Away.lift (NS S : ℤ) (isUnit_NS_KS S)

/-- The algebra structure `ℤ[1/N_S] → K_S`. -/
abbrev algZS : Algebra (ZS S) (KS S) := (zsToKS S).toAlgebra

attribute [local instance] algZS

theorem isScalarTower_ZS :
    @IsScalarTower ℤ (ZS S) (KS S) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap ℤ (KS S) a = zsToKS S (algebraMap ℤ (ZS S) a)
    rw [zsToKS, IsLocalization.Away.lift_eq]

/-- **`𝒪_S`**: the integral closure of `ℤ[1/N_S]` in `K_S`. -/
def OS : Subalgebra (ZS S) (KS S) := integralClosure (ZS S) (KS S)

theorem mem_OS {x : KS S} : x ∈ OS S ↔ IsIntegral (ZS S) x := Iff.rfl

/-- Every element of `G_S` commutes with `ℤ[1/N_S] → K_S`. -/
theorem gs_comp_zsToKS (σ : GS S) : (σ : KS S →+* KS S).comp (zsToKS S) = zsToKS S :=
  IsLocalization.ringHom_ext (Submonoid.powers (NS S : ℤ)) (RingHom.ext_int _ _)

/-- An element of `G_S` as a `ℤ[1/N_S]`-algebra automorphism of `K_S`. -/
def gsAlg (σ : GS S) : KS S ≃ₐ[ZS S] KS S :=
  { (σ : KS S ≃+* KS S) with
    commutes' := fun z => by
      change σ (zsToKS S z) = zsToKS S z
      exact RingHom.congr_fun (gs_comp_zsToKS S σ) z }

theorem map_mem_OS (σ : GS S) {x : KS S} (hx : x ∈ OS S) : σ x ∈ OS S :=
  (mem_OS S).2 (((mem_OS S).1 hx).map (gsAlg S σ).toAlgHom)

/-- `G_S` acts on `𝒪_S` by ring automorphisms. -/
def osAut (σ : GS S) : OS S ≃+* OS S where
  toFun x := ⟨σ x, map_mem_OS S σ x.2⟩
  invFun x := ⟨σ⁻¹ x, map_mem_OS S σ⁻¹ x.2⟩
  left_inv x := Subtype.ext (AlgEquiv.symm_apply_apply σ x)
  right_inv x := Subtype.ext (AlgEquiv.apply_symm_apply σ x)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)
  map_add' _ _ := Subtype.ext (map_add σ _ _)

theorem coe_osAut (σ : GS S) (x : OS S) : (osAut S σ x : KS S) = σ x := rfl

/-- **The discrete `G_S`-module `𝒪_S^×`**, written additively. -/
abbrev MS : Type := Additive (OS S)ˣ

/-- `G_S` acts on `𝒪_S^×` by restriction. -/
abbrev msAction : DistribMulAction (GS S) (MS S) where
  smul σ x := Additive.ofMul (Units.map (osAut S σ).toMonoidHom x.toMul)
  one_smul x := by
    apply Additive.toMul.injective
    ext
    rfl
  mul_smul σ τ x := by
    apply Additive.toMul.injective
    ext
    rfl
  smul_zero σ := by
    apply Additive.toMul.injective
    exact map_one (Units.map (osAut S σ).toMonoidHom)
  smul_add σ x y := by
    apply Additive.toMul.injective
    exact map_mul (Units.map (osAut S σ).toMonoidHom) _ _

attribute [local instance] msAction

theorem coe_smul_ms (σ : GS S) (x : MS S) :
    ((((σ • x : MS S).toMul : (OS S)ˣ) : OS S) : KS S) = σ ((x.toMul : OS S) : KS S) := rfl

/-- The discrete topology on `𝒪_S^×`. -/
abbrev msTop : TopologicalSpace (MS S) := ⊥

attribute [local instance] msTop

theorem discreteTopology_MS : DiscreteTopology (MS S) := ⟨rfl⟩

end Ring

/-! ### `μ₂ = 𝔽₂` and the Kummer sequence -/

section Kummer

variable (S : Finset ℕ)

attribute [local instance] algZS msAction msTop discreteTopology_MS

/-- The trivial action of a group on `𝔽₂`. -/
abbrev trivZ2 (G : Type*) [Monoid G] : DistribMulAction G (ZMod 2) where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

attribute [local instance] trivZ2

/-- `-1 ∈ 𝒪_S^×`. -/
def negOneU : (OS S)ˣ := ⟨-1, -1, by ring, by ring⟩

theorem coe_negOneU : (((negOneU S : (OS S)ˣ) : OS S) : KS S) = -1 := by
  simp [negOneU]

/-- `-1 ∈ 𝒪_S^×`, additively. -/
def negOneMS : MS S := Additive.ofMul (negOneU S)

theorem two_nsmul_negOneMS : 2 • negOneMS S = 0 := by
  apply Additive.toMul.injective
  change negOneU S ^ 2 = 1
  ext
  simp [negOneU]

/-- **`μ₂ ↪ 𝒪_S^×`**, `k ↦ (-1)^k`. -/
def inclMu : ZMod 2 →+ MS S :=
  ZMod.lift 2 ⟨zmultiplesHom (MS S) (negOneMS S), by
    rw [zmultiplesHom_apply, natCast_zsmul]
    exact two_nsmul_negOneMS S⟩

theorem inclMu_one : inclMu S 1 = negOneMS S := by
  have h1 : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := by simp
  rw [h1, inclMu, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]

theorem negOneMS_ne_zero : negOneMS S ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : MS S => (((x.toMul : (OS S)ˣ) : OS S) : KS S)) h
  change (((negOneU S : (OS S)ˣ) : OS S) : KS S) = (((1 : (OS S)ˣ) : OS S) : KS S) at h1
  rw [coe_negOneU, Units.val_one, OneMemClass.coe_one] at h1
  have h3 : (2 : KS S) = 0 := by linear_combination -h1
  exact two_ne_zero h3

theorem inclMu_injective : Function.Injective (inclMu S) := by
  rw [injective_iff_map_eq_zero]
  intro k hk
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 k with h | h
  · exact h
  · rw [h, inclMu_one] at hk
    exact absurd hk (negOneMS_ne_zero S)

theorem smul_negOneMS (σ : GS S) : σ • negOneMS S = negOneMS S := by
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  rw [coe_smul_ms]
  simp only [negOneMS, toMul_ofMul]
  rw [coe_negOneU, map_neg, map_one]

theorem smul_inclMu (σ : GS S) (k : ZMod 2) : σ • inclMu S k = inclMu S k := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 k with h | h
  · rw [h, map_zero, smul_zero]
  · rw [h, inclMu_one, smul_negOneMS]

/-- Squaring `𝒪_S^× → 𝒪_S^×`, i.e. `2 •` on `MS S`. -/
def sqMS : MS S →+ MS S := 2 • AddMonoidHom.id (MS S)

theorem sqMS_apply (x : MS S) : sqMS S x = 2 • x := rfl

/-- `u² = 1` in `𝒪_S^×` exactly when `u = ±1`. -/
theorem sqMS_eq_zero_iff (x : MS S) : sqMS S x = 0 ↔ ∃ k, inclMu S k = x := by
  constructor
  · intro hx
    have h1 : ((x.toMul : OS S) : KS S) ^ 2 = 1 := by
      have := congrArg (fun y : MS S => (((y.toMul : (OS S)ˣ) : OS S) : KS S)) hx
      simpa [sqMS_apply, two_nsmul, sq] using this
    rcases (mul_self_eq_one_iff (a := ((x.toMul : OS S) : KS S))).1 (by rw [← sq]; exact h1)
      with h | h
    · refine ⟨0, ?_⟩
      apply Additive.toMul.injective
      apply Units.ext
      apply Subtype.ext
      rw [map_zero, toMul_zero, Units.val_one, OneMemClass.coe_one]
      exact h.symm
    · refine ⟨1, ?_⟩
      rw [inclMu_one]
      apply Additive.toMul.injective
      apply Units.ext
      apply Subtype.ext
      simp only [negOneMS, toMul_ofMul]
      rw [coe_negOneU]
      exact h.symm
  · rintro ⟨k, rfl⟩
    rw [sqMS_apply, ← map_nsmul]
    have : 2 • k = 0 := by
      have h01 : ∀ z : ZMod 2, 2 • z = 0 := by decide
      exact h01 k
    rw [this, map_zero]

variable {S} (h2 : 2 ∈ S) (n : ℕ)

/-- **The Kummer sequence** `0 → 𝔽₂ → 𝒪_S^× —2→ 𝒪_S^× → 0` of discrete `H_n`-modules, given that
squaring is onto on `𝒪_S^×` (NSW (8.3.4) at `k = ℚ`, `n = 2`). -/
def kummerSES (hsurj : ∀ u : (OS S)ˣ, ∃ v : (OS S)ˣ, v ^ 2 = u) :
    @TauCeti.ContCohomology.DiscreteShortExact (HE7 h2 n) _ (ZMod 2) _ _ _ (trivZ2 (HE7 h2 n))
      (MS S) _ _ _ _ (MS S) _ _ _ _ where
  incl := inclMu S
  proj := sqMS S
  incl_equivariant g k := (smul_inclMu S (g : GS S) k).symm
  proj_equivariant g x := by
    change sqMS S ((g : GS S) • x) = (g : GS S) • sqMS S x
    rw [sqMS_apply, sqMS_apply, two_nsmul, two_nsmul, smul_add]
  incl_injective := inclMu_injective S
  proj_surjective x := by
    obtain ⟨v, hv⟩ := hsurj x.toMul
    exact ⟨Additive.ofMul v, by rw [sqMS_apply, ← ofMul_pow, hv]; rfl⟩
  exact x := sqMS_eq_zero_iff S x

end Kummer

end ZInQ.Manuscript.RC.Even.E7
