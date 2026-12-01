import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Psi

/-! # Galois conjugation on `H¹(Gal(Ω/ℚ(μ_m)), T/2^k)`

For `m ≠ 0`, `ℚ(μ_m) = katoCycF m` is Galois over `ℚ` with group `(ℤ/m)ˣ` through the cyclotomic
character `κ_m = katoCycD m`, whose kernel is `Gal(Ω/ℚ(μ_m))` (`katoCycD_ker`, PROVED).

`katoFieldConj T ρ hc m g k` is the conjugation action of `g ∈ Gal(Ω/ℚ)` on
`Ext¹_{Gal(Ω/ℚ(μ_m))}(ℤ, T/2^k)`, on cocycles `ξ ↦ (h ↦ g · ξ(g⁻¹ h g))`. It is realised through the
coefficient form of Shapiro's lemma, `Ext¹_{Gal(Ω/ℚ(μ_m))}(ℤ, Res A) ≅ Ext¹_{Gal(Ω/ℚ)}(ℤ, A ⊗ ℤ[(ℤ/m)ˣ])`
(`katoLCGaloisCoefficient`, `A ⊗ ℤ[Γ]` the functions `Γ → A` with `(σ f)(x) = σ f(x κ_m(σ))`), as
the translation `f ↦ (x ↦ f(κ_m(g)⁻¹ x))`, which is `Gal(Ω/ℚ)`-equivariant because `(ℤ/m)ˣ` is abelian.
On cocycles: under the untwisting `f ↦ (σ ↦ σ f(κ_m σ))` and evaluation at `1`, translation by
`κ_m(g₀)` becomes `ξ ↦ (h ↦ g₀⁻¹ ξ(g₀ h g₀⁻¹))` up to a coboundary; with `g₀ = g⁻¹` this is the
conjugation by `g`. By construction it depends only on `κ_m(g)`, i.e. on `g` restricted to
`ℚ(μ_m)` (`katoFieldConj_congr`).
-/

open CategoryTheory Polynomial
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.KatoGaloisCoinduction

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

/-- **The kernel of `κ_m` is `Gal(Ω/ℚ(μ_m))`.** -/
theorem katoCycD_ker (m : ℕ) [NeZero m] :
    (katoCycD m).ker = (katoLCPhi ℚ (katoCycF m) katoGTOmega).range := by
  ext τ
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hτ
    have hfix : ∀ ζ : katoGTOmega, ζ ^ m = 1 → τ ζ = ζ := by
      intro ζ hζ
      have h := katoCycD_spec m τ hζ
      rw [hτ, Units.val_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hζ, pow_one] at h
      exact h
    have hle := katoCycF_le_fix τ hfix
    exact ⟨{ τ with commutes' := fun x => hle x.2 }, rfl⟩
  · rintro ⟨ρ', rfl⟩
    refine katoCycD_eq_one_of_fix _ _ ?_
    have hmem : katoZetaRoot m ∈ katoCycF m :=
      katoCycF_mem_of_pow (NeZero.ne m) (katoZetaRoot_spec m).pow_eq_one
    exact ρ'.commutes ⟨_, hmem⟩

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T] (ρ : Gal(katoGTOmega/ℚ) →* T →ₗ[ℤ_[2]] T)
  (hc : KatoContinuous T ρ)

/-- `ℚ(μ_m)/ℚ` is separable. -/
theorem katoCycF_isSeparableQ (m : ℕ) : Algebra.IsSeparable ℚ (katoCycF m) :=
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- `Ω/ℚ` is separable. -/
theorem katoGTOmega_isSeparableQ : Algebra.IsSeparable ℚ katoGTOmega :=
  Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- `Gal(Ω/ℚ(μ_m))` has finite index in `Gal(Ω/ℚ)`. -/
theorem katoCycF_finiteIndex (m : ℕ) : (katoLCPhi ℚ (katoCycF m) katoGTOmega).range.FiniteIndex :=
  katoLCFiniteIndex ℚ (katoCycF m) katoGTOmega

attribute [local instance] katoCycF_isSeparableQ katoGTOmega_isSeparableQ katoCycF_finiteIndex

/-- The coefficient form of Shapiro's lemma for `ℚ ⊆ ℚ(μ_m)`, with `Γ = (ℤ/m)ˣ` through `κ_m`:
`Ext¹_{Gal(Ω/ℚ(μ_m))}(ℤ, T/2^k) ≅ Ext¹_{Gal(Ω/ℚ)}(ℤ, (T/2^k) ⊗ ℤ[(ℤ/m)ˣ])`. -/
abbrev katoCycCoef (m : ℕ) [NeZero m] (k : ℕ) :
    Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF m] katoGTOmega)) (katoKCoef (katoCycF m) T ρ hc k) 1 ≃+
      Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
        ((galCoindTensor (katoCycD m) (katoCycD_continuous m)).obj (katoNATA T ρ hc k)) 1 :=
  katoLCGaloisCoefficient ℚ (katoCycF m) katoGTOmega (katoCycD m) (katoCycD_continuous m)
    (katoCycD_surjective m) (katoCycD_ker m) (katoNATA T ρ hc k) 1

/-- **Galois conjugation** by `g ∈ Gal(Ω/ℚ)` on `H¹(Gal(Ω/ℚ(μ_m)), T/2^k)` (Kato's `σ` for
`κ_m(g) = σ`): on cocycles `ξ ↦ (h ↦ g · ξ(g⁻¹ h g))`, realised through the coefficient form of
Shapiro's lemma as the translation by `κ_m(g)⁻¹` on `(T/2^k) ⊗ ℤ[(ℤ/m)ˣ]` (the identity for the
degenerate `m = 0`). -/
def katoFieldConj (m : ℕ) (g : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (k : ℕ) :
    Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF m] katoGTOmega)) (katoKCoef (katoCycF m) T ρ hc k) 1 →+
      Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF m] katoGTOmega)) (katoKCoef (katoCycF m) T ρ hc k) 1 :=
  if hm : m = 0 then AddMonoidHom.id _ else
    haveI : NeZero m := ⟨hm⟩
    (katoCycCoef T ρ hc m k).symm.toAddMonoidHom.comp
      ((katoExtPostMk₀ ((galCoindTensorTranslate (katoCycD m) (katoCycD_continuous m)
          (katoCycD m g)⁻¹).app (katoNATA T ρ hc k))).comp (katoCycCoef T ρ hc m k).toAddMonoidHom)

/-- The defining formula of `katoFieldConj` for `m ≠ 0`. -/
theorem katoFieldConj_apply (m : ℕ) [NeZero m] (g : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (k : ℕ)
    (x : Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF m] katoGTOmega))
      (katoKCoef (katoCycF m) T ρ hc k) 1) :
    katoFieldConj T ρ hc m g k x =
      (katoCycCoef T ρ hc m k).symm (katoExtPostMk₀ ((galCoindTensorTranslate (katoCycD m)
        (katoCycD_continuous m) (katoCycD m g)⁻¹).app (katoNATA T ρ hc k)) (katoCycCoef T ρ hc m k x)) := by
  simp only [katoFieldConj, NeZero.ne m, ↓reduceDIte]
  rfl

/-- **`katoFieldConj` depends only on `κ_m(g)`** (the restriction of `g` to `ℚ(μ_m)`). -/
theorem katoFieldConj_congr (m : ℕ) [NeZero m] {g g' : katoGTOmega ≃ₐ[ℚ] katoGTOmega}
    (h : katoCycD m g = katoCycD m g') (k : ℕ) :
    katoFieldConj T ρ hc m g k = katoFieldConj T ρ hc m g' k := by
  ext x
  rw [katoFieldConj_apply, katoFieldConj_apply, h]

omit [AddCommGroup T] [Module ℤ_[2] T] in
theorem katoFCPost_comp {C : Type*} [Category C] [Abelian C] [HasExt C] {X Y Z W : C} (f : Y ⟶ Z)
    (g : Z ⟶ W) (x : Abelian.Ext X Y 1) :
    katoExtPostMk₀ g (katoExtPostMk₀ f x) = katoExtPostMk₀ (f ≫ g) x := by
  change (x.comp (Abelian.Ext.mk₀ f) (add_zero 1)).comp (Abelian.Ext.mk₀ g) (add_zero 1) =
    x.comp (Abelian.Ext.mk₀ (f ≫ g)) (add_zero 1)
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]

omit [AddCommGroup T] [Module ℤ_[2] T] in
theorem katoFCPost_id {C : Type*} [Category C] [Abelian C] [HasExt C] {X Y : C}
    (x : Abelian.Ext X Y 1) : katoExtPostMk₀ (𝟙 Y) x = x :=
  Abelian.Ext.comp_mk₀_id x

/-- `katoFieldConj` is multiplicative in `g`. -/
theorem katoFieldConj_mul (m : ℕ) (g h : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (k : ℕ) :
    katoFieldConj T ρ hc m (g * h) k = (katoFieldConj T ρ hc m g k).comp (katoFieldConj T ρ hc m h k) := by
  rcases eq_or_ne m 0 with rfl | hm
  · ext x
    simp [katoFieldConj]
  · have : NeZero m := ⟨hm⟩
    ext x
    rw [AddMonoidHom.comp_apply, katoFieldConj_apply, katoFieldConj_apply, katoFieldConj_apply,
      AddEquiv.apply_symm_apply, katoFCPost_comp, map_mul, mul_inv_rev, galCoindTensorTranslate_mul,
      NatTrans.comp_app]

/-- `katoFieldConj` at `g = 1` is the identity. -/
theorem katoFieldConj_one (m : ℕ) (k : ℕ) : katoFieldConj T ρ hc m 1 k = AddMonoidHom.id _ := by
  rcases eq_or_ne m 0 with rfl | hm
  · ext x
    simp [katoFieldConj]
  · have : NeZero m := ⟨hm⟩
    ext x
    rw [katoFieldConj_apply, map_one, inv_one, galCoindTensorTranslate_one, NatTrans.id_app, katoFCPost_id,
      AddEquiv.symm_apply_apply, AddMonoidHom.id_apply]

/-- `katoFieldConj m g` as an additive automorphism, with inverse `katoFieldConj m g⁻¹`. -/
def katoFieldConjEquiv (m : ℕ) (g : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (k : ℕ) :
    Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF m] katoGTOmega)) (katoKCoef (katoCycF m) T ρ hc k) 1 ≃+
      Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF m] katoGTOmega)) (katoKCoef (katoCycF m) T ρ hc k) 1 where
  toFun := katoFieldConj T ρ hc m g k
  invFun := katoFieldConj T ρ hc m g⁻¹ k
  left_inv x := by
    rw [← AddMonoidHom.comp_apply, ← katoFieldConj_mul, inv_mul_cancel, katoFieldConj_one,
      AddMonoidHom.id_apply]
  right_inv x := by
    rw [← AddMonoidHom.comp_apply, ← katoFieldConj_mul, mul_inv_cancel, katoFieldConj_one,
      AddMonoidHom.id_apply]
  map_add' := map_add _

theorem katoFieldConjEquiv_symm_apply (m : ℕ) (g : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (k : ℕ)
    (x : Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF m] katoGTOmega)) (katoKCoef (katoCycF m) T ρ hc k) 1) :
    (katoFieldConjEquiv T ρ hc m g k).symm x = katoFieldConj T ρ hc m g⁻¹ k x :=
  rfl

/-- **Coefficient level**: under the identification `(T ⊗ ℤ₂[(ℤ/m)ˣ])/2^k ≅ galCoindTensor κ_m (T/2^k)`
(`katoCoindIsoQ`, `t ⊗ y ↦ (x ↦ y(x) [t])`), left multiplication by `[u]` on `ℤ₂[(ℤ/m)ˣ]`
(`katoShapMul`) is the translation `f ↦ (x ↦ f(u⁻¹ x))`. -/
theorem katoShapMul_coindIsoQ (m : ℕ) [NeZero m] (u : (ZMod m)ˣ) (k : ℕ) :
    katoNATAHom (katoShapCont m hc) (katoShapCont m hc) (katoShapMul_equivariant T ρ m u) k ≫
        (katoCoindIsoQ T m k ρ hc).hom =
      (katoCoindIsoQ T m k ρ hc).hom ≫
        (galCoindTensorTranslate (katoCycD m) (katoCycD_continuous m) u⁻¹).app (katoNATA T ρ hc k) := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext v
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
  funext x
  induction w using TensorProduct.inductionOn with
  | tmul t y =>
    change katoCoindFwdQ T m k ((katoNATPow (katoShapT T m) k).mkQ (katoShapMul T m u (t ⊗ₜ y))) x =
      katoCoindFwdQ T m k ((katoNATPow (katoShapT T m) k).mkQ (t ⊗ₜ y)) (u⁻¹ * x)
    rw [katoShapMul, TensorProduct.map_tmul, LinearMap.id_apply, katoCoindFwdQ_mk, katoCoindFwdQ_mk,
      katoShapGRMul_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul]
  | add a b ha hb =>
    change katoCoindFwdQ T m k ((katoNATPow (katoShapT T m) k).mkQ (katoShapMul T m u (a + b))) x =
      katoCoindFwdQ T m k ((katoNATPow (katoShapT T m) k).mkQ (a + b)) (u⁻¹ * x)
    change katoCoindFwdQ T m k ((katoNATPow (katoShapT T m) k).mkQ (katoShapMul T m u a)) x =
      katoCoindFwdQ T m k ((katoNATPow (katoShapT T m) k).mkQ a) (u⁻¹ * x) at ha
    change katoCoindFwdQ T m k ((katoNATPow (katoShapT T m) k).mkQ (katoShapMul T m u b)) x =
      katoCoindFwdQ T m k ((katoNATPow (katoShapT T m) k).mkQ b) (u⁻¹ * x) at hb
    rw [map_add, map_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, ha, hb]

/-- **`katoFieldConj m g` is left multiplication by `[κ_m(g)]` on `ℤ₂[(ℤ/m)ˣ] ⊗ T/2^k`**, read through
Shapiro's lemma and the identification `katoCoindIsoQ`. In particular, for `g` with `κ_m(g) = ℓ`
(`g(ζ_m) = ζ_m^ℓ`), `σ_ℓ := katoFieldConj m g` is the multiplication by `[σ_ℓ]`. -/
theorem katoFieldConj_eq_shapMul (m : ℕ) [NeZero m] (g : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (k : ℕ)
    (x : Abelian.Ext (trivialZ (katoGTOmega ≃ₐ[katoCycF m] katoGTOmega))
      (katoKCoef (katoCycF m) T ρ hc k) 1) :
    katoFieldConj T ρ hc m g k x =
      (katoCycCoef T ρ hc m k).symm (katoExtPostMk₀ ((katoCoindIsoQ T m k ρ hc).inv ≫
        katoNATAHom (katoShapCont m hc) (katoShapCont m hc) (katoShapMul_equivariant T ρ m (katoCycD m g)) k ≫
          (katoCoindIsoQ T m k ρ hc).hom) (katoCycCoef T ρ hc m k x)) := by
  rw [katoFieldConj_apply, katoShapMul_coindIsoQ, Iso.inv_hom_id_assoc]

end ZInQ.Manuscript.RC.KatoSupport
