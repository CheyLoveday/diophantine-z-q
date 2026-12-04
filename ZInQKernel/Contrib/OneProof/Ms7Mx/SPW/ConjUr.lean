import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ConjFrob

/-!
# a2-chain, piece 2b: the unramified condition along the place transport

Manuscript `diophantine_zq.tex`: the unramified condition `U_v` is the Frobenius complex
`[X --(Frob − 1)--> X]` with its inflation into the local cochains (`urToLocal_galois`); the conjugate
datum at a chain address maps it to `U_{c(v)}` (tex 2794–2813, 3808–3810).

* `psum_natural`, `urCocycle_natural` (PROVED): a linear map intertwining the Frobenii carries the
  partial sums and the unramified cocycles, at elements with the same `Ẑ`-coordinate.

Kind: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
open ZInQ.Manuscript.RC.SelmerComplex (urCocycle urPeriod urPeriod_spec urPeriod_neZero)
open TauCeti.ContCohomology

attribute [local instance] TopRep.distribMulAction

namespace A2Chain

section Natural

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {H₁ H₂ : Type} [Group H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁]
  [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
  (e₁ : H₁ ≃ₜ* ↑TauCeti.zHat.toProfinite.toTop) (e₂ : H₂ ≃ₜ* ↑TauCeti.zHat.toProfinite.toTop)
  (X : TopRep k H₁) [ContinuousSMul H₁ X] [DiscreteTopology X] [Finite X]
  (Y : TopRep k H₂) [ContinuousSMul H₂ Y] [DiscreteTopology Y] [Finite Y]
  (φ : X →ₗ[k] Y) (hφ : ∀ x : X, φ (frobElt e₁ • x) = frobElt e₂ • φ x)

omit [IsTopologicalGroup H₁] [IsTopologicalGroup H₂] [ContinuousSMul H₁ X] [DiscreteTopology X]
  [Finite X] [ContinuousSMul H₂ Y] [DiscreteTopology Y] [Finite Y] in
include hφ in
/-- The Frobenius powers commute with `φ`. PROVED. -/
theorem frob_pow_natural (j : ℕ) (x : X) : φ (frobElt e₁ ^ j • x) = frobElt e₂ ^ j • φ x := by
  induction j generalizing x with
  | zero => simp only [pow_zero, one_smul]
  | succ j ih => rw [pow_succ, mul_smul, ih, hφ, pow_succ, mul_smul]

omit [IsTopologicalGroup H₁] [IsTopologicalGroup H₂] [ContinuousSMul H₁ X] [DiscreteTopology X]
  [Finite X] [ContinuousSMul H₂ Y] [DiscreteTopology Y] [Finite Y] in
include hφ in
/-- **The partial sums commute with `φ`.** PROVED. -/
theorem psum_natural (x : X) (m : ℕ) : φ (psum e₁ X x m) = psum e₂ Y (φ x) m := by
  simp only [psum, map_sum]
  exact Finset.sum_congr rfl fun j _ => frob_pow_natural e₁ e₂ X Y φ hφ j x

omit [IsTopologicalGroup H₁] [ContinuousSMul H₁ X] [DiscreteTopology X] [Finite X] in
/-- The value of `chi` read through `toZMod`. PROVED. -/
theorem chi_val (P : ℕ) [NeZero P] (h : H₁) :
    (Multiplicative.toAdd (chi e₁ P h)).val =
      (TauCeti.zHat.toZMod ⟨P, Nat.pos_of_neZero P⟩ (Additive.ofMul (e₁ h))).val := by
  have h := TauCeti.zHat.lift_ofAdd_one_apply (n := ⟨P, Nat.pos_of_neZero P⟩) (e₁ h)
  exact congrArg (fun t => (Multiplicative.toAdd t).val) h

include hφ in
/-- **The unramified cocycles commute with `φ`** at elements with the same `Ẑ`-coordinate. PROVED. -/
theorem urCocycle_natural (h₁ : H₁) (h₂ : H₂) (he : e₁ h₁ = e₂ h₂) (x : X) :
    φ (urCocycle e₁ X x h₁) = urCocycle e₂ Y (φ x) h₂ := by
  have := urPeriod_neZero e₁ X
  have := urPeriod_neZero e₂ Y
  set P₁ := period X (urPeriod e₁ X)
  set P₂ := period Y (urPeriod e₂ Y)
  have hP₁ : 0 < P₁ := Nat.pos_of_neZero P₁
  have hP₂ : 0 < P₂ := Nat.pos_of_neZero P₂
  let M : ℕ+ := ⟨P₁ * P₂, Nat.mul_pos hP₁ hP₂⟩
  set z := Additive.ofMul (e₁ h₁)
  set m := (TauCeti.zHat.toZMod M z).val
  have hm : ∀ (P : ℕ) (hP : 0 < P), P ∣ P₁ * P₂ →
      (TauCeti.zHat.toZMod ⟨P, hP⟩ z).val = m % P := fun P hP hd => by
    have _ : NeZero P := ⟨hP.ne'⟩
    rw [← TauCeti.zHat.cast_toZMod (m := ⟨P, hP⟩) (n := M) hd z, ZMod.cast_eq_val,
      ZMod.val_natCast]
    rfl
  have h1 : (Multiplicative.toAdd (chi e₁ P₁ h₁)).val = m % P₁ := by
    rw [chi_val]
    exact hm P₁ hP₁ (dvd_mul_right _ _)
  have h2 : (Multiplicative.toAdd (chi e₂ P₂ h₂)).val = m % P₂ := by
    rw [chi_val, ← he]
    exact hm P₂ hP₂ (dvd_mul_left _ _)
  change φ (psum e₁ X x (Multiplicative.toAdd (chi e₁ P₁ h₁)).val) =
    psum e₂ Y (φ x) (Multiplicative.toAdd (chi e₂ P₂ h₂)).val
  rw [h1, h2, psum_mod e₁ X x (urPeriod_spec e₁ X) m, psum_natural e₁ e₂ X Y φ hφ,
    psum_mod e₂ Y (φ x) (urPeriod_spec e₂ Y) m]

end Natural

section UrMap

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {H₁ H₂ : Type} [Group H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁]
  [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
  (e₁ : H₁ ≃ₜ* ↑TauCeti.zHat.toProfinite.toTop) (e₂ : H₂ ≃ₜ* ↑TauCeti.zHat.toProfinite.toTop)
  (X : TopRep k H₁) [ContinuousSMul H₁ X] [DiscreteTopology X] [Finite X]
  (Y : TopRep k H₂) [ContinuousSMul H₂ Y] [DiscreteTopology Y] [Finite Y]
  (φ : X →ₗ[k] Y) (hφ : ∀ x : X, φ (frobElt e₁ • x) = frobElt e₂ • φ x)

include hφ in
omit [IsTopologicalGroup H₁] [IsTopologicalGroup H₂] [ContinuousSMul H₁ X] [DiscreteTopology X]
  [Finite X] [ContinuousSMul H₂ Y] [DiscreteTopology Y] [Finite Y] in
private theorem frob_sub_one_comm :
    ModuleCat.ofHom φ ≫ ModuleCat.ofHom (frob e₂ Y - 1) =
      ModuleCat.ofHom (frob e₁ X - 1) ≫ ModuleCat.ofHom φ := by
  ext x
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.sub_apply, map_sub, Module.End.one_apply]
  exact congrArg (· - φ x) (hφ x).symm

/-- **The map of Frobenius complexes** `[X → X] ⟶ [Y → Y]` given by `φ` in both degrees.
Kind: definition. -/
def frobCxMap : HomologicalComplex.double (ModuleCat.ofHom (frob e₁ X - 1)) rel01 ⟶
    HomologicalComplex.double (ModuleCat.ofHom (frob e₂ Y - 1)) rel01 :=
  HomologicalComplex.mkHomFromDouble rel01 zero_ne_one
    (ModuleCat.ofHom φ ≫ (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e₂ Y - 1)) rel01).inv)
    (ModuleCat.ofHom φ ≫
      (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e₂ Y - 1)) rel01 zero_ne_one).inv)
    (by
      rw [HomologicalComplex.double_d _ rel01 zero_ne_one]
      simp only [Category.assoc, Iso.inv_hom_id_assoc,
        reassoc_of% (frob_sub_one_comm e₁ e₂ X Y φ hφ)])
    (fun j hj => by
      rw [HomologicalComplex.double_d_eq_zero₁ _ rel01 1 j (by
          simp only [ComplexShape.up_Rel] at hj
          omega), Limits.comp_zero])

/-- `ofCC` on a cochain map. Kind: definition. -/
private def ofCCMap {C D : CochainComplex (ModuleCat k) ℤ} (ψ : C ⟶ D) : GHom (ofCC C) (ofCC D) where
  f i j h := h ▸ (ψ.f i).hom
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj h₁
    change ((C.d i (i + 1) ≫ ψ.f (i + 1)).hom x) = ((ψ.f i ≫ D.d i (i + 1)).hom x)
    rw [ψ.comm]

end UrMap

section UrCompat

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {H₁ H₂ : Type} [Group H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁]
  [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
  (e₁ : H₁ ≃ₜ* ↑TauCeti.zHat.toProfinite.toTop) (e₂ : H₂ ≃ₜ* ↑TauCeti.zHat.toProfinite.toTop)
  (X : TopRep k H₁) [ContinuousSMul H₁ X] [DiscreteTopology X] [Finite X]
  (Y : TopRep k H₂) [ContinuousSMul H₂ Y] [DiscreteTopology Y] [Finite Y]
  (φ : X →ₗ[k] Y) (hφ : ∀ x : X, φ (frobElt e₁ • x) = frobElt e₂ • φ x)
  {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  (π₁ : G₁ →ₜ* H₁) (π₂ : G₂ →ₜ* H₂)
  {M₁ M₂ : Type} [AddCommGroup M₁] [Module k M₁] [DistribMulAction G₁ M₁] [sc₁ : SMulCommClass G₁ k M₁]
  [TopologicalSpace M₁] [DiscreteTopology M₁] [ContinuousSMul G₁ M₁]
  [AddCommGroup M₂] [Module k M₂] [DistribMulAction G₂ M₂] [sc₂ : SMulCommClass G₂ k M₂]
  [TopologicalSpace M₂] [DiscreteTopology M₂] [ContinuousSMul G₂ M₂]
  (f₁ : X →ₗ[k] M₁) (hf₁ : ∀ (g : G₁) (x : X), f₁ (π₁ g • x) = g • f₁ x)
  (f₂ : Y →ₗ[k] M₂) (hf₂ : ∀ (g : G₂) (x : Y), f₂ (π₂ g • x) = g • f₂ x)
  (ψ : G₂ →ₜ* G₁) (c : M₁ →ₗ[k] M₂) (hc : Continuous c) (hcs : ∀ (g : G₂) (m : M₁), c (ψ g • m) = g • c m)
  (h1 : ∀ x : X, f₂ (φ x) = c (f₁ x))

include h1 in
private theorem urToLocal_frobCxMap_zero (x : (HomologicalComplex.double (ModuleCat.ofHom (frob e₁ X - 1))
      rel01).X 0) :
    ((urToLocal e₂ π₂ Y f₂ hf₂).f 0).hom (((frobCxMap e₁ e₂ X Y φ hφ).f 0).hom x) =
      (natHom (contCochainsMap ψ c hc hcs)).f 0 0 rfl (((urToLocal e₁ π₁ X f₁ hf₁).f 0).hom x) := by
  rw [urToLocal_f₀, urToLocal_f₀, frobCxMap, HomologicalComplex.mkHomFromDouble_f₀]
  have hinv : ∀ z : Y, (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e₂ Y - 1)) rel01).hom.hom
      ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e₂ Y - 1)) rel01).inv.hom z) = z :=
    fun z => Iso.inv_hom_id_apply
      (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e₂ Y - 1)) rel01) z
  change (urLin₀ Y f₂) ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e₂ Y - 1)) rel01).hom.hom
      ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e₂ Y - 1)) rel01).inv.hom
        (φ ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e₁ X - 1)) rel01).hom.hom x)))) =
    natF (contCochainsMap ψ c hc hcs) 0
      ((urLin₀ X f₁) ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e₁ X - 1)) rel01).hom.hom x))
  rw [hinv]
  apply Subtype.ext
  funext g
  exact h1 _

include hφ h1 in
private theorem urToLocal_frobCxMap_one (hK : ∀ g : G₂, e₁ (π₁ (ψ g)) = e₂ (π₂ g))
    (x : (HomologicalComplex.double (ModuleCat.ofHom (frob e₁ X - 1)) rel01).X 1) :
    ((urToLocal e₂ π₂ Y f₂ hf₂).f 1).hom (((frobCxMap e₁ e₂ X Y φ hφ).f 1).hom x) =
      (natHom (contCochainsMap ψ c hc hcs)).f 1 1 rfl (((urToLocal e₁ π₁ X f₁ hf₁).f 1).hom x) := by
  rw [urToLocal_f₁, urToLocal_f₁, frobCxMap, HomologicalComplex.mkHomFromDouble_f₁]
  have hinv : ∀ z : Y,
      (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e₂ Y - 1)) rel01 zero_ne_one).hom.hom
        ((HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e₂ Y - 1)) rel01
          zero_ne_one).inv.hom z) = z :=
    fun z => Iso.inv_hom_id_apply
      (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e₂ Y - 1)) rel01 zero_ne_one) z
  change (urLin₁ e₂ π₂ Y f₂)
      ((HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e₂ Y - 1)) rel01 zero_ne_one).hom.hom
        ((HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e₂ Y - 1)) rel01 zero_ne_one).inv.hom
          (φ ((HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e₁ X - 1)) rel01
            zero_ne_one).hom.hom x)))) =
    natF (contCochainsMap ψ c hc hcs) 1
      ((urLin₁ e₁ π₁ X f₁) ((HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e₁ X - 1)) rel01
        zero_ne_one).hom.hom x))
  rw [hinv]
  apply Subtype.ext
  funext g
  refine Eq.trans ?_ (h1 _)
  exact congrArg f₂ (urCocycle_natural e₁ e₂ X Y φ hφ _ _ (hK (g 0)) _).symm

include hφ h1 in
/-- **The inflations commute with the Frobenius-complex map**, in every degree. PROVED. -/
theorem urToLocal_frobCxMap (hK : ∀ g : G₂, e₁ (π₁ (ψ g)) = e₂ (π₂ g)) (n : ℤ)
    (x : (HomologicalComplex.double (ModuleCat.ofHom (frob e₁ X - 1)) rel01).X n) :
    ((urToLocal e₂ π₂ Y f₂ hf₂).f n).hom (((frobCxMap e₁ e₂ X Y φ hφ).f n).hom x) =
      (natHom (contCochainsMap ψ c hc hcs)).f n n rfl (((urToLocal e₁ π₁ X f₁ hf₁).f n).hom x) := by
  obtain rfl | h0 := eq_or_ne n 0
  · exact urToLocal_frobCxMap_zero e₁ e₂ X Y φ hφ π₁ π₂ f₁ hf₁ f₂ hf₂ ψ c hc hcs h1 x
  obtain rfl | h1' := eq_or_ne n 1
  · exact urToLocal_frobCxMap_one e₁ e₂ X Y φ hφ π₁ π₂ f₁ hf₁ f₂ hf₂ ψ c hc hcs h1 hK x
  have s₁ : Subsingleton ((HomologicalComplex.double (ModuleCat.ofHom (frob e₁ X - 1)) rel01).X n) :=
    ModuleCat.isZero_iff_subsingleton.1 (HomologicalComplex.isZero_double_X _ rel01 n h0 h1')
  have s₂ : Subsingleton ((HomologicalComplex.double (ModuleCat.ofHom (frob e₂ Y - 1)) rel01).X n) :=
    ModuleCat.isZero_iff_subsingleton.1 (HomologicalComplex.isZero_double_X _ rel01 n h0 h1')
  have hL : ((urToLocal e₂ π₂ Y f₂ hf₂).f n).hom (((frobCxMap e₁ e₂ X Y φ hφ).f n).hom x) = 0 :=
    (congrArg ((urToLocal e₂ π₂ Y f₂ hf₂).f n).hom
      (Subsingleton.elim (((frobCxMap e₁ e₂ X Y φ hφ).f n).hom x) 0)).trans (map_zero _)
  have hR : ((urToLocal e₁ π₁ X f₁ hf₁).f n).hom x = 0 :=
    (congrArg ((urToLocal e₁ π₁ X f₁ hf₁).f n).hom (Subsingleton.elim x 0)).trans (map_zero _)
  rw [hL, hR]
  exact (map_zero _).symm

end UrCompat

end A2Chain

open A2Chain

section UrPlace

open CategoryTheory NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.Ms7Mx.Q2

variable {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (σ : K₁ ≃+* K₂)
  {S₁ : Set (HeightOneSpectrum (𝓞 K₁))} {S₂ : Set (HeightOneSpectrum (𝓞 K₂))}
  (v : Places K₁ S₁) (w : Places K₂ S₂) (hw : trPlace σ v.1 = w.1)
  {k : Type} [CommRing k] [TopologicalSpace k]
  (X : TopRep k (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K₁ v.1))
  [ContinuousSMul (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K₁ v.1) X] [DiscreteTopology X] [Finite X]
  (Y : TopRep k (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K₂ w.1))
  [ContinuousSMul (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K₂ w.1) Y] [DiscreteTopology Y] [Finite Y]
  (φ : X →ₗ[k] Y) (hφ : ∀ x : X, φ (frobElt (eUr K₁ v.1) • x) = frobElt (eUr K₂ w.1) • φ x)

/-- **The transported unramified condition** `U_v ⟶ U_w`, `φ` in both degrees of the Frobenius
complex. Kind: definition. -/
def urConjMap : GHom (genuineUq K₁ S₁ k v X) (genuineUq K₂ S₂ k w Y) :=
  ofCCMap (frobCxMap (eUr K₁ v.1) (eUr K₂ w.1) X Y φ hφ)

variable {M₁ M₂ : Type} [AddCommGroup M₁] [Module k M₁] [DistribMulAction (GKS K₁ S₁) M₁]
  [SMulCommClass (GKS K₁ S₁) k M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
  [ContinuousSMul (GKS K₁ S₁) M₁]
  [AddCommGroup M₂] [Module k M₂] [DistribMulAction (GKS K₂ S₂) M₂]
  [SMulCommClass (GKS K₂ S₂) k M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
  [ContinuousSMul (GKS K₂ S₂) M₂]
  (f₁ : X →ₗ[k] M₁)
  (hf₁ : ∀ (g : Gloc K₁ v.1) (x : X), f₁ (resUr K₁ v.1 g • x) = locMap K₁ S₁ v.1 g • f₁ x)
  (f₂ : Y →ₗ[k] M₂)
  (hf₂ : ∀ (g : Gloc K₂ w.1) (x : Y), f₂ (resUr K₂ w.1 g • x) = locMap K₂ S₂ w.1 g • f₂ x)
  (c : ResMod (locMap K₁ S₁ v.1) M₁ →ₗ[k] ResMod (locMap K₂ S₂ w.1) M₂) (hc : Continuous c)
  (hcs : ∀ (y : Gloc K₂ w.1) (m : ResMod (locMap K₁ S₁ v.1) M₁),
    c ((trGloc σ hw).symm y • m) = y • c m)
  (h1 : ∀ x : X, f₂ (φ x) = c (f₁ x))

include h1 in
/-- **`urConjMap` is compatible with the inflations `U → L`** and the local transport
`contCochainsMap (trGloc)⁻¹ c`, in every degree, on the nose. PROVED. -/
theorem genuineιq_urConjMap (n : ℤ) (x : (genuineUq K₁ S₁ k v X).X n) :
    (genuineιq K₂ S₂ k M₂ w Y f₂ hf₂).f n n rfl ((urConjMap v w X Y φ hφ).f n n rfl x) =
      (natHom (contCochainsMap ((trGloc σ hw).symm : Gloc K₂ w.1 →ₜ* Gloc K₁ v.1) c hc hcs)).f
        n n rfl ((genuineιq K₁ S₁ k M₁ v X f₁ hf₁).f n n rfl x) := by
  have hK : ∀ g : Gloc K₂ w.1, eUr K₁ v.1 (resUr K₁ v.1
      (((trGloc σ hw).symm : Gloc K₂ w.1 →ₜ* Gloc K₁ v.1) g)) = eUr K₂ w.1 (resUr K₂ w.1 g) :=
    fun g => by
      have := eUr_resUr_trGloc σ hw ((trGloc σ hw).symm g)
      rw [ContinuousMulEquiv.apply_symm_apply] at this
      exact this.symm
  have key := urToLocal_frobCxMap (k := k) (G₁ := Gloc K₁ v.1) (G₂ := Gloc K₂ w.1)
    (M₁ := ResMod (locMap K₁ S₁ v.1) M₁)
    (M₂ := ResMod (locMap K₂ S₂ w.1) M₂)
    (sc₁ := instSMulCommClassResMod _ _) (sc₂ := instSMulCommClassResMod _ _)
    (eUr K₁ v.1) (eUr K₂ w.1) X Y φ hφ (resUr K₁ v.1) (resUr K₂ w.1) f₁ hf₁ f₂ hf₂
    ((trGloc σ hw).symm : Gloc K₂ w.1 →ₜ* Gloc K₁ v.1) c hc hcs h1 hK n x
  exact key

end UrPlace

section UrRep

open NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.OneProof.Ms7Mx.Q2

variable {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (σ : K₁ ≃+* K₂)
  {S₀₁ S₁ : Set (HeightOneSpectrum (𝓞 K₁))} {S₀₂ S₂ : Set (HeightOneSpectrum (𝓞 K₂))}
  (v : NewPlaces K₁ S₀₁ S₁) (w : NewPlaces K₂ S₀₂ S₂) (hw : trPlace σ v.1 = w.1)
  {k : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  {M₁ M₂ : Type} [AddCommGroup M₁] [Module k M₁] [DistribMulAction (GKS K₁ S₀₁) M₁]
  [SMulCommClass (GKS K₁ S₀₁) k M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
  [AddCommGroup M₂] [Module k M₂] [DistribMulAction (GKS K₂ S₀₂) M₂]
  [SMulCommClass (GKS K₂ S₀₂) k M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
  (c : M₁ →ₗ[k] M₂)

/-- `c` read on the unramified representations (same carriers). Kind: definition. -/
def A2Chain.urRepMap : urRep k M₁ v →ₗ[k] urRep k M₂ w := c

/-- **On the unramified representations `urRep`, a coefficient map compatible with the local
transport intertwines the Frobenii** (a Frobenius lift at `v` goes to one at `w`;
`trGloc_isArithFrobeniusLift`). PROVED. -/
theorem urRep_frob_natural
    (hcs : ∀ (y : Gloc K₂ w.1) (m : M₁),
      c (locMap K₁ S₀₁ v.1 ((trGloc σ hw).symm y) • m) = locMap K₂ S₀₂ w.1 y • c m)
    (x : urRep k M₁ v) :
    urRepMap v w c (frobElt (eUr K₁ v.1) • x) = frobElt (eUr K₂ w.1) • urRepMap v w c x := by
  obtain ⟨g, hg⟩ := TauCeti.exists_isArithFrobeniusLift (v.1.adicCompletion K₁)
  have hv : frobElt (eUr K₁ v.1) = urRes K₁ v.1 g :=
    (ZInQ.Manuscript.RC.Local.resUr_of_isArithFrobeniusLift hg).symm
  have hw' : frobElt (eUr K₂ w.1) = urRes K₂ w.1 (trGloc σ hw g) :=
    (ZInQ.Manuscript.RC.Local.resUr_of_isArithFrobeniusLift
      (trGloc_isArithFrobeniusLift σ hw g hg)).symm
  show c (urFactor K₁ v (frobElt (eUr K₁ v.1)) • (show M₁ from x)) =
    urFactor K₂ w (frobElt (eUr K₂ w.1)) • c (show M₁ from x)
  rw [hv, hw', ← urFactor_spec, ← urFactor_spec]
  have := hcs (trGloc σ hw g) x
  rwa [ContinuousMulEquiv.symm_apply_apply] at this

end UrRep

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
