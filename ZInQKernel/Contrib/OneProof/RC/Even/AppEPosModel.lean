import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonModelNative
import ZInQKernel.Contrib.OneProof.RC.Even.AppEFreeModel

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the positive model, with the wedge model defined

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, tex 7371–7397, 7487–7506, 7519–7522. In the
ELLIOT existential, the wedge model `M : EvenWedgeModel` is pure data (per character `x`, a rank-two
space `V x`, a nonzero `θ x ∈ ⋀²(V x)` and two vectors `a x`, `b x`), pinned by the native model
through an identification `ι x : H¹(P ⊗ K) ≃ V x`. This file removes `M` as a binder: it is
DEFINED from the native data, with `V x := H¹(P ⊗ K)` (`K = Frac A`, reached by
`ΛG → 𝒪₀[G] → K` at `x`) and `ι x := id`. All PROVED:

* `EvenPosModel hΛ ΛG toOuter`: the native inputs without `M` (the fields of `EvenNativeModel`
  other than `ι`, `hι_a`, `hι_b`, `hι_t`): the compatible finite free model `P` (MANUSCRIPT TEXT,
  tex 7371, 7388–7397), the residual dimensions (tex 7487–7500), the classes `aΛ`, `bΛ`
  (tex 7519–7521) and the original basis `t₀, t₁` over `𝒪₀[G]` (tex 7522, 7596–7599);
* `bcCompIso`: `P ⊗_f S ⊗_g S' ≅ P ⊗_{g ∘ f} S'` as complexes;
* `EvenPosModel.finrank_V`: `H¹(P ⊗ K)` has dimension two (from (E.3) after base change,
  `freeModel_homology_two_baseChange`);
* `EvenPosModel.span_β`: the images of `t₀, t₁` span `H¹(P ⊗ K)` (the homotopy equivalence
  `P ⊗ 𝒪₀[G] ≃ 𝒪₀[G]²[−1]` of (E.3), `homotopyEquiv_single_two`, after base change to `K`);
* `EvenPosModel.θ_ne`: the image of `t₀ ∧ t₁` in `⋀²H¹(P ⊗ K)` is nonzero;
* **`EvenPosModel.wedge`**, **`EvenPosModel.native`**: the wedge model and the native model
  (`ι x := id`), so `M` is a definition;
* `EvenNativeModel.toPos`: the forgetful map (the converse direction).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Manuscript.RC.Even.Outer

attribute [local instance] isLocalRing_lamTwoGroupRing

/-! ## Base change in two steps -/

section TwoStep

variable {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃]

/-- **`(P ⊗ S) ⊗ S' ≅ P ⊗ S'`** as complexes, componentwise `extendScalarsComp`. -/
def bcCompIso (f : R₁ →+* R₂) (g : R₂ →+* R₃) (P : CochainComplex (ModuleCat.{0} R₁) ℤ) :
    baseChangeComplex (g.comp f) P ≅ baseChangeComplex g (baseChangeComplex f P) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (ModuleCat.extendScalarsComp f g).app (P.X i))
    (fun i j _ => ((ModuleCat.extendScalarsComp f g).hom.naturality (P.d i j)).symm)

theorem bcCompIso_hom_f (f : R₁ →+* R₂) (g : R₂ →+* R₃) (P : CochainComplex (ModuleCat.{0} R₁) ℤ)
    (i : ℤ) : (bcCompIso f g P).hom.f i = (ModuleCat.extendScalarsComp f g).hom.app (P.X i) :=
  rfl

/-- On a term in degree `i`: `bcTermMap q ↦ 1 ⊗ q`. -/
theorem bcCompIso_hom_bcTermMap (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    (P : CochainComplex (ModuleCat.{0} R₁) ℤ) (i : ℤ) (q : (baseChangeComplex f P).X i) :
    ((bcCompIso f g P).hom.f i).hom (bcTermMap f (g.comp f) g rfl (P.X i) q) =
      bcUnitMap g ((baseChangeComplex f P).X i) q := by
  have key : bcTermHom f (g.comp f) g rfl (P.X i) ≫
      (ModuleCat.restrictScalars g).map ((bcCompIso f g P).hom.f i) =
      (ModuleCat.extendRestrictScalarsAdj g).unit.app ((baseChangeComplex f P).X i) := by
    refine ModuleCat.ExtendScalars.hom_ext fun m => ?_
    erw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply, ConcreteCategory.comp_apply,
      ModuleCat.restrictScalars.map_apply]
    have h1 : (ConcreteCategory.hom (bcTermHom f (g.comp f) g rfl (P.X i))) ((1 : R₂) ⊗ₜ[R₁] m) =
        bcUnitMap (g.comp f) (P.X i) m := by
      erw [← bcUnitMap_apply f (P.X i) m]
      exact bcTermMap_bcUnitMap f (g.comp f) g rfl (P.X i) m
    erw [h1, bcUnitMap_apply, bcCompIso_hom_f]
    exact ModuleCat.extendScalarsComp_hom_app_one_tmul f g (P.X i) m
  have h2 := congrArg (fun φ => (ConcreteCategory.hom φ) q) key
  simp only [ConcreteCategory.comp_apply, ModuleCat.restrictScalars.map_apply] at h2
  erw [bcUnitMap_apply, ← ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
  exact h2

theorem bcCompIso_inv_bcUnitMap (f : R₁ →+* R₂) (g : R₂ →+* R₃)
    (P : CochainComplex (ModuleCat.{0} R₁) ℤ) (i : ℤ) (q : (baseChangeComplex f P).X i) :
    ((bcCompIso f g P).inv.f i).hom (bcUnitMap g ((baseChangeComplex f P).X i) q) =
      bcTermMap f (g.comp f) g rfl (P.X i) q := by
  rw [← bcCompIso_hom_bcTermMap f g P i q, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    Iso.hom_inv_id, HomologicalComplex.id_f, ModuleCat.id_apply]

end TwoStep

/-! ## Two lemmas on `⋀²` of a rank-two module -/

section Wedge

/-- If `t₀ ∧ t₁` generates `⋀²M` and `M` is free of rank two, then `t₀, t₁` span `M`. -/
theorem span_pair_eq_top_of_wedge {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (bas : Module.Basis (Fin 2) R M) (t₀ t₁ : M)
    (ht : Submodule.span R {exteriorPower.ιMulti R 2 ![t₀, t₁]} = ⊤) :
    Submodule.span R (Set.range ![t₀, t₁]) = ⊤ := by
  have h1 : exteriorPower.ιMulti R 2 ⇑bas ∈
      Submodule.span R {exteriorPower.ιMulti R 2 ![t₀, t₁]} := by
    rw [ht]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
  have h2 := congrArg (exteriorPower.alternatingMapLinearEquiv bas.det) hc
  rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Module.Basis.det_self, smul_eq_mul] at h2
  exact ((bas.is_basis_iff_det).mpr
    (IsUnit.of_mul_eq_one (a := bas.det ![t₀, t₁]) c (by rw [mul_comm]; exact h2))).2

/-- The wedge of a spanning pair in a free module of rank two is nonzero (over any nontrivial
commutative ring: a surjective endomorphism of `R²` is injective). -/
theorem wedge_ne_zero_of_span {K V : Type} [CommRing K] [Nontrivial K] [AddCommGroup V]
    [Module K V] (e : V ≃ₗ[K] (Fin 2 → K)) (v₀ v₁ : V)
    (hs : Submodule.span K (Set.range ![v₀, v₁]) = ⊤) :
    exteriorPower.ιMulti K 2 ![v₀, v₁] ≠ 0 := by
  classical
  let L : (Fin 2 → K) →ₗ[K] V := Fintype.linearCombination K ![v₀, v₁]
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]
  have hinj : Function.Injective L := by
    have h := OrzechProperty.injective_of_surjective_endomorphism (e.toLinearMap ∘ₗ L) (by
      rw [LinearMap.coe_comp]
      exact e.surjective.comp hsurj)
    rw [LinearMap.coe_comp] at h
    exact h.of_comp
  have hbij : Function.Bijective L := ⟨hinj, hsurj⟩
  let b : Module.Basis (Fin 2) K V := Module.Basis.ofEquivFun (LinearEquiv.ofBijective L hbij).symm
  have hb : ⇑b = ![v₀, v₁] := by
    funext i
    rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
    change L (Pi.single i 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
  intro h0
  have h3 := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) h0
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_zero, ← hb,
    Module.Basis.det_self] at h3
  exact one_ne_zero h3

end Wedge


/-! ## Base change of a bounded finite free complex over a local ring with (E.3)'s shape -/

section Generic

variable {ΛG B K : Type} [CommRing ΛG] [CommRing B] [IsLocalRing B] [CommRing K] [Nontrivial K]
  (f : ΛG →+* B)
  (ψ : B →+* K) (P : CochainComplex (ModuleCat.{0} ΛG) ℤ)

/-- The map `H¹(P ⊗ B) → H¹(P ⊗ K)` on the homology object. -/
abbrev bcH1 (t : (baseChangeComplex f P).homology 1) :
    LinearMap.ker (twoTermDbar (baseChangeComplex (ψ.comp f) P)) :=
  bcTermH1 f (ψ.comp f) ψ rfl P (twoTermHomologyOneEquiv (baseChangeComplex f P) t)

omit [IsLocalRing B] [CommRing K] [Nontrivial K] in
/-- The base-changed complex is bounded and finite free (PROVED). -/
theorem bc_bounded_free (hfree : ∀ i, Module.Free ΛG (P.X i))
    (hfin : ∀ i, Module.Finite ΛG (P.X i))
    (hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i)) :
    (∀ i, Module.Free B ((baseChangeComplex f P).X i)) ∧
      (∀ i, Module.Finite B ((baseChangeComplex f P).X i)) ∧
      ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton ((baseChangeComplex f P).X i) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · have := hfree i
    exact baseChange_free f (P.X i)
  · have := hfin i
    exact baseChange_finite f (P.X i)
  · obtain ⟨lo, up, h⟩ := hbdd
    refine ⟨lo, up, fun i hi => ?_⟩
    have := h i hi
    exact baseChange_subsingleton f (P.X i)

omit [Nontrivial K] in
/-- **`H¹(P ⊗ K) ≅ K²`** when `P ⊗ B` has (E.3)'s residual shape (PROVED). -/
theorem bc_equiv_two (φ : ΛG →+* K) (hφ : ψ.comp f = φ) (hfree : ∀ i, Module.Free ΛG (P.X i))
    (hfin : ∀ i, Module.Finite ΛG (P.X i))
    (hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i))
    (hdim : ∀ i, Module.finrank (IsLocalRing.ResidueField B)
      ((residualComplex (IsLocalRing.residue B) (baseChangeComplex f P)).homology i) =
        if i = 1 then 2 else 0) :
    Nonempty (LinearMap.ker (twoTermDbar (baseChangeComplex φ P)) ≃ₗ[K] (Fin 2 → K)) := by
  subst hφ
  obtain ⟨hfree', hfin', hbdd'⟩ := bc_bounded_free f P hfree hfin hbdd
  obtain ⟨⟨e⟩, -⟩ := freeModel_homology_two_baseChange (baseChangeComplex f P) hbdd' hdim ψ
  let e2 := (HomologicalComplex.homologyFunctor (ModuleCat.{0} K) (ComplexShape.up ℤ) 1).mapIso
    (bcCompIso f ψ P)
  exact ⟨(twoTermHomologyOneEquiv (baseChangeComplex (ψ.comp f) P)).symm.trans
    (e2 ≪≫ e).toLinearEquiv⟩

/-- **`H¹(P ⊗ K)` has rank two** when `P ⊗ B` has (E.3)'s residual shape (PROVED). -/
theorem finrank_bc_eq_two (φ : ΛG →+* K) (hφ : ψ.comp f = φ) (hfree : ∀ i, Module.Free ΛG (P.X i))
    (hfin : ∀ i, Module.Finite ΛG (P.X i))
    (hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i))
    (hdim : ∀ i, Module.finrank (IsLocalRing.ResidueField B)
      ((residualComplex (IsLocalRing.residue B) (baseChangeComplex f P)).homology i) =
        if i = 1 then 2 else 0) :
    Module.finrank K (LinearMap.ker (twoTermDbar (baseChangeComplex φ P))) = 2 := by
  obtain ⟨e⟩ := bc_equiv_two f ψ P φ hφ hfree hfin hbdd hdim
  exact e.finrank_eq.trans (Module.finrank_fin_fun _)

omit [Nontrivial K] in
/-- **The images of a spanning pair of `H¹(P ⊗ B)` span `H¹(P ⊗ K)`** (PROVED: (E.3)'s homotopy
equivalence `P ⊗ B ≃ B²[−1]` after base change to `K`). -/
theorem span_bc_eq_top (φ : ΛG →+* K) (hφ : ψ.comp f = φ) (hfree : ∀ i, Module.Free ΛG (P.X i))
    (hfin : ∀ i, Module.Finite ΛG (P.X i))
    (hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i))
    (hdim : ∀ i, Module.finrank (IsLocalRing.ResidueField B)
      ((residualComplex (IsLocalRing.residue B) (baseChangeComplex f P)).homology i) =
        if i = 1 then 2 else 0)
    (t₀ t₁ : (baseChangeComplex f P).homology 1)
    (ht : Submodule.span B (Set.range ![t₀, t₁]) = ⊤) :
    Submodule.span K (Set.range ![bcTermH1 f φ ψ hφ P (twoTermHomologyOneEquiv _ t₀),
      bcTermH1 f φ ψ hφ P (twoTermHomologyOneEquiv _ t₁)]) = ⊤ := by
  classical
  subst hφ
  obtain ⟨hfree', hfin', hbdd'⟩ := bc_bounded_free f P hfree hfin hbdd
  obtain ⟨E⟩ := homotopyEquiv_single_two (baseChangeComplex f P) hbdd' hdim
  have hA := extendScalars_additive ψ
  let G := ModuleCat.extendScalars ψ
  let Q := baseChangeComplex f P
  let Pk := baseChangeComplex (ψ.comp f) P
  let ι := bcCompIso f ψ P
  let v : Fin 2 → LinearMap.ker (twoTermDbar Pk) := ![bcH1 f ψ P t₀, bcH1 f ψ P t₁]
  let W : Submodule K (Pk.X 1 ⧸ twoTermB1 Pk) :=
    Submodule.span K (Set.range fun i => ((v i : LinearMap.ker (twoTermDbar Pk)) :
      Pk.X 1 ⧸ twoTermB1 Pk))
  -- step A: base-changed cocycles of `P ⊗ B` have classes in `W`
  have hstepA : ∀ q : Q.X 1, (Q.d 1 2).hom q = 0 →
      (Submodule.Quotient.mk (bcTermMap f (ψ.comp f) ψ rfl (P.X 1) q) :
        Pk.X 1 ⧸ twoTermB1 Pk) ∈ W := by
    intro q hq
    have hc : (Submodule.Quotient.mk q : Q.X 1 ⧸ twoTermB1 Q) ∈ LinearMap.ker (twoTermDbar Q) := by
      rw [LinearMap.mem_ker]
      exact Subtype.ext ((twoTermDbar_mk Q q).trans hq)
    have hτ : (twoTermHomologyOneEquiv Q).symm ⟨_, hc⟩ ∈
        Submodule.span B (Set.range ![t₀, t₁]) := by
      rw [ht]
      exact Submodule.mem_top
    obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hτ
    have hmk : (Submodule.Quotient.mk (bcTermMap f (ψ.comp f) ψ rfl (P.X 1) q) :
        Pk.X 1 ⧸ twoTermB1 Pk) =
        ((bcTermH1 f (ψ.comp f) ψ rfl P ⟨_, hc⟩ : LinearMap.ker (twoTermDbar Pk)) :
          Pk.X 1 ⧸ twoTermB1 Pk) := rfl
    have hsum : (⟨_, hc⟩ : LinearMap.ker (twoTermDbar Q)) =
        ∑ i, cf i • twoTermHomologyOneEquiv Q (![t₀, t₁] i) := by
      rw [← (twoTermHomologyOneEquiv Q).apply_symm_apply ⟨_, hc⟩, ← hcf, map_sum]
      simp only [map_smul]
    rw [hmk, hsum, map_sum, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [LinearMap.map_smulₛₗ, Submodule.coe_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_⟩)
    fin_cases i <;> rfl
  -- step B: every cocycle of `P ⊗ K` has class in `W`
  let S := (HomologicalComplex.single (ModuleCat.{0} B) (ComplexShape.up ℤ) 1).obj
    (ModuleCat.of B (Fin 2 → B))
  let L : G.obj (S.X 1) →ₗ[K] Pk.X 1 ⧸ twoTermB1 Pk :=
    (twoTermB1 Pk).mkQ ∘ₗ (ι.inv.f 1).hom ∘ₗ (G.map (E.inv.f 1)).hom
  have hinv : ∀ w : G.obj (S.X 1), L w ∈ W := by
    let N : Submodule K (G.obj (S.X 1)) := W.comap L
    have hgen : ∀ m : S.X 1, bcUnitMap ψ (S.X 1) m ∈ N := by
      intro m
      have hq : (Q.d 1 2).hom ((E.inv.f 1).hom m) = 0 := by
        have h1 := congrArg (fun φ => φ.hom m) (E.inv.comm 1 2)
        have h0 : S.d 1 2 = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
        rw [h1, h0, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
      have hval : L (bcUnitMap ψ (S.X 1) m) =
          Submodule.Quotient.mk (bcTermMap f (ψ.comp f) ψ rfl (P.X 1) ((E.inv.f 1).hom m)) := by
        change Submodule.Quotient.mk ((ι.inv.f 1).hom ((G.map (E.inv.f 1)).hom
          (bcUnitMap ψ (S.X 1) m))) = _
        rw [bcUnitMap_apply]
        erw [ModuleCat.ExtendScalars.map_tmul]
        rw [← bcUnitMap_apply, bcCompIso_inv_bcUnitMap f ψ P 1]
      change L (bcUnitMap ψ (S.X 1) m) ∈ W
      rw [hval]
      exact hstepA _ hq
    have hext : ModuleCat.ofHom N.mkQ =
        (0 : G.obj (S.X 1) ⟶ ModuleCat.of K (G.obj (S.X 1) ⧸ N)) :=
      ModuleCat.ExtendScalars.hom_ext fun m =>
        (Submodule.Quotient.mk_eq_zero N).mpr (hgen m)
    intro w
    have hw : N.mkQ w = 0 := congrArg (fun φ => φ.hom w) hext
    exact (Submodule.Quotient.mk_eq_zero N).mp hw
  have hstepB : ∀ u : Pk.X 1, (Pk.d 1 2).hom u = 0 →
      (Submodule.Quotient.mk u : Pk.X 1 ⧸ twoTermB1 Pk) ∈ W := by
    intro u hu
    let u' := (ι.hom.f 1).hom u
    have hu' : (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q).d 1 2).hom u' = 0 := by
      have h1 := congrArg (fun φ => φ.hom u) (ι.hom.comm 1 2)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
      change (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q).d 1 2).hom ((ι.hom.f 1).hom u) = 0
      rw [h1, hu, map_zero]
    let Hh := G.mapHomotopy (c := ComplexShape.up ℤ) E.homotopyHomInvId
    have hc := Hh.comm 1
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 1 2 by norm_num),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by norm_num)] at hc
    have hc' := congrArg (fun φ => φ.hom u') hc
    simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at hc'
    have e1 : (((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (E.hom ≫ E.inv)).f 1).hom u' =
        (G.map (E.inv.f 1)).hom ((G.map (E.hom.f 1)).hom u') := by
      change (G.map ((E.hom ≫ E.inv).f 1)).hom u' = _
      rw [HomologicalComplex.comp_f, G.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    have e2 : (((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (𝟙 Q)).f 1).hom u' = u' := by
      rw [CategoryTheory.Functor.map_id, HomologicalComplex.id_f, ModuleCat.hom_id,
        LinearMap.id_apply]
    rw [e1, e2, hu', map_zero, zero_add] at hc'
    have hiu : (ι.inv.f 1).hom u' = u := by
      change (ι.hom.f 1 ≫ ι.inv.f 1).hom u = u
      rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f, ModuleCat.hom_id,
        LinearMap.id_apply]
    have hmk : (Submodule.Quotient.mk u : Pk.X 1 ⧸ twoTermB1 Pk) = L ((G.map (E.hom.f 1)).hom u') := by
      change _ = Submodule.Quotient.mk ((ι.inv.f 1).hom ((G.map (E.inv.f 1)).hom
        ((G.map (E.hom.f 1)).hom u')))
      rw [hc', map_add, hiu, Submodule.Quotient.eq]
      refine ⟨-(ι.inv.f 0).hom ((Hh.hom 1 0).hom u'), ?_⟩
      have h3 := congrArg (fun φ => φ.hom ((Hh.hom 1 0).hom u')) (ι.inv.comm 0 1)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
      rw [map_neg, h3]
      abel
    rw [hmk]
    exact hinv _
  -- conclusion
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (z : Pk.X 1 ⧸ twoTermB1 Pk)
  have hdu : (Pk.d 1 2).hom u = 0 := by
    have hz := z.2
    rw [LinearMap.mem_ker, ← hu] at hz
    have := congrArg Subtype.val hz
    rwa [twoTermDbar_mk] at this
  have hW := hstepB u hdu
  rw [hu] at hW
  have hW' : (z : Pk.X 1 ⧸ twoTermB1 Pk) ∈ Submodule.map (LinearMap.ker (twoTermDbar Pk)).subtype
      (Submodule.span K (Set.range v)) := by
    rw [← Submodule.span_image, ← Set.range_comp]
    exact hW
  obtain ⟨z', hz', hzz⟩ := hW'
  rw [← Subtype.ext hzz]
  exact hz'

/-- **The image of a generating wedge of `H¹(P ⊗ B)` in `⋀²H¹(P ⊗ K)` is nonzero** (PROVED). -/
theorem wedge_bc_ne_zero (φ : ΛG →+* K) (hφ : ψ.comp f = φ) (hfree : ∀ i, Module.Free ΛG (P.X i))
    (hfin : ∀ i, Module.Finite ΛG (P.X i))
    (hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i))
    (hdim : ∀ i, Module.finrank (IsLocalRing.ResidueField B)
      ((residualComplex (IsLocalRing.residue B) (baseChangeComplex f P)).homology i) =
        if i = 1 then 2 else 0)
    (t₀ t₁ : (baseChangeComplex f P).homology 1)
    (ht : Submodule.span B (Set.range ![t₀, t₁]) = ⊤) :
    exteriorPower.ιMulti K 2 ![bcTermH1 f φ ψ hφ P (twoTermHomologyOneEquiv _ t₀),
      bcTermH1 f φ ψ hφ P (twoTermHomologyOneEquiv _ t₁)] ≠ 0 := by
  obtain ⟨e⟩ := bc_equiv_two f ψ P φ hφ hfree hfin hbdd hdim
  exact wedge_ne_zero_of_span e _ _ (span_bc_eq_top f ψ P φ hφ hfree hfin hbdd hdim t₀ t₁ ht)

end Generic

/-! ## The positive model -/

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ}

/-- **The native inputs of the ELLIOT existential, without the wedge model.** The fields of
`EvenNativeModel` other than the identification `ι` and its three equations, verbatim:
* MANUSCRIPT TEXT: `P`, `free`, `fin`, `hbdd` (the compatible finite free model, tex 7371,
  7388–7397); `hdim` (the residual dimensions over `𝒪₀[G]`, tex 7487–7500);
* MANUSCRIPT TEXT: the `Λ[G]`-classes `aΛ` (the fixed real invariant generator) and `bΛ` (the
  integral positive lift), tex 7519–7521, 7562–7566;
* MANUSCRIPT TEXT: the original basis `t₀, t₁` of `H¹(P ⊗ 𝒪₀[G])` (tex 7522, 7596–7599). -/
structure EvenPosModel (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) (ΛG : Type) [CommRing ΛG]
    (toOuter : ΛG →+* LamTwoGroupRing nb) where
  P : CochainComplex (ModuleCat.{0} ΛG) ℤ
  free : ∀ i, Module.Free ΛG (P.X i)
  fin : ∀ i, Module.Finite ΛG (P.X i)
  hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i)
  hdim : ∀ i, Module.finrank (IsLocalRing.ResidueField (LamTwoGroupRing nb))
    ((residualComplex (IsLocalRing.residue (LamTwoGroupRing nb))
      (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P)).homology i) = if i = 1 then 2 else 0
  aΛ : LinearMap.ker (twoTermDbar P)
  bΛ : LinearMap.ker (twoTermDbar P)
  t₀ : (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P).homology 1
  t₁ : (baseChangeComplex (S := LamTwoGroupRing nb) toOuter P).homology 1
  ht : Submodule.span (LamTwoGroupRing nb)
    {exteriorPower.ιMulti (LamTwoGroupRing nb) 2 ![t₀, t₁]} = ⊤

variable {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A} {ΛG : Type} [CommRing ΛG]
  {toOuter : ΛG →+* LamTwoGroupRing nb}

/-- The rational degree-one cohomology `H¹(P ⊗ K)` at `x` (`ker d̄`). -/
abbrev EvenPosModel.V (Pm : EvenPosModel hΛ ΛG toOuter) (x : Fin nb → ZMod 2) : Type :=
  LinearMap.ker (twoTermDbar (baseChangeComplex (ratHom hΛ toOuter x) Pm.P))

/-- `P ⊗ 𝒪₀[G]` as free-model data over the local ring `𝒪₀[G]`. -/
abbrev EvenPosModel.fmd (Pm : EvenPosModel hΛ ΛG toOuter) : FreeModelData (LamTwoGroupRing nb) :=
  freeModelDataOfBaseChange toOuter Pm.P Pm.free Pm.fin Pm.hbdd Pm.hdim

/-- **`H¹(P ⊗ K)` has dimension two** (PROVED: (E.3) after base change to `K`). -/
theorem EvenPosModel.finrank_V (Pm : EvenPosModel hΛ ΛG toOuter) (x : Fin nb → ZMod 2) :
    Module.finrank (FractionRing A) (Pm.V x) = 2 :=
  finrank_bc_eq_two (B := LamTwoGroupRing nb) (K := FractionRing A) toOuter (baseChangeHom A hΛ x)
    Pm.P (ratHom hΛ toOuter x) (baseChangeHom_comp_toOuter hΛ toOuter x) Pm.free Pm.fin Pm.hbdd
    (by exact Pm.hdim)

/-- `t₀, t₁` span `H¹(P ⊗ 𝒪₀[G])` (PROVED: it is free of rank two and `t₀ ∧ t₁` generates `⋀²`). -/
theorem EvenPosModel.span_t (Pm : EvenPosModel hΛ ΛG toOuter) :
    Submodule.span (LamTwoGroupRing nb) (Set.range ![Pm.t₀, Pm.t₁]) = ⊤ := by
  obtain ⟨⟨e⟩, -⟩ := @freeModel_homology_two (LamTwoGroupRing nb) _ _ Pm.fmd.P Pm.fmd.free
    Pm.fmd.fin Pm.fmd.hbdd Pm.fmd.hdim
  exact span_pair_eq_top_of_wedge (Module.Basis.ofEquivFun e.toLinearEquiv) Pm.t₀ Pm.t₁ Pm.ht

/-- **The image of `t₀ ∧ t₁` in `⋀²H¹(P ⊗ K)` is nonzero** (PROVED: `wedge_bc_ne_zero`). -/
theorem EvenPosModel.θ_ne (Pm : EvenPosModel hΛ ΛG toOuter) (x : Fin nb → ZMod 2) :
    exteriorPower.ιMulti (FractionRing A) 2
      ![outerRatH1 hΛ toOuter x Pm.P (twoTermHomologyOneEquiv _ Pm.t₀),
        outerRatH1 hΛ toOuter x Pm.P (twoTermHomologyOneEquiv _ Pm.t₁)] ≠ 0 := by
  have h := wedge_bc_ne_zero (B := LamTwoGroupRing nb) (K := FractionRing A) toOuter
    (baseChangeHom A hΛ x) Pm.P (ratHom hΛ toOuter x) (baseChangeHom_comp_toOuter hΛ toOuter x)
    Pm.free Pm.fin Pm.hbdd (by exact Pm.hdim) (by exact Pm.t₀) (by exact Pm.t₁) (by exact Pm.span_t)
  exact h

/-- **The wedge model, defined** (PROVED): `V x := H¹(P ⊗ K)`, `θ x` the image of `t₀ ∧ t₁`, and
`a x`, `b x` the images of `aΛ`, `bΛ`. -/
def EvenPosModel.wedge (Pm : EvenPosModel hΛ ΛG toOuter) (cE : ℕ) : EvenWedgeModel A nb cE where
  V x := Pm.V x
  rank x := Pm.finrank_V x
  θ x := exteriorPower.ιMulti (FractionRing A) 2
    ![outerRatH1 hΛ toOuter x Pm.P (twoTermHomologyOneEquiv _ Pm.t₀),
      outerRatH1 hΛ toOuter x Pm.P (twoTermHomologyOneEquiv _ Pm.t₁)]
  θ_ne x := Pm.θ_ne x
  a x := ratUnitH1 hΛ toOuter x Pm.P Pm.aΛ
  b x := ratUnitH1 hΛ toOuter x Pm.P Pm.bΛ

/-- **The native model on the defined wedge model** (PROVED), with `ι x := id`. -/
def EvenPosModel.native (Pm : EvenPosModel hΛ ΛG toOuter) (cE : ℕ) :
    EvenNativeModel (Pm.wedge cE) hΛ ΛG toOuter where
  P := Pm.P
  free := Pm.free
  fin := Pm.fin
  hbdd := Pm.hbdd
  hdim := Pm.hdim
  aΛ := Pm.aΛ
  bΛ := Pm.bΛ
  t₀ := Pm.t₀
  t₁ := Pm.t₁
  ht := Pm.ht
  ι x := LinearEquiv.refl (FractionRing A) (Pm.V x)
  hι_a _ := rfl
  hι_b _ := rfl
  hι_t _ := rfl

/-- **The forgetful map** (the converse direction): the native inputs of a native model. -/
def EvenNativeModel.toPos {cE : ℕ} {M : EvenWedgeModel A nb cE}
    (Nn : EvenNativeModel M hΛ ΛG toOuter) : EvenPosModel hΛ ΛG toOuter where
  P := Nn.P
  free := Nn.free
  fin := Nn.fin
  hbdd := Nn.hbdd
  hdim := Nn.hdim
  aΛ := Nn.aΛ
  bΛ := Nn.bΛ
  t₀ := Nn.t₀
  t₁ := Nn.t₁
  ht := Nn.ht

end ZInQ.Manuscript.RC.Even.AppE
