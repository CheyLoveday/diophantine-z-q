module

public import ZInQKernel.Contrib.OneProof.KatoEtaleClosedImmersionCounit
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Functor.TypeValuedFlat

/-! Étale neighborhoods along a closed immersion, and the closed counit

For a closed immersion `i : Z ⟶ Y`:

* (Stacks 04D1, locally) an étale scheme `W ⟶ Z` with a point `x : Spec Ω ⟶ W` is
  refined by the base change `V ×_Y Z` of an étale `V ⟶ Y`: locally `W` is standard
  étale over an affine open `Spec B ⊆ Z`, `B = A/I` for an affine open `Spec A ⊆ Y`,
  and lifting the monic polynomial `f` and `g` to `A` gives a standard étale
  `A`-algebra `D` with `B ⊗_A D` isomorphic to the localization of `W`
  (`exists_standardEtale_lift`, `exists_etale_lift_closed`); this uses Mathlib's local
  structure theorem `Algebra.IsEtaleAt.exists_isStandardEtale`;
* two maps `V ×_Y Z ⟶ W` over `Z` agreeing at a geometric point agree after
  restricting to an open of `V` (`etaleClosed_equalize`), since `W ⟶ Z` is unramified
  and `V ×_Y Z ⟶ V` is an embedding;
* hence the functor of elements induced by base change along `i` is initial at every
  geometric point of `Z` (`etaleComapElements_initial`), the counit `i^* i_* G ⟶ G` is
  an isomorphism (`etaleClosedImmersion_counit_isIso`) and `i_*` is fully faithful
  (`etaleClosedImmersionDirectImageFullyFaithful`, Stacks 04CA).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- Lifting a standard étale presentation along a surjection: for `A ⟶ B` surjective
and `C` étale over `B`, at any prime `Q` of `C` there are `c ∉ Q` and a standard étale
`A`-algebra `D` with `B ⊗_A D ≃ C[1/c]` as `B`-algebras. -/
theorem exists_standardEtale_lift {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] (hsurj : Function.Surjective (algebraMap A B))
    [Algebra.Etale B C] (Q : Ideal C) [Q.IsPrime] :
    ∃ (c : C) (_ : c ∉ Q) (P : StandardEtalePair A),
      Nonempty (B ⊗[A] P.Ring ≃ₐ[B] Localization.Away c) := by
  obtain ⟨c, hc, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := B) Q
  let Pr := hstd.nonempty_standardEtalePresentation.some
  obtain ⟨f₀, hf₀, -, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts _ |>.mpr (Polynomial.map_surjective _ hsurj Pr.f)) Pr.monic_f
  obtain ⟨g₀, hg₀⟩ := Polynomial.map_surjective _ hsurj Pr.g
  let P : StandardEtalePair A :=
    ⟨f₀, hmon, g₀ * Polynomial.derivative f₀, ⟨g₀, 0, 1, by ring⟩⟩
  let PA : StandardEtalePresentation A P.Ring :=
    ⟨P, P.X, P.hasMap_X, by rw [P.lift_X_left]; exact Function.bijective_id⟩
  let Pb := PA.baseChange (T := B)
  have hPf : Pb.f = Pr.f := hf₀
  have hPg : Pb.g = Pr.g * Polynomial.derivative Pr.f := by
    change Polynomial.map _ (g₀ * Polynomial.derivative f₀) = _
    rw [Polynomial.map_mul, ← Polynomial.derivative_map, hg₀, hf₀]
  have h1 : Pr.HasMap Pb.X := by
    refine ⟨?_, ?_⟩
    · rw [← hPf]; exact Pb.hasMap_X.1
    · have := Pb.hasMap_X.2
      rw [hPg, map_mul] at this
      exact isUnit_of_mul_isUnit_left this
  have h2 : Pb.HasMap Pr.X := by
    refine ⟨?_, ?_⟩
    · rw [hPf]; exact Pr.hasMap_X.1
    · rw [hPg, map_mul]
      exact Pr.hasMap_X.2.mul Pr.hasMap_X.isUnit_derivative_f
  let α : Pr.Ring →ₐ[B] Pb.Ring := Pr.lift Pb.X h1
  let β : Pb.Ring →ₐ[B] Pr.Ring := Pb.lift Pr.X h2
  let e2 : Pb.Ring ≃ₐ[B] Pr.Ring := AlgEquiv.ofAlgHom β α
    (StandardEtalePair.hom_ext (P := Pr.P) (by simp [α, β])) (StandardEtalePair.hom_ext (P := Pb.P) (by simp [α, β]))
  exact ⟨c, hc, P, ⟨Pb.equivRing.trans (e2.trans Pr.equivRing.symm)⟩⟩

/-- The affine open `Spec Γ(Z, i⁻¹U) ⟶ Z` is the base change of `Spec Γ(Y, U) ⟶ Y`. -/
theorem isPullback_fromSpec_closed {Z Y : Scheme.{u}} (i : Z ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen (i ⁻¹ᵁ U)) :
    IsPullback hU'.fromSpec (Spec.map (i.appLE U (i ⁻¹ᵁ U) le_rfl)) i hU.fromSpec := by
  have h0 := (isPullback_morphismRestrict i U).flip
  refine h0.of_iso hU'.isoSpec (Iso.refl _) hU.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [IsAffineOpen.isoSpec_hom_fromSpec]
  · rw [← cancel_mono hU.fromSpec, Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec,
      Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec i hU hU', ← Category.assoc,
      IsAffineOpen.isoSpec_hom_fromSpec, morphismRestrict_ι]
  · simp
  · simp [IsAffineOpen.isoSpec_hom_fromSpec]

/-- Scheme form of the lifting: an étale `W ⟶ Z` with a point is refined, over `Z`, by
the base change of an étale `V' ⟶ Y`. -/
theorem exists_etale_lift_closed {Z Y W' : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (w : W' ⟶ Z) [Etale w] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ W') :
    ∃ (V' : Scheme.{u}) (h : V' ⟶ Y) (_ : Etale h) (g : pullback h i ⟶ W')
      (v : Spec (.of Ω) ⟶ pullback h i), g ≫ w = pullback.snd h i ∧ v ≫ g = x := by
  let τ₀ : Spec (.of Ω) := default
  obtain ⟨U, hU, hyU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
    (show i (w (x τ₀)) ∈ (⊤ : Y.Opens) from trivial)
  have hU : IsAffineOpen U := hU
  have hU' : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
  have hxU : x τ₀ ∈ w ⁻¹ᵁ (i ⁻¹ᵁ U) := hyU
  obtain ⟨UW, hUW, hxUW, hle⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    W'.isBasis_affineOpens) hxU
  have hUW : IsAffineOpen UW := hUW
  let φ := i.appLE U (i ⁻¹ᵁ U) le_rfl
  have hφ : Function.Surjective φ.hom := by
    rw [show φ = i.app U from Scheme.Hom.appLE_eq_app i]
    exact i.app_surjective U hU
  let ψ := w.appLE (i ⁻¹ᵁ U) UW hle
  have hψ : ψ.hom.Etale := HasRingHomProperty.appLE @Etale w inferInstance ⟨_, hU'⟩ ⟨UW, hUW⟩ hle
  let _ : Algebra Γ(Y, U) Γ(Z, i ⁻¹ᵁ U) := φ.hom.toAlgebra
  let _ : Algebra Γ(Z, i ⁻¹ᵁ U) Γ(W', UW) := ψ.hom.toAlgebra
  have : Algebra.Etale Γ(Z, i ⁻¹ᵁ U) Γ(W', UW) := hψ
  have hxr : Set.range x ⊆ Set.range hUW.fromSpec := by
    rw [hUW.range_fromSpec]
    rintro _ ⟨τ, rfl⟩
    rw [Subsingleton.elim τ τ₀]
    exact hxUW
  let x₁ := IsOpenImmersion.lift hUW.fromSpec x hxr
  have hx₁ : x₁ ≫ hUW.fromSpec = x := IsOpenImmersion.lift_fac _ _ _
  let q₀ : PrimeSpectrum Γ(W', UW) := x₁ τ₀
  obtain ⟨c, hc, P, ⟨e⟩⟩ := exists_standardEtale_lift (A := Γ(Y, U)) hφ q₀.asIdeal
  let A := Γ(Y, U)
  let B := Γ(Z, i ⁻¹ᵁ U)
  let D := P.Ring
  let algD : A ⟶ CommRingCat.of D := CommRingCat.ofHom (algebraMap A D)
  let h : Spec (CommRingCat.of D) ⟶ Y := Spec.map algD ≫ hU.fromSpec
  have hEt : Etale h := by
    have : Etale (Spec.map algD) :=
      HasRingHomProperty.Spec_iff (P := @Etale).mpr (RingHom.etale_algebraMap.mpr inferInstance)
    infer_instance
  -- the pullback square
  have sq1 := isPullback_fromSpec_closed i hU hU'
  have sq2 := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B D)
  have sq := (sq2.paste_horiz sq1).flip
  let χ := sq.isoPullback
  have hχ₂ : χ.hom ≫ pullback.snd h i = Spec.map (CommRingCat.ofHom
      Algebra.TensorProduct.includeLeftRingHom) ≫ hU'.fromSpec := sq.isoPullback_hom_snd
  let θ : CommRingCat.of (Localization.Away c) ⟶ CommRingCat.of (B ⊗[A] D) :=
    CommRingCat.ofHom e.symm.toRingEquiv.toRingHom
  have : IsIso θ := (RingEquiv.toCommRingCatIso e.symm.toRingEquiv).isIso_hom
  let j : Spec (CommRingCat.of (Localization.Away c)) ⟶ Spec Γ(W', UW) :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(W', UW) (Localization.Away c)))
  have : IsOpenImmersion j := Scheme.isOpenImmersion_SpecMap_localizationAway c
  let g : pullback h i ⟶ W' := χ.inv ≫ Spec.map θ ≫ j ≫ hUW.fromSpec
  have hring : ψ ≫ CommRingCat.ofHom (algebraMap Γ(W', UW) (Localization.Away c)) ≫ θ =
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom := by
    ext b
    change e.symm (algebraMap Γ(W', UW) (Localization.Away c) (algebraMap B Γ(W', UW) b)) =
      b ⊗ₜ 1
    rw [← IsScalarTower.algebraMap_apply, e.symm.commutes]
    rfl
  have hr : Set.range x₁ ⊆ Set.range j := by
    rintro _ ⟨τ, rfl⟩
    rw [Subsingleton.elim τ τ₀]
    have hrange := PrimeSpectrum.localization_away_comap_range (Localization.Away c) c
    exact (Set.ext_iff.mp hrange q₀).mpr hc
  let x₂ := IsOpenImmersion.lift j x₁ hr
  have hx₂ : x₂ ≫ j = x₁ := IsOpenImmersion.lift_fac _ _ _
  refine ⟨_, h, hEt, g, x₂ ≫ inv (Spec.map θ) ≫ χ.hom, ?_, ?_⟩
  · simp only [g, Category.assoc]
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec w hU' hUW hle]
    change χ.inv ≫ Spec.map θ ≫ j ≫ Spec.map ψ ≫ hU'.fromSpec = _
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hring, ← hχ₂, Iso.inv_hom_id_assoc]
  · simp only [g, Category.assoc, Iso.hom_inv_id_assoc, IsIso.inv_hom_id_assoc]
    rw [reassoc_of% hx₂, hx₁]

/-- Étale neighborhoods of a geometric point of an étale `W ⟶ Z` are refined by
base changes of étale neighborhoods along the closed immersion `i`. -/
theorem etaleClosed_lift {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    {Ω : Type u} [Field Ω] (W : Z.Etale) (x : Spec (.of Ω) ⟶ W.left) :
    ∃ (V : Y.Etale) (g : (etaleBaseChange i).obj V ⟶ W)
      (v : Spec (.of Ω) ⟶ ((etaleBaseChange i).obj V).left), v ≫ g.left = x := by
  have : Etale W.hom := W.prop
  obtain ⟨V', h, hEt, g, v, hg, hv⟩ := exists_etale_lift_closed i W.hom x
  exact ⟨MorphismProperty.Over.mk ⊤ h hEt, MorphismProperty.Over.homMk g hg trivial, v, hv⟩

/-- Two maps into an unramified scheme that agree at a point agree on an open
neighborhood; when the source embeds in `S`, that neighborhood is cut out by an
open of `S`. -/
theorem exists_open_eqLocus {P S W' Z' T₀ : Scheme.{u}} (fst : P ⟶ S)
    (hfst : Topology.IsInducing fst) (w : W' ⟶ Z') [FormallyUnramified w] [LocallyOfFiniteType w]
    (a b : P ⟶ W') (hab : a ≫ w = b ≫ w) (v : T₀ ⟶ P) (hv : v ≫ a = v ≫ b) :
    ∃ O : Set S, IsOpen O ∧ (∀ τ, fst (v τ) ∈ O) ∧
      ∀ {T : Scheme.{u}} (g : T ⟶ P), (∀ t, fst (g t) ∈ O) → g ≫ a = g ≫ b := by
  let l : P ⟶ pullback w w := pullback.lift a b hab
  have : IsOpenImmersion (pullback.diagonal w) := FormallyUnramified.isOpenImmersion_diagonal _
  let e : pullback (pullback.diagonal w) l ⟶ P := pullback.snd _ _
  have hea : e ≫ a = e ≫ b := by
    have h0 := pullback.condition (f := pullback.diagonal w) (g := l)
    have h1 := congrArg (· ≫ pullback.fst w w) h0
    have h2 := congrArg (· ≫ pullback.snd w w) h0
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
      l, pullback.lift_fst, pullback.lift_snd] at h1 h2
    exact h1.symm.trans h2
  have hvl : (v ≫ a) ≫ pullback.diagonal w = v ≫ l := by
    apply pullback.hom_ext
    · simp [l]
    · simp [l, hv]
  have hv0 : pullback.lift (v ≫ a) v hvl ≫ e = v := pullback.lift_snd _ _ _
  have hU : IsOpen (Set.range e) := e.isOpenEmbedding.isOpen_range
  obtain ⟨O, hO, hpre⟩ := hfst.isOpen_iff.mp hU
  refine ⟨O, hO, fun τ => ?_, fun {T} g hg => ?_⟩
  · refine (Set.ext_iff.mp hpre _).mpr ?_
    rw [← hv0, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  · have hsub : Set.range g ⊆ Set.range e := by
      rintro _ ⟨t, rfl⟩
      exact (Set.ext_iff.mp hpre _).mp (hg t)
    rw [← IsOpenImmersion.lift_fac e g hsub, Category.assoc, Category.assoc, hea]

/-- Two maps from a base-changed neighborhood agreeing at a geometric point agree after
shrinking the neighborhood on `Y`. -/
theorem etaleClosed_equalize {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (V : Y.Etale) (W : Z.Etale) (h₁ h₂ : (etaleBaseChange i).obj V ⟶ W)
    (v : Spec (.of Ω) ⟶ ((etaleBaseChange i).obj V).left) (hv : v ≫ h₁.left = v ≫ h₂.left) :
    ∃ (V' : Y.Etale) (q : V' ⟶ V) (v' : Spec (.of Ω) ⟶ ((etaleBaseChange i).obj V').left),
      v' ≫ ((etaleBaseChange i).map q).left = v ∧
        (etaleBaseChange i).map q ≫ h₁ = (etaleBaseChange i).map q ≫ h₂ := by
  have hab : h₁.left ≫ W.hom = h₂.left ≫ W.hom :=
    (MorphismProperty.Over.w h₁).trans (MorphismProperty.Over.w h₂).symm
  obtain ⟨O, hO, hvO, hgO⟩ := exists_open_eqLocus (pullback.fst V.hom i)
    (pullback.fst V.hom i).isClosedEmbedding.isInducing W.hom h₁.left h₂.left hab v hv
  let O' : V.left.Opens := ⟨O, hO⟩
  have hι : ∀ x, O'.ι x ∈ O := by
    intro x
    change O'.ι x ∈ (O' : Set V.left)
    rw [← Scheme.Opens.range_ι]
    exact ⟨x, rfl⟩
  let V' : Y.Etale := MorphismProperty.Over.mk ⊤ (O'.ι ≫ V.hom) inferInstance
  let q : V' ⟶ V := MorphismProperty.Over.homMk O'.ι rfl trivial
  have hq : ((etaleBaseChange i).map q).left ≫ pullback.fst V.hom i =
      pullback.fst (O'.ι ≫ V.hom) i ≫ O'.ι := pullback.lift_fst _ _ _
  have hqO : ∀ p, (pullback.fst V.hom i) (((etaleBaseChange i).map q).left p) ∈ O := by
    intro p
    have h' := (Scheme.Hom.comp_apply (((etaleBaseChange i).map q).left)
      (pullback.fst V.hom i) p).symm.trans ((congrArg (fun f => f p) hq).trans
        (Scheme.Hom.comp_apply _ _ p))
    exact (congrArg (· ∈ O) h').mpr (hι _)
  have hvr : Set.range (v ≫ pullback.fst V.hom i) ⊆ Set.range O'.ι := by
    rintro _ ⟨τ, rfl⟩
    refine (Set.ext_iff.mp (Scheme.Opens.range_ι O') _).mpr ?_
    exact (congrArg (· ∈ O) (Scheme.Hom.comp_apply v (pullback.fst V.hom i) τ)).mpr (hvO τ)
  let v₁ := IsOpenImmersion.lift O'.ι (v ≫ pullback.fst V.hom i) hvr
  have hv₁ : v₁ ≫ O'.ι = v ≫ pullback.fst V.hom i := IsOpenImmersion.lift_fac _ _ _
  let v' : Spec (.of Ω) ⟶ pullback (O'.ι ≫ V.hom) i :=
    pullback.lift v₁ (v ≫ pullback.snd V.hom i)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.hom) hv₁).trans
        ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·) pullback.condition).trans
          (Category.assoc _ _ _).symm))))
  refine ⟨V', q, v', ?_, ?_⟩
  · apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (v' ≫ ·) hq).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ O'.ι) (pullback.lift_fst _ _ _)).trans hv₁)))
    · exact (Category.assoc _ _ _).trans ((congrArg (v' ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd _ _ _))
  · apply MorphismProperty.Over.Hom.ext
    exact hgO _ hqO

/-- Initiality of the functor of elements from refinement and equalization. -/
theorem etaleComapElements_initial_of {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Z)
    (hlift : ∀ (W : Z.Etale) (x : Spec (.of Ω) ⟶ W.left), ∃ (V : Y.Etale)
      (g : (etaleBaseChange i).obj V ⟶ W) (v : Spec (.of Ω) ⟶ ((etaleBaseChange i).obj V).left),
        v ≫ g.left = x)
    (heq : ∀ (V : Y.Etale) (W : Z.Etale) (h₁ h₂ : (etaleBaseChange i).obj V ⟶ W)
      (v : Spec (.of Ω) ⟶ ((etaleBaseChange i).obj V).left), v ≫ h₁.left = v ≫ h₂.left →
      ∃ (V' : Y.Etale) (q : V' ⟶ V) (v' : Spec (.of Ω) ⟶ ((etaleBaseChange i).obj V').left),
        v' ≫ ((etaleBaseChange i).map q).left = v ∧
          (etaleBaseChange i).map q ≫ h₁ = (etaleBaseChange i).map q ≫ h₂) :
    (etaleComapElements i s).Initial := by
  have : PreservesFiniteLimits (etaleBaseChange i) := preservesFiniteLimits_of_flat _
  have : PreservesFiniteLimits (etaleBaseChange i ⋙ (Scheme.pointSmallEtale s).fiber) :=
    comp_preservesFiniteLimits _ _
  have : IsCofiltered (etaleBaseChange i ⋙ (Scheme.pointSmallEtale s).fiber).Elements :=
    Functor.isCofiltered_elements _
  apply Functor.initial_of_exists_of_isCofiltered
  · intro d
    obtain ⟨V, g, v, hv⟩ := hlift d.obj d.val.left
    have hvs : v ≫ ((etaleBaseChange i).obj V).hom = s := by
      rw [← MorphismProperty.Over.w g, ← Category.assoc, hv]
      exact Over.w d.val
    refine ⟨Functor.elementsMk _ V (Over.homMk v hvs), ⟨⟨g, ?_⟩⟩⟩
    apply Over.OverMorphism.ext
    exact hv
  · intro d c s₁ s₂
    have h12 : c.val.left ≫ s₁.hom.left = c.val.left ≫ s₂.hom.left := by
      have e₁ := congrArg CommaMorphism.left s₁.map_val
      have e₂ := congrArg CommaMorphism.left s₂.map_val
      exact e₁.trans e₂.symm
    obtain ⟨V', q, v', hv', hq⟩ := heq c.obj d.obj s₁.hom s₂.hom c.val.left h12
    have hvs : v' ≫ ((etaleBaseChange i).obj V').hom = s := by
      rw [← MorphismProperty.Over.w ((etaleBaseChange i).map q), ← Category.assoc, hv']
      exact Over.w c.val
    refine ⟨Functor.elementsMk _ V' (Over.homMk v' hvs), ⟨q, ?_⟩, ?_⟩
    · apply Over.OverMorphism.ext
      exact hv'
    · apply Functor.Elements.Hom.ext
      exact hq

/-- For a closed immersion, the functor of elements induced by base change is initial
at every geometric point of `Z`. -/
theorem etaleComapElements_initial {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Z) :
    (etaleComapElements i s).Initial :=
  etaleComapElements_initial_of i s (etaleClosed_lift i)
    (fun V W h₁ h₂ v hv => etaleClosed_equalize i V W h₁ h₂ v hv)

/-- Stacks 04CA: for a closed immersion `i`, the counit `i^* i_* G ⟶ G` is an
isomorphism. -/
theorem etaleClosedImmersion_counit_isIso {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (G : EtaleAb Z) : IsIso ((etaleInverseImageAdjunction i).counit.app G) :=
  etaleCounit_isIso_of_initial i (fun _ => etaleComapElements_initial i _) G

instance etaleClosedImmersion_counit_isIso' {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] : IsIso (etaleInverseImageAdjunction i).counit := by
  have := etaleClosedImmersion_counit_isIso i
  exact NatIso.isIso_of_isIso_app _

/-- Stacks 04CA: direct image along a closed immersion is fully faithful. -/
def etaleClosedImmersionDirectImageFullyFaithful {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] : (etaleDirectImage i AddCommGrpCat.{u}).FullyFaithful :=
  (etaleInverseImageAdjunction i).fullyFaithfulROfIsIsoCounit

instance etaleClosedImmersionDirectImage_full {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] : (etaleDirectImage i AddCommGrpCat.{u}).Full :=
  (etaleClosedImmersionDirectImageFullyFaithful i).full

instance etaleClosedImmersionDirectImage_faithful {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] : (etaleDirectImage i AddCommGrpCat.{u}).Faithful :=
  (etaleClosedImmersionDirectImageFullyFaithful i).faithful

/-- Stalk of a closed direct image at a geometric point of `Z`: for `s : Spec Ω ⟶ Z`,
the stalk of `i_* G` at `s ≫ i` is the stalk of `G` at `s`, through the canonical map
`etaleComapStalkMap`. -/
def etaleClosedImmersionStalkIso {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Z) (G : EtaleAb Z) :
    (Scheme.pointSmallEtale (s ≫ i)).sheafFiber.obj ((etaleDirectImage i AddCommGrpCat.{u}).obj G) ≅
      (Scheme.pointSmallEtale s).sheafFiber.obj G :=
  have := etaleComapElements_initial i s
  have hκ := etaleComapStalkMap_isIso i s G.obj
  ((pointSheafFiberIsoOfFiberIso (Φ₁ := etaleComapPoint i s) (etaleComapFiberIso i s)
    AddCommGrpCat.{u}).app ((etaleDirectImage i AddCommGrpCat.{u}).obj G)).symm ≪≫
      @asIso _ _ _ _ (etaleComapStalkMap i s G.obj) hκ

end ZInQ.Manuscript.RC.KatoSupport
