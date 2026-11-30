module

public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuityDescent
public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuitySheafify
public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuityLan
public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuityPullback
public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuitySite

/-! The presheaf pullback (left Kan extension) of an étale sheaf along a pro-étale
presentation `Y = lim Dᵢ` satisfies the sheaf condition on the affine étale site of `Y`
(Stacks 03Q6, step (3)–(4) of the outline: coverings descend, and filtered colimits of
equalizers are equalizers). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

section FilteredEqualizer

variable {K : Type u} [SmallCategory K] [IsFiltered K]

/-- Finitely many elements of filtered colimits are represented at a common stage above `j₀`. -/
theorem exists_common_rep {ι : Type u} [Finite ι] (B : ι → K ⥤ AddCommGrpCat.{u})
    (x : ∀ k, (colimit (B k) : AddCommGrpCat.{u})) (j₀ : K) :
    ∃ (j : K) (_ : j₀ ⟶ j) (y : ∀ k, (B k).obj j), ∀ k, colimit.ι (B k) j (y k) = x k := by
  classical
  have := Fintype.ofFinite ι
  choose j f y hy using fun k =>
    Concrete.exists_hom_ι_eq_of_isColimit (B k) (colimit.isColimit _) (x k) j₀
  obtain ⟨S, T⟩ := IsFiltered.sup_objs_exists (insert j₀ (Finset.univ.image j))
  refine ⟨S, (T (by simp)).some, fun k => (B k).map (T (by simp)).some (y k), fun k => ?_⟩
  rw [← hy k]
  exact (colimit.w_apply (B k) _ (y k))

/-- Finitely many equalities in filtered colimits hold at a common later stage. -/
theorem exists_common_eq {α : Type u} [Finite α] (G : α → K ⥤ AddCommGrpCat.{u}) (j : K)
    (a b : ∀ t, (G t).obj j) (h : ∀ t, colimit.ι (G t) j (a t) = colimit.ι (G t) j (b t)) :
    ∃ (j' : K) (f : j ⟶ j'), ∀ t, (G t).map f (a t) = (G t).map f (b t) := by
  classical
  have := Fintype.ofFinite α
  choose k f g hfg using fun t => Concrete.colimit_exists_of_rep_eq (G t) (a t) (b t) (h t)
  let c : α → K := fun t => IsFiltered.coeq (f t) (g t)
  let m : ∀ t, j ⟶ c t := fun t => f t ≫ IsFiltered.coeqHom (f t) (g t)
  have hm : ∀ t, (G t).map (m t) (a t) = (G t).map (m t) (b t) := by
    intro t
    have e : f t ≫ IsFiltered.coeqHom (f t) (g t) = g t ≫ IsFiltered.coeqHom (f t) (g t) :=
      IsFiltered.coeq_condition _ _
    calc (G t).map (m t) (a t)
        = (G t).map (IsFiltered.coeqHom (f t) (g t)) ((G t).map (f t) (a t)) := by
          simp [m, Functor.map_comp]
      _ = (G t).map (IsFiltered.coeqHom (f t) (g t)) ((G t).map (g t) (b t)) := by rw [hfg t]
      _ = (G t).map (m t) (b t) := by simp [m, e, Functor.map_comp]
  clear_value m c
  let O : Finset K := insert j (Finset.univ.image c)
  let H : Finset (Σ' (X Y : K) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    Finset.univ.image fun t => ⟨j, c t, by simp [O], by simp [O], m t⟩
  obtain ⟨S, T, hT⟩ := IsFiltered.sup_exists O H
  refine ⟨S, T (by simp [O]), fun t => ?_⟩
  have e : m t ≫ T (show c t ∈ O by simp [O]) = T (show j ∈ O by simp [O]) :=
    hT (by simp [O]) (by simp [O]) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
  rw [← e, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hm t]

/-- A filtered colimit of diagrams that are eventually equalizer diagrams is an equalizer
diagram (elementwise form, for finitely many terms). -/
theorem colimit_equalizer_of_eventually {ι : Type u} [Finite ι]
    (A : K ⥤ AddCommGrpCat.{u}) (B : ι → K ⥤ AddCommGrpCat.{u})
    (C : ι → ι → K ⥤ AddCommGrpCat.{u}) (r : ∀ k, A ⟶ B k) (s : ∀ k l, B k ⟶ C k l)
    (t : ∀ k l, B l ⟶ C k l) (hcomm : ∀ k l, r k ≫ s k l = r l ≫ t k l) (j₀ : K)
    (H : ∀ (j : K) (_ : j₀ ⟶ j) (x : ∀ k, (B k).obj j),
      (∀ k l, (s k l).app j (x k) = (t k l).app j (x l)) →
        ∃! a : A.obj j, ∀ k, (r k).app j a = x k)
    (x : ∀ k, (colimit (B k) : AddCommGrpCat.{u}))
    (hx : ∀ k l, colim.map (s k l) (x k) = colim.map (t k l) (x l)) :
    ∃! a : (colimit A : AddCommGrpCat.{u}), ∀ k, colim.map (r k) a = x k := by
  classical
  obtain ⟨j, fj, y, hy⟩ := exists_common_rep B x j₀
  have hι : ∀ k l, colimit.ι (C k l) j ((s k l).app j (y k)) =
      colimit.ι (C k l) j ((t k l).app j (y l)) := by
    intro k l
    have h1 := hx k l
    rw [← hy k, ← hy l] at h1
    simpa only [← ConcreteCategory.comp_apply, colimit.ι_map] using h1
  obtain ⟨j', f, hf⟩ := exists_common_eq (α := ι × ι) (fun kl => C kl.1 kl.2) j
    (fun kl => (s kl.1 kl.2).app j (y kl.1)) (fun kl => (t kl.1 kl.2).app j (y kl.2))
    (fun kl => hι kl.1 kl.2)
  have hcompat : ∀ k l, (s k l).app j' ((B k).map f (y k)) =
      (t k l).app j' ((B l).map f (y l)) := by
    intro k l
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, (s k l).naturality,
      (t k l).naturality, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact hf (k, l)
  obtain ⟨a, ha, -⟩ := H j' (fj ≫ f) _ hcompat
  refine ⟨colimit.ι A j' a, fun k => ?_, fun b hb => ?_⟩
  · rw [← ConcreteCategory.comp_apply, colimit.ι_map, ConcreteCategory.comp_apply, ha k, ← hy k]
    exact colimit.w_apply (B k) f (y k)
  · -- uniqueness
    obtain ⟨m, fm, z, hz⟩ := exists_common_rep (ι := ULift.{u} Bool) (fun _ => A)
      (fun i => if i.down then b else colimit.ι A j' a) j₀
    have hz1 : colimit.ι A m (z ⟨true⟩) = b := by simpa using hz ⟨true⟩
    have hz2 : colimit.ι A m (z ⟨false⟩) = colimit.ι A j' a := by simpa using hz ⟨false⟩
    have hB : ∀ k, colimit.ι (B k) m ((r k).app m (z ⟨true⟩)) =
        colimit.ι (B k) m ((r k).app m (z ⟨false⟩)) := by
      intro k
      have e1 : colim.map (r k) (colimit.ι A m (z ⟨true⟩)) =
          colimit.ι (B k) m ((r k).app m (z ⟨true⟩)) := by
        rw [← ConcreteCategory.comp_apply, colimit.ι_map, ConcreteCategory.comp_apply]
      have e2 : colim.map (r k) (colimit.ι A m (z ⟨false⟩)) =
          colimit.ι (B k) m ((r k).app m (z ⟨false⟩)) := by
        rw [← ConcreteCategory.comp_apply, colimit.ι_map, ConcreteCategory.comp_apply]
      rw [← e1, ← e2, hz1, hz2, hb k]
      rw [← ConcreteCategory.comp_apply, colimit.ι_map, ConcreteCategory.comp_apply, ha k, ← hy k]
      exact (colimit.w_apply (B k) f (y k)).symm
    obtain ⟨m', g, hg⟩ := exists_common_eq (fun k => B k) m
      (fun k => (r k).app m (z ⟨true⟩)) (fun k => (r k).app m (z ⟨false⟩)) hB
    have hfam : ∀ k l, (s k l).app m' ((r k).app m' (A.map g (z ⟨false⟩))) =
        (t k l).app m' ((r l).app m' (A.map g (z ⟨false⟩))) := by
      intro k l
      have e := congr_arg (fun φ : A ⟶ C k l => (φ.app m') (A.map g (z ⟨false⟩))) (hcomm k l)
      simpa using e
    obtain ⟨a', -, huniq⟩ := H m' (fm ≫ g) _ hfam
    have hnat : ∀ k w, (r k).app m' (A.map g w) = (B k).map g ((r k).app m w) := fun k w => by
      have h := ConcreteCategory.congr_hom ((r k).naturality g) w
      simpa only [ConcreteCategory.comp_apply] using h
    have e1 : A.map g (z ⟨true⟩) = a' := huniq _ (fun k => by rw [hnat, hnat, hg k])
    have e2 : A.map g (z ⟨false⟩) = a' := huniq _ (fun k => rfl)
    rw [← hz1, ← hz2, ← colimit.w_apply A g (z ⟨true⟩), ← colimit.w_apply A g (z ⟨false⟩),
      e1, e2]

end FilteredEqualizer

variable {X Y : Scheme.{u}} {p : Y ⟶ X}

/-- Stagewise sheaf condition: at a stage where the descended family is jointly surjective,
the restriction of `F` to the affine étale site satisfies the equalizer condition for it. -/
theorem stage_isSheafFor (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {ι : Type u} (V : X.AffineEtale) (W : ι → X.AffineEtale) (τ : ∀ k, W k ⟶ V)
    (hsurj : ⋃ k, Set.range ((affineEtaleToScheme X).map (τ k)) = Set.univ)
    (x : ∀ k, ((etaleAffineRestrict X).obj F).obj.obj (op (W k)))
    (hx : ∀ k l, ((etaleAffineRestrict X).obj F).obj.map (Limits.pullback.fst (τ k) (τ l)).op (x k) =
      ((etaleAffineRestrict X).obj F).obj.map (Limits.pullback.snd (τ k) (τ l)).op (x l)) :
    ∃! a : ((etaleAffineRestrict X).obj F).obj.obj (op V),
      ∀ k, ((etaleAffineRestrict X).obj F).obj.map (τ k).op a = x k := by
  have : PreservesLimitsOfSize.{u, u + 1} (forget AddCommGrpCat.{u}) := inferInstance
  have hF : Presieve.IsSheaf (Scheme.AffineEtale.topology X)
      (((etaleAffineRestrict X).obj F).obj ⋙ forget AddCommGrpCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      (Presheaf.isSheaf_comp_of_isSheaf (J := Scheme.AffineEtale.topology X)
        (P := ((etaleAffineRestrict X).obj F).obj) (s := forget AddCommGrpCat.{u})
        ((etaleAffineRestrict X).obj F).property)
  have hmem := affineEtale_ofArrows_mem_topology X V W τ hsurj
  have h2 : Presieve.IsSheafFor (((etaleAffineRestrict X).obj F).obj ⋙ forget AddCommGrpCat.{u})
      (Presieve.ofArrows W τ) := hF.isSheafFor _ hmem
  rw [Presieve.isSheafFor_arrows_iff_pullbacks] at h2
  exact h2 x (fun k l => hx k l)

theorem EtaleProPresentation.pullback_τ_comm {J : Type u} [SmallCategory J] [IsCofiltered J]
    {V W₁ W₂ : Y.Etale} {P : EtaleProPresentation p J V}
    {P₁ : EtaleProPresentation p J W₁} {P₂ : EtaleProPresentation p J W₂}
    {g₁ : W₁ ⟶ V} {g₂ : W₂ ⟶ V} (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) :
    (EtaleProPresentation.pullbackFst h₁ h₂).τ ≫ h₁.τ =
      (EtaleProPresentation.pullbackSnd h₁ h₂).τ ≫ h₂.τ := by
  ext j
  simp [EtaleProPresentation.pullbackFst_τ_app, EtaleProPresentation.pullbackSnd_τ_app,
    Limits.pullback.condition]

/-- The stage-`j` compatibility for the presented fibre product is the usual pullback
compatibility (the two differ by the identification of `D.obj j` with the pullback). -/
theorem stage_compat_of {J : Type u} [SmallCategory J] [IsCofiltered J]
    (F' : X.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u})
    {V W₁ W₂ : Y.Etale} {P : EtaleProPresentation p J V}
    {P₁ : EtaleProPresentation p J W₁} {P₂ : EtaleProPresentation p J W₂}
    {g₁ : W₁ ⟶ V} {g₂ : W₂ ⟶ V} (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) (j : J)
    (x₁ : F'.obj (op (P₁.D.obj j))) (x₂ : F'.obj (op (P₂.D.obj j)))
    (hx : F'.map ((EtaleProPresentation.pullbackFst h₁ h₂).τ.app j).op x₁ =
      F'.map ((EtaleProPresentation.pullbackSnd h₁ h₂).τ.app j).op x₂) :
    F'.map (Limits.pullback.fst (h₁.τ.app j) (h₂.τ.app j)).op x₁ =
      F'.map (Limits.pullback.snd (h₁.τ.app j) (h₂.τ.app j)).op x₂ := by
  have e := EtaleProPresentation.pullback_D_obj h₁ h₂ j
  rw [EtaleProPresentation.pullbackFst_τ_app, EtaleProPresentation.pullbackSnd_τ_app] at hx
  have := congrArg (F'.map (eqToHom e.symm).op) hx
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at this
  simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans,
    eqToHom_trans_assoc,
    eqToHom_refl, Category.comp_id, Category.id_comp, op_id, Functor.map_id,
    ConcreteCategory.id_apply] using this

theorem iso_hom_injective_apply {A B : AddCommGrpCat.{u}} (φ : A ≅ B) {y z : A}
    (e : φ.hom y = φ.hom z) : y = z := by
  simpa using congrArg φ.inv e

/-- The sheaf condition for the Lan pullback on a family of étale `Y`-schemes that is
presented, over a common cofiltered index, by stagewise eventually jointly surjective
families of affine étale `X`-schemes. -/
theorem lan_isSheafFor_of_presented {J : Type u} [SmallCategory J] [IsCofiltered J]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (PV : EtaleProPresentation p J V) {ι : Type u} [Finite ι] {W : ι → Y.Etale}
    (g : ∀ k, W k ⟶ V) (PW : ∀ k, EtaleProPresentation p J (W k)) (h : ∀ k, (PW k).Hom PV (g k))
    (j₀ : J) (hsurj : ∀ (j : J) (_ : j ⟶ j₀),
      ⋃ k, Set.range ((affineEtaleToScheme X).map ((h k).τ.app j)) = Set.univ)
    (x : ∀ k, (etaleLanPullback p ((etaleAffineRestrict X).obj F).obj).obj (op (W k)))
    (hx : ∀ k l, (etaleLanPullback p ((etaleAffineRestrict X).obj F).obj).map
        (Limits.pullback.fst (g k) (g l)).op (x k) =
      (etaleLanPullback p ((etaleAffineRestrict X).obj F).obj).map
        (Limits.pullback.snd (g k) (g l)).op (x l)) :
    ∃! a : (etaleLanPullback p ((etaleAffineRestrict X).obj F).obj).obj (op V),
      ∀ k, (etaleLanPullback p ((etaleAffineRestrict X).obj F).obj).map (g k).op a = x k := by
  let F' := ((etaleAffineRestrict X).obj F).obj
  let L := etaleLanPullback p F'
  let P12 := fun k l => EtaleProPresentation.pullback (h k) (h l)
  let A := PV.D.op ⋙ F'
  let B := fun k => (PW k).D.op ⋙ F'
  let C := fun k l => (P12 k l).D.op ⋙ F'
  let r : ∀ k, A ⟶ B k := fun k => Functor.whiskerRight (NatTrans.op (h k).τ) F'
  let s : ∀ k l, B k ⟶ C k l := fun k l =>
    Functor.whiskerRight (NatTrans.op (EtaleProPresentation.pullbackFst (h k) (h l)).τ) F'
  let t : ∀ k l, B l ⟶ C k l := fun k l =>
    Functor.whiskerRight (NatTrans.op (EtaleProPresentation.pullbackSnd (h k) (h l)).τ) F'
  have hcomm : ∀ k l, r k ≫ s k l = r l ≫ t k l := by
    intro k l
    ext j : 2
    simp only [r, s, t, NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.op_app,
      ← Functor.map_comp, ← op_comp]
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, EtaleProPresentation.pullback_τ_comm]
  have H : ∀ (j : Jᵒᵖ) (_ : op j₀ ⟶ j) (y : ∀ k, (B k).obj j),
      (∀ k l, (s k l).app j (y k) = (t k l).app j (y l)) →
        ∃! a : A.obj j, ∀ k, (r k).app j a = y k := by
    intro j hj y hy
    exact stage_isSheafFor F (PV.D.obj j.unop) (fun k => (PW k).D.obj j.unop)
      (fun k => (h k).τ.app j.unop) (hsurj j.unop hj.unop) y
      (fun k l => stage_compat_of F' (h k) (h l) j.unop (y k) (y l) (hy k l))
  let φV := PV.lanValueIso F'
  let φW := fun k => (PW k).lanValueIso F'
  let φ12 := fun k l => (P12 k l).lanValueIso F'
  have natW : ∀ k (z : L.obj (op V)), (φW k).hom (L.map (g k).op z) =
      colim.map (r k) (φV.hom z) := fun k z => by
    have := ConcreteCategory.congr_hom (EtaleProPresentation.lanValueIso_naturality (h k) F') z
    simpa only [ConcreteCategory.comp_apply] using this
  have natFst : ∀ k l (z : L.obj (op (W k))),
      (φ12 k l).hom (L.map (Limits.pullback.fst (g k) (g l)).op z) =
        colim.map (s k l) ((φW k).hom z) := fun k l z => by
    have := ConcreteCategory.congr_hom (EtaleProPresentation.lanValueIso_naturality
      (EtaleProPresentation.pullbackFst (h k) (h l)) F') z
    simpa only [ConcreteCategory.comp_apply] using this
  have natSnd : ∀ k l (z : L.obj (op (W l))),
      (φ12 k l).hom (L.map (Limits.pullback.snd (g k) (g l)).op z) =
        colim.map (t k l) ((φW l).hom z) := fun k l z => by
    have := ConcreteCategory.congr_hom (EtaleProPresentation.lanValueIso_naturality
      (EtaleProPresentation.pullbackSnd (h k) (h l)) F') z
    simpa only [ConcreteCategory.comp_apply] using this
  have hx' : ∀ k l, colim.map (s k l) ((φW k).hom (x k)) = colim.map (t k l) ((φW l).hom (x l)) :=
    fun k l => by rw [← natFst, ← natSnd]; exact congrArg (φ12 k l).hom (hx k l)
  obtain ⟨a, ha, huniq⟩ := colimit_equalizer_of_eventually A B C r s t hcomm (op j₀) H
    (fun k => (φW k).hom (x k)) hx'
  refine ⟨φV.inv a, fun k => ?_, fun b hb => ?_⟩
  · apply iso_hom_injective_apply (φW k)
    rw [natW, Iso.inv_hom_id_apply]
    exact ha k
  · have : φV.hom b = a := huniq _ (fun k => by rw [← natW, hb k])
    rw [← this, Iso.hom_inv_id_apply]

set_option backward.isDefEq.respectTransparency false in
/-- C4 (Stacks 03Q6, steps (1)–(4)): if `Y` is presented as a cofiltered limit of affine étale
`X`-schemes, the presheaf pullback of an étale sheaf `F` on `X` (the left Kan extension along
base change) restricted to the affine étale site of `Y` is already a sheaf. -/
theorem etaleLanPullback_isSheaf_affine {I : Type u} [SmallCategory I] [IsCofiltered I]
    (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Presheaf.IsSheaf (Scheme.AffineEtale.topology Y)
      ((Scheme.AffineEtale.Spec Y).op ⋙ etaleLanPullback p ((etaleAffineRestrict X).obj F).obj) := by
  have : ReflectsLimitsOfSize.{u, u + 1} (forget AddCommGrpCat.{u}) := inferInstance
  apply Presheaf.isSheaf_of_isSheaf_comp (s := forget AddCommGrpCat.{u})
  rw [isSheaf_iff_isSheaf_of_type]
  apply affineEtale_isSheaf_of_finite
  intro V ι _ W g hg
  rw [Presieve.isSheafFor_arrows_iff_pullbacks]
  intro x hx
  classical
  have := Fintype.ofFinite ι
  let S := Scheme.AffineEtale.Spec Y
  let L := etaleLanPullback p ((etaleAffineRestrict X).obj F).obj
  have : IsAffine (S.obj V).left := inferInstanceAs (IsAffine (Spec _))
  let gV : S.obj V ⟶ Scheme.Etale.mk (𝟙 Y) :=
    MorphismProperty.Over.homMk (S.obj V).hom (Category.comp_id _) trivial
  obtain ⟨i₀, hV⟩ := PY.exists_descent gV
  obtain ⟨PV, -, -, -⟩ := hV i₀ (𝟙 i₀)
  have hWa : ∀ k, IsAffine (S.obj (W k)).left := fun k => inferInstanceAs (IsAffine (Spec _))
  choose jk hjk using fun k => PV.exists_descent (W := S.obj (W k)) (S.map (g k))
  obtain ⟨jstar, hjstar⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image jk)
  have hmap : ∀ k, Nonempty (jstar ⟶ jk k) := fun k => hjstar (by simp)
  choose PW hW hst htr using fun k => hjk k jstar (hmap k).some
  obtain ⟨j₀, hj₀⟩ := (PV.reindex jstar).exists_jointlySurjective (fun k => S.map (g k)) hg PW hW
    hst htr
  let e := fun k l => PreservesPullback.iso S (g k) (g l)
  have hx' : ∀ k l, L.map (Limits.pullback.fst (S.map (g k)) (S.map (g l))).op (x k) =
      L.map (Limits.pullback.snd (S.map (g k)) (S.map (g l))).op (x l) := by
    intro k l
    apply iso_hom_injective_apply (L.mapIso (e k l).op)
    have h1 := hx k l
    have hf : S.map (Limits.pullback.fst (g k) (g l)) =
        (e k l).hom ≫ Limits.pullback.fst (S.map (g k)) (S.map (g l)) :=
      (PreservesPullback.iso_hom_fst S (g k) (g l)).symm
    have hs : S.map (Limits.pullback.snd (g k) (g l)) =
        (e k l).hom ≫ Limits.pullback.snd (S.map (g k)) (S.map (g l)) :=
      (PreservesPullback.iso_hom_snd S (g k) (g l)).symm
    change L.map (S.map (Limits.pullback.fst (g k) (g l))).op (x k) =
      L.map (S.map (Limits.pullback.snd (g k) (g l))).op (x l) at h1
    rw [hf, hs, op_comp, op_comp, L.map_comp, L.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply] at h1
    exact h1
  exact lan_isSheafFor_of_presented F (PV.reindex jstar) (fun k => S.map (g k)) PW hW j₀ hj₀ x hx'

end ZInQ.Manuscript.RC.KatoSupport
