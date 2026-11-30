module

public import ZInQKernel.Contrib.OneProof.HochschildSerreTwistedNatural

/-! # `H^q(I, N ⊗ P) ≅ H^q(I, N) ⊗ P`, natural in `N` and in `P`

Continuation of `HochschildSerreTwistedNatural`.

* `ihomInvIsoApp'`: `Hom(X, M)^I ≅ Hom(X, M^I)` (explicit), and
  `invTensIsoApp : (M ⊗ P)^I ≅ M^I ⊗ P`, with `invTensIsoApp_inv_tmul`
  (`m ⊗ p ↦ m ⊗ p`) and naturality in `M` and in `P`;
* the complex version `invTensComplexIso`;
* **`subgroupCohTensIsoN I P q N : H^q(I, N ⊗ P) ≅ H^q(I, N) ⊗ P`** with
  `subgroupCohTensIsoN_naturality` (in `N`), `subgroupCohTensIsoN_naturality_right` and
  `subgroupCohTensIsoN_natural_right` (in `P`), `subgroupCohTensIsoN_frob`, and the transports
  `frobKerTensIsoN`, `frobCokerTensIsoN` of `ker`/`coker` of `F - 1`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits TensorProduct DerivedCategory ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology

namespace ZInQ.Contrib.TwistedCoefficients

section Squares

variable {C : Type*} [Category* C]

/-- A commutative square of inverses gives a commutative square of the isomorphisms. -/
lemma hom_square_of_inv_square {A B A' B' : C} (e : A ≅ B) (e' : A' ≅ B') (a : A ⟶ A')
    (b : B ⟶ B') (h : e.inv ≫ a = b ≫ e'.inv) : a ≫ e'.hom = e.hom ≫ b := by
  rw [← cancel_epi e.inv, ← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

/-- The inverse square of a commutative square of isomorphisms. -/
lemma inv_square_of_hom_square {A B A' B' : C} (e : A ≅ B) (e' : A' ≅ B') (a : A ⟶ A')
    (b : B ⟶ B') (h : a ≫ e'.hom = e.hom ≫ b) : e.inv ≫ a = b ≫ e'.inv := by
  rw [← cancel_mono e'.hom, Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Pasting four commutative squares. -/
lemma paste4 {A₀ A₁ A₂ A₃ A₄ B₀ B₁ B₂ B₃ B₄ : C} {a : A₀ ⟶ B₀} {f₁ : B₀ ⟶ B₁} {f₂ : B₁ ⟶ B₂}
    {f₃ : B₂ ⟶ B₃} {f₄ : B₃ ⟶ B₄} {g₁ : A₀ ⟶ A₁} {g₂ : A₁ ⟶ A₂} {g₃ : A₂ ⟶ A₃} {g₄ : A₃ ⟶ A₄}
    {x₁ : A₁ ⟶ B₁} {x₂ : A₂ ⟶ B₂} {x₃ : A₃ ⟶ B₃} {b : A₄ ⟶ B₄}
    (h₁ : a ≫ f₁ = g₁ ≫ x₁) (h₂ : x₁ ≫ f₂ = g₂ ≫ x₂) (h₃ : x₂ ≫ f₃ = g₃ ≫ x₃)
    (h₄ : x₃ ≫ f₄ = g₄ ≫ b) : a ≫ (f₁ ≫ f₂ ≫ f₃ ≫ f₄) = (g₁ ≫ g₂ ≫ g₃ ≫ g₄) ≫ b := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]

end Squares

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D)
  [I.Normal]

section IhomInv

variable (X : DiscMod (D ⧸ I)) [Module.Finite ℤ X.obj.V]

omit [IsTopologicalGroup D] [Module.Finite ℤ X.obj.V] in
lemma quotient_ρ_inv_apply' (i : D) (hi : i ∈ I) (x : X.obj.V) :
    (X.obj.ρ (QuotientGroup.mk' I i⁻¹)).asHom.hom x = x := by
  rw [show QuotientGroup.mk' I i⁻¹ = 1 from (QuotientGroup.eq_one_iff _).2 (I.inv_mem hi),
    rho_one_apply]

/-- The underlying equivalence `Hom(X, M)^I ≃ Hom(X, M^I)`. -/
def ihomInvEquiv (M : DiscMod D) :
    invariants (ihomObj ((inflationFunctor I).obj X) M).obj I ≃+
      (X.obj.V →ₗ[ℤ] invariants M.obj I) where
  toFun f :=
    { toFun := fun x => ⟨ihomEv f.1 x, fun i hi => by
        have h := LinearMap.congr_fun (f.2 i hi) x
        change (M.obj.ρ i).asHom.hom (ihomEv f.1
          ((X.obj.ρ (QuotientGroup.mk' I i⁻¹)).asHom.hom x)) = ihomEv f.1 x at h
        rwa [quotient_ρ_inv_apply' I X i hi] at h⟩
      map_add' := fun a b => Subtype.ext (map_add (ihomEv f.1) a b)
      map_smul' := fun r a => Subtype.ext (map_zsmul (ihomEv f.1) r a) }
  invFun ψ := ⟨(invariants M.obj I).subtype.toIntLinearMap ∘ₗ ψ, fun i hi => by
    apply ihom_ext
    intro x
    change (M.obj.ρ i).asHom.hom (ψ ((X.obj.ρ (QuotientGroup.mk' I i⁻¹)).asHom.hom x)).1 =
      (ψ x).1
    erw [quotient_ρ_inv_apply' I X i hi]
    exact (ψ x).2 i hi⟩
  left_inv f := Subtype.ext (LinearMap.ext fun _ => rfl)
  right_inv ψ := LinearMap.ext fun _ => Subtype.ext rfl
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext rfl

/-- **`Hom(X, M)^I ≅ Hom(X, M^I)`** as discrete `D ⧸ I`-modules (explicit). -/
def ihomInvIsoApp' (M : DiscMod D) :
    (invariantsFunctor I).obj (ihomObj ((inflationFunctor I).obj X) M) ≅
      ihomObj X ((invariantsFunctor I).obj M) :=
  ObjectProperty.isoMk _ (Action.mkIso (M := ((invariantsFunctor I).obj
      (ihomObj ((inflationFunctor I).obj X) M)).obj) (N := (ihomObj X ((invariantsFunctor I).obj M)).obj)
    (ihomInvEquiv I X M).toAddCommGrpIso (fun q => by
      induction q using QuotientGroup.induction_on with
      | H d =>
        ext f
        apply ihom_ext
        intro x
        apply Subtype.ext
        simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply]
        exact congrArg (fun y => (M.obj.ρ d).asHom.hom (ihomEv f.1 ((X.obj.ρ y).asHom.hom x)))
          (map_inv (QuotientGroup.mk' I) d)))

end IhomInv

section InvTens

variable (P : DiscMod (D ⧸ I)) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]

/-- **`(M ⊗ P)^I ≅ M^I ⊗ P`** (`I` trivial on `P`, `P` finite free). -/
def invTensIsoApp (M : DiscMod D) :
    (invariantsFunctor I).obj (tensObj M ((inflationFunctor I).obj P)) ≅
      tensObj ((invariantsFunctor I).obj M) P :=
  (invariantsFunctor I).mapIso (tensIsoIhomDualApp ((inflationFunctor I).obj P) M) ≪≫
    ihomInvIsoApp' I (dualObj P) M ≪≫ (tensIsoIhomDualApp P ((invariantsFunctor I).obj M)).symm

/-- The inverse is `m ⊗ p ↦ m ⊗ p`. -/
lemma invTensIsoApp_inv_tmul (M : DiscMod D) (m : ((invariantsFunctor I).obj M).obj.V)
    (p : P.obj.V) :
    ((invTensIsoApp I P M).inv.hom.hom.hom (m ⊗ₜ p)).1 = m.1 ⊗ₜ p := by
  change (tensDualEquiv ((inflationFunctor I).obj P) M).symm
      ((ihomInvIsoApp' I (dualObj P) M).inv.hom.hom.hom (tensDualEquiv P _ (m ⊗ₜ p))).1 = _
  refine (LinearEquiv.symm_apply_eq _).mpr (LinearMap.ext fun φ => ?_)
  rfl

/-- Naturality of `invTensIsoApp` in `M`. -/
lemma invTensIsoApp_naturality {M M' : DiscMod D} (g : M ⟶ M') :
    (invariantsFunctor I).map (tensMap g ((inflationFunctor I).obj P)) ≫ (invTensIsoApp I P M').hom =
      (invTensIsoApp I P M).hom ≫ tensMap ((invariantsFunctor I).map g) P := by
  apply hom_square_of_inv_square
  apply tensObj_hom_ext
  intro m p
  apply Subtype.ext
  change (((invariantsFunctor I).map (tensMap g ((inflationFunctor I).obj P))).hom.hom.hom
      ((invTensIsoApp I P M).inv.hom.hom.hom (m ⊗ₜ p))).1 =
    ((invTensIsoApp I P M').inv.hom.hom.hom (((invariantsFunctor I).map g).hom.hom.hom m ⊗ₜ p)).1
  rw [invTensIsoApp_inv_tmul]
  change (tensMap g ((inflationFunctor I).obj P)).hom.hom.hom
      ((invTensIsoApp I P M).inv.hom.hom.hom (m ⊗ₜ p)).1 = _
  rw [invTensIsoApp_inv_tmul]
  rfl

/-- Naturality of `invTensIsoApp` in `P`. -/
lemma invTensIsoApp_naturality_right {P' : DiscMod (D ⧸ I)} [Module.Free ℤ P'.obj.V]
    [Module.Finite ℤ P'.obj.V] (f : P' ⟶ P) (M : DiscMod D) :
    (invariantsFunctor I).map (tensMapR M ((inflationFunctor I).map f)) ≫
        (invTensIsoApp I P M).hom =
      (invTensIsoApp I P' M).hom ≫ tensMapR ((invariantsFunctor I).obj M) f := by
  apply hom_square_of_inv_square
  apply tensObj_hom_ext
  intro m p
  apply Subtype.ext
  change (tensMapR M ((inflationFunctor I).map f)).hom.hom.hom
      ((invTensIsoApp I P' M).inv.hom.hom.hom (m ⊗ₜ p)).1 =
    ((invTensIsoApp I P M).inv.hom.hom.hom (m ⊗ₜ f.hom.hom.hom p)).1
  rw [invTensIsoApp_inv_tmul, invTensIsoApp_inv_tmul]
  rfl

/-- The complex version: `(K ⊗ P)^I ≅ K^I ⊗ P`. -/
def invTensComplexIso (K : CochainComplex (DiscMod D) ℤ) :
    ((invariantsFunctor I).mapHomologicalComplex _).obj
        (((tensFunctor ((inflationFunctor I).obj P)).mapHomologicalComplex _).obj K) ≅
      ((tensFunctor P).mapHomologicalComplex _).obj
        (((invariantsFunctor I).mapHomologicalComplex _).obj K) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => invTensIsoApp I P (K.X n))
    (fun i j _ => (invTensIsoApp_naturality I P (K.d i j)).symm)

lemma invTensComplexIso_naturality {K K' : CochainComplex (DiscMod D) ℤ} (φ : K ⟶ K') :
    ((invariantsFunctor I).mapHomologicalComplex _).map
        (((tensFunctor ((inflationFunctor I).obj P)).mapHomologicalComplex _).map φ) ≫
        (invTensComplexIso I P K').hom =
      (invTensComplexIso I P K).hom ≫
        ((tensFunctor P).mapHomologicalComplex _).map
          (((invariantsFunctor I).mapHomologicalComplex _).map φ) := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  exact invTensIsoApp_naturality I P (φ.f n)

lemma invTensComplexIso_naturality_right {P' : DiscMod (D ⧸ I)} [Module.Free ℤ P'.obj.V]
    [Module.Finite ℤ P'.obj.V] (f : P' ⟶ P) (K : CochainComplex (DiscMod D) ℤ) :
    ((invariantsFunctor I).mapHomologicalComplex _).map
        ((NatTrans.mapHomologicalComplex (tensNatR ((inflationFunctor I).map f)) _).app K) ≫
        (invTensComplexIso I P K).hom =
      (invTensComplexIso I P' K).hom ≫
        (NatTrans.mapHomologicalComplex (tensNatR f) _).app
          (((invariantsFunctor I).mapHomologicalComplex _).obj K) := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  exact invTensIsoApp_naturality_right I P f (K.X n)

end InvTens

section Main

variable (P : DiscMod (D ⧸ I)) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]

/-- The standard injective model of `N`. -/
abbrev stdModel (N : DiscMod D) : InjModel N := InjModel.ofResolution (InjectiveResolution.of N)

/-- The standard model map over `g : N ⟶ N'`. -/
abbrev stdModelHom {N N' : DiscMod D} (g : N ⟶ N') : (stdModel N).Hom (stdModel N') g :=
  InjModel.Hom.ofResolution (resolutionHom g)

/-- **`H^q(I, N ⊗ P) ≅ H^q(I, N) ⊗ P`** as discrete `D ⧸ I`-modules, natural in `N` and `P`. -/
def subgroupCohTensIsoN (q : ℤ) (N : DiscMod D) :
    subgroupCoh I q (tensObj N ((inflationFunctor I).obj P)) ≅ tensObj (subgroupCoh I q N) P :=
  ((stdModel N).tens ((inflationFunctor I).obj P)).homologyIso (invariantsFunctor I) q ≪≫
    HomologicalComplex.homologyMapIso (invTensComplexIso I P (stdModel N).K) q ≪≫
    mapHomologyIsoC (tensFunctor P) _ q ≪≫
    (tensFunctor P).mapIso ((stdModel N).homologyIso (invariantsFunctor I) q).symm

lemma subgroupCohTensIsoN_hom (q : ℤ) (N : DiscMod D) :
    (subgroupCohTensIsoN I P q N).hom =
      (((stdModel N).tens ((inflationFunctor I).obj P)).homologyIso (invariantsFunctor I) q).hom ≫
        HomologicalComplex.homologyMap (invTensComplexIso I P (stdModel N).K).hom q ≫
        (mapHomologyIsoC (tensFunctor P) _ q).hom ≫
        (tensFunctor P).map ((stdModel N).homologyIso (invariantsFunctor I) q).inv := rfl

/-- **Naturality in `N`.** -/
theorem subgroupCohTensIsoN_naturality (q : ℤ) {N N' : DiscMod D} (g : N ⟶ N') :
    (subgroupCohFunctor I q).map (tensMap g ((inflationFunctor I).obj P)) ≫
        (subgroupCohTensIsoN I P q N').hom =
      (subgroupCohTensIsoN I P q N).hom ≫ tensMap ((subgroupCohFunctor I q).map g) P := by
  have h1 := ((stdModelHom g).tens ((inflationFunctor I).obj P)).homologyIso_naturality
    (invariantsFunctor I) q
  have h2 : HomologicalComplex.homologyMap (((invariantsFunctor I).mapHomologicalComplex _).map
        (((tensFunctor ((inflationFunctor I).obj P)).mapHomologicalComplex _).map
          (stdModelHom g).φ)) q ≫
        HomologicalComplex.homologyMap (invTensComplexIso I P (stdModel N').K).hom q =
      HomologicalComplex.homologyMap (invTensComplexIso I P (stdModel N).K).hom q ≫
        HomologicalComplex.homologyMap (((tensFunctor P).mapHomologicalComplex _).map
          (((invariantsFunctor I).mapHomologicalComplex _).map (stdModelHom g).φ)) q := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      invTensComplexIso_naturality]
  have h3 := mapHomologyIsoC_naturality (tensFunctor P)
    (((invariantsFunctor I).mapHomologicalComplex _).map (stdModelHom g).φ) q
  have h4 := (stdModelHom g).homologyIso_naturality (invariantsFunctor I) q
  have h4' := congrArg (fun t => (tensFunctor P).map t) (inv_square_of_hom_square _ _ _ _ h4)
  simp only [Functor.map_comp] at h4'
  rw [subgroupCohTensIsoN_hom, subgroupCohTensIsoN_hom]
  exact paste4 h1 h2 h3 h4'.symm

/-- **Naturality in `P`**: for `f : P' ⟶ P`, the isomorphism intertwines
`H^q(I, N ⊗ f)` with `H^q(I, N) ⊗ f`. -/
theorem subgroupCohTensIsoN_naturality_right {P' : DiscMod (D ⧸ I)} [Module.Free ℤ P'.obj.V]
    [Module.Finite ℤ P'.obj.V] (f : P' ⟶ P) (q : ℤ) (N : DiscMod D) :
    (subgroupCohFunctor I q).map (tensMapR N ((inflationFunctor I).map f)) ≫
        (subgroupCohTensIsoN I P q N).hom =
      (subgroupCohTensIsoN I P' q N).hom ≫ tensMapR (subgroupCoh I q N) f := by
  have h1 := ((stdModel N).tensRight ((inflationFunctor I).obj P') ((inflationFunctor I).obj P)
    ((inflationFunctor I).map f)).homologyIso_naturality (invariantsFunctor I) q
  have h2 : HomologicalComplex.homologyMap (((invariantsFunctor I).mapHomologicalComplex _).map
        ((NatTrans.mapHomologicalComplex (tensNatR ((inflationFunctor I).map f)) _).app
          (stdModel N).K)) q ≫
        HomologicalComplex.homologyMap (invTensComplexIso I P (stdModel N).K).hom q =
      HomologicalComplex.homologyMap (invTensComplexIso I P' (stdModel N).K).hom q ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex (tensNatR f) _).app
          (((invariantsFunctor I).mapHomologicalComplex _).obj (stdModel N).K)) q := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      invTensComplexIso_naturality_right]
  have h3 := mapHomologyIsoC_naturality_functor (tensNatR f)
    (((invariantsFunctor I).mapHomologicalComplex _).obj (stdModel N).K) q
  have h4 := (tensNatR f).naturality ((stdModel N).homologyIso (invariantsFunctor I) q).inv
  rw [subgroupCohTensIsoN_hom, subgroupCohTensIsoN_hom]
  exact paste4 h1 h2 h3 h4.symm

/-- **Naturality in `P`, elementwise** (the shape of `TensIsoNaturalRight`). -/
theorem subgroupCohTensIsoN_natural_right {P' : DiscMod (D ⧸ I)} [Module.Free ℤ P'.obj.V]
    [Module.Finite ℤ P'.obj.V] (f : P' ⟶ P) (q : ℤ) (N : DiscMod D)
    (x : (subgroupCoh I q (tensObj N ((inflationFunctor I).obj P'))).obj.V) :
    (subgroupCohTensIsoN I P q N).hom.hom.hom.hom
        (((subgroupCohFunctor I q).map (tensMapR N ((inflationFunctor I).map f))).hom.hom.hom x) =
      TensorProduct.map LinearMap.id f.hom.hom.hom.toIntLinearMap
        ((subgroupCohTensIsoN I P' q N).hom.hom.hom.hom x) :=
  congrArg (fun φ => φ.hom.hom.hom x) (subgroupCohTensIsoN_naturality_right I P f q N)

/-- The action of `g ∈ D ⧸ I` corresponds to `ρ_W(g) ⊗ ρ_P(g)`. -/
lemma subgroupCohTensIsoN_frob (q : ℤ) (N : DiscMod D) (g : D ⧸ I)
    (x : (subgroupCoh I q (tensObj N ((inflationFunctor I).obj P))).obj.V) :
    (subgroupCohTensIsoN I P q N).hom.hom.hom.hom
        (((subgroupCoh I q (tensObj N ((inflationFunctor I).obj P))).obj.ρ g).asHom.hom x) =
      TensorProduct.map (rhoL (subgroupCoh I q N).obj g) (rhoL P.obj g)
        ((subgroupCohTensIsoN I P q N).hom.hom.hom.hom x) :=
  hom_ρ_apply (subgroupCohTensIsoN I P q N).hom.hom g x

/-- `ker(F - 1)` transported along `subgroupCohTensIsoN`. -/
def frobKerTensIsoN (q : ℤ) (N : DiscMod D) (F : D ⧸ I) :
    kernel ((frobSub (D ⧸ I) F).app (subgroupCoh I q (tensObj N ((inflationFunctor I).obj P)))) ≅
      kernel ((frobSub (D ⧸ I) F).app (tensObj (subgroupCoh I q N) P)) :=
  kernel.mapIso _ _ ((forgetV (D ⧸ I)).mapIso (subgroupCohTensIsoN I P q N))
    ((forgetV (D ⧸ I)).mapIso (subgroupCohTensIsoN I P q N))
    ((frobSub (D ⧸ I) F).naturality (subgroupCohTensIsoN I P q N).hom).symm

/-- `coker(F - 1)` transported along `subgroupCohTensIsoN`. -/
def frobCokerTensIsoN (q : ℤ) (N : DiscMod D) (F : D ⧸ I) :
    cokernel ((frobSub (D ⧸ I) F).app
        (subgroupCoh I q (tensObj N ((inflationFunctor I).obj P)))) ≅
      cokernel ((frobSub (D ⧸ I) F).app (tensObj (subgroupCoh I q N) P)) :=
  cokernel.mapIso _ _ ((forgetV (D ⧸ I)).mapIso (subgroupCohTensIsoN I P q N))
    ((forgetV (D ⧸ I)).mapIso (subgroupCohTensIsoN I P q N))
    ((frobSub (D ⧸ I) F).naturality (subgroupCohTensIsoN I P q N).hom).symm

end Main

end ZInQ.Contrib.TwistedCoefficients
