import ZInQKernel.Contrib.OneProof.TopDegreeShapiro

/-! # Right exactness of `H²` and top-degree coinvariants

Setting: `G` a topological group, `Γ` a finite discrete group, `q : G →* Γ` continuous; for
a discrete `G`-module `A`, `A ⊗ ℤ[Γ]` is `galCoindTensor q hq A` (functions `Γ → A`,
`(σ • f) x = σ • f (x * q σ)`), with the right action of `Γ` by translation
`(f · γ) x = f (γ * x)` (`transl`) and the augmentation `augm : A ⊗ ℤ[Γ] → A`,
`f ↦ ∑ₓ f x`. Cohomology is `H^n(G, M) = Ext^n_{DiscMod G}(ℤ, M)`; `groupCohExtEquiv`
identifies it with `groupCoh G n M`.

Under `TopDegreeVanishing G` (`H³(G, B) = 0` for finite `B` of `2`-power order):

* `extMap_surjective_of_vanishing`: right exactness of `H²` — for `0 → B' → B → B'' → 0`
  with `H³(B') = 0`, `H²(B) → H²(B'')` is onto;
* `coinv_surjective`: `H²(augm) : H²(G, A ⊗ ℤ[Γ]) → H²(G, A)` is onto;
* `coinv_ker`: its kernel is the augmentation subgroup
  `augSub = ⟨ (γ − 1)·x | γ ∈ Γ, x ∈ H²(G, A ⊗ ℤ[Γ]) ⟩`, i.e. `I_Γ · H²`;
* **`coinvEquiv : H²(G, A ⊗ ℤ[Γ]) ⧸ augSub ≃+ H²(G, A)`**, the top-degree coinvariants
  `H²(G, A ⊗ ℤ[Γ]) ⊗_{ℤ[Γ]} ℤ ≅ H²(G, A)`; with Shapiro (`shapiroTensorIso`) this is
  `H²(U, A)_Γ ≅ H²(G, A)` for `U = ker q` (the identification of the translation action
  with the conjugation action of `Γ` on `H²(U, A)` is not part of this file).

Route: `0 → K → A ⊗ ℤ[Γ] → A → 0` with `K = ker augm`; the map
`Ψ = ∑_γ (γ − 1) ∘ pr_γ : ⊕_γ A ⊗ ℤ[Γ] → A ⊗ ℤ[Γ]` has image `K` (an element `f` with
`∑ f = 0` is `∑_γ (γ − 1) δ₁ f(γ⁻¹)`); right exactness for `⊕ → K` gives
`H²(K) = Ψ_* H²(⊕)`, and `H²(⊕)` decomposes along the projections.
-/

universe w w' u

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.ProcyclicCohomology

noncomputable section

namespace ZInQ.Contrib.TopDegreeDescent

section ExtMaps

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w'} C]

/-- Postcomposition with `f` on `Ext^n(X, −)`. -/
def extMap (X : C) (n : ℕ) {M N : C} (f : M ⟶ N) : Ext.{w'} X M n →+ Ext.{w'} X N n :=
  (Ext.mk₀ f).postcomp X (add_zero n)

lemma extMap_apply (X : C) (n : ℕ) {M N : C} (f : M ⟶ N) (x : Ext.{w'} X M n) :
    extMap X n f x = x.comp (Ext.mk₀ f) (add_zero n) := rfl

lemma extMap_comp (X : C) (n : ℕ) {M N P : C} (f : M ⟶ N) (g : N ⟶ P) (x : Ext.{w'} X M n) :
    extMap X n (f ≫ g) x = extMap X n g (extMap X n f x) := by
  simp only [extMap_apply]
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]

lemma extMap_id (X : C) (n : ℕ) (M : C) (x : Ext.{w'} X M n) : extMap X n (𝟙 M) x = x :=
  Ext.comp_mk₀_id x

lemma extMap_add (X : C) (n : ℕ) {M N : C} (f g : M ⟶ N) (x : Ext.{w'} X M n) :
    extMap X n (f + g) x = extMap X n f x + extMap X n g x := by
  simp only [extMap_apply, Ext.mk₀_add, Ext.comp_add]

lemma extMap_sub (X : C) (n : ℕ) {M N : C} (f g : M ⟶ N) (x : Ext.{w'} X M n) :
    extMap X n (f - g) x = extMap X n f x - extMap X n g x := by
  rw [sub_eq_add_neg, extMap_add, sub_eq_add_neg]
  congr 1
  simp only [extMap_apply, Ext.mk₀_neg, Ext.comp_neg]

lemma extMap_sum (X : C) (n : ℕ) {M N : C} {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N))
    (x : Ext.{w'} X M n) : extMap X n (∑ i ∈ s, f i) x = ∑ i ∈ s, extMap X n (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, extMap_apply, Ext.mk₀_zero, Ext.comp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, extMap_add, ih]

/-- **Right exactness of `H^n`** when `H^{n+1}` vanishes on the kernel. -/
lemma extMap_surjective_of_vanishing {S : ShortComplex C} (hS : S.ShortExact) (X : C) (n : ℕ)
    (h : ∀ y : Ext.{w'} X S.X₁ (n + 1), y = 0) : Function.Surjective (extMap X n S.g) :=
  fun x₃ => Ext.covariant_sequence_exact₃ X hS x₃ rfl (h _)

lemma extMap_exact {S : ShortComplex C} (hS : S.ShortExact) (X : C) (n : ℕ)
    (x : Ext.{w'} X S.X₂ n) (hx : extMap X n S.g x = 0) : ∃ y, extMap X n S.f y = x :=
  Ext.covariant_sequence_exact₂ X hS x hx

end ExtMaps

section Elements

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma discMod_sum_apply {M N : DiscMod G} {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N))
    (x : M.obj.V) : (∑ i ∈ s, f i).hom.hom.hom x = ∑ i ∈ s, (f i).hom.hom.hom x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

end Elements

section Pi

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The `G`-module `ι → M` with the pointwise action. -/
def piAction (ι : Type u) (M : Action AddCommGrpCat.{u} G) : Action AddCommGrpCat.{u} G where
  V := AddCommGrpCat.of (ι → M.V)
  ρ :=
    { toFun := fun g => End.of (AddCommGrpCat.ofHom ((M.ρ g).asHom.hom.compLeft ι))
      map_one' := by
        ext f i
        exact rho_one_apply M (f i)
      map_mul' := fun a b => by
        ext f i
        exact rho_mul_apply M a b (f i) }

/-- The discrete module `ι → M` (`ι` finite). -/
def piObj (ι : Type u) [Finite ι] (M : DiscMod G) : DiscMod G :=
  DiscMod.mk (piAction ι M.obj) (fun f => by
    have : {g : G | ((piAction ι M.obj).ρ g).asHom.hom f = f} =
        ⋂ i, {g : G | (M.obj.ρ g).asHom.hom (f i) = f i} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact funext_iff
    rw [this]
    exact isOpen_iInter_of_finite (fun i => M.isOpen_stab (f i)))

/-- The projection `ι → M ⟶ M` at `i`. -/
def piEval {ι : Type u} [Finite ι] (M : DiscMod G) (i : ι) : piObj ι M ⟶ M :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ : ι => M.obj.V) i)
      comm := fun _ => rfl }

lemma piEval_apply {ι : Type u} [Finite ι] (M : DiscMod G) (i : ι) (f : (piObj ι M).obj.V) :
    (piEval M i).hom.hom.hom f = f i := rfl

end Pi

section Coinvariants

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Fintype Γ]
  (q : G →* Γ) (hq : Continuous q)

/-- `A ↦ A ⊗ ℤ[Γ]` on `DiscMod G`. -/
def coindT : DiscMod G ⥤ DiscMod G := galCoindTensor q hq

/-- The translation `f ↦ (x ↦ f (γ * x))` on `A ⊗ ℤ[Γ]`. -/
def transl (A : DiscMod G) (γ : Γ) : (coindT q hq).obj A ⟶ (coindT q hq).obj A :=
  (galCoindTensorTranslate q hq γ).app A

/-- The augmentation `A ⊗ ℤ[Γ] → A`, `f ↦ ∑ₓ f x`. -/
def augm (A : DiscMod G) : (coindT q hq).obj A ⟶ A := (galCoindSum q hq).app A

lemma transl_apply (A : DiscMod G) (γ : Γ) (f : ((coindT q hq).obj A).obj.V) (x : Γ) :
    ((transl q hq A γ).hom.hom.hom f : Γ → A.obj.V) x = (f : Γ → A.obj.V) (γ * x) := rfl

lemma augm_apply (A : DiscMod G) (f : ((coindT q hq).obj A).obj.V) :
    (augm q hq A).hom.hom.hom f = ∑ᶠ x, (f : Γ → A.obj.V) x := rfl

lemma transl_augm (A : DiscMod G) (γ : Γ) : transl q hq A γ ≫ augm q hq A = augm q hq A :=
  congrArg (fun τ => NatTrans.app τ A) (galCoindTensorTranslate_comp_sum q hq γ)

/-- `Ψ = ∑_γ (γ − 1) ∘ pr_γ : ⊕_γ (A ⊗ ℤ[Γ]) → A ⊗ ℤ[Γ]`. -/
def augPsi (A : DiscMod G) : piObj Γ ((coindT q hq).obj A) ⟶ (coindT q hq).obj A :=
  ∑ γ : Γ, piEval _ γ ≫ (transl q hq A γ - 𝟙 _)

lemma augPsi_augm (A : DiscMod G) : augPsi q hq A ≫ augm q hq A = 0 := by
  rw [augPsi, Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro γ _
  rw [Category.assoc, Preadditive.sub_comp, transl_augm, Category.id_comp, sub_self,
    Limits.comp_zero]

/-- An element of `A ⊗ ℤ[Γ]` as a function `Γ → A`. -/
def ofCoind {A : DiscMod G} (f : ((coindT q hq).obj A).obj.V) : Γ → A.obj.V := f

/-- A function `Γ → A` as an element of `A ⊗ ℤ[Γ]`. -/
def toCoind {A : DiscMod G} (g : Γ → A.obj.V) : ((coindT q hq).obj A).obj.V := g

lemma ofCoind_toCoind {A : DiscMod G} (g : Γ → A.obj.V) : ofCoind q hq (toCoind q hq g) = g :=
  rfl

lemma toCoind_ofCoind {A : DiscMod G} (f : ((coindT q hq).obj A).obj.V) :
    toCoind q hq (ofCoind q hq f) = f := rfl

lemma augm_surjective (A : DiscMod G) : Function.Surjective (augm q hq A).hom.hom.hom := by
  classical
  intro a
  refine ⟨toCoind q hq (Pi.single 1 a), ?_⟩
  change ∑ᶠ x, (Pi.single 1 a : Γ → A.obj.V) x = a
  rw [finsum_eq_single _ 1 (fun x hx => Pi.single_eq_of_ne hx _), Pi.single_eq_same]

lemma augPsi_exact_apply (A : DiscMod G) (f : ((coindT q hq).obj A).obj.V)
    (hf : (augm q hq A).hom.hom.hom f = 0) :
    ∃ F, (augPsi q hq A).hom.hom.hom F = f := by
  classical
  set g : Γ → A.obj.V := ofCoind q hq f with hg
  have hf' : ∑ᶠ x, g x = 0 := hf
  let F : (piObj Γ ((coindT q hq).obj A)).obj.V := fun γ => toCoind q hq (Pi.single 1 (g γ⁻¹))
  refine ⟨F, ?_⟩
  have hsum : ∑ γ : Γ, g γ⁻¹ = 0 := by
    rw [finsum_eq_sum_of_fintype] at hf'
    rw [← hf']
    exact Fintype.sum_equiv (Equiv.inv Γ) _ _ (fun _ => rfl)
  show ofCoind q hq ((augPsi q hq A).hom.hom.hom F) = g
  funext x
  have hcomp : ofCoind q hq ((augPsi q hq A).hom.hom.hom F) x =
      ∑ γ : Γ, ((Pi.single 1 (g γ⁻¹) : Γ → A.obj.V) (γ * x) -
        (Pi.single 1 (g γ⁻¹) : Γ → A.obj.V) x) := by
    rw [augPsi, discMod_sum_apply]
    change (∑ γ : Γ, ofCoind q hq ((transl q hq A γ - 𝟙 _).hom.hom.hom (F γ))) x = _
    rw [Finset.sum_apply]
    rfl
  rw [hcomp, Finset.sum_sub_distrib]
  have h1 : ∑ γ : Γ, (Pi.single 1 (g γ⁻¹) : Γ → A.obj.V) (γ * x) = g x := by
    rw [Finset.sum_eq_single x⁻¹]
    · rw [inv_mul_cancel, Pi.single_eq_same, inv_inv]
    · intro γ _ hγ
      apply Pi.single_eq_of_ne
      intro h
      exact hγ (eq_inv_of_mul_eq_one_left h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : ∑ γ : Γ, (Pi.single 1 (g γ⁻¹) : Γ → A.obj.V) x = 0 := by
    by_cases hx : x = 1
    · subst hx
      simp only [Pi.single_eq_same]
      exact hsum
    · apply Finset.sum_eq_zero
      intro γ _
      exact Pi.single_eq_of_ne hx _
  rw [h1, h2, sub_zero]

/-- `0 → ker augm → A ⊗ ℤ[Γ] → A → 0`. -/
abbrev augSES (A : DiscMod G) : ShortComplex (DiscMod G) :=
  ShortComplex.mk (kernel.ι (augm q hq A)) (augm q hq A) (kernel.condition _)

lemma augSES_shortExact (A : DiscMod G) : (augSES q hq A).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  mono_f := inferInstance
  epi_g := discMod_epi_of_surjective _ (augm_surjective q hq A)

lemma augPsi_exact (A : DiscMod G) :
    (ShortComplex.mk (augPsi q hq A) (augm q hq A) (augPsi_augm q hq A)).Exact :=
  discMod_exact_of_apply (augPsi_exact_apply q hq A)

/-- `⊕_γ (A ⊗ ℤ[Γ]) ↠ ker augm`. -/
def augPhi (A : DiscMod G) : piObj Γ ((coindT q hq).obj A) ⟶ kernel (augm q hq A) :=
  kernel.lift _ (augPsi q hq A) (augPsi_augm q hq A)

instance augPhi_epi (A : DiscMod G) : Epi (augPhi q hq A) :=
  (augPsi_exact q hq A).epi_kernelLift

/-- `0 → ker Φ → ⊕_γ (A ⊗ ℤ[Γ]) → ker augm → 0`. -/
abbrev phiSES (A : DiscMod G) : ShortComplex (DiscMod G) :=
  ShortComplex.mk (kernel.ι (augPhi q hq A)) (augPhi q hq A) (kernel.condition _)

lemma phiSES_shortExact (A : DiscMod G) : (phiSES q hq A).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  mono_f := inferInstance
  epi_g := inferInstance

lemma coindT_isFinTwo (A : DiscMod G) (hA : IsFinTwo A) : IsFinTwo ((coindT q hq).obj A) := by
  obtain ⟨hfin, k, hk⟩ := hA
  refine ⟨inferInstanceAs (Finite (Γ → A.obj.V)), k, fun x => funext fun γ => ?_⟩
  exact hk ((x : Γ → A.obj.V) γ)

omit [IsTopologicalGroup G] [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] in
lemma piObj_isFinTwo (M : DiscMod G) (hM : IsFinTwo M) : IsFinTwo (piObj Γ M) := by
  obtain ⟨hfin, k, hk⟩ := hM
  refine ⟨inferInstanceAs (Finite (Γ → M.obj.V)), k, fun x => funext fun γ => ?_⟩
  exact hk (x γ)

variable [HasExt.{w'} (DiscMod G)]

/-- The augmentation subgroup `I_Γ · H^n(G, A ⊗ ℤ[Γ])`. -/
def augSub (A : DiscMod G) (n : ℕ) :
    AddSubgroup (Ext.{w'} (trivialZDisc G) ((coindT q hq).obj A) n) :=
  AddSubgroup.closure (⋃ γ : Γ, Set.range fun x =>
    extMap (trivialZDisc G) n (transl q hq A γ) x - x)

section Top

variable (hTop : ∀ B : DiscMod G, IsFinTwo B → ∀ y : Ext.{w'} (trivialZDisc G) B 3, y = 0)
include hTop

/-- **`H²(G, A ⊗ ℤ[Γ]) → H²(G, A)` is onto.** -/
theorem coinv_surjective (A : DiscMod G) (hA : IsFinTwo A) :
    Function.Surjective (extMap (trivialZDisc G) 2 (augm q hq A)) :=
  extMap_surjective_of_vanishing (augSES_shortExact q hq A) _ 2
    (hTop _ (IsFinTwo.of_mono (kernel.ι _) (coindT_isFinTwo q hq A hA)))

/-- **The kernel of `H²(augm)` is the augmentation subgroup.** -/
theorem coinv_ker (A : DiscMod G) (hA : IsFinTwo A) :
    (extMap (trivialZDisc G) 2 (augm q hq A)).ker = augSub q hq A 2 := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy⟩ := extMap_exact (augSES_shortExact q hq A) _ 2 x hx
    have hfin : IsFinTwo (kernel (augPhi q hq A)) :=
      IsFinTwo.of_mono (kernel.ι _) (piObj_isFinTwo _ (coindT_isFinTwo q hq A hA))
    obtain ⟨z, hz⟩ := extMap_surjective_of_vanishing (phiSES_shortExact q hq A) _ 2
      (hTop _ hfin) y
    have hx' : x = extMap (trivialZDisc G) 2 (augPsi q hq A) z := by
      rw [← hy, ← hz]
      change extMap _ 2 (kernel.ι (augm q hq A)) (extMap _ 2 (augPhi q hq A) z) = _
      rw [← extMap_comp, augPhi, kernel.lift_ι]
    rw [hx', augPsi, extMap_sum]
    refine AddSubgroup.sum_mem _ (fun γ _ => AddSubgroup.subset_closure ?_)
    refine Set.mem_iUnion.2 ⟨γ, extMap _ 2 (piEval _ γ) z, ?_⟩
    rw [extMap_comp, extMap_sub, extMap_id]
  · rw [augSub, AddSubgroup.closure_le]
    intro x hx
    obtain ⟨γ, y, rfl⟩ := Set.mem_iUnion.1 hx
    change extMap _ 2 (augm q hq A) (extMap _ 2 (transl q hq A γ) y - y) = 0
    rw [map_sub, ← extMap_comp, transl_augm, sub_self]

/-- **Top-degree coinvariants**: `H²(G, A ⊗ ℤ[Γ]) ⧸ I_Γ H² ≃+ H²(G, A)`. -/
def coinvEquiv (A : DiscMod G) (hA : IsFinTwo A) :
    Ext.{w'} (trivialZDisc G) ((coindT q hq).obj A) 2 ⧸ augSub q hq A 2 ≃+
      Ext.{w'} (trivialZDisc G) A 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq (coinv_ker q hq hTop A hA).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (coinv_surjective q hq hTop A hA))

lemma coinvEquiv_mk (A : DiscMod G) (hA : IsFinTwo A)
    (x : Ext.{w'} (trivialZDisc G) ((coindT q hq).obj A) 2) :
    coinvEquiv q hq hTop A hA (QuotientAddGroup.mk x) = extMap _ 2 (augm q hq A) x := rfl

end Top

end Coinvariants

section TopExt

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [HasDerivedCategory.{w} AddCommGrpCat.{u}] [HasExt.{w'} (DiscMod G)]

/-- `TopDegreeVanishing G` in `Ext` form. -/
lemma ext3_eq_zero (h : TopDegreeVanishing G) (B : DiscMod G) (hB : IsFinTwo B)
    (y : Ext.{w'} (trivialZDisc G) B 3) : y = 0 := by
  have hz : IsZero (groupCoh G ((3 : ℕ) : ℤ) B) := h B hB
  apply (groupCohExtEquiv G B 3).injective
  rw [map_zero]
  exact congrArg (fun f => f.hom ((groupCohExtEquiv G B 3) y)) (hz.eq_of_src (𝟙 _) 0)

end TopExt

end ZInQ.Contrib.TopDegreeDescent
