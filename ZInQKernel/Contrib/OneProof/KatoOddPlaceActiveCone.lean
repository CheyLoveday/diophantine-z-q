import ZInQKernel.Contrib.OneProof.TwoAdicTwistedCohomology
import ZInQKernel.Contrib.OneProof.KatoOddPlaceFrobeniusCone

universe w u

/-! # The active odd-place case of the K16 local cone: everything is killed by `2`

Setting of `KatoOddPlaceFrobeniusCone`: `v` a deleted odd place, `R = O_v`, `Ω` a separable
closure of the residue field, `R'` the strict henselization, `Ω'` a separable closure of
`Frac R'`, `D = katoOddPlaceD` the decomposition group and `I = katoOddPlaceI ⊆ D` the inertia
group. Let `ϖ` be the chosen uniformizer of `R'` and `α = katoOddPlaceSqrtUniformizer`
a square root of it in `Ω'` (`kummerRoot … 1`).

Let `M` be a `2`-primary discrete `D`-module on which `σ ∈ I` acts by `+1` if `σ α = α` and by
`-1` otherwise (the ramified quadratic character). In the Hochschild–Serre `subgroupCoh` model:

* `katoOddPlaceActive_W_two_nsmul : 2 • 𝟙 (subgroupCoh I 1 M) = 0`;
* `katoOddPlaceActive_H0_two_nsmul : 2 • 𝟙 (subgroupCoh I 0 M) = 0`;
* `katoOddPlaceActive_resH1_two_nsmul`, `katoOddPlaceActive_resH0_two_nsmul`: the same for
  `groupCoh I q (M|_I)`, `q = 0, 1`;
* `katoOddPlaceActiveCone_two_nsmul`: for every `q`, `2 • 𝟙 H^q(Cone(infl)) = 0`, where
  `Cone(infl) = (localInflationTriangle (hsInflationChainMap I M)).obj₃`;
* `katoOddPlaceActiveCone_localized_subsingleton`: `H^q(Cone(infl))[1/2] = 0`;
* `katoOddPlaceActive`: the conjunction.

General facts: `kernel_nsmul_id_eq_zero`, `cokernel_nsmul_id_eq_zero`,
`localizedModule_subsingleton_of_two_nsmul` (an abelian group killed by `2` vanishes after
inverting `2`), and its tensor form `tensor_localization_subsingleton_of_two_nsmul`.

Route: `I ≃ₜ* Gal(Ω'/Frac R')` (`katoOddPlaceInertiaEquiv`); a Frobenius `F` with
`F α = -α` (`Frobenius.exists_neg_root`) gives the two-adic Frobenius hypothesis
(`hasTwoAdicFrobenius_of_neg_root`), transported to `I`; the abstract result
`groupCoh_one_two_nsmul_id` gives `2 • 𝟙 H¹(I, M|_I) = 0`, and `katoOddPlaceW_forgetIso`
transfers it to `W`. The cone statement uses `katoOddPlace_localCone_of_twoPrimary`
(`H¹ ≅ ker(F - 1 | W)`, `H² ≅ coker(F - 1 | W)`, other degrees zero).
-/

open CategoryTheory Limits NumberField IsLocalRing DerivedCategory
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.TwoAdicInertia ZInQ.Contrib.ProcyclicCohomology

noncomputable section


namespace ZInQ.Contrib.TwoAdicCohomology

/-- Kernels inherit `n • 𝟙 = 0` from the source. -/
lemma kernel_nsmul_id_eq_zero {C : Type*} [Category C] [Preadditive C] {X Y : C} (f : X ⟶ Y)
    [HasKernel f] (n : ℕ) (h : n • 𝟙 X = 0) : n • 𝟙 (kernel f) = 0 := by
  rw [← cancel_mono (kernel.ι f), Preadditive.nsmul_comp, Category.id_comp, zero_comp,
    ← Category.comp_id (kernel.ι f), ← Preadditive.comp_nsmul, h, comp_zero]

/-- Cokernels inherit `n • 𝟙 = 0` from the target. -/
lemma cokernel_nsmul_id_eq_zero {C : Type*} [Category C] [Preadditive C] {X Y : C} (f : X ⟶ Y)
    [HasCokernel f] (n : ℕ) (h : n • 𝟙 Y = 0) : n • 𝟙 (cokernel f) = 0 := by
  rw [← cancel_epi (cokernel.π f), Preadditive.comp_nsmul, Category.comp_id, comp_zero,
    ← Category.id_comp (cokernel.π f), ← Preadditive.nsmul_comp, h, zero_comp]

/-- Elementwise form of `n • 𝟙 X = 0` in `AddCommGrpCat`. -/
lemma addCommGrp_nsmul_eq_zero_of_id {X : AddCommGrpCat.{u}} {n : ℕ} (h : n • 𝟙 X = 0)
    (x : X) : n • x = 0 := by
  have h2 := congrArg (fun f => f.hom x) h
  simpa using h2

/-- **An abelian group killed by `2` vanishes after inverting `2`.** -/
theorem localizedModule_subsingleton_of_two_nsmul (A : Type*) [AddCommGroup A]
    (h : ∀ a : A, 2 • a = 0) : Subsingleton (LocalizedModule (Submonoid.powers (2 : ℤ)) A) := by
  have h' : ∀ a : A, (2 : ℤ) • a = 0 := fun a => by rw [two_zsmul, ← two_nsmul, h]
  have hz : ∀ z : LocalizedModule (Submonoid.powers (2 : ℤ)) A, z = 0 := by
    intro z
    induction z using LocalizedModule.induction_on with
    | h a s =>
      rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
      refine ⟨⟨2, 1, pow_one 2⟩, ?_⟩
      rw [smul_zero, smul_zero, Submonoid.smul_def]
      exact h' _
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- **The same, as `ℤ[1/2] ⊗ A = 0`.** -/
theorem tensor_localization_subsingleton_of_two_nsmul (A : Type*) [AddCommGroup A]
    (h : ∀ a : A, 2 • a = 0) :
    Subsingleton (TensorProduct ℤ (Localization.Away (2 : ℤ)) A) := by
  have h' : ∀ a : A, (2 : ℤ) • a = 0 := fun a => by rw [two_zsmul, ← two_nsmul, h]
  have hz : ∀ z : TensorProduct ℤ (Localization.Away (2 : ℤ)) A, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s a =>
      have h2 : (2 : Localization.Away (2 : ℤ)) = algebraMap ℤ (Localization.Away (2 : ℤ)) 2 :=
        (map_ofNat _ 2).symm
      have hs : s = s * IsLocalization.Away.invSelf (2 : ℤ) +
          s * IsLocalization.Away.invSelf (2 : ℤ) := by
        rw [← mul_add, ← two_mul, h2, IsLocalization.Away.mul_invSelf, mul_one]
      rw [hs, TensorProduct.add_tmul, ← TensorProduct.tmul_add, ← two_nsmul, h,
        TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- Elementwise form of `n • 𝟙 X = 0` for discrete modules. -/
lemma discMod_nsmul_eq_zero_of_id {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : DiscMod G} {n : ℕ} (h : n • 𝟙 X = 0) (x : X.obj.V) :
    n • x = 0 := by
  have h2 := discMod_nsmul_apply (𝟙 X) n x
  rw [h] at h2
  exact h2.symm

/-- `M^I` is killed by `2` as soon as some `σ ∈ I` acts on `M` by `-1`. -/
lemma invariantsFunctor_two_nsmul_id {D : Type u} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] (I : Subgroup D) [I.Normal] (M : DiscMod D) (σ : D) (hσ : σ ∈ I)
    (hneg : ∀ m : M.obj.V, (M.obj.ρ σ).asHom.hom m = -m) :
    2 • 𝟙 ((invariantsFunctor I).obj M) = 0 := by
  apply DiscMod.hom_ext
  intro x
  rw [discMod_nsmul_apply]
  apply Subtype.ext
  have hx : (M.obj.ρ σ).asHom.hom x.1 = x.1 := x.2 σ hσ
  rw [hneg] at hx
  change 2 • x.1 = 0
  rw [two_nsmul]
  nth_rewrite 1 [← hx]
  exact neg_add_cancel x.1

/-- `H⁰(I, M) = subgroupCoh I 0 M` is killed by `2` as soon as some `σ ∈ I` acts by `-1`. -/
lemma subgroupCoh_zero_two_nsmul_id {D : Type u} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] (I : Subgroup D) [I.Normal] (M : DiscMod D) (σ : D) (hσ : σ ∈ I)
    (hneg : ∀ m : M.obj.V, (M.obj.ρ σ).asHom.hom m = -m) :
    2 • 𝟙 (subgroupCoh I 0 M) = 0 :=
  nsmul_id_eq_zero_of_iso (subgroupCohZeroIso I M) 2
    (invariantsFunctor_two_nsmul_id I M σ hσ hneg)

/-- **`H¹(H, M|_H)` is killed by `2`** for a subgroup `H` with a two-adic Frobenius `(N, F)`,
if `N` acts trivially on `M` and `F` by `-1`. -/
theorem groupCoh_res_one_two_nsmul_id {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [HasDerivedCategory.{w} AddCommGrpCat.{u}] (H : Subgroup G)
    {N : Subgroup H} {F : H} (hq : HasTwoAdicFrobenius N F) (M : DiscMod G)
    (hM : IsTwoPrimaryDisc M) (hMN : ∀ n ∈ N, ∀ m : M.obj.V, (M.obj.ρ (n : G)).asHom.hom m = m)
    (hMF : ∀ m : M.obj.V, (M.obj.ρ (F : G)).asHom.hom m = -m) :
    2 • 𝟙 (groupCoh H 1 ((resFunctor H).obj M)) = 0 :=
  groupCoh_one_two_nsmul_id hq _ hM hMN hMF

/-- **`H⁰(H, M|_H)` is killed by `2`** if some `F ∈ H` acts by `-1`. -/
theorem groupCoh_res_zero_two_nsmul_id {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [HasDerivedCategory.{w} AddCommGrpCat.{u}] (H : Subgroup G)
    (F : H) (M : DiscMod G) (hMF : ∀ m : M.obj.V, (M.obj.ρ (F : G)).asHom.hom m = -m) :
    2 • 𝟙 (groupCoh H 0 ((resFunctor H).obj M)) = 0 :=
  groupCoh_zero_two_nsmul_id _ F hMF

end ZInQ.Contrib.TwoAdicCohomology

namespace ZInQ.Manuscript.RC.KatoSupport

/-- The isomorphism `I.map D.subtype ≃ₜ* I` does not change the underlying element. -/
theorem subgroupMapSubtypeContinuousMulEquiv_coe {G : Type u} [Group G] [TopologicalSpace G]
    (D : Subgroup G) (I : Subgroup D) (y : I.map D.subtype) :
    (((subgroupMapSubtypeContinuousMulEquiv D I y : I) : D) : G) = (y : G) := by
  obtain ⟨x, rfl⟩ := (I.equivMapOfInjective D.subtype D.subtype_injective).surjective y
  change ((((I.equivMapOfInjective D.subtype D.subtype_injective).symm
    ((I.equivMapOfInjective D.subtype D.subtype_injective) x) : I) : D) : G) = _
  rw [MulEquiv.symm_apply_apply, Subgroup.coe_equivMapOfInjective_apply]
  rfl

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  IsSepClosure.sep_closed

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- The valuation data of `Gal(Ω'/Frac R')` at the odd place. -/
theorem katoOddPlaceInertiaData :
    InertiaValuationData (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
      (StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceStrict K v Ω)) Ω')
      (StrictHenselizationGalois.strictUniformizer (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceStrict K v Ω))) :=
  StrictHenselizationGalois.strictInertiaValuationData (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω' (katoOddPlace_two_isUnit' K v)

/-- **`α = √ϖ`**, the chosen square root in `Ω'` of the chosen uniformizer `ϖ` of `R'`. -/
def katoOddPlaceSqrtUniformizer : Ω' :=
  kummerRoot (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
    (StrictHenselizationGalois.strictUniformizer (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceStrict K v Ω)))
    (katoOddPlaceInertiaData K v Ω Ω').two_ne_zero 1

/-- `α ^ 2 = ϖ`. -/
theorem katoOddPlaceSqrtUniformizer_sq :
    katoOddPlaceSqrtUniformizer K v Ω Ω' ^ 2 =
      algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
        (StrictHenselizationGalois.strictUniformizer (katoOddPlaceLocalRing K v) Ω
          (FractionRing (katoOddPlaceStrict K v Ω))) :=
  Frobenius.root_one_sq _

variable [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- The identification `Gal(Ω'/Frac R') ≃ₜ* I`. -/
def katoOddPlaceInertiaEquivI :
    Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)) ≃ₜ* katoOddPlaceI K v Ω Ω' :=
  (katoOddPlaceInertiaEquiv K v Ω Ω').trans (subgroupMapSubtypeContinuousMulEquiv _ _)

/-- `katoOddPlaceInertiaEquivI` does not change the action on `Ω'`. -/
theorem katoOddPlaceInertiaEquivI_apply (τ : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)))
    (x : Ω') :
    (((katoOddPlaceInertiaEquivI K v Ω Ω' τ : katoOddPlaceI K v Ω Ω') : katoOddPlaceD K v Ω Ω') :
      Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) x = τ x := by
  have h1 := subgroupMapSubtypeContinuousMulEquiv_coe (katoOddPlaceD K v Ω Ω')
    (katoOddPlaceI K v Ω Ω') (katoOddPlaceInertiaEquiv K v Ω Ω' τ)
  have h2 := katoOddPlaceInertiaEquiv_apply K v Ω Ω' τ
  exact DFunLike.congr_fun (h1.trans h2) x

section Active

variable (N : DiscMod (katoOddPlaceD K v Ω Ω'))

/-- **The ramified quadratic character hypothesis**, `+1` half: every `σ ∈ I` fixing `α`
acts trivially on `N`. -/
def KatoOddPlaceQuadFix : Prop :=
  ∀ σ ∈ katoOddPlaceI K v Ω Ω',
    (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (katoOddPlaceSqrtUniformizer K v Ω Ω') =
      katoOddPlaceSqrtUniformizer K v Ω Ω' → ∀ m : N.obj.V, (N.obj.ρ σ).asHom.hom m = m

/-- **The ramified quadratic character hypothesis**, `-1` half: every `σ ∈ I` moving `α`
acts by `-1` on `N`. -/
def KatoOddPlaceQuadNeg : Prop :=
  ∀ σ ∈ katoOddPlaceI K v Ω Ω',
    (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (katoOddPlaceSqrtUniformizer K v Ω Ω') ≠
      katoOddPlaceSqrtUniformizer K v Ω Ω' → ∀ m : N.obj.V, (N.obj.ρ σ).asHom.hom m = -m

omit [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- A Frobenius-type element of `I`: it negates `α`. -/
theorem katoOddPlace_exists_neg_root :
    ∃ F : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)),
      F (katoOddPlaceSqrtUniformizer K v Ω Ω') = -katoOddPlaceSqrtUniformizer K v Ω Ω' :=
  Frobenius.exists_neg_root (katoOddPlaceInertiaData K v Ω Ω')

/-- **The two-adic Frobenius hypothesis on `I`**, for any `F` negating `α`. -/
theorem katoOddPlaceI_hasTwoAdicFrobenius (F : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)))
    (hF : F (katoOddPlaceSqrtUniformizer K v Ω Ω') = -katoOddPlaceSqrtUniformizer K v Ω Ω') :
    HasTwoAdicFrobenius ((kummerN (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
        (StrictHenselizationGalois.strictUniformizer (katoOddPlaceLocalRing K v) Ω
          (FractionRing (katoOddPlaceStrict K v Ω)))
        (katoOddPlaceInertiaData K v Ω Ω').two_ne_zero).map
          (katoOddPlaceInertiaEquivI K v Ω Ω').toMulEquiv.toMonoidHom)
      (katoOddPlaceInertiaEquivI K v Ω Ω' F) :=
  (hasTwoAdicFrobenius_of_neg_root (katoOddPlaceInertiaData K v Ω Ω') F hF).map_continuousMulEquiv
    (katoOddPlaceInertiaEquivI K v Ω Ω')

/-- **`H⁰(I, M) = M^I` is killed by `2`**: `2 • 𝟙 (subgroupCoh I 0 M) = 0`. -/
theorem katoOddPlaceActive_H0_two_nsmul (hneg : KatoOddPlaceQuadNeg K v Ω Ω' N) :
    2 • 𝟙 (subgroupCoh (katoOddPlaceI K v Ω Ω') 0 N) = 0 := by
  obtain ⟨F, hF⟩ := katoOddPlace_exists_neg_root K v Ω Ω'
  refine subgroupCoh_zero_two_nsmul_id _ N _ (katoOddPlaceInertiaEquivI K v Ω Ω' F).2
    (hneg _ (katoOddPlaceInertiaEquivI K v Ω Ω' F).2 ?_)
  rw [katoOddPlaceInertiaEquivI_apply, hF]
  exact neg_root_ne (katoOddPlaceInertiaData K v Ω Ω')

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- **`2 • 𝟙 H¹(I, M|_I) = 0`** for the quadratic character. -/
theorem katoOddPlaceActive_resH1_two_nsmul (hN : IsTwoPrimaryDisc N)
    (hfix : KatoOddPlaceQuadFix K v Ω Ω' N) (hneg : KatoOddPlaceQuadNeg K v Ω Ω' N) :
    2 • 𝟙 (groupCoh (katoOddPlaceI K v Ω Ω') 1 ((resFunctor (katoOddPlaceI K v Ω Ω')).obj N)) =
      0 := by
  obtain ⟨F, hF⟩ := katoOddPlace_exists_neg_root K v Ω Ω'
  refine groupCoh_res_one_two_nsmul_id _ (katoOddPlaceI_hasTwoAdicFrobenius K v Ω Ω' F hF) N
    hN (fun n hn m => ?_) (fun m => ?_)
  · obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 hn
    refine hfix _ (katoOddPlaceInertiaEquivI K v Ω Ω' τ).2 ?_ m
    rw [katoOddPlaceInertiaEquivI_apply]
    exact kummerN_fix_root (katoOddPlaceInertiaData K v Ω Ω') τ hτ
  · refine hneg _ (katoOddPlaceInertiaEquivI K v Ω Ω' F).2 ?_ m
    rw [katoOddPlaceInertiaEquivI_apply, hF]
    exact neg_root_ne (katoOddPlaceInertiaData K v Ω Ω')

/-- **`2 • 𝟙 H⁰(I, M|_I) = 0`** for the quadratic character. -/
theorem katoOddPlaceActive_resH0_two_nsmul (hneg : KatoOddPlaceQuadNeg K v Ω Ω' N) :
    2 • 𝟙 (groupCoh (katoOddPlaceI K v Ω Ω') 0 ((resFunctor (katoOddPlaceI K v Ω Ω')).obj N)) =
      0 := by
  obtain ⟨F, hF⟩ := katoOddPlace_exists_neg_root K v Ω Ω'
  refine groupCoh_res_zero_two_nsmul_id _ (katoOddPlaceInertiaEquivI K v Ω Ω' F) N (fun m => ?_)
  refine hneg _ (katoOddPlaceInertiaEquivI K v Ω Ω' F).2 ?_ m
  rw [katoOddPlaceInertiaEquivI_apply, hF]
  exact neg_root_ne (katoOddPlaceInertiaData K v Ω Ω')

/-- **`W = H¹(I, M)` is killed by `2`**: `2 • 𝟙 (subgroupCoh I 1 M) = 0`. -/
theorem katoOddPlaceActive_W_two_nsmul (hN : IsTwoPrimaryDisc N)
    (hfix : KatoOddPlaceQuadFix K v Ω Ω' N) (hneg : KatoOddPlaceQuadNeg K v Ω Ω' N) :
    2 • 𝟙 (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N) = 0 := by
  apply (forgetDisc _).map_injective
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
  exact nsmul_id_eq_zero_of_iso (katoOddPlaceW_forgetIso K v Ω Ω' N) 2
    (katoOddPlaceActive_resH1_two_nsmul K v Ω Ω' N hN hfix hneg)

/-- **`W` is killed by `2`**, elementwise. -/
theorem katoOddPlaceActive_W_two_nsmul_apply (hN : IsTwoPrimaryDisc N)
    (hfix : KatoOddPlaceQuadFix K v Ω Ω' N) (hneg : KatoOddPlaceQuadNeg K v Ω Ω' N)
    (x : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N).obj.V) : 2 • x = 0 :=
  discMod_nsmul_eq_zero_of_id (katoOddPlaceActive_W_two_nsmul K v Ω Ω' N hN hfix hneg) x

/-- **Every cohomology group of the cone of the Hochschild–Serre inflation is killed by
`2`**, for the quadratic character. -/
theorem katoOddPlaceActiveCone_two_nsmul (hN : IsTwoPrimaryDisc N)
    (hfix : KatoOddPlaceQuadFix K v Ω Ω' N) (hneg : KatoOddPlaceQuadNeg K v Ω Ω' N) (q : ℤ) :
    2 • 𝟙 ((homologyFunctor AddCommGrpCat.{u} q).obj
      (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃) = 0 := by
  have hW2 := katoOddPlaceActive_W_two_nsmul K v Ω Ω' N hN hfix hneg
  have hWt : IsTorsionDisc (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N) :=
    isTorsionDisc_of_nsmul_id _ 2 two_pos hW2
  obtain ⟨-, ⟨e1⟩, ⟨e2⟩, hz⟩ := katoOddPlace_localCone_of_twoPrimary K v Ω Ω' N hN hWt
  have hV : 2 • 𝟙 ((forgetV _).obj (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N)) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hW2, Functor.map_zero]
  by_cases h1 : q = 1
  · subst h1
    exact nsmul_id_eq_zero_of_iso e1 2 (kernel_nsmul_id_eq_zero _ 2 hV)
  by_cases h2 : q = 2
  · subst h2
    exact nsmul_id_eq_zero_of_iso e2 2 (cokernel_nsmul_id_eq_zero _ 2 hV)
  exact (hz q ⟨h1, h2⟩).eq_of_src _ _

/-- **Every cohomology group of the cone vanishes after inverting `2`.** -/
theorem katoOddPlaceActiveCone_localized_subsingleton (hN : IsTwoPrimaryDisc N)
    (hfix : KatoOddPlaceQuadFix K v Ω Ω' N) (hneg : KatoOddPlaceQuadNeg K v Ω Ω' N) (q : ℤ) :
    Subsingleton (LocalizedModule (Submonoid.powers (2 : ℤ))
      ((homologyFunctor AddCommGrpCat.{u} q).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃)) :=
  localizedModule_subsingleton_of_two_nsmul _
    (addCommGrp_nsmul_eq_zero_of_id (katoOddPlaceActiveCone_two_nsmul K v Ω Ω' N hN hfix hneg q))

/-- **The same, as `ℤ[1/2] ⊗ H^q(Cone) = 0`.** -/
theorem katoOddPlaceActiveCone_tensor_subsingleton (hN : IsTwoPrimaryDisc N)
    (hfix : KatoOddPlaceQuadFix K v Ω Ω' N) (hneg : KatoOddPlaceQuadNeg K v Ω Ω' N) (q : ℤ) :
    Subsingleton (TensorProduct ℤ (Localization.Away (2 : ℤ))
      ((homologyFunctor AddCommGrpCat.{u} q).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃)) :=
  tensor_localization_subsingleton_of_two_nsmul _
    (addCommGrp_nsmul_eq_zero_of_id (katoOddPlaceActiveCone_two_nsmul K v Ω Ω' N hN hfix hneg q))

/-- **The active odd-place case of the K16 local cone.** For a `2`-primary discrete
`D`-module `M` on which `I` acts through the ramified quadratic character:
`W = H¹(I, M)` and `H⁰(I, M)` are killed by `2`, and for every `q`, `H^q(Cone(infl))` is killed
by `2` and vanishes after inverting `2`. -/
theorem katoOddPlaceActive (hN : IsTwoPrimaryDisc N)
    (hfix : KatoOddPlaceQuadFix K v Ω Ω' N) (hneg : KatoOddPlaceQuadNeg K v Ω Ω' N) :
    2 • 𝟙 (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N) = 0 ∧
    2 • 𝟙 (subgroupCoh (katoOddPlaceI K v Ω Ω') 0 N) = 0 ∧
    (∀ q : ℤ, 2 • 𝟙 ((homologyFunctor AddCommGrpCat.{u} q).obj
      (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃) = 0) ∧
    ∀ q : ℤ, Subsingleton (LocalizedModule (Submonoid.powers (2 : ℤ))
      ((homologyFunctor AddCommGrpCat.{u} q).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃)) :=
  ⟨katoOddPlaceActive_W_two_nsmul K v Ω Ω' N hN hfix hneg,
    katoOddPlaceActive_H0_two_nsmul K v Ω Ω' N hneg,
    katoOddPlaceActiveCone_two_nsmul K v Ω Ω' N hN hfix hneg,
    katoOddPlaceActiveCone_localized_subsingleton K v Ω Ω' N hN hfix hneg⟩

end Active

end ZInQ.Manuscript.RC.KatoSupport
