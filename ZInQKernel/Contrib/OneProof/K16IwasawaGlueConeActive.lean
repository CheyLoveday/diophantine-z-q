import ZInQKernel.Contrib.OneProof.K16IwasawaGlueConeNat
import ZInQKernel.Contrib.OneProof.IwasawaLimitConeDataActive

/-! # K16 cone data: the finite-level identifications `eOne`, `eTwo`

For the `Λ`-linear tower `katoK16LamTower K M hc` (one base field `K`, coefficient system `X n`
with transitions `τ n` and `Λ`-actions `act n`), this file builds the finite-level
identifications consumed by `K16ConeData.ofEtaleCycWithActive`:

* `katoK16EOne n : H¹(RΓ(Y, B_n)) ≃ₗ[Λ] (∀ q ∈ ι, ker cycConeN_{q,n}) × E¹_n`,
* `katoK16ETwo n : H²(RΓ(Y, B_n)) ≃ₗ[Λ] (∀ q ∈ ι, coker cycConeN_{q,n}) × E²_n`,

with their naturality in `n` (`katoK16EOne_trans`, `katoK16ETwo_trans`), in exactly the shape of
the arguments `eOne`, `heOne`, `eTwo`, `heTwo`. `katoK16ConeDataOfGlue` feeds them into
`K16ConeData.ofEtaleCycWithActive`.

## Construction

1. **Splitting over the odd places** (proved, natural): `katoK16SplitEquiv F q :
   H^q(RΓ(Y, B_F)) ≃+ ∀ v, H^q(RΓ(T_v, B_{T,v}))` for the chosen cofibers, with component `v` the
   restriction map (`katoK16SplitNat`, natural by `etaleLocalSquareHom₃_naturality`) and
   bijective by `katoK16Glue_cofiber_traits_isIso`.
2. **Local cones** (hypothesis `K16GapA`): for each odd place `v`, an additive functor `W v` with
   an endomorphism `φ v` (`F − 1`) and isomorphisms `H¹(RΓ(T_v, B_{T,v}(N))) ≃+ ker (φ v)_N`,
   `H²(…) ≃+ coker (φ v)_N`, natural in `N`, for `N` killed by a power of `2`.
3. **Places**: `part : oddClosedSupport K M ≃ ι ⊕ Act` separates the places of the index set `ι`
   (inactive and old bad) from the active ones.
4. **Level coordinates** (hypothesis `K16LevelCycData`, L4): for `q ∈ ι`,
   `levelCyc q n : W_q(X n) ≃+ cycConeLevel (κι q) n` with `φ ↦ −cycConeN`, `Λ`-linear and
   compatible with the transitions.
5. **Active places**: `E¹_n = ∀ a ∈ Act, ker (φ a)_{X n}`, `E²_n = ∀ a, coker (φ a)_{X n}` as
   `Λ`-modules through the action on `X n` (`lamObj`), with transitions `lamTrans`; that they
   are killed by `2` is a hypothesis (L4's active case).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16Finiteness ZInQ.Manuscript.RC.Even

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Split

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]

/-- The odd places form a finite type. -/
local instance katoK16ActiveOddFintype : Fintype (oddClosedSupport K M) := Fintype.ofFinite _

/-- Decidable equality of odd places (classical). -/
local instance katoK16ActiveOddDecEq : DecidableEq (oddClosedSupport K M) := Classical.decEq _

/-- The trait term at `v`: `F ↦ H^q(RΓ(T_v, B_{T,v}(t_{U,v}^* F)))`. -/
abbrev katoK16Trait (v : oddClosedSupport K M) (q : ℤ) : EtaleAb (k16U K M) ⥤ AddCommGrpCat.{u} :=
  etaleK16TraitTerm (katoK16OddPuncture K v) (katoK16OddGeneric K v)
    (T := Spec (CommRingCat.of (katoOddPlaceHensel K v))) q

/-- The restriction map to the trait at `v` on `H^q`, natural in the sheaf. -/
abbrev katoK16SplitNat (v : oddClosedSupport K M) (q : ℤ) :
    k16TermC (katoFullOpen K M) q ⟶ katoK16Trait K v q :=
  etaleK16SplitNat (katoFullOpen K M) (katoOddPlaceHenselToDyadic K v) (katoK16OddPuncture K v)
    (katoK16OddGeneric K v) (katoK16Odd_sq K v) q

omit [NumberField K] in
/-- Components of the biproduct cohomology isomorphism. -/
theorem homologyIsoBiproductOfIsIso_hom_π {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : DerivedCategory AddCommGrpCat.{u}} {Y : ι → DerivedCategory AddCommGrpCat.{u}}
    (f : X ⟶ ⨁ Y) (hf : IsIso f) (q : ℤ) (v : ι) :
    (homologyIsoBiproductOfIsIso f hf q).hom ≫ biproduct.π _ v =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map (f ≫ biproduct.π Y v) := by
  have : PreservesBiproduct Y (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q) :=
    preservesBiproduct_of_additive _ _
  simp only [homologyIsoBiproductOfIsIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    Category.assoc, Functor.mapBiproduct_hom, biproduct.lift_π, Functor.map_comp]

/-- **The splitting is bijective** (`katoK16Glue_cofiber_traits_isIso` for the chosen cofibers). -/
theorem katoK16Split_bijective (F : EtaleAb (k16U K M)) (q : ℤ) :
    Function.Bijective (fun (x : (k16TermC (katoFullOpen K M) q).obj F)
      (v : oddClosedSupport K M) => ((katoK16SplitNat K v q).app F).hom x) := by
  have hf := katoK16Glue_cofiber_traits_isIso K F (etaleK16GlueConeG (katoFullOpen K M) F)
    (etaleK16GlueConeH (katoFullOpen K M) F) (etaleK16GlueCone_distinguished (katoFullOpen K M) F)
    (fun v => etaleK16GlueConeG (katoK16OddPuncture K v) ((etaleInverseImage (katoK16OddGeneric K v)).obj F))
    (fun v => etaleK16GlueConeH (katoK16OddPuncture K v) ((etaleInverseImage (katoK16OddGeneric K v)).obj F))
    (fun v => etaleK16GlueCone_distinguished (katoK16OddPuncture K v)
      ((etaleInverseImage (katoK16OddGeneric K v)).obj F))
  let Yv := fun v : oddClosedSupport K M =>
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj (DerivedCategory.Plus.ι.obj
      ((etaleGamma (Spec (CommRingCat.of (katoOddPlaceHensel K v)))).rightDerivedFunctorPlus.obj
        (etaleK16GlueCone (katoK16OddPuncture K v) ((etaleInverseImage (katoK16OddGeneric K v)).obj F))))
  let e := homologyIsoBiproductOfIsIso _ hf q ≪≫
    IsLimit.conePointUniqueUpToIso (biproduct.isLimit Yv) (AddCommGrpCat.HasLimit.productLimitCone Yv).isLimit
  have heq : (fun (x : (k16TermC (katoFullOpen K M) q).obj F)
      (v : oddClosedSupport K M) => ((katoK16SplitNat K v q).app F).hom x) = e.hom.hom := by
    funext x v
    have h1 := IsLimit.conePointUniqueUpToIso_hom_comp (biproduct.isLimit Yv)
      (AddCommGrpCat.HasLimit.productLimitCone Yv).isLimit ⟨v⟩
    have h2 := homologyIsoBiproductOfIsIso_hom_π _ hf q v
    have h3 := congrArg (fun φ => φ.hom x) h2
    have h4 := congrArg (fun φ => φ.hom ((homologyIsoBiproductOfIsIso _ hf q).hom x)) h1
    simp only [biproduct.lift_π] at h3
    dsimp only [AddCommGrpCat.HasLimit.productLimitCone, Discrete.natTrans_app, Iso.trans_hom,
      AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h3 h4 ⊢
    exact h3.symm.trans h4.symm
  rw [heq]
  exact e.addCommGroupIsoToAddEquiv.bijective

/-- **The splitting over the odd places** as an additive equivalence. -/
def katoK16SplitEquiv (F : EtaleAb (k16U K M)) (q : ℤ) :
    (k16TermC (katoFullOpen K M) q).obj F ≃+ ∀ v : oddClosedSupport K M, (katoK16Trait K v q).obj F :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun (x : (k16TermC (katoFullOpen K M) q).obj F)
        (v : oddClosedSupport K M) => ((katoK16SplitNat K v q).app F).hom x)
      (fun x y => by funext v; exact map_add _ x y))
    (katoK16Split_bijective K F q)

theorem katoK16SplitEquiv_apply (F : EtaleAb (k16U K M)) (q : ℤ) (x) (v : oddClosedSupport K M) :
    katoK16SplitEquiv K F q x v = ((katoK16SplitNat K v q).app F).hom x := rfl

/-- **Naturality of the splitting.** -/
theorem katoK16SplitEquiv_naturality {F G : EtaleAb (k16U K M)} (α : F ⟶ G) (q : ℤ) (x)
    (v : oddClosedSupport K M) :
    katoK16SplitEquiv K G q (((k16TermC (katoFullOpen K M) q).map α).hom x) v =
      ((katoK16Trait K v q).map α).hom (katoK16SplitEquiv K F q x v) := by
  rw [katoK16SplitEquiv_apply, katoK16SplitEquiv_apply]
  exact congrArg (fun φ => φ.hom x) ((katoK16SplitNat K v q).naturality α)

end Split

section GapA

/-- An endomorphism of a functor maps the range of `φ_F` into the range of `φ_G`. -/
theorem natTrans_range_le {C : Type*} [Category C] {W : C ⥤ AddCommGrpCat.{u}} (φ : W ⟶ W)
    {F G : C} (α : F ⟶ G) :
    (φ.app F).hom.range ≤ ((φ.app G).hom.range).comap (W.map α).hom := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(W.map α).hom x, ?_⟩
  exact congrArg (fun ψ => ψ.hom x) (φ.naturality α)

/-- An endomorphism of a functor maps the kernel of `φ_F` into the kernel of `φ_G`. -/
theorem natTrans_ker_le {C : Type*} [Category C] {W : C ⥤ AddCommGrpCat.{u}} (φ : W ⟶ W)
    {F G : C} (α : F ⟶ G) :
    (φ.app F).hom.ker ≤ ((φ.app G).hom.ker).comap (W.map α).hom := by
  intro x hx
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_ker]
  rw [AddMonoidHom.mem_ker] at hx
  have := congrArg (fun ψ => ψ.hom x) (φ.naturality α)
  dsimp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at this
  rw [this, hx, map_zero]

variable (K : Type u) [Field K] [NumberField K] (M : ℕ) [NeZero M]

/-- **The local-cone input (Gap A), as an explicit hypothesis.** For every odd deleted place
`v`: an additive functor `W v` of the coefficient sheaf (`N ↦ H¹(I_v, N)`) with the endomorphism
`φ v` (`F − 1`), and for `N` killed by a power of `2` isomorphisms
`H¹(RΓ(T_v, B_{T,v}(N))) ≃+ ker (φ v)_N`, `H²(RΓ(T_v, B_{T,v}(N))) ≃+ coker (φ v)_N`, natural in
`N`. -/
structure K16GapA where
  W : oddClosedSupport K M → (EtaleAb (k16U K M) ⥤ AddCommGrpCat.{u})
  additive : ∀ v, (W v).Additive
  φ : ∀ v, W v ⟶ W v
  e1 : ∀ v (F : EtaleAb (k16U K M)), (∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 F = 0) →
    ((katoK16Trait K v 1).obj F ≃+ ((φ v).app F).hom.ker)
  e1_nat : ∀ v {F G : EtaleAb (k16U K M)} (α : F ⟶ G) hF hG x,
    (↑(e1 v G hG (((katoK16Trait K v 1).map α).hom x)) : (W v).obj G) =
      ((W v).map α).hom (e1 v F hF x)
  e2 : ∀ v (F : EtaleAb (k16U K M)), (∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 F = 0) →
    ((katoK16Trait K v 2).obj F ≃+ ((W v).obj F ⧸ ((φ v).app F).hom.range))
  e2_nat : ∀ v {F G : EtaleAb (k16U K M)} (α : F ⟶ G) hF hG x,
    e2 v G hG (((katoK16Trait K v 2).map α).hom x) =
      QuotientAddGroup.map _ _ ((W v).map α).hom (natTrans_range_le (φ v) α) (e2 v F hF x)

end GapA

section Functors

variable {C : Type*} [Category C] [Preadditive C] {Act : Type} (W : Act → (C ⥤ AddCommGrpCat.{0}))
  [∀ a, (W a).Additive] (φ : ∀ a, W a ⟶ W a)

/-- `F ↦ ∀ a, ker (φ a)_F` as a functor. -/
def actKerFunctor : C ⥤ AddCommGrpCat.{0} where
  obj F := AddCommGrpCat.of (∀ a, ((φ a).app F).hom.ker)
  map {F G} α := AddCommGrpCat.ofHom
    { toFun := fun z a => ⟨((W a).map α).hom (z a), natTrans_ker_le (φ a) α (z a).2⟩
      map_zero' := by funext a; exact Subtype.ext (map_zero _)
      map_add' := fun z z' => by funext a; exact Subtype.ext (map_add _ _ _) }
  map_id F := by
    ext z a
    change ((W a).map (𝟙 F)).hom (z a).1 = (z a).1
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp α β := by
    ext z a
    change ((W a).map (α ≫ β)).hom (z a).1 = ((W a).map β).hom (((W a).map α).hom (z a).1)
    rw [CategoryTheory.Functor.map_comp]
    rfl

instance actKerFunctor_additive : (actKerFunctor W φ).Additive where
  map_add {F G α β} := by
    ext z
    funext a
    apply Subtype.ext
    change ((W a).map (α + β)).hom (z a).1 =
      ((W a).map α).hom (z a).1 + ((W a).map β).hom (z a).1
    rw [(W a).map_add]
    rfl

/-- `F ↦ ∀ a, coker (φ a)_F` as a functor. -/
def actCokFunctor : C ⥤ AddCommGrpCat.{0} where
  obj F := AddCommGrpCat.of (∀ a, (W a).obj F ⧸ ((φ a).app F).hom.range)
  map {F G} α := AddCommGrpCat.ofHom
    { toFun := fun z a => QuotientAddGroup.map _ _ ((W a).map α).hom (natTrans_range_le (φ a) α) (z a)
      map_zero' := by funext a; exact map_zero _
      map_add' := fun z z' => by funext a; exact map_add _ _ _ }
  map_id F := by
    ext z a
    change QuotientAddGroup.map _ _ ((W a).map (𝟙 F)).hom (natTrans_range_le (φ a) (𝟙 F)) (z a) = z a
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (z a)
    rw [← hw]
    rw [QuotientAddGroup.map_mk, CategoryTheory.Functor.map_id]
    rfl
  map_comp α β := by
    ext z a
    change QuotientAddGroup.map _ _ ((W a).map (α ≫ β)).hom (natTrans_range_le (φ a) (α ≫ β)) (z a) =
      QuotientAddGroup.map _ _ ((W a).map β).hom (natTrans_range_le (φ a) β)
        (QuotientAddGroup.map _ _ ((W a).map α).hom (natTrans_range_le (φ a) α) (z a))
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (z a)
    rw [← hw]
    rw [QuotientAddGroup.map_mk, QuotientAddGroup.map_mk, QuotientAddGroup.map_mk,
      CategoryTheory.Functor.map_comp]
    rfl

instance actCokFunctor_additive : (actCokFunctor W φ).Additive where
  map_add {F G α β} := by
    ext z
    funext a
    change QuotientAddGroup.map _ _ ((W a).map (α + β)).hom (natTrans_range_le (φ a) (α + β)) (z a) =
      QuotientAddGroup.map _ _ ((W a).map α).hom (natTrans_range_le (φ a) α) (z a) +
        QuotientAddGroup.map _ _ ((W a).map β).hom (natTrans_range_le (φ a) β) (z a)
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (z a)
    rw [← hw]
    rw [QuotientAddGroup.map_mk, QuotientAddGroup.map_mk, QuotientAddGroup.map_mk,
      (W a).map_add]
    rfl

end Functors

section Levels

variable (K : Type) [Field K] [NumberField K] (M : ℕ) [NeZero M]
  {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, cycLevel n →+* End (X n)}

/-- The odd places form a finite type. -/
local instance katoK16LevelsOddFintype : Fintype (oddClosedSupport K M) := Fintype.ofFinite _

/-- Decidable equality of odd places (classical). -/
local instance katoK16LevelsOddDecEq : DecidableEq (oddClosedSupport K M) := Classical.decEq _

variable (A : K16GapA K M) (htors : ∀ n, ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (X n) = 0)

/-- Splitting followed by the local-cone isomorphisms, degree `1`. -/
def katoK16ZOne (n : ℕ) :
    (k16TermC (katoFullOpen K M) 1).obj (X n) ≃+ ∀ v, ((A.φ v).app (X n)).hom.ker :=
  (katoK16SplitEquiv K (X n) 1).trans (AddEquiv.piCongrRight fun v => A.e1 v (X n) (htors n))

/-- Splitting followed by the local-cone isomorphisms, degree `2`. -/
def katoK16ZTwo (n : ℕ) :
    (k16TermC (katoFullOpen K M) 2).obj (X n) ≃+
      ∀ v, (A.W v).obj (X n) ⧸ ((A.φ v).app (X n)).hom.range :=
  (katoK16SplitEquiv K (X n) 2).trans (AddEquiv.piCongrRight fun v => A.e2 v (X n) (htors n))

theorem katoK16ZOne_naturality {m n : ℕ} (e : X m ⟶ X n) (x) (v : oddClosedSupport K M) :
    (↑(katoK16ZOne K M A htors n (((k16TermC (katoFullOpen K M) 1).map e).hom x) v) :
      (A.W v).obj (X n)) = ((A.W v).map e).hom (katoK16ZOne K M A htors m x v) := by
  change (↑(A.e1 v (X n) (htors n) (katoK16SplitEquiv K (X n) 1
      (((k16TermC (katoFullOpen K M) 1).map e).hom x) v)) : (A.W v).obj (X n)) =
    ((A.W v).map e).hom (A.e1 v (X m) (htors m) (katoK16SplitEquiv K (X m) 1 x v))
  rw [katoK16SplitEquiv_naturality]
  exact A.e1_nat v e _ _ _

theorem katoK16ZTwo_naturality {m n : ℕ} (e : X m ⟶ X n) (x) (v : oddClosedSupport K M) :
    katoK16ZTwo K M A htors n (((k16TermC (katoFullOpen K M) 2).map e).hom x) v =
      QuotientAddGroup.map _ _ ((A.W v).map e).hom (natTrans_range_le (A.φ v) e)
        (katoK16ZTwo K M A htors m x v) := by
  change A.e2 v (X n) (htors n) (katoK16SplitEquiv K (X n) 2
      (((k16TermC (katoFullOpen K M) 2).map e).hom x) v) =
    QuotientAddGroup.map _ _ ((A.W v).map e).hom (natTrans_range_le (A.φ v) e)
      (A.e2 v (X m) (htors m) (katoK16SplitEquiv K (X m) 2 x v))
  rw [katoK16SplitEquiv_naturality]
  exact A.e2_nat v e _ _ _

variable {ι Act : Type} (part : oddClosedSupport K M ≃ ι ⊕ Act)

/-- `(∀ v, P v) ≃+ (∀ q ∈ ι, P q) × (∀ a ∈ Act, P a)` along `part`. -/
def k16PartEquiv (P : oddClosedSupport K M → Type) [∀ v, AddCommGroup (P v)] :
    (∀ v, P v) ≃+ (∀ q, P (part.symm (Sum.inl q))) × (∀ a, P (part.symm (Sum.inr a))) :=
  { (Equiv.piCongrLeft' P part).trans
      (Equiv.sumPiEquivProdPi (fun s => P (part.symm s))) with
    map_add' := fun _ _ => rfl }

omit [NumberField K] [NeZero M] in
theorem k16PartEquiv_fst (P : oddClosedSupport K M → Type) [∀ v, AddCommGroup (P v)]
    (z : ∀ v, P v) (q : ι) : (k16PartEquiv K M part P z).1 q = z (part.symm (Sum.inl q)) := rfl

omit [NumberField K] [NeZero M] in
theorem k16PartEquiv_snd (P : oddClosedSupport K M → Type) [∀ v, AddCommGroup (P v)]
    (z : ∀ v, P v) (a : Act) : (k16PartEquiv K M part P z).2 a = z (part.symm (Sum.inr a)) := rfl

/-- The active-place functors. -/
abbrev katoK16ActKer : EtaleAb (k16U K M) ⥤ AddCommGrpCat.{0} :=
  haveI := A.additive
  actKerFunctor (fun a => A.W (part.symm (Sum.inr a))) (fun a => A.φ (part.symm (Sum.inr a)))

/-- The active-place functors, degree `2`. -/
abbrev katoK16ActCok : EtaleAb (k16U K M) ⥤ AddCommGrpCat.{0} :=
  haveI := A.additive
  actCokFunctor (fun a => A.W (part.symm (Sum.inr a))) (fun a => A.φ (part.symm (Sum.inr a)))

variable (κι : ι → Type) [∀ q, Fintype (κι q)] [∀ q, DecidableEq (κι q)] (Wb : ι → Type)
  [∀ q, AddCommGroup (Wb q)] [∀ q, Module ℤ_[2] (Wb q)]
  (b : ∀ q, Module.Basis (κι q) ℤ_[2] (Wb q)) (Fr : ∀ q, Wb q →ₗ[ℤ_[2]] Wb q)
  (σ : ι → cycIwasawaRingˣ)

/-- **The level coordinates (L4), as explicit hypotheses.** For every place `q ∈ ι` and level
`n`, an identification `W_q(X n) ≃+ cycConeLevel (κι q) n` carrying `φ` to `−cycConeN` (L4's
`levelCycEquiv_frob_eq`), `Λ`-linear and compatible with the transitions. -/
structure K16LevelCycData where
  levelCyc : ∀ q n, (A.W (part.symm (Sum.inl q))).obj (X n) ≃+ cycConeLevel (κι q) n
  frob : ∀ q n x, levelCyc q n (((A.φ (part.symm (Sum.inl q))).app (X n)).hom x) =
    -(cycConeN (b q) (Fr q) (σ q) n (levelCyc q n x))
  linear : ∀ q n (l : cycIwasawaRing) x,
    levelCyc q n (((A.W (part.symm (Sum.inl q))).map
      (act n (seqRingLimProj cycTransition n l)).asHom).hom x) = l • levelCyc q n x
  trans : ∀ q n x, levelCyc q n (((A.W (part.symm (Sum.inl q))).map (τ n)).hom x) =
    cycConeTrans (κι q) n (levelCyc q (n + 1) x)

variable {K M A part κι Wb b Fr σ}
variable (L : K16LevelCycData K M (X := X) (τ := τ) (act := act) A part κι Wb b Fr σ)

/-- `ker φ ≃+ ker cycConeN` in the level coordinates. -/
def K16LevelCycData.kerEquiv (q : ι) (n : ℕ) :
    ((A.φ (part.symm (Sum.inl q))).app (X n)).hom.ker ≃+
      LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n) where
  toFun z := ⟨L.levelCyc q n z.1, by
    rw [LinearMap.mem_ker, ← neg_eq_zero, ← L.frob, (AddMonoidHom.mem_ker).mp z.2, map_zero]⟩
  invFun w := ⟨(L.levelCyc q n).symm w, by
    rw [AddMonoidHom.mem_ker]
    apply (L.levelCyc q n).injective
    rw [L.frob, AddEquiv.apply_symm_apply, (LinearMap.mem_ker).mp w.2, neg_zero, map_zero]⟩
  left_inv z := Subtype.ext ((L.levelCyc q n).symm_apply_apply z.1)
  right_inv w := Subtype.ext ((L.levelCyc q n).apply_symm_apply w.1)
  map_add' z z' := Subtype.ext (map_add (L.levelCyc q n) z.1 z'.1)

theorem K16LevelCycData.range_le_ker (q : ι) (n : ℕ) :
    ((A.φ (part.symm (Sum.inl q))).app (X n)).hom.range ≤
      (((LinearMap.range (cycConeN (b q) (Fr q) (σ q) n)).mkQ.toAddMonoidHom).comp
        (L.levelCyc q n).toAddMonoidHom).ker := by
  rintro _ ⟨y, rfl⟩
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, L.frob]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.neg_mem _ (LinearMap.mem_range_self _ _))

/-- The level map on cokernels. -/
def K16LevelCycData.cokHom (q : ι) (n : ℕ) :
    ((A.W (part.symm (Sum.inl q))).obj (X n) ⧸ ((A.φ (part.symm (Sum.inl q))).app (X n)).hom.range) →+
      cokFam (cycConeN (b q) (Fr q) (σ q)) n :=
  QuotientAddGroup.lift _ (((LinearMap.range (cycConeN (b q) (Fr q) (σ q) n)).mkQ.toAddMonoidHom).comp
    (L.levelCyc q n).toAddMonoidHom) (L.range_le_ker q n)

theorem K16LevelCycData.cokHom_mk (q : ι) (n : ℕ) (y) :
    L.cokHom q n (QuotientAddGroup.mk y) = Submodule.Quotient.mk (L.levelCyc q n y) := rfl

theorem K16LevelCycData.cokHom_bijective (q : ι) (n : ℕ) : Function.Bijective (L.cokHom q n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using QuotientAddGroup.induction_on with
    | H w =>
      rw [L.cokHom_mk, Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨u, hu⟩ := hz
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨-(L.levelCyc q n).symm u, (L.levelCyc q n).injective ?_⟩
      rw [L.frob, map_neg, AddEquiv.apply_symm_apply, map_neg, neg_neg, hu]
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | H w =>
      exact ⟨QuotientAddGroup.mk ((L.levelCyc q n).symm w), by
        rw [L.cokHom_mk, AddEquiv.apply_symm_apply]⟩

/-- `coker φ ≃+ coker cycConeN` in the level coordinates. -/
def K16LevelCycData.cokEquiv (q : ι) (n : ℕ) :=
  AddEquiv.ofBijective (L.cokHom q n) (L.cokHom_bijective q n)

/-- **`eOne` as an additive equivalence.** -/
def katoK16EOneAdd (n : ℕ) :
    (k16TermC (katoFullOpen K M) 1).obj (X n) ≃+
      (∀ q, LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n)) × (katoK16ActKer K M A part).obj (X n) :=
  (katoK16ZOne K M A htors n).trans ((k16PartEquiv K M part _).trans
    (AddEquiv.prodCongr (AddEquiv.piCongrRight fun q => L.kerEquiv q n) (AddEquiv.refl _)))

/-- **`eTwo` as an additive equivalence.** -/
def katoK16ETwoAdd (n : ℕ) :
    (k16TermC (katoFullOpen K M) 2).obj (X n) ≃+
      (∀ q, cokFam (cycConeN (b q) (Fr q) (σ q)) n) × (katoK16ActCok K M A part).obj (X n) :=
  (katoK16ZTwo K M A htors n).trans ((k16PartEquiv K M part _).trans
    (AddEquiv.prodCongr (AddEquiv.piCongrRight fun q => L.cokEquiv q n) (AddEquiv.refl _)))

end Levels

section Linear

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]
  {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, cycLevel n →+* End (X n)} (hc : IsCompatAction cycTransition X τ act)
  {A : K16GapA K M} (htors : ∀ n, ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (X n) = 0)
  {ι Act : Type} {part : oddClosedSupport K M ≃ ι ⊕ Act}
  {κι : ι → Type} [∀ q, Fintype (κι q)] [∀ q, DecidableEq (κι q)] {Wb : ι → Type}
  [∀ q, AddCommGroup (Wb q)] [∀ q, Module ℤ_[2] (Wb q)]
  {b : ∀ q, Module.Basis (κι q) ℤ_[2] (Wb q)} {Fr : ∀ q, Wb q →ₗ[ℤ_[2]] Wb q}
  {σ : ι → cycIwasawaRingˣ}
  (L : K16LevelCycData K M (X := X) (τ := τ) (act := act) A part κι Wb b Fr σ)

/-- The active summand `E¹_n = ∀ a ∈ Act, ker (φ a)_{X n}` as a `Λ`-module. -/
abbrev katoK16E1 (n : ℕ) : ModuleCat cycIwasawaRing :=
  haveI := A.additive
  lamObj cycTransition X act (katoK16ActKer K M A part) n

/-- The active summand `E²_n = ∀ a ∈ Act, coker (φ a)_{X n}` as a `Λ`-module. -/
abbrev katoK16E2 (n : ℕ) : ModuleCat cycIwasawaRing :=
  haveI := A.additive
  lamObj cycTransition X act (katoK16ActCok K M A part) n

/-- The transitions of `E¹`. -/
abbrev katoK16PE1 (n : ℕ) : katoK16E1 (X := X) (act := act) (A := A) (part := part) n.succ →ₗ[cycIwasawaRing]
    katoK16E1 (X := X) (act := act) (A := A) (part := part) n :=
  haveI := A.additive
  lamTrans (katoK16ActKer K M A part) hc n

/-- The transitions of `E²`. -/
abbrev katoK16PE2 (n : ℕ) : katoK16E2 (X := X) (act := act) (A := A) (part := part) n.succ →ₗ[cycIwasawaRing]
    katoK16E2 (X := X) (act := act) (A := A) (part := part) n :=
  haveI := A.additive
  lamTrans (katoK16ActCok K M A part) hc n

/-- `eOne` on a coefficient map, generic form. -/
theorem katoK16EOneAdd_map_fst {m n : ℕ} (e : X m ⟶ X n) (x) (q : ι) :
    ((katoK16EOneAdd htors L n (((k16TermC (katoFullOpen K M) 1).map e).hom x)).1 q :
        cycConeLevel (κι q) n) =
      L.levelCyc q n (((A.W (part.symm (Sum.inl q))).map e).hom
        (katoK16ZOne K M A htors m x (part.symm (Sum.inl q)))) := by
  change L.levelCyc q n (katoK16ZOne K M A htors n
    (((k16TermC (katoFullOpen K M) 1).map e).hom x) (part.symm (Sum.inl q))).1 = _
  rw [katoK16ZOne_naturality]

theorem katoK16EOneAdd_map_snd {m n : ℕ} (e : X m ⟶ X n) (x) (a : Act) :
    (((katoK16EOneAdd htors L n (((k16TermC (katoFullOpen K M) 1).map e).hom x)).2 a :
        ((A.φ (part.symm (Sum.inr a))).app (X n)).hom.ker) : (A.W (part.symm (Sum.inr a))).obj (X n)) =
      ((A.W (part.symm (Sum.inr a))).map e).hom
        (katoK16ZOne K M A htors m x (part.symm (Sum.inr a))) :=
  katoK16ZOne_naturality K M A htors e x _

/-- **`eOne`**: `H¹(RΓ(Y, B_n)) ≃ₗ[Λ] (∀ q ∈ ι, ker cycConeN_{q,n}) × E¹_n`. -/
def katoK16EOne (n : ℕ) : ((katoK16LamTower K M hc).E n).Hc1 ≃ₗ[cycIwasawaRing]
    (∀ q, LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n)) × katoK16E1 (X := X) (act := act) (A := A) (part := part) n :=
  { katoK16EOneAdd htors L n with
    map_smul' := fun l x => by
      change katoK16EOneAdd htors L n (((k16TermC (katoFullOpen K M) 1).map
          (act n (seqRingLimProj cycTransition n l)).asHom).hom x) = _
      refine Prod.ext (funext fun q => Subtype.ext ?_) (funext fun a => Subtype.ext ?_)
      · refine (katoK16EOneAdd_map_fst htors L _ x q).trans ?_
        rw [L.linear]
        rfl
      · exact katoK16EOneAdd_map_snd htors L _ x a }

/-- **Naturality of `eOne` in `n`**, in the shape of `heOne`. -/
theorem katoK16EOne_trans (n : ℕ) (x) :
    katoK16EOne hc htors L n ((katoK16LamTower K M hc).pHc1 n x) =
      prodTrans (A := fun n => ∀ q, LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n))
        (B := fun n => katoK16E1 (X := X) (act := act) (A := A) (part := part) n)
        (piTrans (P := fun q n => LinearMap.ker (cycConeN (b q) (Fr q) (σ q) n))
          fun q => kerTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
            (cycConeN_isSeqHom (b q) (Fr q) (σ q))) (katoK16PE1 hc) n
        (katoK16EOne hc htors L (n + 1) x) := by
  change katoK16EOneAdd htors L n (((k16TermC (katoFullOpen K M) 1).map (τ n)).hom x) = _
  refine Prod.ext (funext fun q => Subtype.ext ?_) (funext fun a => Subtype.ext ?_)
  · refine (katoK16EOneAdd_map_fst htors L _ x q).trans ?_
    rw [L.trans]
    rfl
  · exact katoK16EOneAdd_map_snd htors L _ x a

theorem K16LevelCycData.cokHom_smul (q : ι) (n : ℕ) (l : cycIwasawaRing) (z) :
    L.cokHom q n (QuotientAddGroup.map _ _ ((A.W (part.symm (Sum.inl q))).map
      (act n (seqRingLimProj cycTransition n l)).asHom).hom
      (natTrans_range_le (A.φ (part.symm (Sum.inl q))) _) z) = l • L.cokHom q n z := by
  induction z using QuotientAddGroup.induction_on with
  | H y =>
    rw [QuotientAddGroup.map_mk, L.cokHom_mk, L.cokHom_mk, L.linear]
    rfl

theorem K16LevelCycData.cokHom_trans (q : ι) (n : ℕ) (z) :
    L.cokHom q n (QuotientAddGroup.map _ _ ((A.W (part.symm (Sum.inl q))).map (τ n)).hom
      (natTrans_range_le (A.φ (part.symm (Sum.inl q))) _) z) =
      cokTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
        (cycConeN_isSeqHom (b q) (Fr q) (σ q)) n (L.cokHom q (n + 1) z) := by
  induction z using QuotientAddGroup.induction_on with
  | H y =>
    rw [QuotientAddGroup.map_mk, L.cokHom_mk, L.cokHom_mk, L.trans]
    rfl

theorem katoK16ETwoAdd_map_fst {m n : ℕ} (e : X m ⟶ X n) (x) (q : ι) :
    (katoK16ETwoAdd htors L n (((k16TermC (katoFullOpen K M) 2).map e).hom x)).1 q =
      L.cokHom q n (QuotientAddGroup.map _ _ ((A.W (part.symm (Sum.inl q))).map e).hom
        (natTrans_range_le (A.φ (part.symm (Sum.inl q))) e)
        (katoK16ZTwo K M A htors m x (part.symm (Sum.inl q)))) := by
  change L.cokHom q n (katoK16ZTwo K M A htors n
    (((k16TermC (katoFullOpen K M) 2).map e).hom x) (part.symm (Sum.inl q))) = _
  rw [katoK16ZTwo_naturality]

theorem katoK16ETwoAdd_map_snd {m n : ℕ} (e : X m ⟶ X n) (x) (a : Act) :
    (katoK16ETwoAdd htors L n (((k16TermC (katoFullOpen K M) 2).map e).hom x)).2 a =
      QuotientAddGroup.map _ _ ((A.W (part.symm (Sum.inr a))).map e).hom
        (natTrans_range_le (A.φ (part.symm (Sum.inr a))) e)
        (katoK16ZTwo K M A htors m x (part.symm (Sum.inr a))) :=
  katoK16ZTwo_naturality K M A htors e x _

/-- **`eTwo`**: `H²(RΓ(Y, B_n)) ≃ₗ[Λ] (∀ q ∈ ι, coker cycConeN_{q,n}) × E²_n`. -/
def katoK16ETwo (n : ℕ) : ((katoK16LamTower K M hc).E n).Hc2 ≃ₗ[cycIwasawaRing]
    (∀ q, cokFam (cycConeN (b q) (Fr q) (σ q)) n) ×
      katoK16E2 (X := X) (act := act) (A := A) (part := part) n :=
  { katoK16ETwoAdd htors L n with
    map_smul' := fun l x => by
      change katoK16ETwoAdd htors L n (((k16TermC (katoFullOpen K M) 2).map
          (act n (seqRingLimProj cycTransition n l)).asHom).hom x) = _
      refine Prod.ext (funext fun q => ?_) (funext fun a => ?_)
      · exact (katoK16ETwoAdd_map_fst htors L _ x q).trans (L.cokHom_smul q n l _)
      · exact katoK16ETwoAdd_map_snd htors L _ x a }

/-- **Naturality of `eTwo` in `n`**, in the shape of `heTwo`. -/
theorem katoK16ETwo_trans (n : ℕ) (x) :
    katoK16ETwo hc htors L n ((katoK16LamTower K M hc).pHc2 n x) =
      prodTrans (A := fun n => ∀ q, cokFam (cycConeN (b q) (Fr q) (σ q)) n)
        (B := fun n => katoK16E2 (X := X) (act := act) (A := A) (part := part) n)
        (piTrans (P := fun q n => cokFam (cycConeN (b q) (Fr q) (σ q)) n)
          fun q => cokTrans (cycConeTrans (κι q)) (cycConeN (b q) (Fr q) (σ q))
            (cycConeN_isSeqHom (b q) (Fr q) (σ q))) (katoK16PE2 hc) n
        (katoK16ETwo hc htors L (n + 1) x) := by
  change katoK16ETwoAdd htors L n (((k16TermC (katoFullOpen K M) 2).map (τ n)).hom x) = _
  refine Prod.ext (funext fun q => ?_) (funext fun a => ?_)
  · exact (katoK16ETwoAdd_map_fst htors L _ x q).trans (L.cokHom_trans q n _)
  · exact katoK16ETwoAdd_map_snd htors L _ x a

/-- **The cone data from the glue.** `K16ConeData.ofEtaleCycWithActive` with `eOne`, `heOne`,
`eTwo`, `heTwo` built here; the remaining arguments are those of `ofEtaleCycWithActive` and the
hypotheses `hE1`, `hE2` (the active summands are killed by `2`). -/
def katoK16ConeDataOfGlue [∀ q, Module.Free ℤ_[2] (Wb q)] [∀ q, Module.Finite ℤ_[2] (Wb q)]
    [Fintype ι] [DecidableEq ι]
    (hL : FinitenessLiterature.{0}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (h2 : IsUnit (2 : R))
    (hφ : ∀ q, Function.Injective ((cycCone (Fr q) (σ q)).baseChange R))
    (hE1 : ∀ n (z : katoK16E1 (X := X) (act := act) (A := A) (part := part) n), 2 • z = 0)
    (hE2 : ∀ n (z : katoK16E2 (X := X) (act := act) (A := A) (part := part) n), 2 • z = 0) :
    K16ConeData R :=
  K16ConeData.ofEtaleCycWithActive K M hc hL hM hloc R h2 κι Wb b Fr σ hφ
    (fun n => katoK16E1 (X := X) (act := act) (A := A) (part := part) n) (katoK16PE1 hc) hE1
    (katoK16EOne hc htors L) (katoK16EOne_trans hc htors L)
    (fun n => katoK16E2 (X := X) (act := act) (A := A) (part := part) n) (katoK16PE2 hc) hE2
    (katoK16ETwo hc htors L) (katoK16ETwo_trans hc htors L)

end Linear

end ZInQ.Manuscript.RC.KatoSupport
