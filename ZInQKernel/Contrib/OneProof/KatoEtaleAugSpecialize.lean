import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNatural
import ZInQKernel.Contrib.OneProof.KatoEtaleK16Additive
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! # Specialization of Kato's natural global object at the trivial character

Setting of `KatoEtaleKatoObjects` / `KatoEtaleKatoNatural`: `U = Spec ℤ[1/(2M)]`,
`Y = Spec ℤ[1/2]`, `j : U ⟶ Y`, `K_n = ℚ(ζ_{2^{n+2}})`, `G_n = Gal(K_n/ℚ)`, a tower `A_m` of
discrete `Gal(ℚ̄/ℚ)`-modules with maps `t m : A_{m+1} ⟶ A_m`, `A_m` killed by `2^m`, and
`F̃_m = galoisSheaf A_m` on `U`. Kato's global object with the natural action is
`𝐇¹_nat = katoNAHMod M 1 t hA = lim_n lim_m H¹(Y_n, j_{n*} π_n^{-1} F̃_m)`, a module over
`Λ = fullIwasawaRing = lim_k ℤ/2^k[G_k]` (and over `KatoLam` through `katoFullEquiv`).

**The specialization map.** At level `(n, m)`, through the identification
`katoKOE : H¹(Y_n, j_{n*} π_n^{-1} F̃_m) ≅ H¹(Y, j_* galoisSheaf (A_m ⊗ ℤ[G_n]))`, apply the
augmentation `A_m ⊗ ℤ[G_n] → A_m`, `f ↦ ∑_x f x` (`galCoindSum`), and then the restriction
`H¹(Y, j_* F̃_m) → H¹(U, F̃_m)` (`katoK16GlobalNatQ ℚ M 1`, the first map of the K16 sequence):

  `katoSpLevel n m : H¹(Y_n, j_{n*} π_n^{-1} F̃_m) → H¹(U, F̃_m)`.

* These maps are compatible with corestriction (`katoSpLevel_tn`: the augmentation of
  `ℤ[G_{n+1}]` factors through the coefficient projection to `ℤ[G_n]`) and with the
  coefficient maps (`katoSpLevel_tm`), and they are invariant under the Galois action
  (`katoSpLevel_act`: the augmentation is invariant under translation).
* Hence a map of double limits `katoSpHom : 𝐇¹_nat ⟶ lim_n lim_m H¹(U, F̃_m)` which is
  `Λ`-linear, where `Λ` acts on `H¹(U, F̃_m)` through the augmentation
  `ε_m : Λ → ℤ/2^m[G_0] → ℤ/2^m`, `[γ] ↦ 1` (`katoSpPsi`). The target does not depend on `n`
  (the transitions in `n` are identities), and `katoSpDblEquiv` identifies it with
  `lim_m H¹(U, F̃_m)` (`katoSpLim`). `katoSpecialize` is the composite, with
  `katoSpecialize_apply`: its `m`-th component is `katoSpLevel 0 m` of the `(0, m)` component.
* **Augmentation ideal.** `katoSpAugIdeal ⊆ Λ` is the set of `l` with `ε_m(l) = 0` for all `m`
  (the trivial character `δ ↦ 1`, `t = 0`: every group element maps to `1`). It acts by zero on
  the target (`katoSpAugIdeal_smul`), so the map factors through
  `𝐇¹_nat ⧸ I·𝐇¹_nat ≅ (Λ ⧸ I) ⊗_Λ 𝐇¹_nat` (`katoSpecializeQuot`, `katoSpecializeTensor`), with
  `R = Λ ⧸ I` the residue ring at the augmentation ideal.
* **In Kato's coordinates** (`KatoLam = ℤ₂[Δ]⟦T⟧`, `katoFullEquiv : KatoLam ≃+* Λ`):
  `katoSpAug_katoFullEquiv`: `ε_m(katoFullEquiv f)` is the reduction mod `2^m` of the constant
  coefficient of `katoAug f` (`δ ↦ 1`, then `t = 0`); hence `mem_katoSpAugIdeal_iff`:
  `katoFullEquiv f ∈ I ↔ constantCoeff (katoAug f) = 0`. So `I` is the image of the kernel of
  `KatoLam → ℤ₂`, `δ ↦ 1`, `t ↦ 0`.

Here `H¹(U, -)` and `H¹(Y, j_* -)` are the derived-functor groups `katoK16HqU ℚ M 1`,
`katoK16HqY ℚ M 1` of the K16 development. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

universe u

/-! ## Abstract helpers: the augmentation and the trivial level action -/

section Aug

/-- The augmentation `ℤ/2^m[G] → ℤ/2^m`, `[γ] ↦ 1`. -/
def katoSpAug (m : ℕ) (G : Type) [Group G] : MonoidAlgebra (ZMod (2 ^ m)) G →+* ZMod (2 ^ m) :=
  (MonoidAlgebra.lift (ZMod (2 ^ m)) (ZMod (2 ^ m)) G 1).toRingHom

theorem katoSpAug_single (m : ℕ) {G : Type} [Group G] (γ : G) (r : ZMod (2 ^ m)) :
    katoSpAug m G (MonoidAlgebra.single γ r) = r := by
  rw [katoSpAug, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_single,
    MonoidHom.one_apply, smul_eq_mul, mul_one]

variable {X : Type u} [AddCommGroup X]

/-- The level action of the trivial group action is the scalar action of the augmentation. -/
theorem katoSpLevelAct_one (m : ℕ) {G : Type} [Group G] (hX : ∀ x : X, (2 ^ m : ℕ) • x = 0) :
    katoKOLevelAct m hX (1 : G →* AddMonoid.End X) = (katoKOScalar m hX).comp (katoSpAug m G) := by
  apply katoKO_ringHom_ext
  intro γ r
  refine DFunLike.ext _ _ fun x => ?_
  rw [katoKOLevelAct_single, RingHom.comp_apply, katoSpAug_single, katoKOScalar_apply]
  rfl

/-- The augmentation is invariant under inversion. -/
theorem katoSpAug_inv (n m : ℕ) (a : MonoidAlgebra (ZMod (2 ^ m)) (FullGroup n)) :
    katoSpAug m (FullGroup n) (katoNAInvNM n m a) = katoSpAug m (FullGroup n) a := by
  rw [← RingHom.comp_apply]
  congr 1
  apply katoKO_ringHom_ext
  intro γ r
  rw [RingHom.comp_apply, katoNAInvNM_single, katoSpAug_single, katoSpAug_single]

/-- The augmentation commutes with the group reduction `ℤ/2^m[G_{n+1}] → ℤ/2^m[G_n]`. -/
theorem katoSpAug_levelGroup (n m : ℕ) (a : MonoidAlgebra (ZMod (2 ^ m)) (FullGroup (n + 1))) :
    katoSpAug m (FullGroup n) (katoKOLevelGroup n m a) = katoSpAug m (FullGroup (n + 1)) a := by
  rw [← RingHom.comp_apply]
  congr 1
  apply katoKO_ringHom_ext
  intro γ r
  rw [RingHom.comp_apply, katoKOLevelGroup, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, katoSpAug_single, katoSpAug_single]

/-- The augmentation `ε_m(l)` of `l ∈ Λ` at the level `(n, m)` does not depend on `n`. -/
theorem katoSpAug_theta (n m : ℕ) (l : fullIwasawaRing) :
    katoSpAug m (FullGroup n) (katoKOTheta n m l) = katoSpAug m (FullGroup 0) (katoKOTheta 0 m l) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih, ← katoKOTheta_group n m l, katoSpAug_levelGroup]

end Aug

/-! ## The levels -/

section Levels

variable (M : ℕ) [NeZero M]
  {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (t : ∀ m, A (m + 1) ⟶ A m)
  (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- `galoisSheaf` is additive (local instance). -/
local instance katoSpSheaf_additive : (katoKOSheaf M).Additive := by
  have := (genericAdjunction (katoGTEtaQ M) katoGTOmega).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

/-- `H¹(U, -)` is additive (local instance). -/
local instance katoSpHqU_additive : (katoK16HqU ℚ M 1).Additive := katoK16HqU_additive ℚ M 1

variable (A) in
/-- The target level `H¹(U, F̃_m)`. -/
abbrev katoSpT (m : ℕ) : AddCommGrpCat.{0} :=
  (katoK16HqU ℚ M 1).obj ((katoKOSheaf M).obj (A m))

/-- The target transition `H¹(U, F̃_{m+1}) → H¹(U, F̃_m)`. -/
def katoSpTm (m : ℕ) : katoSpT M A (m + 1) →+ katoSpT M A m :=
  ((katoK16HqU ℚ M 1).map ((katoKOSheaf M).map (t m))).hom

include hA in
/-- The target levels are killed by `2^m`. -/
theorem katoSpT_torsion (m : ℕ) (y : katoSpT M A m) : (2 ^ m : ℕ) • y = 0 := by
  have h0 : (2 ^ m : ℕ) • 𝟙 (A m) = 0 := by
    ext x
    exact hA m x
  have h1 : (katoK16HqU ℚ M 1).map ((katoKOSheaf M).map ((2 ^ m : ℕ) • 𝟙 (A m))) = 0 := by
    rw [h0, Functor.map_zero, Functor.map_zero]
  rw [Functor.map_nsmul, Functor.map_nsmul, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id] at h1
  have h2 := congrArg (fun f => f.hom y) h1
  simpa using h2

/-- The sheaf-level map at level `n`: augmentation, then restriction to `U`. -/
def katoSpSheafMap (n m : ℕ) :
    katoKOOursLevel M 1 A n m ⟶ katoSpT M A m :=
  (katoK16HqY ℚ M 1).map ((katoKOSheaf M).map
      ((galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app (A m))) ≫
    (katoK16GlobalNatQ ℚ M 1).app ((katoKOSheaf M).obj (A m))

/-- **The specialization at level `(n, m)`**: `katoKOE`, the augmentation, the restriction. -/
def katoSpLevel (n m : ℕ) : katoKOLevel M 1 A n m →+ katoSpT M A m :=
  (katoSpSheafMap M n m).hom.comp (katoKOE M 1 A n m).toAddMonoidHom

theorem katoSpLevel_apply (n m : ℕ) (x : katoKOLevel M 1 A n m) :
    katoSpLevel M n m x = (katoSpSheafMap M n m).hom (katoKOE M 1 A n m x) :=
  rfl

/-- Decidable equality on `G_n` (local instance, the one used by `katoKOBProj`). -/
local instance katoSpDecEq (n : ℕ) : DecidableEq (katoTowG n) := Classical.decEq _

/-- The augmentation of `ℤ[G_{n+1}]` factors through the coefficient projection. -/
theorem katoSpProj_sum (n : ℕ) :
    katoKOBProj n ≫ galCoindSum (katoGBQ n) (katoGBQ_continuous n) =
      galCoindSum (katoGBQ (n + 1)) (katoGBQ_continuous (n + 1)) := by
  ext N f
  change (∑ᶠ γ, ∑ᶠ δ, if katoTowRes n δ = γ then f δ else 0) = ∑ᶠ δ, f δ
  have := Fintype.ofFinite (katoTowG n)
  have := Fintype.ofFinite (katoTowG (n + 1))
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun δ _ => ?_) (finsum_eq_sum_of_fintype _).symm
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The augmentation is invariant under translation, on the level. -/
theorem katoSpSheafMap_translate (n m : ℕ) (γ : FullGroup n) (y : katoKOOursLevel M 1 A n m) :
    (katoSpSheafMap M n m).hom (katoKOOursG M 1 A n m γ y) = (katoSpSheafMap M n m).hom y := by
  rw [katoKOOursG, katoKOGroupHom_apply, ← AddCommGrpCat.comp_apply, katoSpSheafMap,
    ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← NatTrans.comp_app,
    galCoindTensorTranslate_comp_sum]

include t hA in
/-- **Compatibility with corestriction.** -/
theorem katoSpLevel_tn (n m : ℕ) (x : katoKOLevel M 1 A (n + 1) m) :
    katoSpLevel M n m (katoKOTn M 1 A n m x) = katoSpLevel M (n + 1) m x := by
  rw [katoSpLevel_apply, katoSpLevel_apply]
  have h := (katoKOE_isHom M 1 t hA).fst n m x
  change katoKOOursTn M 1 A n m (katoKOE M 1 A (n + 1) m x) = katoKOE M 1 A n m _ at h
  rw [← h, katoKOOursTn, ← AddCommGrpCat.comp_apply, katoSpSheafMap, katoSpSheafMap,
    ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← NatTrans.comp_app, katoSpProj_sum]

include hA in
/-- **Compatibility with the coefficient maps.** -/
theorem katoSpLevel_tm (n m : ℕ) (x : katoKOLevel M 1 A n (m + 1)) :
    katoSpLevel M n m (katoKOTm M 1 A t n m x) = katoSpTm M t m (katoSpLevel M n (m + 1) x) := by
  rw [katoSpLevel_apply, katoSpLevel_apply]
  have h := (katoKOE_isHom M 1 t hA).snd n m x
  change katoKOOursTm M 1 A t n m (katoKOE M 1 A n (m + 1) x) = katoKOE M 1 A n m _ at h
  rw [← h, katoKOOursTm, katoSpTm, ← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply]
  congr 1
  rw [katoSpSheafMap, katoSpSheafMap, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    (galCoindSum (katoGBQ n) (katoGBQ_continuous n)).naturality, Category.assoc,
    ← (katoK16GlobalNatQ ℚ M 1).naturality, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  rfl

end Levels

/-! ## The double limits -/

section Dbl

variable (M : ℕ) [NeZero M]
  {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (t : ∀ m, A (m + 1) ⟶ A m)
  (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- The target as a double system: constant in `n`. -/
abbrev katoSpH (_n m : ℕ) : Type := katoSpT M A m

/-- The target transition in `n` (identity). -/
def katoSpTn' (n m : ℕ) : katoSpH M (A := A) (n + 1) m →+ katoSpH M (A := A) n m :=
  AddMonoidHom.id _

/-- The target transition in `m`. -/
def katoSpTm' (n m : ℕ) : katoSpH M (A := A) n (m + 1) →+ katoSpH M (A := A) n m :=
  katoSpTm M t m

/-- **The action of `Λ` on the target**, through the augmentation `ε_m : Λ → ℤ/2^m`. -/
def katoSpPsi : ∀ n m, fullIwasawaRing →+* AddMonoid.End (katoSpH M (A := A) n m) :=
  katoKOPsi (fun _ m => katoSpT_torsion M hA m) (fun _ _ => 1)

theorem katoSpPsi_apply (n m : ℕ) (l : fullIwasawaRing) (y : katoSpH M (A := A) n m) :
    katoSpPsi M hA n m l y =
      katoKOScalar m (katoSpT_torsion M hA m) (katoSpAug m (FullGroup 0) (katoKOTheta 0 m l)) y := by
  rw [katoSpPsi, katoKOPsi, RingHom.comp_apply, katoSpLevelAct_one, RingHom.comp_apply,
    katoSpAug_theta]

theorem katoSpPsi_inv (n m : ℕ) (l : fullIwasawaRing) :
    katoSpPsi M hA n m (katoNAInv l) = katoSpPsi M hA n m l := by
  refine DFunLike.ext _ _ fun y => ?_
  rw [katoSpPsi_apply, katoSpPsi_apply, katoNATheta_inv, katoSpAug_inv]

theorem katoSp_compat :
    KatoKOCompat (katoSpTn' M (A := A)) (katoSpTm' M t) (katoSpPsi M hA) :=
  katoKOPsi_compat _ _ _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- `lim_n lim_m H¹(U, F̃_m)` with the augmentation action. -/
abbrev katoSpTarget : ModuleCat.{0} fullIwasawaRing := katoKODblMod (katoSp_compat M t hA)

/-- The levelwise maps intertwine the transitions and the actions (natural action on the source,
augmentation on the target). -/
theorem katoSp_isHom :
    KatoKOIsHom (tn := katoKOTn M 1 A) (tm := katoKOTm M 1 A t) (ψ := katoNAKatoPsi M 1 hA)
      (tn' := katoSpTn' M (A := A)) (tm' := katoSpTm' M t) (ψ' := katoSpPsi M hA)
      (fun n m => katoSpLevel M n m) where
  fst n m x := (katoSpLevel_tn M t hA n m x).symm
  snd n m x := (katoSpLevel_tm M t hA n m x).symm
  act n m l x := by
    rw [katoNAKatoPsi_eq, ← katoSpPsi_inv M hA n m l, katoSpLevel_apply]
    have h := (katoKOE_isHom M 1 t hA).act n m (katoNAInv l) x
    change katoKOE M 1 A n m (katoKOKatoPsi M 1 hA n m (katoNAInv l) x) =
      katoKOOursPsi M 1 hA n m (katoNAInv l) (katoKOE M 1 A n m x) at h
    rw [h, katoKOOursPsi, katoSpPsi, katoKOPsi, katoKOPsi, RingHom.comp_apply, RingHom.comp_apply]
    exact katoKOLevelAct_compat m (katoKOOurs_torsion M 1 hA n m) (katoSpT_torsion M hA m)
      (katoKOOursG M 1 A n m) 1 (katoSpSheafMap M n m).hom (MonoidHom.id _) dvd_rfl
      (RingHom.id _)
      (fun γ r => by
        change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
        congr 1
        exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
          (Subsingleton.elim (RingHom.id _) _))
      (fun γ y => katoSpSheafMap_translate M n m γ y) _ _

/-- **The specialization map** `𝐇¹_nat ⟶ lim_n lim_m H¹(U, F̃_m)`, `Λ`-linear for the natural
action on the source and the augmentation action on the target. -/
def katoSpHom : katoNAHMod M 1 t hA ⟶ katoSpTarget M t hA :=
  katoKODblHom (katoNAKato_compat M 1 t hA) (katoSp_compat M t hA) _ (katoSp_isHom M t hA)

theorem katoSpHom_apply (x : katoNAHMod M 1 t hA) (n m : ℕ) :
    ((katoSpHom M t hA).hom x : katoKODbl (katoSpTn' M (A := A)) (katoSpTm' M t)).1 n m =
      katoSpLevel M n m ((x : katoKOH M 1 A t).1 n m) :=
  rfl

end Dbl

/-! ## The single limit and the augmentation ideal -/

section Lim

variable (M : ℕ) [NeZero M]
  {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (t : ∀ m, A (m + 1) ⟶ A m)
  (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- **`lim_m H¹(U, F̃_m)`**: the families compatible with the coefficient maps. -/
def katoSpLim : AddSubgroup (∀ m, katoSpT M A m) where
  carrier := {y | ∀ m, katoSpTm M t m (y (m + 1)) = y m}
  add_mem' {a b} ha hb m := by
    change katoSpTm M t m (a (m + 1) + b (m + 1)) = a m + b m
    rw [map_add, ha m, hb m]
  zero_mem' m := map_zero (katoSpTm M t m)
  neg_mem' {a} ha m := by
    change katoSpTm M t m (-a (m + 1)) = -a m
    rw [map_neg, ha m]

/-- The target double limit is the single limit (the transitions in `n` are identities). -/
def katoSpDblEquiv : katoKODbl (katoSpTn' M (A := A)) (katoSpTm' M t) ≃+ katoSpLim M t where
  toFun y := ⟨fun m => y.1 0 m, fun m => (y.2 0 m).2⟩
  invFun z := ⟨fun _ m => z.1 m, fun _ m => ⟨rfl, z.2 m⟩⟩
  left_inv y := by
    refine Subtype.ext (funext fun n => funext fun m => ?_)
    change y.1 0 m = y.1 n m
    induction n with
    | zero => rfl
    | succ n ih => rw [ih]; exact ((y.2 n m).1).symm
  right_inv z := rfl
  map_add' _ _ := rfl

/-- **The specialization** `𝐇¹_nat → lim_m H¹(U, F̃_m)` (additive form). -/
def katoSpecialize : katoNAHMod M 1 t hA →+ katoSpLim M t :=
  (katoSpDblEquiv M t).toAddMonoidHom.comp (katoSpHom M t hA).hom.toAddMonoidHom

theorem katoSpecialize_apply (x : katoNAHMod M 1 t hA) (m : ℕ) :
    (katoSpecialize M t hA x).1 m = katoSpLevel M 0 m ((x : katoKOH M 1 A t).1 0 m) :=
  rfl

/-- **The augmentation ideal** of `Λ`: the `l` with `ε_m(l) = 0` for every `m` (every group
element `[γ]` maps to `1`; this is the trivial character `δ ↦ 1`, `t = 0`). -/
def katoSpAugIdeal : Ideal fullIwasawaRing :=
  ⨅ m : ℕ, RingHom.ker ((katoSpAug m (FullGroup 0)).comp (katoKOTheta 0 m))

theorem mem_katoSpAugIdeal (l : fullIwasawaRing) :
    l ∈ katoSpAugIdeal ↔ ∀ m, katoSpAug m (FullGroup 0) (katoKOTheta 0 m l) = 0 := by
  simp only [katoSpAugIdeal, Ideal.mem_iInf, RingHom.mem_ker, RingHom.comp_apply]

/-- The augmentation ideal acts by zero on the target. -/
theorem katoSpAugIdeal_smul (l : fullIwasawaRing) (hl : l ∈ katoSpAugIdeal)
    (y : katoSpTarget M t hA) : l • y = 0 := by
  refine Subtype.ext (funext fun n => funext fun m => ?_)
  change katoSpPsi M hA n m l (y.1 n m) = 0
  rw [katoSpPsi_apply, (mem_katoSpAugIdeal l).mp hl m, map_zero]
  rfl

/-- `I · 𝐇¹_nat` lies in the kernel of the specialization. -/
theorem katoSpAugIdeal_smul_le_ker :
    katoSpAugIdeal • (⊤ : Submodule fullIwasawaRing (katoNAHMod M 1 t hA)) ≤
      LinearMap.ker (katoSpHom M t hA).hom := by
  rw [Submodule.smul_le]
  intro l hl x _
  rw [LinearMap.mem_ker, map_smul]
  exact katoSpAugIdeal_smul M t hA l hl _

/-- **The specialization through `𝐇¹_nat ⧸ I·𝐇¹_nat`**, `Λ`-linear. -/
def katoSpecializeQuot :
    (katoNAHMod M 1 t hA ⧸ katoSpAugIdeal • (⊤ : Submodule fullIwasawaRing (katoNAHMod M 1 t hA)))
      →ₗ[fullIwasawaRing] katoSpTarget M t hA :=
  Submodule.liftQ _ (katoSpHom M t hA).hom (katoSpAugIdeal_smul_le_ker M t hA)

/-- **The specialization through `R ⊗_Λ 𝐇¹_nat`**, `R = Λ ⧸ I` the residue ring at the
augmentation ideal. -/
def katoSpecializeTensor :
    (fullIwasawaRing ⧸ katoSpAugIdeal) ⊗[fullIwasawaRing] katoNAHMod M 1 t hA
      →ₗ[fullIwasawaRing] katoSpTarget M t hA :=
  (katoSpecializeQuot M t hA).comp
    (TensorProduct.quotTensorEquivQuotSMul (katoNAHMod M 1 t hA) katoSpAugIdeal).toLinearMap

theorem katoSpecializeTensor_tmul (x : katoNAHMod M 1 t hA) :
    katoSpecializeTensor M t hA (Ideal.Quotient.mk katoSpAugIdeal 1 ⊗ₜ x) = (katoSpHom M t hA).hom x := by
  rw [katoSpecializeTensor, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.quotTensorEquivQuotSMul_mk_tmul, katoSpecializeQuot, one_smul,
    Submodule.liftQ_apply]

end Lim

/-! ## The augmentation ideal in Kato's coordinates: `δ ↦ 1`, `t = 0` -/

section KatoLam

open ZInQ.Manuscript.RC.K16Shapiro

/-- Along `ℤ/2^m[G_m] → ℤ/2^m[G_0]` the augmentation is the augmentation. -/
theorem katoSpAug_red (m : ℕ) (a : fullLevel m) :
    katoSpAug m (FullGroup 0) (katoKORed m 0 m (Nat.zero_le m) le_rfl a) =
      katoSpAug m (FullGroup m) a := by
  rw [← RingHom.comp_apply]
  congr 1
  apply katoKO_ringHom_ext
  intro u r
  rw [RingHom.comp_apply, katoKORed_single, katoSpAug_single, katoSpAug_single]
  exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r) (Subsingleton.elim _ (RingHom.id _))

/-- The augmentation kills `t_m = [5] - 1`. -/
theorem katoSpAug_fullT (m : ℕ) : katoSpAug m (FullGroup m) (fullT m) = 0 := by
  have h := congrArg (katoSpAug m (FullGroup m)) (one_add_fullT m)
  rw [map_add, map_one, MonoidAlgebra.of_apply, katoSpAug_single] at h
  linear_combination h

/-- On coefficients, the augmentation is `δ ↦ 1` followed by reduction mod `2^m`. -/
theorem katoSpAug_fullCoeffMap (m : ℕ) :
    (katoSpAug m (FullGroup m)).comp (fullCoeffMap m) =
      (PadicInt.toZModPow m).comp deltaAug.toRingHom := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, fullCoeffMap_single, katoSpAug_single,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, deltaAug_single]
  · intro d
    rw [RingHom.comp_apply, RingHom.comp_apply, fullCoeffMap_single, katoSpAug_single,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, deltaAug_single]

/-- Evaluation at `0` is the constant coefficient. -/
theorem katoSpEvalNil_zero {R S : Type*} [CommRing R] [CommRing S] (c : R →+* S) (N : ℕ)
    (ht : (0 : S) ^ N = 0) (f : PowerSeries R) :
    iwasawaEvalNil c 0 N ht f = c (PowerSeries.constantCoeff f) := by
  rw [iwasawaEvalNil_apply, iwasawaTruncEval, Polynomial.eval₂_at_zero, PowerSeries.coeff_trunc]
  split_ifs with h
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · omega

/-- **The augmentation in Kato's coordinates.** For `f ∈ KatoLam = ℤ₂[Δ]⟦T⟧`, the augmentation
`ε_m` of `katoFullEquiv f` is the reduction mod `2^m` of the constant coefficient of `katoAug f`
(`δ ↦ 1`, then `t = 0`). -/
theorem katoSpAug_katoFullEquiv (m : ℕ) (f : KatoLam) :
    katoSpAug m (FullGroup 0) (katoKOTheta 0 m (katoFullEquiv f)) =
      PadicInt.toZModPow m (PowerSeries.constantCoeff (katoAug f)) := by
  rw [katoKOTheta_eq 0 m m (Nat.zero_le m) le_rfl, katoSpAug_red]
  change katoSpAug m (FullGroup m) (fullLevelMap m f) = _
  rw [fullLevelMap, fullEvalNil_hom, katoSpAug_fullCoeffMap,
    fullEvalNil_congr _ (zero_pow one_ne_zero) rfl (katoSpAug_fullT m) f, katoSpEvalNil_zero,
    katoAug, RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]

/-- **The augmentation ideal is `δ ↦ 1`, `t = 0`**: `katoFullEquiv f ∈ I` iff the constant
coefficient of `katoAug f` vanishes. -/
theorem mem_katoSpAugIdeal_iff (f : KatoLam) :
    katoFullEquiv f ∈ katoSpAugIdeal ↔ PowerSeries.constantCoeff (katoAug f) = 0 := by
  rw [mem_katoSpAugIdeal]
  simp only [katoSpAug_katoFullEquiv]
  constructor
  · intro h
    exact PadicInt.ext_of_toZModPow.mp fun n => by rw [h n, map_zero]
  · intro h m
    rw [h, map_zero]

end KatoLam

end ZInQ.Manuscript.RC.KatoSupport
