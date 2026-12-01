import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Loc
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalH2loc

/-! # The `Γ`-forms with the natural action and the local restriction on them

* `katoR1PlusEquiv`: for `Λ`-linear `p : H → G`, `s : G → H` with `p s = 2`, `s p = 1 + δ`, and a
  `Λ`-algebra `R` with `2 ∈ Rˣ`, `δ ↦ 1`: `R ⊗_Λ H ≃ₗ[R] R ⊗_Λ G`, `r ⊗ x ↦ r ⊗ p x`.
* `katoR1GamMod`: the `Γ`-coefficient form `lim_n lim_m H^q(Y, j_* (A_m ⊗ ℤ[Γ_n])~)` with the
  natural action (`katoKOGamPsi` after `ι = katoNAInv`); `katoR1P`, `katoR1S`: `p₊`, `s₊` between the
  natural global module `katoNAHMod` and `katoR1GamMod`, with `p₊ s₊ = 2` (`katoR1_sp`) and
  `s₊ p₊ = 1 + δ` (`katoR1_ps`).
* `katoR1LocGamT`: the coefficient-form local restriction for `Γ_n` on `H^q`;
  `katoR1_locResNat_gam`: it is `katoGPLocResNat` after the generic-point comparison;
  `katoR1LocG`: the induced `Λ`-linear map `katoR1GamMod ⟶ katoKLGamMod`; `katoR1LocG_P`:
  `katoR1LocG ∘ p₊ = p₊ ∘ katoR1LocGen`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

universe u

section Plus

variable {Λ : Type u} [CommRing Λ] (R : Type u) [CommRing R] [Algebra Λ R]
  {H G : Type u} [AddCommGroup H] [Module Λ H] [AddCommGroup G] [Module Λ G]
  (P : H →ₗ[Λ] G) (S : G →ₗ[Λ] H) (δ : Λ) (h2 : IsUnit (2 : R))
  (hδ : algebraMap Λ R δ = 1) (hsp : ∀ y, P (S y) = (2 : ℕ) • y)
  (hps : ∀ x, S (P x) = x + δ • x)

include hδ in
theorem katoR1_tmul_delta (r : R) (x : H) : r ⊗ₜ[Λ] (δ • x) = r ⊗ₜ[Λ] x := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, hδ, one_mul]

/-- **The `e₊ = 𝟙` comparison**: `R ⊗_Λ H ≃ₗ[R] R ⊗_Λ G`, `r ⊗ x ↦ r ⊗ p x`, inverse
`r ⊗ y ↦ r/2 ⊗ s y`, when `p s = 2`, `s p = 1 + δ`, `2 ∈ Rˣ` and `δ ↦ 1`. -/
def katoR1PlusEquiv : R ⊗[Λ] H ≃ₗ[R] R ⊗[Λ] G :=
  LinearEquiv.ofLinearMap (P.baseChange R) (((h2.unit⁻¹ : Rˣ) : R) • S.baseChange R)
    (LinearMap.ext fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul r y =>
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
          LinearMap.map_smul, hsp, LinearMap.id_apply]
        rw [TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_ofNat,
          IsUnit.val_inv_mul, one_smul]
      | add a b ha hb => rw [map_add, ha, hb, map_add])
    (LinearMap.ext fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul r x =>
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
          hps, LinearMap.id_apply]
        rw [TensorProduct.tmul_add, katoR1_tmul_delta R δ hδ, ← two_smul R,
          smul_smul, IsUnit.val_inv_mul, one_smul]
      | add a b ha hb => rw [map_add, ha, hb, map_add])

theorem katoR1PlusEquiv_tmul (r : R) (x : H) :
    katoR1PlusEquiv R P S δ h2 hδ hsp hps (r ⊗ₜ x) = r ⊗ₜ P x :=
  rfl

end Plus

section GamNat

variable (M : ℕ) [NeZero M] (q : ℕ) {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
  (t : ∀ m, A (m + 1) ⟶ A m) (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- The natural `Λ`-action on the `Γ`-levels: `katoKOGamPsi` after `ι`. -/
def katoR1GamPsi (n m : ℕ) : fullIwasawaRing →+* AddMonoid.End (katoKOGamLevel M q A n m) :=
  (katoKOGamPsi M q hA n m).comp katoNAInv

theorem katoR1Gam_compat :
    KatoKOCompat (katoKOGamTn M q A) (katoKOGamTm M q A t) (katoR1GamPsi M q hA) :=
  ⟨fun n m l x => (katoKOGam_compat M q t hA).1 n m (katoNAInv l) x,
   fun n m l x => (katoKOGam_compat M q t hA).2 n m (katoNAInv l) x⟩

/-- **The `Γ`-coefficient form with the natural action**. -/
def katoR1GamMod : ModuleCat.{0} fullIwasawaRing := katoKODblMod (katoR1Gam_compat M q t hA)

/-- The identity of carriers `katoR1GamMod ≃ (restrictScalars ι).obj katoKOGamMod`. -/
def katoR1GamEquiv :
    katoR1GamMod M q t hA ≃ₗ[fullIwasawaRing]
      (ModuleCat.restrictScalars katoNAInv).obj (katoKOGamMod M q t hA) where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `p₊` from the natural global module to the natural `Γ`-form. -/
def katoR1P : katoNAHMod M q t hA →ₗ[fullIwasawaRing] katoR1GamMod M q t hA :=
  (katoR1GamEquiv M q t hA).symm.toLinearMap ∘ₗ
    ((ModuleCat.restrictScalars katoNAInv).map (katoKOPKato M q t hA)).hom ∘ₗ
      (katoNAHModEquiv M q t hA).toLinearMap

/-- `s₊` from the natural `Γ`-form to the natural global module. -/
def katoR1S : katoR1GamMod M q t hA →ₗ[fullIwasawaRing] katoNAHMod M q t hA :=
  (katoNAHModEquiv M q t hA).symm.toLinearMap ∘ₗ
    ((ModuleCat.restrictScalars katoNAInv).map (katoKOSKato M q t hA)).hom ∘ₗ
      (katoR1GamEquiv M q t hA).toLinearMap

theorem katoR1PS_apply (y : katoR1GamMod M q t hA) :
    katoR1GamEquiv M q t hA (katoR1P M q t hA (katoR1S M q t hA y)) =
      (katoKOPKato M q t hA).hom ((katoKOSKato M q t hA).hom (katoR1GamEquiv M q t hA y)) :=
  rfl

theorem katoR1SP_apply (x : katoNAHMod M q t hA) :
    katoNAHModEquiv M q t hA (katoR1S M q t hA (katoR1P M q t hA x)) =
      (katoKOSKato M q t hA).hom ((katoKOPKato M q t hA).hom (katoNAHModEquiv M q t hA x)) :=
  rfl

/-- `ι` fixes `δ = [-1]`. -/
theorem katoR1_inv_fullSign : katoNAInv fullSign = fullSign :=
  Subtype.ext (funext fun k => by
    rw [katoNAInv_apply_coe]
    change katoNAInvLevel k (MonoidAlgebra.of (ZMod (2 ^ k)) (FullGroup k) (-1)) =
      MonoidAlgebra.of (ZMod (2 ^ k)) (FullGroup k) (-1)
    rw [MonoidAlgebra.of_apply, katoNAInvLevel_single, inv_neg_one])

/-- `p₊ s₊ = 2`. -/
theorem katoR1_sp (y : katoR1GamMod M q t hA) :
    katoR1P M q t hA (katoR1S M q t hA y) = (2 : ℕ) • y := by
  apply (katoR1GamEquiv M q t hA).injective
  have h := congrArg (fun f => f.hom (katoR1GamEquiv M q t hA y)) (katoKO_rel_kato M q t hA).sp
  simp only [ModuleCat.hom_comp, ModuleCat.hom_nsmul, ModuleCat.hom_id] at h
  rw [katoR1PS_apply, map_nsmul]
  exact h

/-- `s₊ p₊ = 1 + δ` for the natural action. -/
theorem katoR1_ps (x : katoNAHMod M q t hA) :
    katoR1S M q t hA (katoR1P M q t hA x) = x + fullSign • x := by
  apply (katoNAHModEquiv M q t hA).injective
  have h := congrArg (fun f => f.hom (katoNAHModEquiv M q t hA x)) (katoKO_rel_kato M q t hA).ps
  rw [katoKODKato_eq_smul] at h
  simp only [ModuleCat.hom_comp, ModuleCat.hom_add, ModuleCat.hom_smul, ModuleCat.hom_id] at h
  rw [katoR1SP_apply, map_add, map_smul, ModuleCat.restrictScalars.smul_def, katoR1_inv_fullSign]
  exact h

end GamNat

section LocGam

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoDCTop katoDCDiscrete

variable (M : ℕ) [NeZero M] (q : ℕ)

/-- **The coefficient-form local restriction for `Γ_n`** on `H^q`:
`H^q(Y, j_* (N ⊗ ℤ[Γ_n])~) ⟶ H^q(Spec ℚ₂, ((Res_ι N) ⊗ ℤ[Γ_n])~)`. -/
def katoR1LocGamT (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoK16HqY ℚ M q).obj ((katoKOSheaf M).obj
        ((galCoindTensor (katoKOQGam n) (katoKOQGam_continuous n)).obj N)) ⟶
      (katoKLHq q).obj ((galCoindTensor (katoKLQGam n) (katoKLQGam_continuous n)).obj
        (katoLCResDecomp.obj N)) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
    (DerivedCategory.Plus.ι.map (katoGPLocResOf M (katoKLQGam n) (katoKLQGam_continuous n)
      (katoKOQGam n) (katoKOQGam_continuous n) (katoKL_hab n) N))

theorem katoR1LocGamT_proj (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoR1LocGamT M q (n + 1) N ≫ (katoKLHq q).map ((katoKLProjGam n).app (katoLCResDecomp.obj N)) =
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOProjGam n).app N)) ≫
        katoR1LocGamT M q n N :=
  katoR1LocT_of_derived M q _ _ _ _
    (katoGPLocResOf_comm M _ _ _ _ _ _ _ _ _ _ (katoKOProjGam n) (katoKLProjGam n) N
      (by ext f; funext y; rfl))

theorem katoR1LocGamT_translate (n : ℕ) (c : CycGroup n)
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoR1LocGamT M q n N ≫ (katoKLHq q).map
        ((galCoindTensorTranslate (katoKLQGam n) (katoKLQGam_continuous n) c).app
          (katoLCResDecomp.obj N)) =
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
          ((galCoindTensorTranslate (katoKOQGam n) (katoKOQGam_continuous n) c).app N)) ≫
        katoR1LocGamT M q n N :=
  katoR1LocT_of_derived M q _ _ _ _
    (katoGPLocResOf_comm M _ _ _ _ _ _ _ _ _ _
      (galCoindTensorTranslate (katoKOQGam n) (katoKOQGam_continuous n) c)
      (galCoindTensorTranslate (katoKLQGam n) (katoKLQGam_continuous n) c) N
      (by ext f; funext y; rfl))

theorem katoR1LocGamT_naturality (n : ℕ) {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (a : N ⟶ N') :
    katoR1LocGamT M q n N ≫ (katoKLHq q).map
        ((galCoindTensor (katoKLQGam n) (katoKLQGam_continuous n)).map (katoLCResDecomp.map a)) =
      (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
          ((galCoindTensor (katoKOQGam n) (katoKOQGam_continuous n)).map a)) ≫
        katoR1LocGamT M q n N' := by
  refine katoR1LocT_of_derived M q _ _ _ _ ?_
  have h1 := katoGPLocRes_naturality M
    ((galCoindTensor (katoKOQGam n) (katoKOQGam_continuous n)).map a)
  have h2 := congrArg katoLCCoeffFun.map
    (((katoLCResTensorIsoOf (katoKLQGam n) (katoKLQGam_continuous n) (katoKOQGam n)
      (katoKOQGam_continuous n) (katoKL_hab n)).inv.naturality a))
  rw [Functor.map_comp, Functor.map_comp] at h2
  change _ ≫ katoGPLocRes M _ ≫ katoLCCoeffFun.map ((katoLCResTensorIsoOf (katoKLQGam n)
      (katoKLQGam_continuous n) (katoKOQGam n) (katoKOQGam_continuous n) (katoKL_hab n)).inv.app N') =
    (katoGPLocRes M _ ≫ katoLCCoeffFun.map ((katoLCResTensorIsoOf (katoKLQGam n)
      (katoKLQGam_continuous n) (katoKOQGam n) (katoKOQGam_continuous n) (katoKL_hab n)).inv.app N)) ≫ _
  rw [reassoc_of% h1, Category.assoc]
  exact congrArg (fun φ => katoGPLocRes M _ ≫ φ) h2

/-- **`p₊` and the coefficient-form local restrictions.** -/
theorem katoR1LocGamT_p (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoR1LocT M q n N ≫ (katoKLHq q).map
        ((deltaCModProj (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app
          (katoLCResDecomp.obj N)) =
      (katoK16HqY ℚ M q).map (katoDCp n M N) ≫ katoR1LocGamT M q n N :=
  katoR1LocT_of_derived M q _ _ _ _ (katoGPLocResT_proj M n N)

/-- The coefficient-form local restriction on `H^q`, with the comparison written as `(e.app N).inv`
(a regular definition; `katoR1LocGamT_eq` identifies it with `katoR1LocGamT`). -/
def katoR1LocResH {Γ' : Type} [Group Γ'] [TopologicalSpace Γ'] [DiscreteTopology Γ'] [Finite Γ']
    (a : (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) →* Γ') (ha : Continuous a)
    (b : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Γ') (hb : Continuous b)
    (hab : ∀ σ, b (katoLCIota σ) = a σ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoK16HqY ℚ M q).obj ((katoKOSheaf M).obj ((galCoindTensor b hb).obj N)) ⟶
      (katoKLHq q).obj ((galCoindTensor a ha).obj (katoLCResDecomp.obj N)) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
    (DerivedCategory.Plus.ι.map (katoGPLocRes M ((galCoindTensor b hb).obj N) ≫
      katoLCCoeffFun.map ((katoLCResTensorIsoOf a ha b hb hab).app N).inv))

theorem katoR1LocGamT_eq (k : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoR1LocGamT M q k N = katoR1LocResH M q (katoKLQGam k) (katoKLQGam_continuous k)
      (katoKOQGam k) (katoKOQGam_continuous k) (katoKL_hab k) N :=
  congrArg (fun t => (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
    (DerivedCategory.Plus.ι.map t))
    (congrArg (fun u => katoGPLocRes M ((galCoindTensor (katoKOQGam k) (katoKOQGam_continuous k)).obj N) ≫
      katoLCCoeffFun.map u) (Iso.app_inv _ _).symm)

/-- `H^q` of a composite with a coefficient map. -/
theorem katoR1_comp_coeff {X Y : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    {Z : DerivedCategory.Plus AddCommGrpCat.{0}} (a : Z ⟶ katoLCCoeffFun.obj X) (f : X ⟶ Y) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map (DerivedCategory.Plus.ι.map a) ≫
        (katoKLHq q).map f =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
        (DerivedCategory.Plus.ι.map (a ≫ katoLCCoeffFun.map f)) :=
  ((congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
    (DerivedCategory.Plus.ι.map_comp _ _)).trans
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map_comp _ _)).symm

/-- **The local restriction of `H^q(Y, j_* -)` on the `Γ`-levels** is the coefficient-form
local restriction for `Γ_k`, after the generic-point comparison `katoGPLocTermIso`. -/
theorem katoR1_locResNat_gam (k : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoGPLocResNat M (q : ℤ)).app ((katoKOSheaf M).obj
        ((galCoindTensor (katoKOQGam k) (katoKOQGam_continuous k)).obj N)) ≫
      (katoGPLocTermIso M (q : ℤ)).hom.app
        ((galCoindTensor (katoKOQGam k) (katoKOQGam_continuous k)).obj N) ≫
        (katoKLHq q).map ((katoLCResTensorIsoOf (katoKLQGam k) (katoKLQGam_continuous k)
          (katoKOQGam k) (katoKOQGam_continuous k) (katoKL_hab k)).inv.app N) =
      katoR1LocGamT M q k N := by
  rw [← Category.assoc, katoGPLocResNat_galois]
  exact ((congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
    (DerivedCategory.Plus.ι.map_comp _ _)).trans
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map_comp _ _)).symm

variable {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
  (t : ∀ m, A (m + 1) ⟶ A m) (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- The `Γ`-level maps. -/
def katoR1LocGamLevel (n m : ℕ) :
    katoKOGamLevel M q A n m →+ katoKLGamLevel q (katoR1B A) n m :=
  (katoR1LocGamT M q n (A m)).hom

/-- The `Γ`-level maps commute with the transitions and the natural actions. -/
theorem katoR1LocGamLevel_isHom :
    KatoKOIsHom (tn := katoKOGamTn M q A) (tm := katoKOGamTm M q A t) (ψ := katoR1GamPsi M q hA)
      (tn' := katoKLGamTn q (katoR1B A)) (tm' := katoKLGamTm q (katoR1B A) (katoR1u A t))
      (ψ' := katoKLGamPsi q (katoR1B_tors hA)) (katoR1LocGamLevel M q (A := A)) where
  fst n m x := by
    have h := congrArg (fun φ => φ.hom x) (katoR1LocGamT_proj M q n (A m))
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
    exact h
  snd n m x := by
    have h := congrArg (fun φ => φ.hom x) (katoR1LocGamT_naturality M q n (t m))
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
    exact h
  act n m l x := by
    have e : katoR1GamPsi M q hA n m l x = katoKOLevelAct m (katoKOGam_torsion M q hA n m)
        ((katoKOGamG M q A n m).comp invMonoidHom) (katoKOTheta n m l) x := by
      rw [katoNALevelAct_inv]
      change katoKOLevelAct m (katoKOGam_torsion M q hA n m) (katoKOGamG M q A n m)
          (katoKOTheta n m (katoNAInv l)) x = _
      rw [katoNATheta_inv]
      rfl
    rw [e]
    refine katoKOLevelAct_compat m (katoKOGam_torsion M q hA n m)
      (katoKLGam_torsion q (katoR1B_tors hA) n m) ((katoKOGamG M q A n m).comp invMonoidHom)
      (katoKLGamG q (katoR1B A) n m) (katoR1LocGamLevel M q n m) (MonoidHom.id _) dvd_rfl
      (RingHom.id _) (fun γ r => ?_) (fun γ y => ?_) _ x
    · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
      congr 1
      exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
        (Subsingleton.elim (RingHom.id _) _)
    · have h := congrArg (fun φ => φ.hom y)
        (katoR1LocGamT_translate M q n (cycProjHom n γ)⁻¹ (A m))
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
      change katoR1LocGamLevel M q n m (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
          ((galCoindTensorTranslate (katoKOQGam n) (katoKOQGam_continuous n)
            (cycProjHom n γ⁻¹)).app (A m)))).hom y) =
        ((katoKLHq q).map ((galCoindTensorTranslate (katoKLQGam n) (katoKLQGam_continuous n)
          (cycProjHom n γ)⁻¹).app (katoR1B A m))).hom (katoR1LocGamLevel M q n m y)
      rw [map_inv]
      exact h.symm

/-- **The local restriction on the `Γ`-forms**, `Λ`-linear for the natural actions. -/
def katoR1LocG :
    katoR1GamMod M q t hA →ₗ[fullIwasawaRing] katoKLGamMod q (katoR1u A t) (katoR1B_tors hA) :=
  katoKODblLin (katoR1Gam_compat M q t hA) (katoKLGam_compat q (katoR1u A t) (katoR1B_tors hA))
    (katoR1LocGamLevel M q) (katoR1LocGamLevel_isHom M q t hA)

/-- **`p₊` commutes with the localisation maps**: `p₊ ∘ katoR1LocGen = katoR1LocG ∘ p₊`. -/
theorem katoR1LocG_P (x : katoNAHMod M q t hA) :
    katoR1LocG M q t hA (katoR1P M q t hA x) =
      (katoKLPKato q (katoR1u A t) (katoR1B_tors hA)).hom (katoR1LocGen M q t hA x) := by
  refine Subtype.ext (funext fun n => funext fun m => ?_)
  have h := congrArg (fun φ => φ.hom ((katoKOPsiIso M q n (A m)).hom
    ((x : katoKOH M q A t).1 n m))) (katoR1LocGamT_p M q n (A m))
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
  change katoR1LocGamLevel M q n m (((katoK16HqY ℚ M q).map (katoDCp n M (A m))).hom
      ((katoKOPsiIso M q n (A m)).hom ((x : katoKOH M q A t).1 n m))) =
    ((katoKLHq q).map ((deltaCModProj (katoLCQ2 n) (deltaCPi n) (katoLCQ2_continuous n)).app
      (katoR1B A m))).hom ((katoKLPsiIso q n (katoR1B A m)).hom
        ((katoKLPsiIso q n (katoR1B A m)).inv ((katoR1LocT M q n (A m))
          ((katoKOPsiIso M q n (A m)).hom ((x : katoKOH M q A t).1 n m)))))
  rw [Iso.inv_hom_id_apply]
  exact h.symm

end LocGam

end ZInQ.Manuscript.RC.KatoSupport
