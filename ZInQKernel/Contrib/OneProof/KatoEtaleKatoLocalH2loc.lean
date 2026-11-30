import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalPlus
import ZInQKernel.Contrib.OneProof.KatoEtaleGenericPointAt2Lim

/-! # `H2loc` in Kato's terms

For the glue's coefficient system `A_m = concA E χ hχ m` (`T/2ᵐ(χ)`, `katoKLA`), restricted along
the decomposition map `ι = katoLCIota` (`B_m = Res_ι A_m`, `katoKLB`):

* `katoKLHlocKato q = 𝐇^q_loc,Kato = lim_n lim_m H^q(Spec L'_n, B_m~)`, a `fullIwasawaRing`-module
  through the natural action (`katoKLHMod`).
* `katoKLTgtIso k`: the `k`-th level `H^q(Spec ℚ₂, g^* j_* galoisSheaf (A_k ⊗ ℤ[Γ_k]))` of the local
  limit `katoGPLocLimTarget` is the diagonal `Γ`-level `H^q(Spec ℚ₂, (B_k ⊗ ℤ[Γ_k])~)`
  (`katoGPLocTermIso`, then `Res_ι (A ⊗ ℤ[Γ_k]) = B ⊗ ℤ[Γ_k]`); it carries the glue's transitions to
  the diagonal steps (`katoKLTgtIso_trans_hom`) and the glue's action of `fullProj l` to the natural
  action of `l ∈ Λ` (`katoKLTgtIso_smul`; both `[γ]` act by translation by `γ⁻¹`, so the comparison is
  linear).
* `katoKLGamEquivLam q`: `lim_n lim_m H^q(Spec ℚ₂, (B_m ⊗ ℤ[Γ_n])~) ≃ₗ[Λ] katoGPLocLimTarget q`,
  `Λ` acting on the target through `fullProj` (`katoKLTgtModule`).
* **(L2)** `katoKLH2locEquivKato q R h2 : R ⊗[cycIwasawaRing] katoGPLocLimTarget q ≃ₗ[R]
  R ⊗[fullIwasawaRing] 𝐇^q_loc,Kato` for a `cycIwasawaRing`-algebra `R` with `2 ∈ Rˣ`, `R` a
  `Λ`-algebra through `fullProj` (`katoKLAlgOfCyc`, untwisted); `e₊ = 𝟙` there
  (`katoKLEPlusMap_eq_id_cyc`). `q = 2`: `katoKLH2locEquivKatoTwo`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16Finiteness
  ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoDCTop katoDCDiscrete katoKOBC_additive

section Conj

/-- Conjugation by an additive equivalence, as a ring map of endomorphism rings. -/
def katoKLConjRing {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (e : X ≃+ Y) :
    AddMonoid.End Y →+* AddMonoid.End X where
  toFun f := e.symm.toAddMonoidHom.comp (f.comp e.toAddMonoidHom)
  map_one' := DFunLike.ext _ _ fun x => e.symm_apply_apply x
  map_mul' f g := DFunLike.ext _ _ fun x => by
    change e.symm (f (g (e x))) = e.symm (f (e (e.symm (g (e x)))))
    rw [e.apply_symm_apply]
  map_zero' := DFunLike.ext _ _ fun x => by
    change e.symm 0 = 0
    exact map_zero _
  map_add' f g := DFunLike.ext _ _ fun x => by
    change e.symm (f (e x) + g (e x)) = e.symm (f (e x)) + e.symm (g (e x))
    exact map_add _ _ _

theorem katoKLConjRing_apply {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (e : X ≃+ Y)
    (f : AddMonoid.End Y) (x : X) : katoKLConjRing e f x = e.symm (f (e x)) :=
  rfl

end Conj

section Coefficients

variable (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- The glue's coefficients `A_m = concA E χ hχ m` as discrete `Gal(ℚ̄/ℚ)`-modules. -/
abbrev katoKLA (m : ℕ) : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) := concA E χ hχ m

/-- The glue's transitions `A_{m+1} ⟶ A_m`. -/
abbrev katoKLτA (m : ℕ) : katoKLA E χ hχ (m + 1) ⟶ katoKLA E χ hχ m := concτA E χ hχ m

/-- `B_m = Res_ι A_m`, the glue's coefficients restricted to the decomposition group at `2`. -/
abbrev katoKLB (m : ℕ) : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :=
  katoLCResDecomp.obj (katoKLA E χ hχ m)

/-- The transitions `Res_ι A_{m+1} ⟶ Res_ι A_m`. -/
abbrev katoKLu (m : ℕ) : katoKLB E χ hχ (m + 1) ⟶ katoKLB E χ hχ m :=
  katoLCResDecomp.map (katoKLτA E χ hχ m)

theorem katoKLB_tors (m : ℕ) (x : (katoKLB E χ hχ m).obj.V) : (2 ^ m : ℕ) • x = 0 :=
  katoGL_concA_tors E χ hχ m x

/-- **Kato's local object** `𝐇^q_loc,Kato = lim_n lim_m H^q(Spec L'_n, (Res_ι A_m)~)` for the
glue's coefficients, a `fullIwasawaRing`-module through the natural action. -/
abbrev katoKLHlocKato (q : ℕ) : ModuleCat.{0} fullIwasawaRing :=
  katoKLHMod q (katoKLu E χ hχ) (katoKLB_tors E χ hχ)

end Coefficients

section Target

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (q : ℕ)

theorem katoKL_hab (k : ℕ) (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    katoGLq k (katoLCIota σ) = katoKLQGam k σ := by
  change deltaCPi k (katoGBQ k (katoLCIota σ)) = deltaCPi k (katoLCQ2 k σ)
  rw [katoLCQ2_eq_comp]

/-- `Res_ι (N ⊗ ℤ[Γ_k]) = (Res_ι N) ⊗ ℤ[Γ_k]`. -/
abbrev katoKLResGam (k : ℕ) :=
  katoLCResTensorIsoOf (katoKLQGam k) (katoKLQGam_continuous k) (katoGLq k) (katoGLq_continuous k)
    (katoKL_hab k)

/-- The coefficient functor of `katoGPLocTermIso` is `katoKLHq q ∘ Res_ι`. -/
theorem katoKL_coeff_map {X Y : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (f : X ⟶ Y) :
    (katoLCResDecomp ⋙ katoLCCoeffFun ⋙ DerivedCategory.Plus.ι ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map f =
      (katoKLHq q).map (katoLCResDecomp.map f) :=
  rfl

/-- **The levels of the local limit**: `H^q(Spec ℚ₂, g^* j_* galoisSheaf (A_k ⊗ ℤ[Γ_k])) ≅
H^q(Spec ℚ₂, ((Res_ι A_k) ⊗ ℤ[Γ_k])~)`. -/
def katoKLTgtIso (k : ℕ) :
    (katoGPLocTerm M (q : ℤ)).obj (katoGLX M E χ hχ k) ≅ katoKLGamLevel q (katoKLB E χ hχ) k k :=
  (katoGPLocTermIso M (q : ℤ)).app ((katoGLCoind k).obj (katoKLA E χ hχ k)) ≪≫
    (katoKLHq q).mapIso ((katoKLResGam k).app (katoKLA E χ hχ k)).symm

/-- The level isomorphisms as additive equivalences. -/
def katoKLTgtE (k : ℕ) :
    (katoGPLocTerm M (q : ℤ)).obj (katoGLX M E χ hχ k) ≃+ katoKLGamLevel q (katoKLB E χ hχ) k k :=
  (katoKLTgtIso M E χ hχ q k).addCommGroupIsoToAddEquiv

theorem katoKLTgtE_apply (k : ℕ) (z : (katoGPLocTerm M (q : ℤ)).obj (katoGLX M E χ hχ k)) :
    katoKLTgtE M E χ hχ q k z = (katoKLTgtIso M E χ hχ q k).hom z :=
  rfl

theorem katoKLTgtIso_hom (k : ℕ) :
    (katoKLTgtIso M E χ hχ q k).hom =
      (katoGPLocTermIso M (q : ℤ)).hom.app ((katoGLCoind k).obj (katoKLA E χ hχ k)) ≫
        (katoKLHq q).map ((katoKLResGam k).app (katoKLA E χ hχ k)).inv :=
  rfl

/-- Naturality of `katoGPLocTermIso` in the form used below. -/
theorem katoKLLocTermIso_nat {X Y : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (f : X ⟶ Y) :
    (katoGPLocTerm M (q : ℤ)).map ((katoDCSheaf M).map f) ≫
        (katoGPLocTermIso M (q : ℤ)).hom.app Y =
      (katoGPLocTermIso M (q : ℤ)).hom.app X ≫ (katoKLHq q).map (katoLCResDecomp.map f) :=
  (katoGPLocTermIso M (q : ℤ)).hom.naturality f

/-- The glue's `Γ`-transition corresponds to coefficient map then coefficient projection. -/
theorem katoKL_res_trans (k : ℕ) :
    katoLCResDecomp.map (katoGLTrans (katoKLA E χ hχ) (katoKLτA E χ hχ) k) ≫
        ((katoKLResGam k).app (katoKLA E χ hχ k)).inv =
      ((katoKLResGam (k + 1)).app (katoKLA E χ hχ (k + 1))).inv ≫
        (galCoindTensor (katoKLQGam (k + 1)) (katoKLQGam_continuous (k + 1))).map
          (katoKLu E χ hχ k) ≫ (katoKLProjGam k).app (katoKLB E χ hχ k) := by
  ext f
  funext y
  rfl

/-- **Transitions**: the glue's transition on the local limit is the diagonal step of the
`Γ`-levels. -/
theorem katoKLTgtIso_trans_hom (k : ℕ) :
    (katoGPLocTerm M (q : ℤ)).map (katoGLτ M E χ hχ k) ≫ (katoKLTgtIso M E χ hχ q k).hom =
      (katoKLTgtIso M E χ hχ q (k + 1)).hom ≫
        (katoKLHq q).map ((galCoindTensor (katoKLQGam (k + 1)) (katoKLQGam_continuous (k + 1))).map
          (katoKLu E χ hχ k)) ≫ (katoKLHq q).map ((katoKLProjGam k).app (katoKLB E χ hχ k)) := by
  have h1 := katoKLLocTermIso_nat M q (katoGLTrans (katoKLA E χ hχ) (katoKLτA E χ hχ) k)
  have h2 := congrArg (katoKLHq q).map (katoKL_res_trans E χ hχ k)
  simp only [Functor.map_comp] at h2
  rw [katoKLTgtIso_hom, katoKLTgtIso_hom, ← Category.assoc]
  erw [h1]
  rw [Category.assoc, h2, Category.assoc]

theorem katoKLTgtIso_trans (k : ℕ)
    (z : (katoGPLocTerm M (q : ℤ)).obj (katoGLX M E χ hχ (k + 1))) :
    katoKLTgtE M E χ hχ q k (((katoGPLocTerm M (q : ℤ)).map (katoGLτ M E χ hχ k)).hom z) =
      katoKLGamTn q (katoKLB E χ hχ) k k (katoKLGamTm q (katoKLB E χ hχ) (katoKLu E χ hχ) (k + 1) k
        (katoKLTgtE M E χ hχ q (k + 1) z)) := by
  have h := congrArg (fun f => f.hom z) (katoKLTgtIso_trans_hom M E χ hχ q k)
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
  exact h

/-- The glue's translations correspond to the local translations. -/
theorem katoKL_res_translate (k : ℕ) (c : CycGroup k) :
    katoLCResDecomp.map ((galCoindTensorTranslate (katoGLq k) (katoGLq_continuous k) c).app
        (katoKLA E χ hχ k)) ≫ ((katoKLResGam k).app (katoKLA E χ hχ k)).inv =
      ((katoKLResGam k).app (katoKLA E χ hχ k)).inv ≫
        (galCoindTensorTranslate (katoKLQGam k) (katoKLQGam_continuous k) c).app
          (katoKLB E χ hχ k) := by
  ext f
  funext y
  rfl

/-- **Level maps**: a module map of `A_k ⊗ ℤ[Γ_k]` and a module map of `B_k ⊗ ℤ[Γ_k]` that
correspond under `Res_ι` are intertwined by the level isomorphism. -/
theorem katoKLTgtIso_comm_hom (k : ℕ)
    (f : (katoGLCoind k).obj (katoKLA E χ hχ k) ⟶ (katoGLCoind k).obj (katoKLA E χ hχ k))
    (f₂ : (galCoindTensor (katoKLQGam k) (katoKLQGam_continuous k)).obj (katoKLB E χ hχ k) ⟶
      (galCoindTensor (katoKLQGam k) (katoKLQGam_continuous k)).obj (katoKLB E χ hχ k))
    (hf : katoLCResDecomp.map f ≫ ((katoKLResGam k).app (katoKLA E χ hχ k)).inv =
      ((katoKLResGam k).app (katoKLA E χ hχ k)).inv ≫ f₂) :
    (katoGPLocTerm M (q : ℤ)).map ((katoDCSheaf M).map f) ≫ (katoKLTgtIso M E χ hχ q k).hom =
      (katoKLTgtIso M E χ hχ q k).hom ≫ (katoKLHq q).map f₂ := by
  have h1 := katoKLLocTermIso_nat M q f
  have h2 := congrArg (katoKLHq q).map hf
  simp only [Functor.map_comp] at h2
  rw [katoKLTgtIso_hom, ← Category.assoc, h1, Category.assoc, h2, Category.assoc]

/-- The glue's ring action on the `k`-th level of the local limit, through `fullProjLevel`. -/
def katoKLTgtAct (k : ℕ) :
    fullLevel k →+* AddMonoid.End ((katoGPLocTerm M (q : ℤ)).obj (katoGLX M E χ hχ k)) :=
  ((endToAddMonoidEnd (katoGPLocTerm M (q : ℤ)) (katoGLX M E χ hχ k)).comp
    (katoGLAct M E χ hχ k)).comp (fullProjLevel k)

theorem katoKOGroupRed_refl (k : ℕ) (u : FullGroup k) : katoKOGroupRed (le_refl k) u = u := by
  apply Units.ext
  change ZMod.castHom _ (ZMod (2 ^ (k + 2))) (u : ZMod (2 ^ (k + 2))) = (u : ZMod (2 ^ (k + 2)))
  rw [ZMod.castHom_apply, ZMod.cast_id]

/-- **The actions agree** on the levels: the glue's action of `fullProjLevel a` is, under
`katoKLTgtE`, the natural action of `a` on the diagonal `Γ`-level. -/
theorem katoKLTgtAct_eq (k : ℕ) :
    katoKLTgtAct M E χ hχ q k =
      (katoKLConjRing (katoKLTgtE M E χ hχ q k)).comp
        ((katoKOLevelAct k (katoKLGam_torsion q (katoKLB_tors E χ hχ) k k)
          (katoKLGamG q (katoKLB E χ hχ) k k)).comp (katoKORed k k k le_rfl le_rfl)) := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    exact congrArg (fun f => f r) (RingHom.ext_zmod
      ((katoKLTgtAct M E χ hχ q k).comp MonoidAlgebra.singleOneRingHom)
      (((katoKLConjRing (katoKLTgtE M E χ hχ q k)).comp
        ((katoKOLevelAct k (katoKLGam_torsion q (katoKLB_tors E χ hχ) k k)
          (katoKLGamG q (katoKLB E χ hχ) k k)).comp (katoKORed k k k le_rfl le_rfl))).comp
        MonoidAlgebra.singleOneRingHom))
  · intro u
    refine DFunLike.ext _ _ fun z => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, katoKORed_single, map_one, katoKOGroupRed_refl,
      katoKLConjRing_apply, katoKOLevelAct_of]
    apply (katoKLTgtE M E χ hχ q k).injective
    rw [AddEquiv.apply_symm_apply, katoKLTgtE_apply, katoKLTgtE_apply]
    change (katoKLTgtIso M E χ hχ q k).hom (((katoGPLocTerm M (q : ℤ)).map
        (katoGLAct M E χ hχ k (fullProjLevel k (MonoidAlgebra.single u 1))).asHom).hom z) = _
    rw [fullProjLevel_single, katoGLAct_single]
    have h := congrArg (fun f => f.hom z)
      (katoKLTgtIso_comm_hom M E χ hχ q k
        ((galCoindTensorTranslate (katoGLq k) (katoGLq_continuous k) (cycProjHom k u)⁻¹).app
          (katoKLA E χ hχ k))
        ((galCoindTensorTranslate (katoKLQGam k) (katoKLQGam_continuous k) (cycProjHom k u)⁻¹).app
          (katoKLB E χ hχ k)) (katoKL_res_translate E χ hχ k (cycProjHom k u)⁻¹))
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
    exact h

/-- **Actions, elementwise**: the glue's action of `fullProj l` corresponds to the natural action
of `l`. -/
theorem katoKLTgtIso_smul (k : ℕ) (l : fullIwasawaRing)
    (z : (katoGPLocTerm M (q : ℤ)).obj (katoGLX M E χ hχ k)) :
    katoKLTgtE M E χ hχ q k (katoKLTgtAct M E χ hχ q k ((l : ∀ n, fullLevel n) k) z) =
      katoKLGamPsi q (katoKLB_tors E χ hχ) k k l (katoKLTgtE M E χ hχ q k z) := by
  rw [katoKLTgtAct_eq]
  change katoKLTgtE M E χ hχ q k ((katoKLTgtE M E χ hχ q k).symm
      (katoKOLevelAct k (katoKLGam_torsion q (katoKLB_tors E χ hχ) k k)
        (katoKLGamG q (katoKLB E χ hχ) k k) (katoKORed k k k le_rfl le_rfl ((l : ∀ n, fullLevel n) k))
          (katoKLTgtE M E χ hχ q k z))) =
    katoKOLevelAct k (katoKLGam_torsion q (katoKLB_tors E χ hχ) k k)
      (katoKLGamG q (katoKLB E χ hχ) k k) (katoKOTheta k k l) (katoKLTgtE M E χ hχ q k z)
  rw [AddEquiv.apply_symm_apply, katoKOTheta_eq k k k le_rfl le_rfl l]
  rfl

/-- The diagonal system of the `Γ`-levels of `B = Res_ι A`. -/
abbrev katoKLGamFunctor : (ℕ × ℕ)ᵒᵖ ⥤ ModuleCat.{0} fullIwasawaRing :=
  katoKODblFunctor (katoKLGam_compat q (katoKLu E χ hχ) (katoKLB_tors E χ hχ))
    (katoKLGam_comm q (katoKLu E χ hχ))

/-- `Λ` acting on the local limit through `fullProj` (untwisted). -/
abbrev katoKLTgtModule : Module fullIwasawaRing (katoGPLocLimTarget M E χ hχ q) :=
  Module.compHom (katoGPLocLimTarget M E χ hχ q) fullProj

attribute [local instance high] katoKLTgtModule

theorem katoKLTgt_smul_coe (l : fullIwasawaRing) (z : katoGPLocLimTarget M E χ hχ q) (k : ℕ) :
    ((fullProj l • z : katoGPLocLimTarget M E χ hχ q) :
        ∀ k, lamObj cycTransition (katoGLX M E χ hχ) (katoGLAct M E χ hχ)
          (katoGPLocTerm M (q : ℤ)) k) k =
      katoKLTgtAct M E χ hχ q k ((l : ∀ n, fullLevel n) k)
        ((z : ∀ k, lamObj cycTransition (katoGLX M E χ hχ) (katoGLAct M E χ hχ)
          (katoGPLocTerm M (q : ℤ)) k) k) :=
  rfl

/-- `z ↦ (katoKLTgtE k (z_k))_k`, from the local limit to the diagonal limit of the `Γ`-levels. -/
def katoKLTgtToDiag :
    katoGPLocLimTarget M E χ hχ q ≃+ dblDiag (katoKLGamFunctor E χ hχ q) where
  toFun z := ⟨fun k => katoKLTgtE M E χ hχ q k
      ((z : ∀ k, lamObj cycTransition (katoGLX M E χ hχ) (katoGLAct M E χ hχ)
        (katoGPLocTerm M (q : ℤ)) k) k), (mem_seqLim _).mpr fun k => by
    refine (katoKODbl_diagStep (katoKLGam_compat q (katoKLu E χ hχ) (katoKLB_tors E χ hχ))
      (katoKLGam_comm q (katoKLu E χ hχ)) k _).trans ?_
    refine (katoKLTgtIso_trans M E χ hχ q k _).symm.trans ?_
    exact congrArg (katoKLTgtE M E χ hχ q k) ((mem_seqLim _).mp z.2 k)⟩
  invFun y := ⟨fun k => (katoKLTgtE M E χ hχ q k).symm (y.1 k), (mem_seqLim _).mpr fun k => by
    apply (katoKLTgtE M E χ hχ q k).injective
    refine (katoKLTgtIso_trans M E χ hχ q k _).trans ?_
    refine (congrArg (fun w => katoKLGamTn q (katoKLB E χ hχ) k k
      (katoKLGamTm q (katoKLB E χ hχ) (katoKLu E χ hχ) (k + 1) k w))
        ((katoKLTgtE M E χ hχ q (k + 1)).apply_symm_apply _)).trans ?_
    refine Eq.trans ?_ ((katoKLTgtE M E χ hχ q k).apply_symm_apply _).symm
    exact (katoKODbl_diagStep (katoKLGam_compat q (katoKLu E χ hχ) (katoKLB_tors E χ hχ))
      (katoKLGam_comm q (katoKLu E χ hχ)) k _).symm.trans
        ((mem_seqLim _).mp y.2 k)⟩
  left_inv z := Subtype.ext (funext fun k => (katoKLTgtE M E χ hχ q k).symm_apply_apply _)
  right_inv y := Subtype.ext (funext fun k => (katoKLTgtE M E χ hχ q k).apply_symm_apply _)
  map_add' z z' := Subtype.ext (funext fun k => map_add (katoKLTgtE M E χ hχ q k) _ _)

theorem katoKLTgtToDiag_smul (l : fullIwasawaRing) (z : katoGPLocLimTarget M E χ hχ q) :
    katoKLTgtToDiag M E χ hχ q (fullProj l • z) = l • katoKLTgtToDiag M E χ hχ q z :=
  Subtype.ext (funext fun k => katoKLTgtIso_smul M E χ hχ q k l _)

/-- The local limit and the diagonal limit, `Λ`-linearly. -/
def katoKLTgtToDiagLin :
    katoGPLocLimTarget M E χ hχ q ≃ₗ[fullIwasawaRing] dblDiag (katoKLGamFunctor E χ hχ q) where
  toAddEquiv := katoKLTgtToDiag M E χ hχ q
  map_smul' := katoKLTgtToDiag_smul M E χ hχ q

/-- **The `Γ`-coefficient form is the local limit**, `Λ`-linearly (`Λ` acting on the target through
`fullProj`): `lim_n lim_m H^q(Spec ℚ₂, (B_m ⊗ ℤ[Γ_n])~) ≃ lim_k H^q(Spec ℚ₂, g^* j_*(A_k ⊗ ℤ[Γ_k])~)`. -/
def katoKLGamEquivLam :
    katoKLGamMod q (katoKLu E χ hχ) (katoKLB_tors E χ hχ) ≃ₗ[fullIwasawaRing]
      katoGPLocLimTarget M E χ hχ q :=
  (katoKODDiagEquiv (katoKLGam_compat q (katoKLu E χ hχ) (katoKLB_tors E χ hχ))
    (katoKLGam_comm q (katoKLu E χ hχ))).trans
      (katoKLTgtToDiagLin M E χ hχ q).symm

end Target

section L2

/-- A `cycIwasawaRing`-algebra as a `fullIwasawaRing`-algebra through `fullProj` (untwisted). -/
abbrev katoKLAlgOfCyc (R : Type) [CommRing R] [Algebra cycIwasawaRing R] :
    Algebra fullIwasawaRing R :=
  ((algebraMap cycIwasawaRing R).comp fullProj).toAlgebra

attribute [local instance high] katoKLTgtModule katoKLAlgOfCyc

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (q : ℕ)
  (R : Type) [CommRing R] [Algebra cycIwasawaRing R] (h2 : IsUnit (2 : R))

theorem katoKL_cyc_fullSign : algebraMap fullIwasawaRing R fullSign = 1 := by
  change algebraMap cycIwasawaRing R (fullProj fullSign) = 1
  rw [fullProj_fullSign, map_one]

/-- **`e₊ = 𝟙`** on `R ⊗_Λ 𝐇^q_loc,Kato` for a `cycIwasawaRing`-algebra `R` (`δ ↦ 1`). -/
theorem katoKLEPlusMap_eq_id_cyc :
    katoKLEPlusMap q (katoKLu E χ hχ) (katoKLB_tors E χ hχ) R h2 = 𝟙 _ :=
  katoKLEPlusMap_eq_id q (katoKLu E χ hχ) (katoKLB_tors E χ hχ) R h2 (katoKL_cyc_fullSign R)

/-- `R ⊗_cyc L ≃ R ⊗_Λ L` for the local limit `L` (`Λ` acting through `fullProj`). -/
def katoKLBCTgt :
    R ⊗[cycIwasawaRing] katoGPLocLimTarget M E χ hχ q ≃ₗ[R]
      R ⊗[fullIwasawaRing] katoGPLocLimTarget M E χ hχ q :=
  (katoCKSurjBC fullProj katoCK_fullProj_surjective R
    (fun s r => by rw [Algebra.smul_def, Algebra.smul_def]; rfl)
    (katoGPLocLimTarget M E χ hχ q) (fun _ _ => rfl)).symm

/-- **(L2) `H2loc ≅ R ⊗ e₊ 𝐇^q_loc,Kato`** (`e₊ = 𝟙` after `δ ↦ 1`, `katoKLEPlusMap_eq_id_cyc`):
for a `cycIwasawaRing`-algebra `R` with `2 ∈ Rˣ`, viewed over `Λ = fullIwasawaRing` through
`fullProj` (untwisted),
`R ⊗_cyc lim_k H^q(Spec ℚ₂, g^* j_*(A_k ⊗ ℤ[Γ_k])~) ≃ R ⊗_Λ lim_n lim_m H^q(Spec L'_n, (Res_ι A_m)~)`. -/
def katoKLH2locEquivKato :
    R ⊗[cycIwasawaRing] katoGPLocLimTarget M E χ hχ q ≃ₗ[R]
      R ⊗[fullIwasawaRing] katoKLHlocKato E χ hχ q :=
  (katoKLBCTgt M E χ hχ q R).trans
    ((LinearEquiv.baseChange fullIwasawaRing R _ _ (katoKLGamEquivLam M E χ hχ q).symm).trans
      (katoKLPlusEquiv q (katoKLu E χ hχ) (katoKLB_tors E χ hχ) R h2
        (katoKL_cyc_fullSign R)).symm)

/-- **(L2), `q = 2`**: `R ⊗[cycIwasawaRing] katoGPLocLimTarget 2 ≃ₗ[R] R ⊗[Λ] 𝐇²_loc,Kato`. -/
def katoKLH2locEquivKatoTwo :
    R ⊗[cycIwasawaRing] katoGPLocLimTarget M E χ hχ 2 ≃ₗ[R]
      R ⊗[fullIwasawaRing] katoKLHlocKato E χ hχ 2 :=
  katoKLH2locEquivKato M E χ hχ 2 R h2

end L2

end ZInQ.Manuscript.RC.KatoSupport
