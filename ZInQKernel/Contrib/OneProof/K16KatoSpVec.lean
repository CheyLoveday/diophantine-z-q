import ZInQKernel.Contrib.OneProof.K16KatoSpPhi

/-!
# The native specialization vector `katoSpVec` and its semilinearity

For `F : KatoChiFac χ`, `n ≥ 1`, `m = D · 2^{n+2}`:

* `katoSpLayer … y k`: the layer-`k` local class of the level-`n` component of `y ∈ 𝐇¹(T₂E'(χ))`
  along `Φ_n` (`katoSpPhiA = (T₂E'(χ) tower iso)⁻¹ ≫ katoSpPhi`); `katoSpLayer_eq`: it is `loc₂` of
  the level-`n` global class descended along `Φ_n`.
* `katoSpLoc … : katoNAH → katoLocLim` (the compatible family).
* **`katoSpVec Z hχ F n hn : katoNAH M E' χ hχ 1 →+ ℚ_[2] ⊗ (Sf ⊗ ℚ(ζ_m))`**:
  `y ↦ Z.expStarF m (2^{-(cE+c')} ⊗ katoSpLoc y)`. The factor `2^{-(cE+c')}` undoes the lattice
  comparison `katoTateProj` (`ι ∘ katoTateProj = 2^{cE+c'}`). There is no `χ`-sum inside;
  the `χ_ζ`-sum and the scalar map are lane (c)'s `katoTwScalar`.
* **`katoSpVec_smul`** (PROVED from `KatoExpStarEquivariant Z` alone):
  `katoSpVec (s • y) = Σ_γ (katoTheta n s)_γ • ψ₂(γ mod 8) • katoCycAct m (katoCrtUnit γ) (katoSpVec y)`.

Relative to Kato's literal (13.7.1) map, the localization used is C2's (`katoR1LocGen`), which agrees
with Kato's geometric localization up to the levelwise translation `τ′_n` (C2's
`katoR1LocGen_geo_tau`). Hence `katoSpVec`, followed by the `χ_ζ`-sum, equals Kato's map up to the
root of unity `χ_ζ(τ′_n)` until C2's compatible-roots refactor (`τ′_n = 1`), and exactly after it.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16LocalCone

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

section Gen

variable (M : ℕ) [NeZero M] (q : ℕ) {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}

/-- The natural action, in the descended form: translation of the coefficient. -/
theorem katoGlobDescG_act (n k : ℕ) {N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (φ : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (A k) ⟶ N') (δ : katoTowG n)
    (x : katoKOLevel M q A n k) :
    katoGlobDescG M q n k φ ((katoKOActK M q n δ ((katoKOSheaf M).obj (A k))).hom x) =
      katoGlobDescG M q n k ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) δ).app (A k) ≫ φ) x := by
  have h := congrArg (fun F => F.hom x) (katoKOPsiIso_action M q n δ (A k))
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
  simp only [katoGlobDescG, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
    Functor.map_comp]
  rw [h]

theorem katoLCResDecomp_map_zsmul {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (r : ℤ) (f : N ⟶ N') :
    katoLCResDecomp.map (r • f) = r • katoLCResDecomp.map f := by
  ext x
  rfl

theorem katoKLHq_map_zsmul (q : ℕ) {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (r : ℤ) (f : N ⟶ N')
    (z : (katoKLHq q).obj (katoLCResDecomp.obj N)) :
    ((katoKLHq q).map (katoLCResDecomp.map (r • f))).hom z =
      r • ((katoKLHq q).map (katoLCResDecomp.map f)).hom z := by
  have katoKLHqAdd : (katoKLHq q).Additive := katoKLHq_additive q
  rw [katoLCResDecomp_map_zsmul, Functor.map_zsmul]
  rfl

end Gen

section Vec

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}
  (Z : KatoZetaDataLoc W M Pd) {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (F : KatoChiFac χ) (n : ℕ) (hn : 1 ≤ n)

omit [NeZero M] in
include hχ in
theorem katoDyE_inv_comm (k : ℕ) :
    (katoDyE χ hχ (k + 1)).inv ≫
        katoNATτ (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) k =
      concτA E' χ hχ k ≫ (katoDyE χ hχ k).inv := by
  have h := katoNATowerIso_comm E' χ hχ _ _ _ (katoRTLevelEquiv_equivariant E' χ hχ)
    (katoRT_concτA_proj E' χ hχ) (katoRTTwistRep_cont χ hχ) k
  have h2 : (katoDyE χ hχ (k + 1)).inv ≫
      katoNATτ (ellTate E' Qb) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) k =
        concτA E' χ hχ k ≫ (katoDyE χ hχ k).inv := by
    refine (Iso.inv_comp_eq _).mpr ?_
    exact ((Iso.eq_comp_inv _).mpr h.symm).trans (Category.assoc _ _ _)
  exact h2

/-- `Φ_n` on the `concA` tower. -/
abbrev katoSpPhiA (k : ℕ) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (concA E' χ hχ k) ⟶ katoLA Z.L (katoSpP F n) k :=
  (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoDyE χ hχ k).inv ≫
    katoSpPhi hχ F n hn k (L := Z.L)

theorem katoSpPhiA_tm (k : ℕ) :
    katoSpPhiA Z hχ F n hn (k + 1) ≫ katoLt Z.L (katoSpP F n) k =
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (concτA E' χ hχ k) ≫ katoSpPhiA Z hχ F n hn k := by
  rw [Category.assoc, katoSpPhi_tm, ← Category.assoc]
  erw [← Functor.map_comp, katoDyE_inv_comm, Functor.map_comp]
  rw [Category.assoc]

/-- `Φ_n ∘ T_{σ_γ⁻¹} = ψ₂(γ mod 8) · [c_γ] ∘ Φ_n` on the `concA` tower. -/
theorem katoSpPhiA_translate (γ : FullGroup n) (k : ℕ) :
    (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) ((deltaCChi n).symm γ)⁻¹).app
        (concA E' χ hχ k) ≫ katoSpPhiA Z hχ F n hn k =
      katoSpPhiA Z hχ F n hn k ≫ (((F.ψ₂ (katoKOGroupRed hn γ) : ℤˣ) : ℤ) •
        katoLAMul Z.L (katoSpP F n) (katoUnitsCast (katoSpM F n) (katoCrtUnit F.D F.hodd n γ)) k) := by
  rw [← Category.assoc]
  erw [← (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) ((deltaCChi n).symm γ)⁻¹).naturality]
  rw [Category.assoc, katoSpPhi_translate, ← Category.assoc]

/-- The layer-`k` local class of the level-`n` component along `Φ_n`. -/
def katoSpLayer (y : katoNAH M E' χ hχ 1) (k : ℕ) : katoLocLayer 1 (katoLA Z.L (katoSpP F n)) k :=
  katoLocDescG 1 (concA E' χ hχ) n k (katoResCoeff n k (katoSpPhiA Z hχ F n hn k))
    ((katoR1LocGen M 1 (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ) y :
      katoKLH 1 (katoR1B (concA E' χ hχ)) (katoR1u (concA E' χ hχ) (concτA E' χ hχ))).1 n k)

/-- **The layer is `loc₂` of the descended level-`n` global class.** -/
theorem katoSpLayer_eq (y : katoNAH M E' χ hχ 1) (k : ℕ) :
    katoSpLayer Z hχ F n hn y k = (katoLocRes2 M 1 (katoLA Z.L (katoSpP F n) k)).hom
      (katoGlobDescG M 1 n k (katoSpPhiA Z hχ F n hn k)
        ((y : katoKOH M 1 (concA E' χ hχ) (concτA E' χ hχ)).1 n k)) :=
  katoLocDescG_level' M 1 n k _ _

theorem katoSpLayer_tm (y : katoNAH M E' χ hχ 1) (k : ℕ) :
    katoLocLayerT 1 (katoLA Z.L (katoSpP F n)) (katoLt Z.L (katoSpP F n)) k
        (katoSpLayer Z hχ F n hn y (k + 1)) = katoSpLayer Z hχ F n hn y k := by
  rw [katoSpLayer, katoLocDescG_tm 1 n (katoSpPhiA Z hχ F n hn) (katoSpPhiA_tm Z hχ F n hn)]
  exact congrArg _ (((katoR1LocGen M 1 (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ) y :
    katoKLH 1 (katoR1B (concA E' χ hχ)) (katoR1u (concA E' χ hχ) (concτA E' χ hχ))).2 n k).2)

/-- The compatible family of layers. -/
def katoSpLoc : katoNAH M E' χ hχ 1 →+
    katoLocLim 1 (katoLA Z.L (katoSpP F n)) (katoLt Z.L (katoSpP F n)) (katoLA_tors Z.L (katoSpP F n)) :=
  AddMonoidHom.mk' (fun y => ⟨fun k => katoSpLayer Z hχ F n hn y k, fun k => katoSpLayer_tm Z hχ F n hn y k⟩)
    (fun y y' => Subtype.ext (funext fun k => by
      change katoLocDescG 1 (concA E' χ hχ) n k _
          ((katoR1LocGen M 1 (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ) (y + y') :
            katoKLH 1 (katoR1B (concA E' χ hχ)) (katoR1u (concA E' χ hχ) (concτA E' χ hχ))).1 n k) = _
      rw [map_add]
      exact map_add _ _ _))

theorem katoSpLoc_apply (y : katoNAH M E' χ hχ 1) (k : ℕ) :
    ((katoSpLoc Z hχ F n hn y : katoLocLim 1 (katoLA Z.L (katoSpP F n)) (katoLt Z.L (katoSpP F n))
      (katoLA_tors Z.L (katoSpP F n))) : katoLocPi 1 (katoLA Z.L (katoSpP F n)) (katoLA_tors Z.L (katoSpP F n))) k =
      katoSpLayer Z hχ F n hn y k :=
  rfl

/-- The lattice-comparison scalar `2^{-(cE + c')}`. -/
abbrev katoSpScale : ℚ_[2] := ((2 : ℚ_[2]) ^ (katoLatIdx Z.L + katoLatIdx' Z.L))⁻¹

/-- **The native specialization vector** `y ↦ exp*_m (2^{-(cE+c')} ⊗ loc_n(y))`. -/
def katoSpVec : katoNAH M E' χ hχ 1 →+
    TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Z.Sf (CyclotomicField (katoSpM F n) ℚ)) :=
  (Z.expStarF (katoSpM F n)).toAddMonoidHom.comp
    ((TensorProduct.mk ℤ_[2] ℚ_[2] _ (katoSpScale Z)).toAddMonoidHom.comp (katoSpLoc Z hχ F n hn))

theorem katoSpVec_apply (y : katoNAH M E' χ hχ 1) :
    katoSpVec Z hχ F n hn y = Z.expStarF (katoSpM F n) (katoSpScale Z ⊗ₜ[ℤ_[2]] katoSpLoc Z hχ F n hn y) :=
  rfl

/-- **The layers of `s • y`.** -/
theorem katoSpLayer_smul (s : fullIwasawaRing) (y : katoNAH M E' χ hχ 1) (k : ℕ) :
    katoSpLayer Z hχ F n hn (s • y) k =
      ∑ γ : FullGroup n, katoV k ((katoTheta n s).coeff γ) •
        (((F.ψ₂ (katoKOGroupRed hn γ) : ℤˣ) : ℤ) •
          ((katoKLHq 1).map (katoLCResDecomp.map (katoLAMul Z.L (katoSpP F n)
            (katoUnitsCast (katoSpM F n) (katoCrtUnit F.D F.hodd n γ)) k))).hom
            (katoSpLayer Z hχ F n hn y k)) := by
  rw [katoSpLayer_eq, katoNAH_smul_lvl M 1 (katoGL_concA_tors E' χ hχ) s n k y, map_sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_nsmul, map_nsmul]
  congr 1
  have h1 := katoGlobDescG_act M 1 n k (A := concA E' χ hχ) (katoSpPhiA Z hχ F n hn k)
    ((deltaCChi n).symm γ)⁻¹ ((y : katoKOH M 1 (concA E' χ hχ) (concτA E' χ hχ)).1 n k)
  rw [katoSpPhiA_translate] at h1
  refine (congrArg (katoLocRes2 M 1 (katoLA Z.L (katoSpP F n) k)).hom
    (h1.trans (katoGlobDescG_push (M := M) 1 n k _ _ _).symm)).trans ?_
  rw [← katoLocRes2_push, katoKLHq_map_zsmul, katoSpLayer_eq]

/-- **`katoSpLoc (s • y)`.** -/
theorem katoSpLoc_smul (s : fullIwasawaRing) (y : katoNAH M E' χ hχ 1) :
    katoSpLoc Z hχ F n hn (s • y) =
      ∑ γ : FullGroup n, (katoTheta n s).coeff γ •
        (((F.ψ₂ (katoKOGroupRed hn γ) : ℤˣ) : ℤ) •
          katoLocLimMap (katoLAMul Z.L (katoSpP F n)
              (katoUnitsCast (katoSpM F n) (katoCrtUnit F.D F.hodd n γ))) (fun k =>
            katoNATAHom_comm (katoShapCont (katoSpP F n) (katoL1Cont Z.L))
              (katoShapCont (katoSpP F n) (katoL1Cont Z.L))
              (katoShapMulG_equivariant Z.L.L (katoL1Rep W Z.L) (katoSpP F n)
                (katoUnitsCast (katoSpM F n) (katoCrtUnit F.D F.hodd n γ))) k)
            (katoSpLoc Z hχ F n hn y)) := by
  refine Subtype.ext (funext fun k => ?_)
  rw [katoSpLoc_apply, katoSpLayer_smul, Submodule.coe_sum]
  erw [Finset.sum_apply]
  rfl

/-- **Semilinearity of the native specialization vector** (from `KatoExpStarEquivariant Z` alone). -/
theorem katoSpVec_smul (hE : KatoExpStarEquivariant Z) (s : fullIwasawaRing) (y : katoNAH M E' χ hχ 1) :
    katoSpVec Z hχ F n hn (s • y) =
      ∑ γ : FullGroup n, (((katoTheta n s).coeff γ : ℤ_[2]) : ℚ_[2]) •
        (((F.ψ₂ (katoKOGroupRed hn γ) : ℤˣ) : ℤ) •
          katoCycAct Z.Sf (katoSpM F n) (katoCrtUnit F.D F.hodd n γ) (katoSpVec Z hχ F n hn y)) := by
  rw [katoSpVec_apply, katoSpLoc_smul, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [TensorProduct.tmul_smul, ← algebraMap_smul ℚ_[2], map_smul, TensorProduct.tmul_smul, map_zsmul,
    katoSpVec_apply, ← hE (katoSpM F n) (katoCrtUnit F.D F.hodd n γ)]
  rfl

end Vec

end ZInQ.Manuscript.RC.KatoSupport
