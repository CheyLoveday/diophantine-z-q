import ZInQKernel.Contrib.OneProof.K16KatoSpLink

/-!
# The native specialization of the dyadic class (part 2: the class)

For `Y = katoZDDyNat (Zl.toZetaDataWith zl) χo hχo F.ψ₂ χ hχ hfac F.D F.ψ hψ` (any `zl`):

* `katoSpLayer_zdDy` (PROVED): the layer-`k` local class of `Y` along `Φ_n` is
  `H¹(2^{cE+c'} · P_ψ)` of the layer-`k` class of `zlocLvlN Zl F.D F.hodd n`.
* `katoSpLoc_zdDy`, and **`katoSpVec_zdDy`** (PROVED, no hypothesis):
  `katoSpVec Zl hχ F n hn Y = Σ_h ψ(h) • Zl.expStarF m (katoLocAct Zl.L P (E(1, h)) (Zl.zlocLvlN F.D F.hodd n))`.
* **`katoSpVec_zdDy_equiv`** (from `KatoExpStarEquivariant Zl`):
  `katoSpVec … Y = Σ_h ψ(h) • katoCycAct Zl.Sf m (katoSpCrtOdd F n h) (Zl.expStarF m (Zl.zlocLvlN F.D F.hodd n))`,
  where `katoSpCrtOdd F n h ∈ (ℤ/m)ˣ` is `≡ h mod D`, `≡ 1 mod 2^{n+2}` (`katoSpCrtOdd_odd`, `_two`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoTwist

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

section Add

variable {T T' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
  {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)}
  {ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')}
  (hc : KatoContinuous T ρ) (hc' : KatoContinuous T' ρ')

theorem katoEquiv_add {φ ψ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ') (hψ : KatoEquivariant ψ ρ ρ') :
    KatoEquivariant (φ + ψ) ρ ρ' :=
  ⟨fun σ t => by rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hφ.comm, hψ.comm]⟩

theorem katoEquiv_zsmul (z : ℤ) {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ') :
    KatoEquivariant (z • φ) ρ ρ' :=
  ⟨fun σ t => by rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, hφ.comm]⟩

theorem katoEquiv_zero : KatoEquivariant (0 : T →ₗ[ℤ_[2]] T') ρ ρ' :=
  ⟨fun σ t => by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]⟩

theorem katoNATAHom_add {φ ψ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ') (hψ : KatoEquivariant ψ ρ ρ')
    (hφψ : KatoEquivariant (φ + ψ) ρ ρ') (k : ℕ) :
    katoNATAHom hc hc' hφψ k = katoNATAHom hc hc' hφ k + katoNATAHom hc hc' hψ k := by
  ext x
  obtain ⟨t, rfl⟩ := katoNATMk_surjective T ρ k x
  rfl

theorem katoNATAHom_zsmul (z : ℤ) {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ')
    (hzφ : KatoEquivariant (z • φ) ρ ρ') (k : ℕ) :
    katoNATAHom hc hc' hzφ k = z • katoNATAHom hc hc' hφ k := by
  ext x
  obtain ⟨t, rfl⟩ := katoNATMk_surjective T ρ k x
  change katoNATMk T' ρ' k ((z • φ) t) = z • katoNATMk T' ρ' k (φ t)
  rw [LinearMap.smul_apply]
  exact map_zsmul ((katoNATPow T' k).mkQ) z (φ t)

theorem katoEquiv_sum {ι : Type*} (S : Finset ι) (z : ι → ℤ) (φ : ι → T →ₗ[ℤ_[2]] T')
    (hφ : ∀ i, KatoEquivariant (φ i) ρ ρ') : KatoEquivariant (∑ i ∈ S, z i • φ i) ρ ρ' := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact katoEquiv_zero
  | insert i S hi ih => rw [Finset.sum_insert hi]; exact katoEquiv_add (katoEquiv_zsmul (z i) (hφ i)) ih

theorem katoNATAHom_zero (h0 : KatoEquivariant (0 : T →ₗ[ℤ_[2]] T') ρ ρ') (k : ℕ) :
    katoNATAHom hc hc' h0 k = 0 := by
  ext x
  obtain ⟨t, rfl⟩ := katoNATMk_surjective T ρ k x
  change katoNATMk T' ρ' k ((0 : T →ₗ[ℤ_[2]] T') t) = 0
  rw [LinearMap.zero_apply]
  exact map_zero ((katoNATPow T' k).mkQ)

theorem katoNATAHom_congr {φ ψ : T →ₗ[ℤ_[2]] T'} (e : φ = ψ) (hφ : KatoEquivariant φ ρ ρ')
    (hψ : KatoEquivariant ψ ρ ρ') (k : ℕ) : katoNATAHom hc hc' hφ k = katoNATAHom hc hc' hψ k := by
  subst e
  rfl

theorem katoNATAHom_sum {ι : Type*} (S : Finset ι) (z : ι → ℤ) (φ : ι → T →ₗ[ℤ_[2]] T')
    (hφ : ∀ i, KatoEquivariant (φ i) ρ ρ') (h : KatoEquivariant (∑ i ∈ S, z i • φ i) ρ ρ') (k : ℕ) :
    katoNATAHom hc hc' h k = ∑ i ∈ S, z i • katoNATAHom hc hc' (hφ i) k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [katoNATAHom_congr hc hc' Finset.sum_empty h katoEquiv_zero, Finset.sum_empty]
    exact katoNATAHom_zero hc hc' _ k
  | insert i S hi ih =>
    rw [katoNATAHom_congr hc hc' (Finset.sum_insert hi) h
        (katoEquiv_add (katoEquiv_zsmul (z i) (hφ i)) (katoEquiv_sum S z φ hφ)),
      Finset.sum_insert hi,
      katoNATAHom_add hc hc' (katoEquiv_zsmul (z i) (hφ i)) (katoEquiv_sum S z φ hφ) _ k,
      katoNATAHom_zsmul hc hc' (z i) (hφ i) _ k, ih (katoEquiv_sum S z φ hφ)]

end Add

section Hloc

/-- `H¹(Spec ℚ₂, (Res_ι ·)~)` of a coefficient morphism. -/
abbrev katoHloc {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (f : N ⟶ N') :
    (katoKLHq 1).obj (katoLCResDecomp.obj N) →+ (katoKLHq 1).obj (katoLCResDecomp.obj N') :=
  ((katoKLHq 1).map (katoLCResDecomp.map f)).hom

theorem katoHloc_add {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (f g : N ⟶ N') :
    katoHloc (f + g) = katoHloc f + katoHloc g := by
  have katoKLHqAdd : (katoKLHq 1).Additive := katoKLHq_additive 1
  have h : katoLCResDecomp.map (f + g) = katoLCResDecomp.map f + katoLCResDecomp.map g := by
    ext x
    rfl
  rw [katoHloc, h, Functor.map_add]
  rfl

/-- `katoHloc` as an additive map of the `Hom` group. -/
def katoHlocHom (N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (N ⟶ N') →+ ((katoKLHq 1).obj (katoLCResDecomp.obj N) →+ (katoKLHq 1).obj (katoLCResDecomp.obj N')) :=
  AddMonoidHom.mk' katoHloc katoHloc_add

theorem katoHloc_sum {ι : Type*} {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (S : Finset ι)
    (z : ι → ℤ) (f : ι → (N ⟶ N')) (y : (katoKLHq 1).obj (katoLCResDecomp.obj N)) :
    katoHloc (∑ i ∈ S, z i • f i) y = ∑ i ∈ S, z i • katoHloc (f i) y := by
  have h := map_sum (katoHlocHom N N') (fun i => z i • f i) S
  simp only [map_zsmul] at h
  change katoHlocHom N N' _ y = _
  rw [h, AddMonoidHom.finsetSum_apply]
  rfl

theorem katoHloc_zsmul {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (z : ℤ) (f : N ⟶ N')
    (y : (katoKLHq 1).obj (katoLCResDecomp.obj N)) : katoHloc (z • f) y = z • katoHloc f y := by
  change katoHlocHom N N' (z • f) y = _
  rw [map_zsmul]
  rfl

end Hloc

section ZD

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}
  (Zl : KatoZetaDataLoc W M Pd) (zl : Zl.ZlocCoord)
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ} (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (F : KatoChiFac χ) (hψ : ∀ σ, χo σ = F.ψ (katoCycD F.D σ))
  (hfac : ∀ σ, χ σ = χo σ * katoDyChar F.ψ₂ σ) (n : ℕ) (hn : 1 ≤ n)

/-- The dyadic class of `F`'s data. -/
abbrev katoSpY : katoNAH M E' χ hχ 1 :=
  katoZDDyNat (Zl.toZetaDataWith zl) χo hχo F.ψ₂ χ hχ hfac F.D F.ψ hψ

/-- **The layers of the dyadic class along `Φ_n`.** -/
theorem katoSpLayer_zdDy (k : ℕ) :
    katoSpLayer Zl hχ F n hn (katoSpY Zl zl hχ χo hχo F hψ hfac) k =
      katoHloc (katoSpPsiA Zl.L F n k)
        (katoLvlNLayer Zl.L F.D (katoSpP F n) n (katoToPNat_lvlN F.D n) F.hodd (Zl.z F.D) k) := by
  rw [katoSpLayer_eq, katoLvlNLayer_eq, katoHloc, katoLocRes2_push, katoGlobDescG_push,
    ← katoSpCI Zl.L hχ χo hχo F hψ hfac n hn k]
  congr 1
  -- the level-`n` component of the class
  have h1 := katoGlobDescG_map M 1 n k (katoDyE χ hχ k).hom
    ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoDyE χ hχ k).hom ≫ katoSpPhiA Zl hχ F n hn k)
    (katoSpPhiA Zl hχ F n hn k) (𝟙 _) (Category.comp_id _).symm
    (((katoDyPsi (M := M) χo hχo F.ψ₂ χ hχ hfac
      (katoZDPhiH (Zl.toZetaDataWith zl) χo hχo F.D F.ψ hψ (Zl.z F.D)) :
        katoNATH M (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) 1) :
          katoKOH M 1 _ _).1 n k)
  refine h1.trans ?_
  simp only [CategoryTheory.Functor.map_id, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]
  rw [katoSpPhiA, ← Category.assoc]
  erw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [katoGlobDescG_psiTwH M 1 F.ψ₂ (katoDyChar F.ψ₂) (katoDyChar_spec F.ψ₂) (ellTate E' katoGTOmega)
    (katoRTTwistRep E' χo) (katoRTTwistRep E' χ) (katoDy_hρ χo F.ψ₂ χ hfac)
    (katoRTTwistRep_cont χo hχo) (katoRTTwistRep_cont χ hχ) _ n k hn]
  have h2 := katoGlobDescG_map M 1 n k
    (katoNATAHom (katoShapCont F.D (katoL1Cont Zl.L)) (katoRTTwistRep_cont χo hχo)
        (katoPhiLat_equivariant Zl.L (katoLatIdx Zl.L) (katoLatIdx_spec Zl.L) F.ψ χo hψ) k)
    ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map
        (katoNATAHom (katoShapCont F.D (katoL1Cont Zl.L)) (katoRTTwistRep_cont χo hχo)
          (katoPhiLat_equivariant Zl.L (katoLatIdx Zl.L) (katoLatIdx_spec Zl.L) F.ψ χo hψ) k) ≫
      katoPsiPhi F.ψ₂ (katoDyChar F.ψ₂) (katoDyChar_spec F.ψ₂) (ellTate E' katoGTOmega)
        (katoRTTwistRep E' χo) (katoRTTwistRep E' χ) (katoDy_hρ χo F.ψ₂ χ hfac)
        (katoRTTwistRep_cont χo hχo) (katoRTTwistRep_cont χ hχ) n k (Or.inl hn) ≫
      katoSpPhi hχ F n hn k (L := Zl.L))
    _ (𝟙 _) (Category.comp_id _).symm ((Zl.z F.D : katoKOH M 1 (katoZA (Zl.toZetaDataWith zl) F.D) _).1 n k)
  refine h2.trans ?_
  simp only [CategoryTheory.Functor.map_id, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]


/-- The layers of `zlocLvlN`, as a compatible family. -/
abbrev katoSpZInner : katoLocLim 1 (katoLA Zl.L (katoSpP F n)) (katoLt Zl.L (katoSpP F n))
    (katoLA_tors Zl.L (katoSpP F n)) :=
  ⟨fun k => katoLvlNLayer Zl.L F.D (katoSpP F n) n (katoToPNat_lvlN F.D n) F.hodd (Zl.z F.D) k,
    fun k => katoLvlNLayer_tm Zl.L F.D (katoSpP F n) n (katoToPNat_lvlN F.D n) F.hodd (Zl.z F.D) k⟩

theorem katoSpZInner_eq : Zl.zlocLvlN F.D F.hodd n = (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] katoSpZInner Zl F n := rfl

/-- `E(1, h)` at `P`. -/
abbrev katoSpEh (h : (ZMod (F.D : ℕ))ˣ) : (ZMod (katoSpP F n : ℕ))ˣ := katoSpE F n (1, h)

/-- **The localization of the dyadic class.** -/
theorem katoSpLoc_zdDy :
    katoSpLoc Zl hχ F n hn (katoSpY Zl zl hχ χo hχo F hψ hfac) =
      (((2 ^ (katoLatIdx Zl.L + katoLatIdx' Zl.L) : ℕ) : ℤ)) •
        ∑ h : (ZMod (F.D : ℕ))ˣ, ((F.ψ h : ℤˣ) : ℤ) •
          katoLocLimMap (katoLAMul Zl.L (katoSpP F n) (katoSpEh F n h)) (fun k =>
            katoNATAHom_comm (katoShapCont (katoSpP F n) (katoL1Cont Zl.L))
              (katoShapCont (katoSpP F n) (katoL1Cont Zl.L))
              (katoShapMulG_equivariant Zl.L.L (katoL1Rep W Zl.L) (katoSpP F n) (katoSpEh F n h)) k)
            (katoSpZInner Zl F n) := by
  refine Subtype.ext (funext fun k => ?_)
  rw [katoSpLoc_apply, katoSpLayer_zdDy]
  have hP : katoSpPsiA Zl.L F n k =
      (((2 ^ (katoLatIdx Zl.L + katoLatIdx' Zl.L) : ℕ) : ℤ)) •
        ∑ h : (ZMod (F.D : ℕ))ˣ, ((F.ψ h : ℤˣ) : ℤ) • katoLAMul Zl.L (katoSpP F n) (katoSpEh F n h) k := by
    rw [katoSpPsiA, katoNATAHom_congr _ _ (show katoSpPsiProjC Zl.L F n =
        (((2 ^ (katoLatIdx Zl.L + katoLatIdx' Zl.L) : ℕ) : ℤ)) • katoSpPsiProj Zl.L F n from rfl) _
        (katoEquiv_zsmul _ (katoSpPsiProj_equivariant Zl.L F n)),
      katoNATAHom_zsmul _ _ _ (katoSpPsiProj_equivariant Zl.L F n),
      katoNATAHom_congr _ _ (show katoSpPsiProj Zl.L F n = ∑ h : (ZMod (F.D : ℕ))ˣ, ((F.ψ h : ℤˣ) : ℤ) •
        katoShapMulG Zl.L.L (katoSpP F n : ℕ) (katoSpEh F n h) from rfl) _
        (katoEquiv_sum _ _ _ (fun h => katoShapMulG_equivariant Zl.L.L (katoL1Rep W Zl.L) (katoSpP F n)
          (katoSpEh F n h))),
      katoNATAHom_sum _ _ Finset.univ _ _
        (fun h => katoShapMulG_equivariant Zl.L.L (katoL1Rep W Zl.L) (katoSpP F n) (katoSpEh F n h))]
  rw [hP, katoHloc_zsmul, katoHloc_sum, AddSubgroupClass.coe_zsmul, Submodule.coe_sum]
  erw [Pi.smul_apply, Finset.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
  rw [AddSubgroupClass.coe_zsmul]
  rfl

/-- **The native specialization vector of the dyadic class** (no hypothesis). -/
theorem katoSpVec_zdDy :
    katoSpVec Zl hχ F n hn (katoSpY Zl zl hχ χo hχo F hψ hfac) =
      ∑ h : (ZMod (F.D : ℕ))ˣ, ((F.ψ h : ℤˣ) : ℤ) •
        Zl.expStarF (katoSpM F n) (katoLocAct Zl.L (katoSpP F n) (katoSpEh F n h)
          (Zl.zlocLvlN F.D F.hodd n)) := by
  rw [katoSpVec_apply, katoSpLoc_zdDy, ← Int.cast_smul_eq_zsmul ℤ_[2], ← TensorProduct.smul_tmul,
    katoSpScale]
  have h1 : (((((2 ^ (katoLatIdx Zl.L + katoLatIdx' Zl.L) : ℕ) : ℤ)) : ℤ_[2]) •
      ((2 : ℚ_[2]) ^ (katoLatIdx Zl.L + katoLatIdx' Zl.L))⁻¹ : ℚ_[2]) = 1 := by
    rw [← algebraMap_smul ℚ_[2], smul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)
  rw [h1, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℤ_[2], TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul, map_zsmul,
    katoSpZInner_eq, katoLocAct, LinearMap.baseChange_tmul]

/-- `g_h ∈ (ℤ/m)ˣ`, `≡ h mod D`, `≡ 1 mod 2^{n+2}`. -/
def katoSpCrtOdd (h : (ZMod (F.D : ℕ))ˣ) : (ZMod (katoSpM F n))ˣ :=
  (katoUnitsCast (katoSpM F n)).symm (katoSpEh F n h)

theorem katoSpCrtOdd_odd (h : (ZMod (F.D : ℕ))ˣ) :
    ZMod.unitsMap (Dvd.intro _ rfl : (F.D : ℕ) ∣ katoSpM F n) (katoSpCrtOdd F n h) = h := by
  rw [← katoUnitsCast_unitsMap _ _ (katoSpP_dvdD F n), katoSpCrtOdd, MulEquiv.apply_symm_apply, katoSpE_odd]

theorem katoSpCrtOdd_two (h : (ZMod (F.D : ℕ))ˣ) :
    ZMod.unitsMap (Dvd.intro_left _ rfl : 2 ^ (n + 2) ∣ katoSpM F n) (katoSpCrtOdd F n h) = 1 := by
  rw [← katoUnitsCast_unitsMap _ _ (katoSpP_dvd2 F n), katoSpCrtOdd, MulEquiv.apply_symm_apply, katoSpE_two]

/-- **Under `KatoExpStarEquivariant`**: the `ψ`-isotypic sum of Galois conjugates of `exp*(zlocLvlN)`. -/
theorem katoSpVec_zdDy_equiv (hE : KatoExpStarEquivariant Zl) :
    katoSpVec Zl hχ F n hn (katoSpY Zl zl hχ χo hχo F hψ hfac) =
      ∑ h : (ZMod (F.D : ℕ))ˣ, ((F.ψ h : ℤˣ) : ℤ) •
        katoCycAct Zl.Sf (katoSpM F n) (katoSpCrtOdd F n h)
          (Zl.expStarF (katoSpM F n) (Zl.zlocLvlN F.D F.hodd n)) := by
  rw [katoSpVec_zdDy]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← hE (katoSpM F n) (katoSpCrtOdd F n h), katoSpCrtOdd, MulEquiv.apply_symm_apply]

end ZD

end ZInQ.Manuscript.RC.KatoSupport
