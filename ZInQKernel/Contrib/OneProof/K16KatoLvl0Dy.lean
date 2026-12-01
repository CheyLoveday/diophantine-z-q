import ZInQKernel.Contrib.OneProof.K16KatoLvl0
import ZInQKernel.Contrib.OneProof.K16KatoLocTwistPsi

/-!
# The dyadic class at level `0`: the `χ_h`-part of Kato's `z_{4D′}`

Notation as in `K16KatoLocTwistPsi` (the localization of the dyadic class, `katoZDDyNat_loc`) and
`K16KatoLvl0` (the CRT transport of the level-`0` component of the odd tower to level `N = 4D′`).

For a dyadic twist `ψ₂` factoring through `G_0 = (ℤ/4)ˣ` (`hψ₂ : ψ₂ = ψ₄ ∘ (mod 4)`; for odd `h`,
`ψ₂ ∈ {1, χ₋₄}`):

* `katoCrtChar N D′ hN hodd ψ₄ ψ : (ℤ/N)ˣ →* ℤˣ`, `u ↦ ψ₄(u mod 4) · ψ(u mod D′)`;
  `katoCrtChar_spec` (PROVED): `χ = katoCrtChar ∘ κ_N` for `χ = χo · katoDyChar ψ₂`, `χo = ψ ∘ κ_{D′}`.
* `katoChiPartLvl0 … m`: the `χ_h`-part of the level-`N` local layer, `H¹(Res_ι Φ_{ψ_N})` with
  Kato's coefficient map `Φ_{ψ_N} : L(1) ⊗ ℤ₂[(ℤ/N)ˣ] → T₂E′(χ)`, `v ⊗ [a] ↦ ψ_N(a) ι v`.
* `katoPhiLat_lvl0J` (PROVED): `Φ_{ψ_N} ∘ J_c = ψ₄(c) · Φ_ψ` for the CRT maps `J_c` of `K16KatoLvl0`.
* `katoLvl0Dy_coeff` (PROVED): the coefficient identity
  `proj₀ ≫ katoLvl0Phi ≫ Φ_{ψ_N} = katoDyPhi` (`Φ_ψ ⊗ ℤ[G_1]`, the pointwise twist by `ψ₂`, the
  augmentation) at level `1`.
* **`katoZDDyNat_loc_lvl0`** (PROVED): the level-`0` augmented localization of the dyadic class
  `katoZDDyNat … D′ ψ hψ` at layer `m` is `H¹(Res_ι e_m)` of the `χ_h`-part of
  `katoLvl0Layer Z.L D′ N hN hodd (Z.z D′) m` — the `m`-th layer of `zlocLvlAt` (Kato's `z_{4D′}`,
  the level-`0` component of the odd tower `Z.z D′`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoTwist

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

section Char

variable (N D' : ℕ) [NeZero N] [NeZero D'] (hN : N = 4 * D') (hodd : Odd D')

/-- **The level-`N` character** `u ↦ ψ₄(u mod 4) · ψ(u mod D′)`. -/
def katoCrtChar (ψ₄ : (ZMod 4)ˣ →* ℤˣ) (ψ : (ZMod D')ˣ →* ℤˣ) : (ZMod N)ˣ →* ℤˣ :=
  ((ψ₄.comp (MonoidHom.fst _ _)) * (ψ.comp (MonoidHom.snd _ _))).comp
    (katoCrtE N D' hN hodd).symm.toMonoidHom

omit [NeZero D'] in
theorem katoCrtChar_crt (ψ₄ : (ZMod 4)ˣ →* ℤˣ) (ψ : (ZMod D')ˣ →* ℤˣ) (a : (ZMod 4)ˣ)
    (g : (ZMod D')ˣ) : katoCrtChar N D' hN hodd ψ₄ ψ (katoCrtE N D' hN hodd (a, g)) = ψ₄ a * ψ g := by
  simp [katoCrtChar]

/-- **`χ = katoCrtChar ∘ κ_N`** for `χ = χo · katoDyChar ψ₂`, `χo = ψ ∘ κ_{D′}`, `ψ₂ = ψ₄ ∘ (mod 4)`. -/
theorem katoCrtChar_spec (ψ₄ : (ZMod 4)ˣ →* ℤˣ) (ψ : (ZMod D')ˣ →* ℤˣ) (ψ₂ : FullGroup 1 →* ℤˣ)
    (hψ₂ : ψ₂ = ψ₄.comp (ZMod.unitsMap (by norm_num : 4 ∣ 8)))
    (χo χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD D' σ))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψ₂ σ) (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    χ σ = katoCrtChar N D' hN hodd ψ₄ ψ (katoCycD N σ) := by
  rw [katoCycD_crt N D' hN hodd σ, katoCrtChar_crt, hfac, hψ, katoDyChar, MonoidHom.comp_apply, hψ₂,
    MonoidHom.comp_apply, katoCycD_unitsMap, mul_comm]

end Char

section Lin

open ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'}
  (L : KatoLattice W) (cE : ℕ) (idx : ∀ v ∈ L.L, (2 : ℤ_[2]) ^ cE • v ∈ katoTateLat W)
  (N D' : ℕ) [NeZero N] [NeZero D'] (hN : N = 4 * D') (hodd : Odd D')

theorem katoPsiLift_single {D : ℕ} (ψ : (ZMod D)ˣ →* ℤˣ) (g : (ZMod D)ˣ) (r : ℤ_[2]) :
    katoPsiLift ψ (MonoidAlgebra.single g r) = r * (((ψ g : ℤˣ) : ℤ) : ℤ_[2]) := by
  rw [katoPsiLift, MonoidAlgebra.lift_single, katoPsiZ2_apply, smul_eq_mul]

omit [NeZero D'] in
/-- **`Φ_{ψ_N} ∘ J_c = ψ₄(c) · Φ_ψ`.** -/
theorem katoPhiLat_lvl0J (ψ₄ : (ZMod 4)ˣ →* ℤˣ) (ψ : (ZMod D')ˣ →* ℤˣ) (c : katoTowG 0)
    (t : katoShapT L.L D') :
    katoPhiLat L cE idx (katoCrtChar N D' hN hodd ψ₄ ψ) (katoLvl0J L.L N D' hN hodd c t) =
      (((ψ₄ (deltaCChi 0 c) : ℤˣ) : ℤ) : ℤ_[2]) • katoPhiLat L cE idx ψ t := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, smul_add]
  | tmul v y =>
    change katoPhiLat L cE idx _ (v ⊗ₜ katoLvl0Iota N D' hN hodd c y) = _
    rw [katoPhiLat_tmul, katoPhiLat_tmul, smul_smul]
    congr 1
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, mul_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
    | single g r =>
      rw [katoLvl0Iota_single, katoPsiLift_single, katoPsiLift_single, katoCrtChar_crt, Units.val_mul,
        Int.cast_mul]
      ring

end Lin

section Red

/-- `ψ₂(c₁ x) = ψ₄(c₀ (res x))` for `ψ₂ = ψ₄ ∘ (mod 4)`. -/
theorem katoPsiCG_one_of_four (ψ₄ : (ZMod 4)ˣ →* ℤˣ) (ψ₂ : FullGroup 1 →* ℤˣ)
    (hψ₂ : ψ₂ = ψ₄.comp (ZMod.unitsMap (by norm_num : 4 ∣ 8))) (x : katoTowG 1) :
    katoPsiCG ψ₂ 1 x = ((ψ₄ (deltaCChi 0 (katoTowRes 0 x)) : ℤˣ) : ℤ) := by
  rw [katoPsiCG, katoPsiC_succ, hψ₂, MonoidHom.comp_apply, katoKO_chi_res 0 x]
  congr 2
  apply Units.ext
  change (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4))
      ((ZMod.castHom _ (ZMod (2 ^ (0 + 1 + 2)))) (deltaCChi (0 + 1) x : ZMod (2 ^ (0 + 1 + 2)))) =
    (ZMod.castHom _ (ZMod (2 ^ (0 + 2)))) (deltaCChi (0 + 1) x : ZMod (2 ^ (0 + 1 + 2)))
  rw [← RingHom.comp_apply]
  exact congrArg (fun f : ZMod (2 ^ (0 + 1 + 2)) →+* ZMod 4 => f (deltaCChi (0 + 1) x : _))
    (RingHom.ext_zmod _ _)

end Red

section DyLvl0

open ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]
  (Z : KatoZetaData W M) (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (ψ₂ : FullGroup 1 →* ℤˣ)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψ₂ σ)

/-- **The `χ_h`-part of the level-`N` local layer**: `H¹(Res_ι Φ_{ψ_N})`, `ψ_N = katoCrtChar`. -/
def katoChiPartLvl0 (D' : ℕ+) (hodd : Odd (D' : ℕ)) (ψ₄ : (ZMod 4)ˣ →* ℤˣ)
    (ψ : (ZMod D')ˣ →* ℤˣ)
    (hψN : ∀ σ, χ σ = katoCrtChar (Nat.toPNat' (4 * (D' : ℕ))) D' (katoToPNat'_four D') hodd ψ₄ ψ
      (katoCycD (Nat.toPNat' (4 * (D' : ℕ))) σ)) (m : ℕ) :=
  (katoKLHq 1).map (katoLCResDecomp.map
    (katoNATAHom (katoShapCont (Nat.toPNat' (4 * (D' : ℕ))) (katoL1Cont Z.L))
      (katoRTTwistRep_cont χ hχ)
      (katoPhiLat_equivariant Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) _ χ hψN) m))

/-- **The coefficient identity at level `1`**: `proj₀ ≫ katoLvl0Phi ≫ Φ_{ψ_N} = katoDyPhi`. -/
theorem katoLvl0Dy_coeff (D' : ℕ+) (hodd : Odd (D' : ℕ)) (ψ : (ZMod D')ˣ →* ℤˣ)
    (hψ : ∀ σ, χo σ = ψ (katoCycD D' σ)) (ψ₄ : (ZMod 4)ˣ →* ℤˣ)
    (hψ₂ : ψ₂ = ψ₄.comp (ZMod.unitsMap (by norm_num : 4 ∣ 8))) (m : ℕ) :
    (katoKOBProj 0).app (katoZA Z D' m) ≫
        katoLvl0PhiL Z.L D' (Nat.toPNat' (4 * (D' : ℕ))) (katoToPNat'_four D') hodd m ≫
          katoNATAHom (katoShapCont (Nat.toPNat' (4 * (D' : ℕ))) (katoL1Cont Z.L))
            (katoRTTwistRep_cont χ hχ)
            (katoPhiLat_equivariant Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) _ χ
              (katoCrtChar_spec _ D' (katoToPNat'_four D') hodd ψ₄ ψ ψ₂ hψ₂ χo χ hψ hfac)) m =
      katoDyPhi Z χo hχo ψ₂ χ hχ hfac D' ψ hψ m := by
  classical
  ext f
  change katoNATLevelHom (katoShapRho Z.L.L (katoL1Rep W Z.L) (Nat.toPNat' (4 * (D' : ℕ))))
      (katoRTTwistRep E' χ) (katoPhiLat Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) _) m
      (∑ y : katoTowG 0, katoLvl0JQ Z.L.L (katoL1Rep W Z.L) _ D' (katoToPNat'_four D') hodd y m
        (∑ᶠ x, if katoTowRes 0 x = y then f x else 0)) =
    ∑ᶠ x, katoPsiCG ψ₂ 1 x • katoTwCast (ellTate E' katoGTOmega) m (katoRTTwistRep E' χo)
      (katoRTTwistRep E' χ) (katoNATLevelHom (katoShapRho Z.L.L (katoL1Rep W Z.L) D')
        (katoRTTwistRep E' χo) (katoPhiLat Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) ψ) m (f x))
  simp only [finsum_eq_sum_of_fintype, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (katoTowRes 0 x) (fun y _ hy => by
    simp only [Ne.symm hy, ↓reduceIte, map_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  obtain ⟨t, ht⟩ := katoNATMk_surjective _ _ m (f x)
  rw [← ht, katoLvl0JQ_mk, katoNATLevelHom_mk, katoNATLevelHom_mk, katoTwCast_mk,
    katoPhiLat_lvl0J, katoPsiCG_one_of_four ψ₄ ψ₂ hψ₂ x]
  change (Submodule.Quotient.mk _ : ellTate E' katoGTOmega ⧸ katoNATPow _ m) =
    _ • Submodule.Quotient.mk _
  rw [Submodule.Quotient.mk_smul, Int.cast_smul_eq_zsmul]
  rfl

/-- Pushing `loc₂` along a coefficient map. -/
theorem katoLocRes2_push (q : ℕ) {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (a : N ⟶ N')
    (X : (katoK16HqY ℚ M q).obj ((katoKOSheaf M).obj N)) :
    ((katoKLHq q).map (katoLCResDecomp.map a)).hom ((katoLocRes2 M q N).hom X) =
      (katoLocRes2 M q N').hom (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map a)).hom X) := by
  have h := congrArg (fun F => F.hom X) (katoLocRes2_naturality M q a)
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
  exact h.symm

/-- Pushing a global descent along a coefficient map. -/
theorem katoGlobDescG_push (q n m : ℕ) {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    {N' N'' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (φ : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj (A m) ⟶ N') (a : N' ⟶ N'')
    (y : katoKOLevel M q A n m) :
    ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map a)).hom (katoGlobDescG M q n m φ y) =
      katoGlobDescG M q n m (φ ≫ a) y := by
  simp only [katoGlobDescG, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
    Functor.map_comp]

/-- **The dyadic class at level `0`**: its augmented localization is the tower-isomorphism transport
of the `χ_h`-part of the `m`-th layer of `zlocLvlAt` (Kato's `z_{4D′}`). -/
theorem katoZDDyNat_loc_lvl0 (D' : ℕ+) (hodd : Odd (D' : ℕ)) (ψ : (ZMod D')ˣ →* ℤˣ)
    (hψ : ∀ σ, χo σ = ψ (katoCycD D' σ)) (ψ₄ : (ZMod 4)ˣ →* ℤˣ)
    (hψ₂ : ψ₂ = ψ₄.comp (ZMod.unitsMap (by norm_num : 4 ∣ 8))) (m : ℕ) :
    katoLocDesc 1 (concA E' χ hχ) m
        ((katoR1LocGen M 1 (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ)
          (katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D' ψ hψ :
            katoNAHMod M 1 (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ)) :
            katoKLH 1 (katoR1B (concA E' χ hχ)) (katoR1u (concA E' χ hχ) (concτA E' χ hχ))).1 0 m) =
      ((katoKLHq 1).map (katoLCResDecomp.map (katoDyE χ hχ m).hom)).hom
        ((katoChiPartLvl0 Z χ hχ D' hodd ψ₄ ψ
          (katoCrtChar_spec _ D' (katoToPNat'_four D') hodd ψ₄ ψ ψ₂ hψ₂ χo χ hψ hfac) m).hom
          (katoLvl0Layer Z.L D' (Nat.toPNat' (4 * (D' : ℕ))) (katoToPNat'_four D') hodd (Z.z D') m)) := by
  rw [katoZDDyNat_loc]
  congr 1
  refine (katoLocDescG_level' M 1 1 m (A := katoZA Z D') _ _).trans ?_
  rw [katoLvl0Layer_eq]
  refine Eq.trans ?_ (katoLocRes2_push (M := M) 1 _ _).symm
  congr 1
  rw [katoGlobDescG_push]
  have hy := ((Z.z D' : katoKOH M 1 (katoZA Z D') (katoZt Z D')).2 0 m).1
  refine Eq.trans ?_ (congrArg (katoGlobDescG M 1 0 m _) hy)
  refine Eq.trans ?_ (katoGlobDescG_tn M 1 0 m _ _).symm
  rw [katoLvl0Dy_coeff Z χo hχo ψ₂ χ hχ hfac D' hodd ψ hψ ψ₄ hψ₂ m]

end DyLvl0

end ZInQ.Manuscript.RC.KatoSupport
