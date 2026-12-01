import ZInQKernel.Contrib.OneProof.K16KatoSpLvlN

/-!
# The native specialization of the dyadic class is the `ψ`-part of `zlocLvlN`

For `F : KatoChiFac χ`, `χo = ψ ∘ κ_D`, `n ≥ 1`, `P = Nat.toPNat' (D · 2^{n+2})`:

* `katoSpCI` (PROVED, the coefficient identity at level `n`):
  `(Φ_ψ ⊗ ℤ[G_n]) ≫ (pointwise ψ₂-twist) ≫ Φ_n = (CRT map J) ≫ 2^{cE+c'} · P_ψ`, where
  `P_ψ = id ⊗ Σ_{h ∈ (ℤ/D)ˣ} ψ(h)·[E(1, h)]` (the `ψ`-isotypic projector, unnormalized).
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

theorem katoPsiCG_of_le (ψb : FullGroup 1 →* ℤˣ) {n : ℕ} (hn : 1 ≤ n) (x : katoTowG n) :
    katoPsiCG ψb n x = ((ψb (katoKOGroupRed hn (deltaCChi n x)) : ℤˣ) : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [katoPsiCG, katoPsiC_succ]

theorem katoUnits_sq (u : ℤˣ) : (u : ℤ) * u = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

section Lin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} (L : KatoLattice W)

/-- `κ' ∘ ι = 2^{cE + c'}` on `L(1)`. -/
theorem katoTateProj_incl (v : L.L) :
    katoTateProj L (katoTateIncl L (katoLatIdx L) (katoLatIdx_spec L) v) =
      ((2 : ℤ_[2]) ^ (katoLatIdx L + katoLatIdx' L)) • v := by
  apply Subtype.ext
  change (2 : ℤ_[2]) ^ katoLatIdx' L • katoTateMap W (katoTateIncl L (katoLatIdx L) (katoLatIdx_spec L) v) = _
  rw [katoTateMap_katoTateIncl, smul_smul, ← pow_add, add_comm]
  rfl

end Lin

section CI

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} (L : KatoLattice W)
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ} (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (F : KatoChiFac χ) (hψ : ∀ σ, χo σ = F.ψ (katoCycD F.D σ))
  (hfac : ∀ σ, χ σ = χo σ * katoDyChar F.ψ₂ σ) (n : ℕ) (hn : 1 ≤ n)

/-- `E(t, g)` at `P`. -/
abbrev katoSpE (p : (ZMod (2 ^ (n + 2)))ˣ × (ZMod (F.D : ℕ))ˣ) : (ZMod (katoSpP F n : ℕ))ˣ :=
  katoCrtEN (katoSpP F n : ℕ) F.D n (katoToPNat_lvlN F.D n) F.hodd p

/-- `P_ψ = id ⊗ Σ_h ψ(h) [E(1, h)]`. -/
def katoSpPsiProj : katoShapT L.L (katoSpP F n : ℕ) →ₗ[ℤ_[2]] katoShapT L.L (katoSpP F n : ℕ) :=
  ∑ h : (ZMod (F.D : ℕ))ˣ, ((F.ψ h : ℤˣ) : ℤ) • katoShapMulG L.L (katoSpP F n : ℕ) (katoSpE F n (1, h))

omit [E'.IsElliptic] in
theorem katoSpPsiProj_equivariant :
    KatoEquivariant (katoSpPsiProj L F n) (katoShapRho L.L (katoL1Rep W L) (katoSpP F n : ℕ))
      (katoShapRho L.L (katoL1Rep W L) (katoSpP F n : ℕ)) :=
  ⟨fun σ t => by
    rw [katoSpPsiProj, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul,
      (katoShapMulG_equivariant L.L (katoL1Rep W L) _ _).comm]⟩

/-- **The fibre of `a ↦ x_a` over `x`**, parametrized by `(ℤ/D)ˣ`. -/
theorem katoSpX_crt (x : katoTowG n) (g : (ZMod (F.D : ℕ))ˣ) :
    katoSpX F n (katoSpE F n (deltaCChi n x, g)) = x := by
  rw [katoSpX]
  have h := congrArg Prod.fst (katoCrtHomN_E (katoSpP F n : ℕ) F.D n (katoToPNat_lvlN F.D n) F.hodd
    (deltaCChi n x, g))
  change ZMod.unitsMap _ _ = _ at h
  rw [show katoSpP_dvd2 F n = katoCrtN_dvd2 (katoSpP F n : ℕ) F.D n (katoToPNat_lvlN F.D n) from rfl, h,
    MulEquiv.symm_apply_apply]


theorem katoSpE_two (p : (ZMod (2 ^ (n + 2)))ˣ × (ZMod (F.D : ℕ))ˣ) :
    ZMod.unitsMap (katoSpP_dvd2 F n) (katoSpE F n p) = p.1 :=
  congrArg Prod.fst (katoCrtHomN_E (katoSpP F n : ℕ) F.D n (katoToPNat_lvlN F.D n) F.hodd p)

theorem katoSpE_odd (p : (ZMod (2 ^ (n + 2)))ˣ × (ZMod (F.D : ℕ))ˣ) :
    ZMod.unitsMap (katoSpP_dvdD F n) (katoSpE F n p) = p.2 :=
  congrArg Prod.snd (katoCrtHomN_E (katoSpP F n : ℕ) F.D n (katoToPNat_lvlN F.D n) F.hodd p)

theorem katoSpE_hom (a : (ZMod (katoSpP F n : ℕ))ˣ) :
    katoSpE F n (ZMod.unitsMap (katoSpP_dvd2 F n) a, ZMod.unitsMap (katoSpP_dvdD F n) a) = a :=
  katoCrtEN_hom (katoSpP F n : ℕ) F.D n (katoToPNat_lvlN F.D n) F.hodd a

theorem katoSpUnits8 (a : (ZMod (katoSpP F n : ℕ))ˣ) :
    ZMod.unitsMap (katoSpP_dvd8 F n hn) a = katoKOGroupRed hn (ZMod.unitsMap (katoSpP_dvd2 F n) a) := by
  apply Units.ext
  change ZMod.castHom (katoSpP_dvd8 F n hn) (ZMod 8) (a : ZMod (katoSpP F n : ℕ)) =
    ZMod.castHom (katoKO_dvd_group hn) (ZMod (2 ^ (1 + 2)))
      (ZMod.castHom (katoSpP_dvd2 F n) (ZMod (2 ^ (n + 2))) (a : ZMod (katoSpP F n : ℕ)))
  rw [← RingHom.comp_apply]
  exact RingHom.congr_fun (RingHom.ext_zmod _ _) _

/-- `χ_P(E(t, d)) = ψ(d) · ψ₂(t mod 8)`. -/
theorem katoSpChi_E (t : (ZMod (2 ^ (n + 2)))ˣ) (d : (ZMod (F.D : ℕ))ˣ) :
    katoSpChi F n hn (katoSpE F n (t, d)) = F.ψ d * F.ψ₂ (katoKOGroupRed hn t) := by
  rw [katoSpChi, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, katoSpE_odd,
    katoSpUnits8, katoSpE_two]

/-- The `ℤ`-coefficient identity behind the coefficient identity. -/
theorem katoSpCoeff_int (x : katoTowG n) (h g : (ZMod (F.D : ℕ))ˣ) :
    ((katoSpChi F n hn (katoSpE F n (deltaCChi n x, h * g)) : ℤˣ) : ℤ) * katoPsiCG F.ψ₂ n x *
      ((F.ψ g : ℤˣ) : ℤ) = ((F.ψ h : ℤˣ) : ℤ) := by
  rw [katoSpChi_E, katoPsiCG_of_le F.ψ₂ hn, map_mul, Units.val_mul, Units.val_mul]
  have hB := katoUnits_sq (F.ψ g)
  have hC := katoUnits_sq (F.ψ₂ (katoKOGroupRed hn (deltaCChi n x)))
  linear_combination (((F.ψ h : ℤˣ) : ℤ) * (F.ψ₂ (katoKOGroupRed hn (deltaCChi n x)) : ℤ) *
    (F.ψ₂ (katoKOGroupRed hn (deltaCChi n x)) : ℤ)) * hB + ((F.ψ h : ℤˣ) : ℤ) * hC

open Classical in
/-- The fibre `{a : x_a = x}`. -/
abbrev katoSpFib (x : katoTowG n) : Finset (ZMod (katoSpP F n : ℕ))ˣ :=
  Finset.univ.filter fun a => katoSpX F n a = x

/-- **The linear identity**: on `T ⊗ ℤ₂[(ℤ/D)ˣ]`,
`Σ_{x_a = x} χ_P(a) ψ₂(x) · λ_a ∘ Φ_ψ = 2^{cE+c'} · P_ψ ∘ J_x`. -/
theorem katoSpLin (x : katoTowG n) (t : katoShapT L.L (F.D : ℕ)) :
    ∑ a ∈ katoSpFib F n x, (((katoSpChi F n hn a : ℤˣ) : ℤ) * katoPsiCG F.ψ₂ n x) •
        katoSpLam L F n a (katoPhiLat L (katoLatIdx L) (katoLatIdx_spec L) F.ψ t) =
      ((2 : ℤ_[2]) ^ (katoLatIdx L + katoLatIdx' L)) •
        katoSpPsiProj L F n (katoLvlNJ L.L (katoSpP F n : ℕ) F.D n (katoToPNat_lvlN F.D n) F.hodd x t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add, smul_add, Finset.sum_add_distrib]
    rw [ha, hb]
  | tmul v y =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, smul_zero, Finset.sum_const_zero]
    | add y₁ y₂ h₁ h₂ =>
      simp only [TensorProduct.tmul_add, map_add, smul_add, Finset.sum_add_distrib]
      rw [h₁, h₂]
    | single g r =>
      have hT : ∀ (a : (ZMod (katoSpP F n : ℕ))ˣ) (s : ℤ_[2]),
          v ⊗ₜ[ℤ_[2]] MonoidAlgebra.single a s = s • (v ⊗ₜ[ℤ_[2]] MonoidAlgebra.single a (1 : ℤ_[2])) :=
        fun a s => by rw [← TensorProduct.tmul_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hL : ∀ a, katoSpLam L F n a (katoPhiLat L (katoLatIdx L) (katoLatIdx_spec L) F.ψ
          (v ⊗ₜ MonoidAlgebra.single g r)) =
          (r * (((F.ψ g : ℤˣ) : ℤ) : ℤ_[2]) * (2 : ℤ_[2]) ^ (katoLatIdx L + katoLatIdx' L)) •
            (v ⊗ₜ[ℤ_[2]] MonoidAlgebra.single a (1 : ℤ_[2])) := fun a => by
        rw [katoPhiLat_tmul, katoPsiLift_single, map_smul, katoSpLam_apply, katoTateProj_incl,
          ← TensorProduct.smul_tmul', smul_smul]
      rw [Finset.sum_congr rfl fun a _ => congrArg _ (hL a)]
      rw [katoSpPsiProj, LinearMap.sum_apply, Finset.smul_sum]
      symm
      refine Finset.sum_nbij' (fun h => katoSpE F n (deltaCChi n x, h * g))
        (fun a => ZMod.unitsMap (katoSpP_dvdD F n) a * g⁻¹) (fun h _ => ?_) (fun a _ => Finset.mem_univ _)
        (fun h _ => ?_) (fun a ha => ?_) (fun h _ => ?_)
      · simp only [katoSpFib, Finset.mem_filter, Finset.mem_univ, true_and]
        exact katoSpX_crt F n x (h * g)
      · rw [katoSpE_odd, mul_inv_cancel_right]
      · simp only [katoSpFib, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have h2 : ZMod.unitsMap (katoSpP_dvd2 F n) a = deltaCChi n x := by
          rw [← ha, katoSpX, MulEquiv.apply_symm_apply]
        rw [inv_mul_cancel_right, ← h2, katoSpE_hom]
      · rw [LinearMap.smul_apply, katoLvlNJ, TensorProduct.map_tmul, LinearMap.id_apply,
          katoLvlNIota_single, katoShapMulG_tmul, katoShapGRMul_apply, MonoidAlgebra.of_apply,
          MonoidAlgebra.single_mul_single, one_mul, ← map_mul, Prod.mk_mul_mk, one_mul, hT]
        simp only [← Int.cast_smul_eq_zsmul ℤ_[2], smul_smul]
        congr 1
        have hc := congrArg (fun z : ℤ => (z : ℤ_[2])) (katoSpCoeff_int F n hn x h g)
        simp only [Int.cast_mul] at hc
        rw [← hc]
        push_cast
        ring


/-- `2^{cE+c'} · P_ψ`. -/
def katoSpPsiProjC : katoShapT L.L (katoSpP F n : ℕ) →ₗ[ℤ_[2]] katoShapT L.L (katoSpP F n : ℕ) :=
  (((2 ^ (katoLatIdx L + katoLatIdx' L) : ℕ) : ℤ)) • katoSpPsiProj L F n

theorem katoSpPsiProjC_equivariant :
    KatoEquivariant (katoSpPsiProjC L F n) (katoShapRho L.L (katoL1Rep W L) (katoSpP F n : ℕ))
      (katoShapRho L.L (katoL1Rep W L) (katoSpP F n : ℕ)) :=
  ⟨fun σ t => by
    rw [katoSpPsiProjC, LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul,
      (katoSpPsiProj_equivariant L F n).comm]⟩

/-- `2^{cE+c'} · P_ψ` on the coefficient tower. -/
abbrev katoSpPsiA (k : ℕ) : katoLA L (katoSpP F n) k ⟶ katoLA L (katoSpP F n) k :=
  katoNATAHom (katoShapCont (katoSpP F n) (katoL1Cont L)) (katoShapCont (katoSpP F n) (katoL1Cont L))
    (katoSpPsiProjC_equivariant L F n) k

include hψ in
/-- **The coefficient identity at level `n`.** -/
theorem katoSpCI (k : ℕ) :
    (galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map
        (katoNATAHom (katoShapCont F.D (katoL1Cont L)) (katoRTTwistRep_cont χo hχo)
          (katoPhiLat_equivariant L (katoLatIdx L) (katoLatIdx_spec L) F.ψ χo hψ) k) ≫
      katoPsiPhi F.ψ₂ (katoDyChar F.ψ₂) (katoDyChar_spec F.ψ₂) (ellTate E' katoGTOmega)
        (katoRTTwistRep E' χo) (katoRTTwistRep E' χ) (katoDy_hρ χo F.ψ₂ χ hfac)
        (katoRTTwistRep_cont χo hχo) (katoRTTwistRep_cont χ hχ) n k (Or.inl hn) ≫
      katoSpPhi hχ F n hn k (L := L) =
    katoLvlNPhiL L F.D (katoSpP F n) n (katoToPNat_lvlN F.D n) F.hodd k ≫ katoSpPsiA L F n k := by
  classical
  ext f
  change (∑ a : (ZMod (katoSpP F n : ℕ))ˣ, ((katoSpChi F n hn a : ℤˣ) : ℤ) •
      katoSpQ L F n a k (katoPsiCG F.ψ₂ n (katoSpX F n a) • katoTwCast (ellTate E' katoGTOmega) k
        (katoRTTwistRep E' χo) (katoRTTwistRep E' χ)
        (katoNATLevelHom (katoShapRho L.L (katoL1Rep W L) F.D) (katoRTTwistRep E' χo)
          (katoPhiLat L (katoLatIdx L) (katoLatIdx_spec L) F.ψ) k (f (katoSpX F n a))))) =
    katoNATLevelHom (katoShapRho L.L (katoL1Rep W L) (katoSpP F n : ℕ))
      (katoShapRho L.L (katoL1Rep W L) (katoSpP F n : ℕ)) (katoSpPsiProjC L F n) k
      (∑ x : katoTowG n, katoLvlNJQ L.L (katoL1Rep W L) (katoSpP F n : ℕ) F.D n
        (katoToPNat_lvlN F.D n) F.hodd x k (f x))
  rw [map_sum, ← Finset.sum_fiberwise Finset.univ (katoSpX F n)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hfib : ∀ a ∈ Finset.univ.filter (fun a => katoSpX F n a = x),
      ((katoSpChi F n hn a : ℤˣ) : ℤ) • katoSpQ L F n a k (katoPsiCG F.ψ₂ n (katoSpX F n a) •
        katoTwCast (ellTate E' katoGTOmega) k (katoRTTwistRep E' χo) (katoRTTwistRep E' χ)
          (katoNATLevelHom (katoShapRho L.L (katoL1Rep W L) F.D) (katoRTTwistRep E' χo)
            (katoPhiLat L (katoLatIdx L) (katoLatIdx_spec L) F.ψ) k (f (katoSpX F n a)))) =
      ((katoSpChi F n hn a : ℤˣ) : ℤ) • katoSpQ L F n a k (katoPsiCG F.ψ₂ n x •
        katoTwCast (ellTate E' katoGTOmega) k (katoRTTwistRep E' χo) (katoRTTwistRep E' χ)
          (katoNATLevelHom (katoShapRho L.L (katoL1Rep W L) F.D) (katoRTTwistRep E' χo)
            (katoPhiLat L (katoLatIdx L) (katoLatIdx_spec L) F.ψ) k (f x))) := fun a ha => by
    rw [(Finset.mem_filter.mp ha).2]
  rw [Finset.sum_congr rfl hfib]
  obtain ⟨t, ht⟩ := katoNATMk_surjective _ _ k (f x)
  rw [← ht]
  have key := katoSpLin L F n hn x t
  change (∑ a ∈ Finset.univ.filter (fun a => katoSpX F n a = x), ((katoSpChi F n hn a : ℤˣ) : ℤ) •
      (katoNATPow (katoShapT L.L (katoSpP F n : ℕ)) k).mkQ (katoSpLam L F n a
        (katoPsiCG F.ψ₂ n x • katoPhiLat L (katoLatIdx L) (katoLatIdx_spec L) F.ψ t))) =
    (katoNATPow (katoShapT L.L (katoSpP F n : ℕ)) k).mkQ (katoSpPsiProjC L F n
      (katoLvlNJ L.L (katoSpP F n : ℕ) F.D n (katoToPNat_lvlN F.D n) F.hodd x t))
  rw [katoSpPsiProjC, LinearMap.smul_apply,
    show ((((2 ^ (katoLatIdx L + katoLatIdx' L) : ℕ) : ℤ)) • katoSpPsiProj L F n
      (katoLvlNJ L.L (katoSpP F n : ℕ) F.D n (katoToPNat_lvlN F.D n) F.hodd x t)) =
        ((2 : ℤ_[2]) ^ (katoLatIdx L + katoLatIdx' L)) • katoSpPsiProj L F n
          (katoLvlNJ L.L (katoSpP F n : ℕ) F.D n (katoToPNat_lvlN F.D n) F.hodd x t) by
      rw [← Int.cast_smul_eq_zsmul ℤ_[2]]; push_cast; rfl,
    ← key, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul, map_zsmul, mul_comm, mul_zsmul, map_zsmul, map_zsmul]
  exact smul_comm _ _ _

end CI

end ZInQ.Manuscript.RC.KatoSupport
