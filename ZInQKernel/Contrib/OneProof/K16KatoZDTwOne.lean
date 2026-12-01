import ZInQKernel.Contrib.OneProof.K16KatoZDTw
import ZInQKernel.Contrib.OneProof.K16KatoDyadic

/-! # The `D = 1` twisted class and `y_{2^∞}`: the bridge for the transported 13.4(2)

* `katoShapAug T : T ⊗ ℤ₂[(ℤ/1)ˣ] → T` (the augmentation, an isomorphism with inverse
  `katoShapUnaug`), equivariant for `katoShapRho T ρ 1` and `ρ`; `katoShapAugH`, its `𝐇¹`, a
  `fullIwasawaRing`-linear equivalence `katoShapAugEquiv` (`katoNATHMap_id`).
* `katoShapAugH_twProj`: `aug ∘ proj_{D→1} ∘ katoTwH_ψ = Φ_ψ` on `𝐇¹(L(1)_D)`.
* **`katoZDTwClass_one`**: `katoShapAugH (katoZDTwClass Z χ hχ ψ hψ 1) = katoZDPhiH Z χ hχ d ψ hψ (Z.z d)`.
* `KatoNorm812c` (premise `cd ⊥ 6N`, from (8.1.2) via (8.1.3)), `katoNorm812_of_six`,
  `katoCoprime_two_of_six`.
* **`katoZDDyNat_eq_psi`**: `y = towerIso (Ψ (katoShapAugH (katoZDTwClass … 1)))`, `Ψ = katoDyPsi`
  (lane (a)'s `katoPsiTwH`), the class with dyadic twist of `katoZDE1_dyHE1`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16KatoModular ZInQ.Contrib.K16KatoTwist

section Id

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent ZInQ.Contrib.HochschildSerre

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

variable (M : ℕ) [NeZero M] {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
  {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)} (hc : KatoContinuous T ρ)

theorem katoEquivariant_id : KatoEquivariant (LinearMap.id : T →ₗ[ℤ_[2]] T) ρ ρ :=
  ⟨fun _ _ => rfl⟩

/-- **`𝐇^q(id) = id`.** -/
theorem katoNATHMap_id (q : ℕ) (x : katoNATH M T ρ hc q) :
    katoNATHMap M hc hc (katoEquivariant_id (ρ := ρ)) q x = x := by
  have hid : ∀ m, katoNATAHom hc hc (katoEquivariant_id (ρ := ρ)) m = 𝟙 _ := by
    intro m
    apply DiscMod.hom_ext
    intro y
    obtain ⟨z, rfl⟩ := katoNATMk_surjective T ρ m y
    rfl
  have h1 := katoNAHModMap_congr M q (katoNATA_tors T ρ hc) (katoNATA_tors T ρ hc)
    (katoNATAHom_comm hc hc (katoEquivariant_id (ρ := ρ))) (f' := fun m => 𝟙 _)
    (fun m => by rw [Category.id_comp, Category.comp_id]) hid
  change (katoNAHModMap M q _ _ _).hom x = x
  rw [h1]
  apply Subtype.ext
  funext n m
  change (katoKOKatoMap M q n ((katoKOSheaf M).map (𝟙 _))).hom _ = _
  rw [katoKOKatoMap]
  erw [CategoryTheory.Functor.map_id]
  rfl

end Id

section Aug

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))

/-- The augmentation `ℤ₂[(ℤ/1)ˣ] → ℤ₂`. -/
abbrev katoAug1 : katoShapGR 1 →ₐ[ℤ_[2]] ℤ_[2] := katoPsiLift (1 : (ZMod 1)ˣ →* ℤˣ)

theorem katoAug1_of (g : (ZMod 1)ˣ) : katoAug1 (MonoidAlgebra.of ℤ_[2] (ZMod 1)ˣ g) = 1 := by
  rw [katoPsiLift_of, MonoidHom.one_apply, Units.val_one, Int.cast_one]

theorem katoGR1_eq (y : katoShapGR 1) : katoAug1 y • (1 : katoShapGR 1) = y := by
  induction y using MonoidAlgebra.induction_on with
  | of g =>
    rw [katoAug1_of, one_smul, Subsingleton.elim g 1, map_one]
  | add a b ha hb => rw [map_add, add_smul, ha, hb]
  | smul r a ha => rw [map_smul, smul_eq_mul, mul_smul, ha]

/-- **The augmentation** `T ⊗ ℤ₂[(ℤ/1)ˣ] → T`. -/
def katoShapAug : katoShapT T 1 →ₗ[ℤ_[2]] T :=
  (TensorProduct.rid ℤ_[2] T).toLinearMap ∘ₗ TensorProduct.map LinearMap.id katoAug1.toLinearMap

theorem katoShapAug_tmul (v : T) (y : katoShapGR 1) : katoShapAug T (v ⊗ₜ y) = katoAug1 y • v := by
  change TensorProduct.rid ℤ_[2] T (v ⊗ₜ katoAug1 y) = _
  rw [TensorProduct.rid_tmul]

/-- Its inverse `v ↦ v ⊗ 1`. -/
def katoShapUnaug : T →ₗ[ℤ_[2]] katoShapT T 1 :=
  (TensorProduct.mk ℤ_[2] T (katoShapGR 1)).flip 1

theorem katoShapUnaug_apply (v : T) : katoShapUnaug T v = v ⊗ₜ 1 := rfl

theorem katoShapAug_unaug : katoShapAug T ∘ₗ katoShapUnaug T = LinearMap.id := by
  ext v
  change katoShapAug T (v ⊗ₜ 1) = v
  rw [katoShapAug_tmul, map_one, one_smul]

theorem katoShapUnaug_aug : katoShapUnaug T ∘ₗ katoShapAug T = LinearMap.id := by
  apply TensorProduct.ext'
  intro v y
  change katoShapAug T (v ⊗ₜ y) ⊗ₜ 1 = v ⊗ₜ y
  rw [katoShapAug_tmul, TensorProduct.smul_tmul, katoGR1_eq]

theorem katoShapAug_equivariant :
    KatoEquivariant (katoShapAug T) (katoShapRho T ρ 1) ρ :=
  ⟨fun σ t => by
    induction t using TensorProduct.inductionOn with
    | tmul v y =>
      rw [katoShapRho_tmul, katoShapAug_tmul, katoShapAug_tmul, katoShapGRMul_apply, map_mul,
        katoAug1_of, one_mul, map_smul]
    | add a b ha hb => simp only [map_add, ha, hb]⟩

theorem katoShapUnaug_equivariant :
    KatoEquivariant (katoShapUnaug T) ρ (katoShapRho T ρ 1) :=
  ⟨fun σ v => by
    rw [katoShapUnaug_apply, katoShapUnaug_apply, katoShapRho_tmul, katoShapGRMul_apply, mul_one,
      Subsingleton.elim ((katoCycD 1 σ)⁻¹) 1, map_one]⟩

variable {T ρ} (hc : KatoContinuous T ρ) (M : ℕ) [NeZero M]

/-- **`𝐇¹` of the augmentation**, `𝐇¹(T ⊗ ℤ₂[(ℤ/1)ˣ]) → 𝐇¹(T)`. -/
def katoShapAugH : katoZSHgen T ρ hc M 1 →ₗ[fullIwasawaRing] katoNATH M T ρ hc 1 :=
  katoNATHMap M (katoShapCont 1 hc) hc (katoShapAug_equivariant T ρ) 1

/-- `𝐇¹` of `v ↦ v ⊗ 1`. -/
def katoShapUnaugH : katoNATH M T ρ hc 1 →ₗ[fullIwasawaRing] katoZSHgen T ρ hc M 1 :=
  katoNATHMap M hc (katoShapCont 1 hc) (katoShapUnaug_equivariant T ρ) 1

theorem katoShapAugH_unaugH (x : katoNATH M T ρ hc 1) :
    katoShapAugH hc M (katoShapUnaugH hc M x) = x := by
  have h1 := katoNATHMap_comp M hc (katoShapCont 1 hc) hc (katoShapUnaug_equivariant T ρ)
    (katoShapAug_equivariant T ρ) 1 x
  have h2 := katoNATHMap_congr M hc hc
    ((katoShapUnaug_equivariant T ρ).comp (katoShapAug_equivariant T ρ))
    (katoEquivariant_id (ρ := ρ)) (katoShapAug_unaug T) 1
  exact h1.symm.trans ((congrArg (fun F => F x) h2).trans (katoNATHMap_id M hc 1 x))

theorem katoShapUnaugH_augH (x : katoZSHgen T ρ hc M 1) :
    katoShapUnaugH hc M (katoShapAugH hc M x) = x := by
  have h1 := katoNATHMap_comp M (katoShapCont 1 hc) hc (katoShapCont 1 hc)
    (katoShapAug_equivariant T ρ) (katoShapUnaug_equivariant T ρ) 1 x
  have h2 := katoNATHMap_congr M (katoShapCont 1 hc) (katoShapCont 1 hc)
    ((katoShapAug_equivariant T ρ).comp (katoShapUnaug_equivariant T ρ))
    (katoEquivariant_id (ρ := katoShapRho T ρ 1)) (katoShapUnaug_aug T) 1
  exact h1.symm.trans ((congrArg (fun F => F x) h2).trans (katoNATHMap_id M (katoShapCont 1 hc) 1 x))

/-- **It is a `fullIwasawaRing`-linear equivalence** (inverse `katoShapUnaugH`). -/
def katoShapAugEquiv : katoZSHgen T ρ hc M 1 ≃ₗ[fullIwasawaRing] katoNATH M T ρ hc 1 where
  toLinearMap := katoShapAugH hc M
  invFun := katoShapUnaugH hc M
  left_inv := katoShapUnaugH_augH hc M
  right_inv := katoShapAugH_unaugH hc M

theorem katoShapAugEquiv_apply (x : katoZSHgen T ρ hc M 1) :
    katoShapAugEquiv hc M x = katoShapAugH hc M x := rfl

end Aug

section One

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}

theorem katoAugProjTw_lat (D : ℕ+) (ψ' : (ZMod D)ˣ →* ℤˣ) :
    katoShapAug (ellTate E' katoGTOmega) ∘ₗ
        (katoShapProj (ellTate E' katoGTOmega) (one_dvd (D : ℕ)) ∘ₗ
          katoTwLat Z.L Z.cE Z.idx ψ') =
      katoPhiLat Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) ψ' := by
  apply TensorProduct.ext'
  intro v y
  change katoShapAug (ellTate E' katoGTOmega) (katoTateIncl Z.L Z.cE Z.idx v ⊗ₜ
      MonoidAlgebra.mapDomainAlgHom ℤ_[2] ℤ_[2] (ZMod.unitsMap (one_dvd (D : ℕ)))
        (katoPsiTwGR ψ' y)) = _
  rw [katoShapAug_tmul, katoPhiLat_tmul]
  refine congrArg (fun c : ℤ_[2] => c • katoTateIncl Z.L Z.cE Z.idx v) ?_
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine congrArg (fun F : katoShapGR D →ₐ[ℤ_[2]] ℤ_[2] => F y) ?_
  ext g
  simp [katoPsiTwGR, katoPsiLift, katoPsiZ2, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single]

/-- **`aug ∘ proj_{D→1} ∘ Φ^tw_ψ = Φ_ψ`** on `𝐇¹(L(1)_D)`. -/
theorem katoShapAugH_twProj (D : ℕ+) (ψ' : (ZMod D)ˣ →* ℤˣ) (hψ' : ∀ σ, χ σ = ψ' (katoCycD D σ))
    (x : katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D) :
    katoShapAugH (katoRTTwistRep_cont χ hχ) M
        (katoShapProjH (ellTate E' katoGTOmega) (katoRTTwistRep E' χ) (katoRTTwistRep_cont χ hχ) M
          (one_dvd (D : ℕ)) (katoTwH Z χ hχ D ψ' hψ' x)) =
      katoZDPhiH Z χ hχ D ψ' hψ' x := by
  have hφ := katoTwLat_equivariant Z.L Z.cE Z.idx ψ' χ hψ'
  have hp := katoShapProj_equivariant (ellTate E' katoGTOmega) (katoRTTwistRep E' χ)
    (one_dvd (D : ℕ))
  have ha := katoShapAug_equivariant (ellTate E' katoGTOmega) (katoRTTwistRep E' χ)
  have h1 := katoNATHMap_comp M (katoShapCont D (katoL1Cont Z.L))
    (katoShapCont D (katoRTTwistRep_cont χ hχ)) (katoShapCont 1 (katoRTTwistRep_cont χ hχ)) hφ hp 1 x
  have h2 := katoNATHMap_comp M (katoShapCont D (katoL1Cont Z.L))
    (katoShapCont 1 (katoRTTwistRep_cont χ hχ)) (katoRTTwistRep_cont χ hχ) (hφ.comp hp) ha 1 x
  have h3 := katoNATHMap_congr M (katoShapCont D (katoL1Cont Z.L)) (katoRTTwistRep_cont χ hχ)
    ((hφ.comp hp).comp ha) (katoPhiLat_equivariant Z.L (katoLatIdx Z.L) (katoLatIdx_spec Z.L) ψ' χ hψ')
    (katoAugProjTw_lat Z D ψ') 1
  change katoNATHMap M _ _ ha 1 (katoNATHMap M _ _ hp 1 (katoNATHMap M _ _ hφ 1 x)) = _
  rw [← h1, ← h2, h3]
  rfl

theorem katoZDPhiH_congr (D : ℕ+) {ψ₁ ψ₂ : (ZMod D)ˣ →* ℤˣ} (h₁ : ∀ σ, χ σ = ψ₁ (katoCycD D σ))
    (h₂ : ∀ σ, χ σ = ψ₂ (katoCycD D σ)) (h : ψ₁ = ψ₂) :
    katoZDPhiH Z χ hχ D ψ₁ h₁ = katoZDPhiH Z χ hχ D ψ₂ h₂ := by
  subst h
  rfl

theorem katoZDPhiH_z_transport {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD d σ)) :
    ∀ (D : ℕ+) (_ : D = d) (h : (d : ℕ) ∣ D) (hψ' : ∀ σ, χ σ = (ψ.comp (ZMod.unitsMap h)) (katoCycD D σ)),
      katoZDPhiH Z χ hχ D (ψ.comp (ZMod.unitsMap h)) hψ' (Z.z D) = katoZDPhiH Z χ hχ d ψ hψ (Z.z d) := by
  intro D hD h hψ'
  subst hD
  have hh : ψ.comp (ZMod.unitsMap h) = ψ := by
    rw [Subsingleton.elim h (dvd_refl _), ZMod.unitsMap_self, MonoidHom.comp_id]
  rw [katoZDPhiH_congr (hχ := hχ) Z D hψ' hψ hh]

variable (χ hχ) in
/-- **The `D = 1` twisted class, augmented, is `Φ_ψ(z_d)`.** -/
theorem katoZDTwClass_one {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD d σ)) :
    katoShapAugH (katoRTTwistRep_cont χ hχ) M (katoZDTwClass Z χ hχ ψ hψ 1) =
      katoZDPhiH Z χ hχ d ψ hψ (Z.z d) := by
  rw [katoZDTwClass, katoShapAugH_twProj]
  exact katoZDPhiH_z_transport Z ψ hψ (1 * d) (one_mul d) (katoTw_dvd_right 1) (katoTw_hψ χ ψ hψ 1)

end One

section Bridge

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (ψ₂ : FullGroup 1 →* ℤˣ)
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψ₂ σ)

omit [E'.IsElliptic] in
/-- `katoDyPsi` is lane (a)'s `katoPsiTwH` at `q = 1` (by definition). -/
theorem katoDyPsi_eq :
    katoDyPsi (M := M) χo hχo ψ₂ χ hχ hfac =
      katoPsiTwH M 1 ψ₂ (katoDyChar ψ₂) (katoDyChar_spec ψ₂) (ellTate E' katoGTOmega)
        (katoRTTwistRep E' χo) (katoRTTwistRep E' χ) (katoDy_hρ χo ψ₂ χ hfac)
        (katoRTTwistRep_cont χo hχo) (katoRTTwistRep_cont χ hχ) :=
  rfl

/-- **`y_{2^∞} = towerIso (Ψ (aug (c₁)))`**: the class with dyadic twist (the receiver's `y`,
`katoZDDyNat`, `katoZDDyMj_apply`) is the image under lane (a)'s `Ψ = katoPsiTwH` of the augmented
`D = 1` member of the `T(χ_odd)` Euler system `katoZDTwClass`. -/
theorem katoZDDyNat_eq_psi {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD d σ)) :
    katoZDDyNat Z χo hχo ψ₂ χ hχ hfac d ψ hψ =
      (katoTwTowerIso M χ hχ).hom.hom (katoDyPsi (M := M) χo hχo ψ₂ χ hχ hfac
        (katoShapAugH (katoRTTwistRep_cont χo hχo) M (katoZDTwClass Z χo hχo ψ hψ 1))) := by
  rw [katoZDTwClass_one Z χo hχo ψ hψ]
  rfl

end Bridge

section Norm6

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)

/-- **Kato's Prop. 8.12 with the hypotheses of (8.1.2) as well.** 8.12 begins "Let the notation be
as in (8.1.3)", and Kato, Astérisque 295, p. 180 (verbatim): "(8.1.2) _{c,d}z_{1,N,m}^{(p)}(k, r, r′,
ξ, S) ∈ H¹(ℤ[1/p, ζ_m], V_{k,ℤ_p}(Y₁(N))(k − r)) where N, m ⩾ 1, ξ, S are as in (5.1.1), p ∈ S, and
r, r′, c, d are integers satisfying 1 ⩽ r′ ⩽ k − 1, prime(cd) ∩ S = ∅, (cd, 6) = 1, (d, N) = 1.
(8.1.3) _{c,d}z_m^{(p)}(f, r, r′, ξ, S) ∈ H¹(ℤ[1/p, ζ_m], V_{O_λ}(f)(k − r)) where m ⩾ 1, f = … is a
normalized newform in M_k(X₁(N)) ⊗ ℂ (N ⩾ 1), ξ, S, r, r′, c, d are as in (8.1.2), …". With
`c = d = c d_s`-smoothing, `S′ = prime(2D′N)`: `prime(cd) ∩ S′ = ∅`, `(cd, 6) = 1`, `(d, N) = 1`
together are `cd ⊥ 6N` (the premise) and `D′ ⊥ cd`. Statement otherwise as `KatoNorm812` (whose
verbatim quotations of 8.12, (13.1.1), Ex. 13.3 and transcription notes apply). This is the faithful
form of lane (b)'s `P_b`; `katoNorm812_of_six` feeds every `katoZD*` result (stated with
`KatoNorm812` and `cd ⊥ 2N`, via `katoCoprime_two_of_six`). -/
def KatoNorm812c (Z : KatoZetaData W M) : Prop :=
  Nat.Coprime (Z.c * Z.ds) (6 * W.N) →
    ∀ (D D' : ℕ+) (h : (D : ℕ) ∣ D'), Odd (D' : ℕ) → Nat.Coprime D' (Z.c * Z.ds) →
      katoShapProjH Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M h (Z.z D') =
        katoEulerProd Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D W.a (katoNewPrimes W D D')
          (Z.z D)

theorem katoCoprime_two_of_six {a N : ℕ} (h : Nat.Coprime a (6 * N)) : Nat.Coprime a (2 * N) :=
  Nat.Coprime.coprime_dvd_right (mul_dvd_mul_right (by norm_num : 2 ∣ 6) N) h

/-- `cd ⊥ 2N` and `3 ∣ N` give `cd ⊥ 6N` (at `E_ℓ`: `3 ∣ W.N`, bad reduction at `3`). -/
theorem katoCoprime_six_of_two {a N : ℕ} (h : Nat.Coprime a (2 * N)) (h3 : 3 ∣ N) :
    Nat.Coprime a (6 * N) := by
  obtain ⟨k, rfl⟩ := h3
  refine Nat.Coprime.coprime_dvd_right ?_ (Nat.Coprime.mul_right h h)
  exact ⟨2 * k, by ring⟩

/-- **`KatoNorm812c` with `cd ⊥ 6N` gives `KatoNorm812`** (the premise of every `katoZD*` result). -/
theorem katoNorm812_of_six (hP : KatoNorm812c Z) (hcd : Nat.Coprime (Z.c * Z.ds) (6 * W.N)) :
    KatoNorm812 Z :=
  fun _ => hP hcd

end Norm6

end ZInQ.Manuscript.RC.KatoSupport
