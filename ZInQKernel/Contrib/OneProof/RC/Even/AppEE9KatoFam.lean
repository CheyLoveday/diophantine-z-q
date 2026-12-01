import ZInQKernel.Contrib.OneProof.K16KatoDyadic

/-! # The family Kato class `Z_F` over `ℤ₂[G]` (KC1, part 1: before the dyadic twist)

Let `G = (ℤ/2)^{nb}` (the family's group) and `ℤ₂[G] = AddMonoidAlgebra ℤ_[2] G`. The family coefficient
lattice is `famTate = T₂E ⊗ ℤ₂[G]` with `σ` acting by `χ(σ)ρ_T(σ) ⊗ [ψ(σ)]` (`famRep χ ψ`), where `χ` is a
`±1`-valued character and `ψ : Gal →* G` collects the family's quadratic characters.

PROVED:
* `famRep`, `famRep_cont` (continuity, as `katoShapCont`);
* `famPsiLift ψo ψG : ℤ₂[(ℤ/D)ˣ] →ₐ ℤ₂[G]`, `[u] ↦ ψo(u)·[ψG(u)]`, and `famPhiLat` (the group-ring analogue of
  `katoPhiLat`, with the same lattice scaling `katoTateIncl L cE idx`), equivariant from Kato's Shapiro
  lattice to `famRep χ ψ` when `χ = ψo ∘ κ_D` and `ψ = ψG ∘ κ_D` (`famPhiLat_equivariant`);
* **`katoFamClass Z D ψo ψG χ hχ ψ hψ hfo hfG : katoNATH M famTate (famRep χ ψ) _ 1`**, the push-forward of
  Kato's `Z.z D` (the world's lattice convention `katoLatIdx Z.L`, as in `katoZDPhiH`);
* `famSpec ε`, the specialization `famTate → T₂E` along a character `ε : G → ℤˣ` (`[g] ↦ ε(g)`), equivariant to
  `katoRTTwistRep (χ · ε∘ψ)`;
* **`famSpec_katoFamClass`**: `𝐇¹(famSpec ε)(katoFamClass …) = katoZDPhiH Z (χ·ε∘ψ) _ D (ψo·ε∘ψG) _ (Z.z D)`:
  the `ε`-constituent of the family class is the world's Kato class for the specialized character.
-/

noncomputable section

open TensorProduct ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even

namespace ZInQ.Manuscript.RC.Even.AppE

section GR

variable (nb : ℕ)

/-- `ℤ₂[G]`, `G = (ℤ/2)^{nb}`. -/
abbrev famGR : Type := AddMonoidAlgebra ℤ_[2] (Fin nb → ZMod 2)

/-- Multiplication by `[g]`. -/
def famGRMul (g : Fin nb → ZMod 2) : famGR nb →ₗ[ℤ_[2]] famGR nb :=
  LinearMap.mulLeft ℤ_[2] (AddMonoidAlgebra.single g (1 : ℤ_[2]))

theorem famGRMul_apply (g : Fin nb → ZMod 2) (y : famGR nb) :
    famGRMul nb g y = AddMonoidAlgebra.single g (1 : ℤ_[2]) * y := rfl

theorem famGRMul_zero : famGRMul nb 0 = LinearMap.id :=
  LinearMap.ext fun y => by
    rw [famGRMul_apply, LinearMap.id_apply]
    exact one_mul y

theorem famGRMul_add (g h : Fin nb → ZMod 2) :
    famGRMul nb (g + h) = famGRMul nb g ∘ₗ famGRMul nb h :=
  LinearMap.ext fun y => by
    simp only [famGRMul_apply, LinearMap.comp_apply, ← mul_assoc, AddMonoidAlgebra.single_mul_single,
      mul_one]

end GR

section Rep

variable (nb : ℕ) (E' : WeierstrassCurve ℚ)

/-- The family lattice `T₂E ⊗ ℤ₂[G]`. -/
abbrev famTate : Type := ellTate E' katoGTOmega ⊗[ℤ_[2]] famGR nb

variable {nb E'}

/-- The family action `σ ↦ χ(σ)ρ_T(σ) ⊗ [ψ(σ)]`. -/
def famRep (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2)) :
    (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (famTate nb E' →ₗ[ℤ_[2]] famTate nb E') where
  toFun σ := TensorProduct.map (katoRTTwistRep E' χ σ) (famGRMul nb (Multiplicative.toAdd (ψ σ)))
  map_one' := TensorProduct.ext' fun x y => by
    change katoRTTwistRep E' χ 1 x ⊗ₜ famGRMul nb (Multiplicative.toAdd (ψ 1)) y = x ⊗ₜ y
    rw [map_one, map_one, toAdd_one, famGRMul_zero]
    rfl
  map_mul' σ τ := TensorProduct.ext' fun x y => by
    change katoRTTwistRep E' χ (σ * τ) x ⊗ₜ famGRMul nb (Multiplicative.toAdd (ψ (σ * τ))) y =
      katoRTTwistRep E' χ σ (katoRTTwistRep E' χ τ x) ⊗ₜ
        famGRMul nb (Multiplicative.toAdd (ψ σ)) (famGRMul nb (Multiplicative.toAdd (ψ τ)) y)
    rw [map_mul, map_mul, toAdd_mul, famGRMul_add]
    rfl

theorem famRep_tmul (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (x : ellTate E' katoGTOmega) (y : famGR nb) :
    famRep χ ψ σ (x ⊗ₜ y) = katoRTTwistRep E' χ σ x ⊗ₜ famGRMul nb (Multiplicative.toAdd (ψ σ)) y :=
  rfl

/-- **Continuity of the family lattice.** -/
theorem famRep_cont (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) :
    KatoContinuous (famTate nb E') (famRep χ ψ) := by
  intro n t
  have key : ∃ H : Subgroup (katoGTOmega ≃ₐ[ℚ] katoGTOmega),
      IsOpen (H : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) ∧
      ∀ σ ∈ H, ∃ u, famRep χ ψ σ t - t = (2 ^ n : ℤ_[2]) • u := by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      refine ⟨ψ.ker ⊓ MulAction.stabilizer _ (katoNATMk _ (katoRTTwistRep E' χ) n x), ?_, ?_⟩
      · rw [Subgroup.coe_inf]
        exact hψ.inter (katoNATLevel_isOpen _ _ (katoRTTwistRep_cont χ hχ) n _)
      · rintro σ ⟨hk, hs⟩
        have hs' : σ • katoNATMk _ (katoRTTwistRep E' χ) n x = katoNATMk _ (katoRTTwistRep E' χ) n x := hs
        rw [katoNATLevel_smul_mk, katoNATMk_eq_iff] at hs'
        obtain ⟨u, hu⟩ := hs'
        refine ⟨u ⊗ₜ y, ?_⟩
        rw [famRep_tmul, MonoidHom.mem_ker.mp (show σ ∈ ψ.ker from hk), toAdd_one, famGRMul_zero,
          LinearMap.id_apply, ← TensorProduct.sub_tmul, hu, TensorProduct.smul_tmul']
    | add a b ha hb =>
      obtain ⟨H₁, h₁, hH₁⟩ := ha
      obtain ⟨H₂, h₂, hH₂⟩ := hb
      refine ⟨H₁ ⊓ H₂, by rw [Subgroup.coe_inf]; exact h₁.inter h₂, fun σ hσ => ?_⟩
      obtain ⟨u₁, hu₁⟩ := hH₁ σ hσ.1
      obtain ⟨u₂, hu₂⟩ := hH₂ σ hσ.2
      refine ⟨u₁ + u₂, ?_⟩
      rw [map_add, smul_add, ← hu₁, ← hu₂]
      abel
  obtain ⟨H, hH, hHS⟩ := key
  have hset : {σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega |
      ∃ u, famRep χ ψ σ t - t = (2 ^ n : ℤ_[2]) • u} =
      (MulAction.stabilizer (katoGTOmega ≃ₐ[ℚ] katoGTOmega)
        (katoNATMk (famTate nb E') (famRep χ ψ) n t) : Set _) := by
    ext σ
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, katoNATLevel_smul_mk, katoNATMk_eq_iff]
    rfl
  rw [hset]
  refine Subgroup.isOpen_mono (H₁ := H) (fun σ hσ => ?_) hH
  rw [MulAction.mem_stabilizer_iff, katoNATLevel_smul_mk, katoNATMk_eq_iff]
  exact hHS σ hσ

end Rep

section Push

variable {nb : ℕ} {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'}

/-- `[u] ↦ ψo(u)·[ψG(u)]` as a monoid hom into `ℤ₂[G]`. -/
def famPsiHom {D : ℕ} (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2)) :
    (ZMod D)ˣ →* famGR nb where
  toFun u := AddMonoidAlgebra.single (Multiplicative.toAdd (ψG u)) (((ψo u : ℤˣ) : ℤ) : ℤ_[2])
  map_one' := by
    rw [MonoidHom.map_one ψG, MonoidHom.map_one ψo, toAdd_one, Units.val_one, Int.cast_one]
    rfl
  map_mul' u v := by
    rw [MonoidHom.map_mul ψG, MonoidHom.map_mul ψo, toAdd_mul, Units.val_mul, Int.cast_mul,
      AddMonoidAlgebra.single_mul_single]

/-- `famPsiHom` as an algebra map `ℤ₂[(ℤ/D)ˣ] → ℤ₂[G]`. -/
def famPsiLift {D : ℕ} (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2)) :
    katoShapGR D →ₐ[ℤ_[2]] famGR nb :=
  MonoidAlgebra.lift ℤ_[2] (famGR nb) (ZMod D)ˣ (famPsiHom ψo ψG)

theorem famPsiLift_of {D : ℕ} (ψo : (ZMod D)ˣ →* ℤˣ)
    (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2)) (u : (ZMod D)ˣ) :
    famPsiLift ψo ψG (MonoidAlgebra.of ℤ_[2] (ZMod D)ˣ u) =
      AddMonoidAlgebra.single (Multiplicative.toAdd (ψG u)) (((ψo u : ℤˣ) : ℤ) : ℤ_[2]) :=
  MonoidAlgebra.lift_of _ _

variable (L : KatoLattice W)

/-- **`Φ_Ψ`**, the group-ring analogue of `katoPhiLat`: `v ⊗ [u] ↦ ι(v) ⊗ ψo(u)[ψG(u)]`. -/
def famPhiLat {D : ℕ} (ψo : (ZMod D)ˣ →* ℤˣ) (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2)) :
    katoShapT L.L D →ₗ[ℤ_[2]] famTate nb E' :=
  TensorProduct.map (katoTateIncl L (katoLatIdx L) (katoLatIdx_spec L)) (famPsiLift ψo ψG).toLinearMap

theorem famPhiLat_tmul {D : ℕ} (ψo : (ZMod D)ˣ →* ℤˣ)
    (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2)) (v : L.L) (y : katoShapGR D) :
    famPhiLat L ψo ψG (v ⊗ₜ y) = katoTateIncl L (katoLatIdx L) (katoLatIdx_spec L) v ⊗ₜ famPsiLift ψo ψG y := rfl

theorem famPsiLift_inv {D : ℕ} (ψo : (ZMod D)ˣ →* ℤˣ)
    (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2)) (u : (ZMod D)ˣ) :
    famPsiLift ψo ψG (MonoidAlgebra.of ℤ_[2] (ZMod D)ˣ u⁻¹) =
      (((ψo u : ℤˣ) : ℤ) : ℤ_[2]) • AddMonoidAlgebra.single (Multiplicative.toAdd (ψG u)) (1 : ℤ_[2]) := by
  rw [famPsiLift_of, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidHom.map_inv ψo,
    Int.units_inv_eq_self, MonoidHom.map_inv ψG, toAdd_inv]
  congr 1
  funext i
  exact ZMod.neg_eq_self_mod_two _

/-- **Equivariance of `Φ_Ψ`** for `famRep χ ψ` when `χ = ψo ∘ κ_D` and `ψ = ψG ∘ κ_D`. -/
theorem famPhiLat_equivariant {D : ℕ} [NeZero D] (ψo : (ZMod D)ˣ →* ℤˣ)
    (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
    (hχ : ∀ σ, χ σ = ψo (katoCycD D σ)) (hψ : ∀ σ, ψ σ = ψG (katoCycD D σ)) :
    KatoEquivariant (famPhiLat (E' := E') L ψo ψG) (katoShapRho L.L (katoL1Rep W L) D) (famRep χ ψ) :=
  ⟨fun σ t => by
    induction t using TensorProduct.inductionOn with
    | tmul v y =>
      rw [katoShapRho_tmul, famPhiLat_tmul, famPhiLat_tmul, famRep_tmul, katoRTTwistRep_apply,
        katoTateIncl_equivariant, katoShapGRMul_apply, map_mul, famPsiLift_inv, famGRMul_apply,
        smul_mul_assoc, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hχ σ, hψ σ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]⟩

end Push

section Class

variable {nb : ℕ} {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The family Kato class** `Z_F ∈ 𝐇¹(T₂E ⊗ ℤ₂[G])`: the push-forward of Kato's `Z.z D` along `Φ_Ψ`
(tex 7036–7084, (K10); (K1) tex 6862–6866). The lattice scaling is the world's `katoLatIdx Z.L`, as in
`katoZDPhiH`. -/
def katoFamClass (Z : KatoZetaData W M) (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ)
    (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfo : ∀ σ, χ σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ)) :
    katoNATH M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) 1 :=
  katoNATHMap M (katoShapCont D (katoL1Cont Z.L)) (famRep_cont χ hχ ψ hψ)
    (famPhiLat_equivariant Z.L ψo ψG χ ψ hfo hfG) 1 (Z.z D)

/-- The character `ε : G → ℤˣ` as an algebra map `ℤ₂[G] → ℤ₂`. -/
def famEps (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) : famGR nb →ₐ[ℤ_[2]] ℤ_[2] :=
  AddMonoidAlgebra.lift ℤ_[2] ℤ_[2] (Fin nb → ZMod 2)
    ((Int.castRingHom ℤ_[2]).toMonoidHom.comp ((Units.coeHom ℤ).comp ε))

theorem famEps_single (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (g : Fin nb → ZMod 2) (r : ℤ_[2]) :
    famEps ε (AddMonoidAlgebra.single g r) = r * (((ε (Multiplicative.ofAdd g) : ℤˣ) : ℤ) : ℤ_[2]) := by
  rw [famEps, AddMonoidAlgebra.lift_single]
  simp

/-- **The `ε`-specialization** `T₂E ⊗ ℤ₂[G] → T₂E`, `t ⊗ y ↦ ε(y) t`. -/
def famSpec (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) :
    famTate nb E' →ₗ[ℤ_[2]] ellTate E' katoGTOmega :=
  (TensorProduct.rid ℤ_[2] (ellTate E' katoGTOmega)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (famEps ε).toLinearMap

omit [E'.IsElliptic] in
theorem famSpec_tmul (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (x : ellTate E' katoGTOmega)
    (y : famGR nb) : famSpec (E' := E') ε (x ⊗ₜ y) = famEps ε y • x := by
  change TensorProduct.rid ℤ_[2] _ (x ⊗ₜ famEps ε y) = _
  rw [TensorProduct.rid_tmul]

theorem famEps_famGRMul (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) (g : Fin nb → ZMod 2)
    (y : famGR nb) :
    famEps ε (famGRMul nb g y) = (((ε (Multiplicative.ofAdd g) : ℤˣ) : ℤ) : ℤ_[2]) * famEps ε y := by
  rw [famGRMul_apply, map_mul, famEps_single, one_mul]

omit [E'.IsElliptic] in
/-- **Equivariance of the specialization**: `famRep χ ψ → T(χ · ε∘ψ)`. -/
theorem famSpec_equivariant (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2)) :
    KatoEquivariant (famSpec (E' := E') ε) (famRep χ ψ) (katoRTTwistRep E' (χ * ε.comp ψ)) :=
  ⟨fun σ t => by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      rw [famRep_tmul, famSpec_tmul, famSpec_tmul, famEps_famGRMul, katoRTTwistRep_apply,
        katoRTTwistRep_apply, map_smul, smul_smul, smul_smul, MonoidHom.mul_apply,
        MonoidHom.comp_apply, ofAdd_toAdd, Units.val_mul, Int.cast_mul]
      congr 1
      ring
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]⟩

/-- `ε ∘ Φ_Ψ = Φ_{ψo · ε∘ψG}` on Kato's Shapiro lattice. -/
theorem famSpec_comp_famPhiLat (L : KatoLattice W) {D : ℕ} (ψo : (ZMod D)ˣ →* ℤˣ)
    (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2)) (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ) :
    famSpec (E' := E') ε ∘ₗ famPhiLat L ψo ψG =
      katoPhiLat L (katoLatIdx L) (katoLatIdx_spec L) (ψo * ε.comp ψG) := by
  refine TensorProduct.ext' fun v y => ?_
  rw [LinearMap.comp_apply, famPhiLat_tmul, famSpec_tmul, katoPhiLat_tmul]
  congr 1
  induction y using MonoidAlgebra.induction_on with
  | of u =>
    rw [famPsiLift_of, famEps_single, katoPsiLift_of, MonoidHom.mul_apply, MonoidHom.comp_apply,
      ofAdd_toAdd, Units.val_mul, Int.cast_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | smul r a ha => rw [map_smul, map_smul, ha, map_smul]

/-- **The `ε`-constituent of the family class is the world's Kato class** for `χ · ε∘ψ` at level `D`:
`𝐇¹(famSpec ε)(katoFamClass …) = katoZDPhiH Z (χ·ε∘ψ) _ D (ψo·ε∘ψG) _ (Z.z D)`. -/
theorem famSpec_katoFamClass (Z : KatoZetaData W M) (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ)
    (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfo : ∀ σ, χ σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχε : IsOpen ((χ * ε.comp ψ).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hε : ∀ σ, (χ * ε.comp ψ) σ = (ψo * ε.comp ψG) (katoCycD D σ)) :
    katoNATHMap M (famRep_cont χ hχ ψ hψ) (katoRTTwistRep_cont (χ * ε.comp ψ) hχε)
        (famSpec_equivariant ε χ ψ) 1 (katoFamClass Z D ψo ψG χ hχ ψ hψ hfo hfG) =
      katoZDPhiH Z (χ * ε.comp ψ) hχε D (ψo * ε.comp ψG) hε (Z.z D) := by
  rw [katoFamClass, ← katoNATHMap_comp]
  exact congrArg (fun f => f (Z.z D)) (katoNATHMap_congr M _ _ _ _ (famSpec_comp_famPhiLat Z.L ψo ψG ε) 1)

omit [E'.IsElliptic] in
/-- The family action twisted by a character `c`: `famRep (χo * c) ψ σ = c(σ) • famRep χo ψ σ`. -/
theorem famRep_mul_smul (χo c : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    famRep (E' := E') (χo * c) ψ σ = (((c σ : ℤˣ) : ℤ) : ℤ_[2]) • famRep (E' := E') χo ψ σ := by
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.smul_apply, famRep_tmul, famRep_tmul, katoRTTwistRep_apply, katoRTTwistRep_apply,
    MonoidHom.mul_apply, Units.val_mul, Int.cast_mul, TensorProduct.smul_tmul', smul_smul,
    mul_comm (((c σ : ℤˣ) : ℤ) : ℤ_[2])]

/-- **The dyadic-twisted family class** `𝐇¹(famRep χo ψ) → 𝐇¹(famRep (χo · κ₈-character) ψ)` via the generic
twist `katoPsiTwH` (lane (a)'s), applied to `katoFamClass`. -/
def katoFamClassDy (Z : KatoZetaData W M) (D : ℕ+) (ψo : (ZMod D)ˣ →* ℤˣ)
    (ψG : (ZMod D)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
    (hψ : IsOpen (ψ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfo : ∀ σ, χo σ = ψo (katoCycD D σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD D σ))
    (ψ₂ : FullGroup 1 →* ℤˣ)
    (hχ : IsOpen ((χo * katoDyChar ψ₂).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) :
    katoNATH M (famTate nb E') (famRep (χo * katoDyChar ψ₂) ψ) (famRep_cont _ hχ ψ hψ) 1 :=
  ZInQ.Contrib.K16KatoTwist.katoPsiTwH M 1 ψ₂ (katoDyChar ψ₂) (katoDyChar_spec ψ₂) (famTate nb E')
    (famRep χo ψ) (famRep (χo * katoDyChar ψ₂) ψ) (famRep_mul_smul χo (katoDyChar ψ₂) ψ)
    (famRep_cont χo hχo ψ hψ) (famRep_cont _ hχ ψ hψ)
    (katoFamClass Z D ψo ψG χo hχo ψ hψ hfo hfG)

end Class



end ZInQ.Manuscript.RC.Even.AppE
