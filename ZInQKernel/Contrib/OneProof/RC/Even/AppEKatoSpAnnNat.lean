import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoEvalNat
import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroAnn
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKato134iZD

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): `KatoSpAnn` from the natural normalization

On `𝐇¹(T₂E′(χ)) = 𝐇¹(V(f)(1) ⊗ χ)`, with `Λ = ℤ₂[[ℤ₂^×]]` acting by Galois transport, the twisted
specialization (13.7.1) through the `χχ′`-sum is semilinear along `σ ↦ χ′(σ)⁻¹`: `[−1] ↦ −1` at
odd `χ′`, and `[5] ↦ ζ⁻¹` (no cyclotomic factor). This file takes that semilinearity as its input
(`katoEvNat`, built as `katoEvPSNat (ζ⁻¹) ∘ katoAug ∘ τ_{ψm}` with `ψm(−1) = −1`, `ψm = χ₋₄`), and
derives the annihilator statements `KatoSpAnn` at every class `katoZDDyNat` twisted from `z₁`:

* the two companion families now cover the minimal primes the other way round: the family at
  `χ_p = χ_o` forces annihilators of `z₁` into `(deltaAdd)`, the family at `χ_m = χ_o · χ₋₄ ∘ κ₈`
  into `(deltaSub)` (`ann_katoZDTwClass_of_natural`): so `ann_Λ(z₁) ⊆ (deltaSub) ∩ (deltaAdd)`,
  i.e. both generic sign components of `z₁` are nonzero, DERIVED from the semilinearity and the
  printed bundles (Kato 9.7, 6.6, 13.5 (2), the shared link) at `χ_p`, `χ_m`;
* transported along lane (a)'s twist and the tower isomorphism (`katoZDDyNat_eq_psi`), every
  annihilator of `katoZDDyNat … ψ̄ χ …` lies in `ker katoAug` (`katoSpAnn_of_ann`), which gives
  `KatoSpAnn` there for any specialization (`katoSpAnn_of_natural`).

All results are PROVED.
-/

open scoped TensorProduct

noncomputable section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.KatoDeltaComponent ZInQ.Contrib.K16Kato134
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular

/-! ## The natural evaluation -/

/-- **The natural evaluation at the odd character `χ′` with `χ′(5) = ζ`**: `katoEvPSNat (ζ⁻¹)` after
`katoAug ∘ τ_{ψm}`. For `ψm(−1) = −1` it sends `[−1] ↦ −1` (`katoEvNat_C_deltaG`). -/
def katoEvNat (ψm : FullGroup 1 →* ℤˣ) (ζ : katoOddChar) : KatoLam →+* AlgebraicClosure ℚ_[2] :=
  (katoEvPSNat (katoOddCharInv ζ)).comp (katoAug.comp (katoPsiTauLam ψm : KatoLam →+* KatoLam))

/-- `katoAug (C δ) = 1` (PROVED). -/
theorem katoAug_C_deltaG : katoAug (PowerSeries.C deltaG) = 1 := by
  rw [katoAug, PowerSeries.map_C, show deltaG = MonoidAlgebra.single deltaGen 1 from rfl]
  change PowerSeries.C (deltaAug (MonoidAlgebra.single deltaGen 1)) = 1
  rw [deltaAug_single, map_one]

/-- **`[−1] ↦ −1`** (PROVED). -/
theorem katoEvNat_C_deltaG (ψm : FullGroup 1 →* ℤˣ) (hψm : ψm (-1) = -1) (ζ : katoOddChar) :
    katoEvNat ψm ζ (PowerSeries.C deltaG) = -1 := by
  rw [katoEvNat, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.coe_toRingHom,
    katoPsiTauLam_C_deltaG, hψm, map_mul, map_intCast, katoAug_C_deltaG, mul_one, map_intCast]
  simp

/-- `katoAug deltaSub = 0` (PROVED). -/
theorem katoAug_deltaSub_eq_zero : katoAug deltaSub = 0 := by
  change katoAug (PowerSeries.C (deltaG - 1)) = 0
  rw [map_sub, map_sub, katoAug_C_deltaG, map_one, map_one, sub_self]

/-- `ker katoAug ⊇ (deltaSub)` (PROVED). -/
theorem katoAug_eq_zero_of_mem_span_deltaSub {s : KatoLam} (hs : s ∈ Ideal.span {deltaSub}) :
    katoAug s = 0 := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hs
  rw [map_mul, katoAug_deltaSub_eq_zero, mul_zero]

/-! ## The twist on `deltaSub`, `deltaAdd` -/

section Sign

variable (ψb : FullGroup 1 →* ℤˣ)

theorem katoPsiTauLam_deltaSub :
    katoPsiTauLam ψb deltaSub = (((ψb (-1) : ℤˣ) : ℤ) : KatoLam) * PowerSeries.C deltaG - 1 := by
  change katoPsiTauLam ψb (PowerSeries.C (deltaG - 1)) = _
  rw [map_sub, map_one, map_sub, map_one, katoPsiTauLam_C_deltaG]

theorem katoPsiTauLam_deltaAdd :
    katoPsiTauLam ψb deltaAdd = (((ψb (-1) : ℤˣ) : ℤ) : KatoLam) * PowerSeries.C deltaG + 1 := by
  change katoPsiTauLam ψb (PowerSeries.C (deltaG + 1)) = _
  rw [map_add, map_one, map_add, map_one, katoPsiTauLam_C_deltaG]

theorem katoPsiTauLam_symm_deltaAdd :
    (katoPsiTauLam ψb).symm deltaAdd =
      (((ψb (-1) : ℤˣ) : ℤ) : KatoLam) * PowerSeries.C deltaG + 1 := by
  change (katoPsiTauLam ψb).symm (PowerSeries.C (deltaG + 1)) = _
  rw [map_add, map_one, map_add, map_one, katoPsiTauLam_symm_C_deltaG]

/-- **`ψ̄(−1) = 1`: `τ` preserves `(deltaSub)`** (PROVED). -/
theorem psiTau_mem_span_deltaSub_of_plus (h : ψb (-1) = 1) {x : KatoLam}
    (hx : x ∈ Ideal.span {deltaSub}) : katoPsiTauLam ψb x ∈ Ideal.span {deltaSub} := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  have hd : katoPsiTauLam ψb deltaSub = deltaSub := by
    rw [katoPsiTauLam_deltaSub, h, Units.val_one, Int.cast_one, one_mul]
    change PowerSeries.C deltaG - 1 = PowerSeries.C (deltaG - 1)
    rw [map_sub, map_one]
  rw [map_mul, hd]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- **`ψ̄(−1) = −1`: `τ` sends `(deltaAdd)` into `(deltaSub)`** (PROVED). -/
theorem psiTau_mem_span_deltaSub_of_minus (h : ψb (-1) = -1) {x : KatoLam}
    (hx : x ∈ Ideal.span {deltaAdd}) : katoPsiTauLam ψb x ∈ Ideal.span {deltaSub} := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  have hd : katoPsiTauLam ψb deltaAdd = -deltaSub := by
    rw [katoPsiTauLam_deltaAdd, h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul]
    change -PowerSeries.C deltaG + 1 = -PowerSeries.C (deltaG - 1)
    rw [map_sub, map_one]
    ring
  rw [map_mul, hd, mul_neg]
  exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

/-- **`ψ̄(−1) = 1`: `τ(s) ∈ (deltaAdd)` forces `s ∈ (deltaAdd)`** (PROVED). -/
theorem mem_span_deltaAdd_of_psiTau_deltaAdd_plus (h : ψb (-1) = 1) {s : KatoLam}
    (hs : katoPsiTauLam ψb s ∈ Ideal.span {deltaAdd}) : s ∈ Ideal.span {deltaAdd} := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hs
  have hs' : s = (katoPsiTauLam ψb).symm t * (katoPsiTauLam ψb).symm deltaAdd := by
    rw [← map_mul, ht, RingEquiv.symm_apply_apply]
  have hd : (katoPsiTauLam ψb).symm deltaAdd = deltaAdd := by
    rw [katoPsiTauLam_symm_deltaAdd, h, Units.val_one, Int.cast_one, one_mul]
    change PowerSeries.C deltaG + 1 = PowerSeries.C (deltaG + 1)
    rw [map_add, map_one]
  rw [hs', hd]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- **`ψ̄(−1) = −1`: `τ(s) ∈ (deltaAdd)` forces `s ∈ (deltaSub)`** (PROVED). -/
theorem mem_span_deltaSub_of_psiTau_deltaAdd_minus (h : ψb (-1) = -1) {s : KatoLam}
    (hs : katoPsiTauLam ψb s ∈ Ideal.span {deltaAdd}) : s ∈ Ideal.span {deltaSub} := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hs
  have hs' : s = (katoPsiTauLam ψb).symm t * (katoPsiTauLam ψb).symm deltaAdd := by
    rw [← map_mul, ht, RingEquiv.symm_apply_apply]
  have hd : (katoPsiTauLam ψb).symm deltaAdd = -deltaSub := by
    rw [katoPsiTauLam_symm_deltaAdd, h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul]
    change -PowerSeries.C deltaG + 1 = -PowerSeries.C (deltaG - 1)
    rw [map_sub, map_one]
    ring
  rw [hs', hd, mul_neg]
  exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

end Sign

/-! ## Annihilators from a family of specializations -/

section Ann

variable {H : Type} [AddCommGroup H] [Module KatoLam H]

/-- **One family along `katoAug ∘ τ`** (PROVED): an annihilator `s` of `z` has `katoAug (τ s) = 0`,
when the specializations of `z` vanish at only finitely many members. -/
theorem katoAug_tau_eq_zero_of_smul_eq_zero (z : H) {F : Type} [Field F] [CharZero F]
    (ι₀ : ℤ_[2] →+* F) {ι : Type} [Infinite ι] (ev : ι → PowerSeries ℤ_[2] →+* F)
    (hC : ∀ i (a : ℤ_[2]), ev i (PowerSeries.C a) = ι₀ a)
    (hX : Function.Injective fun i => ev i PowerSeries.X) (τ : KatoLam →+* KatoLam)
    (sp : ι → H →+ F) (hsp : ∀ i (l : KatoLam) (m : H), sp i (l • m) = ev i (katoAug (τ l)) • sp i m)
    (hfin : {i | sp i z = 0}.Finite) (s : KatoLam) (hs : s • z = 0) : katoAug (τ s) = 0 := by
  by_contra haug
  have hcover : (Set.univ : Set ι) ⊆
      {i | ev i (katoAug (τ s)) = 0} ∪ {i | sp i z = 0} := by
    intro i _
    have h1 := hsp i s z
    rw [hs, map_zero] at h1
    rcases smul_eq_zero.mp h1.symm with h2 | h2
    · exact Or.inl h2
    · exact Or.inr h2
  exact Set.infinite_univ (((finite_setOf_ev_eq_zero ι₀ ev hC hX haug).union hfin).subset hcover)

end Ann

/-! ## The classes twisted from `z₁` -/

section Instance

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- The transport `𝐇¹(T₂E′(χ_o) ⊗ ℤ₂[(ℤ/1)^×]) → 𝐇¹(T₂E′(χ))` underlying `katoSpDy`: augmentation,
lane (a)'s twist `Ψ`, the tower isomorphism. -/
def katoDyTransport (ψb : FullGroup 1 →* ℤˣ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ) :
    katoZSHgen (ellTate E' katoGTOmega) (katoRTTwistRep E' χo) (katoRTTwistRep_cont χo hχo) M 1 →+
      katoNAH M E' χ hχ 1 :=
  (katoTwTowerLamEquiv M χ hχ).toLinearMap.toAddMonoidHom.comp
    ((katoPsiTwEquivLam M ψb (katoDyChar ψb) (katoDyChar_spec ψb) (ellTate E' katoGTOmega)
      (katoRTTwistRep E' χo) (katoRTTwistRep E' χ) (katoDy_hρ χo ψb χ hfac)
      (katoRTTwistRep_cont χo hχo) (katoRTTwistRep_cont χ hχ) 1).toLinearMap.toAddMonoidHom.comp
      (katoLinEquivLam (katoShapAugEquiv (katoRTTwistRep_cont χo hχo) M)).toLinearMap.toAddMonoidHom)

theorem katoDyTransport_smul (ψb : FullGroup 1 →* ℤˣ)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ) (l : KatoLam)
    (m : katoZSHgen (ellTate E' katoGTOmega) (katoRTTwistRep E' χo) (katoRTTwistRep_cont χo hχo)
      M 1) :
    katoDyTransport χo hχo ψb χ hχ hfac (l • m) =
      katoPsiTauLam ψb l • katoDyTransport χo hχo ψb χ hχ hfac m := by
  simp only [katoDyTransport, AddMonoidHom.coe_comp, Function.comp_apply,
    LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe]
  rw [map_smul, LinearEquiv.map_smulₛₗ, map_smul]
  rfl

theorem katoDyTransport_injective (ψb : FullGroup 1 →* ℤˣ)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ) :
    Function.Injective (katoDyTransport (E' := E') (M := M) χo hχo ψb χ hχ hfac) := by
  simp only [katoDyTransport, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe]
  exact (LinearEquiv.injective _).comp ((LinearEquiv.injective _).comp (LinearEquiv.injective _))

/-- **`katoZDDyNat` is the transport of `z₁`** (PROVED: lane (b)'s `katoZDDyNat_eq_psi`). -/
theorem katoZDDyNat_eq_transport (ψb : FullGroup 1 →* ℤˣ)
    (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ) {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ)
    (hψ : ∀ σ, χo σ = ψ (katoCycD d σ)) :
    katoZDDyNat Z χo hχo ψb χ hχ hfac d ψ hψ =
      katoDyTransport χo hχo ψb χ hχ hfac (katoZDTwClass Z χo hχo ψ hψ 1) := by
  rw [katoZDDyNat_eq_psi]
  rfl

/-- **Annihilators of `z₁` in `(deltaSub) ∩ (deltaAdd)` give `KatoSpAnn` at every twisted class**
(PROVED): an annihilator of `katoZDDyNat … ψ̄ χ …` lies in `ker katoAug`. -/
theorem katoSpAnn_of_ann (ψb : FullGroup 1 →* ℤˣ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ) {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ)
    (hψ : ∀ σ, χo σ = ψ (katoCycD d σ))
    (hann : ∀ s : KatoLam, s • katoZDTwClass Z χo hχo ψ hψ 1 = 0 →
      s ∈ Ideal.span {deltaSub} ∧ s ∈ Ideal.span {deltaAdd}) :
    KatoSpAnn Z χ hχ (katoZDDyNat Z χo hχo ψb χ hχ hfac d ψ hψ) := by
  intro s hs ζ
  have hz : (katoPsiTauLam ψb).symm s • katoZDTwClass Z χo hχo ψ hψ 1 = 0 := by
    apply katoDyTransport_injective χo hχo ψb χ hχ hfac
    rw [katoDyTransport_smul, RingEquiv.apply_symm_apply, ← katoZDDyNat_eq_transport, hs,
      map_zero]
  obtain ⟨h1, h2⟩ := hann _ hz
  have hmem : s ∈ Ideal.span {deltaSub} := by
    rcases Int.units_eq_one_or (ψb (-1)) with h | h
    · have := psiTau_mem_span_deltaSub_of_plus ψb h h1
      rwa [RingEquiv.apply_symm_apply] at this
    · have := psiTau_mem_span_deltaSub_of_minus ψb h h2
      rwa [RingEquiv.apply_symm_apply] at this
  rw [katoEv, RingHom.comp_apply, katoAug_eq_zero_of_mem_span_deltaSub hmem, map_zero, zero_smul]

/-- The twisted specializations of `z₁` with the natural normalization are semilinear along
`katoEvPSNat (ζ⁻¹) ∘ katoAug ∘ τ_{ψm} ∘ τ_{ψ̄}` (PROVED from the natural semilinearity at `χ`). -/
theorem katoSpDy_smul_nat (ψm ψb : FullGroup 1 →* ℤˣ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ)
    (hsem : ∀ (ζ : katoOddChar) (l : KatoLam) (m : katoNAH M E' χ hχ 1),
      Z.spTw χ hχ ζ (l • m) = katoEvNat ψm ζ l • Z.spTw χ hχ ζ m)
    (ζ : katoOddChar) (l : KatoLam)
    (m : katoZSHgen (ellTate E' katoGTOmega) (katoRTTwistRep E' χo) (katoRTTwistRep_cont χo hχo)
      M 1) :
    katoSpDy Z χo hχo ψb χ hχ hfac ζ (l • m) =
      katoEvPSNat (katoOddCharInv ζ) (katoAug (((katoPsiTauLam ψm : KatoLam →+* KatoLam).comp
        (katoPsiTauLam ψb : KatoLam →+* KatoLam)) l)) • katoSpDy Z χo hχo ψb χ hχ hfac ζ m := by
  simp only [katoSpDy, AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe]
  rw [map_smul, LinearEquiv.map_smulₛₗ, map_smul, hsem]
  rfl

/-- **Both generic sign components of `z₁` are nonzero** (PROVED from the natural semilinearity and
the printed bundles at the companions): every annihilator of `z₁` lies in `(deltaSub) ∩ (deltaAdd)`.
The family at `χ_p` (`ψ̄_p(−1) = 1`) gives `(deltaAdd)`, the family at `χ_m` (`ψ̄_m(−1) = −1`)
gives `(deltaSub)`. -/
theorem ann_katoZDTwClass_of_natural (ψm : FullGroup 1 →* ℤˣ) (hψm : ψm (-1) = -1) {d : ℕ+}
    (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD d σ))
    (ψbp ψbm : FullGroup 1 →* ℤˣ) (hψbp : ψbp (-1) = 1) (hψbm : ψbm (-1) = -1)
    (χp : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχp : IsOpen (χp.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacp : ∀ σ, χp σ = χo σ * katoDyChar ψbp σ)
    (χm : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχm : IsOpen (χm.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacm : ∀ σ, χm σ = χo σ * katoDyChar ψbm σ)
    (hsemp : ∀ (ζ : katoOddChar) (l : KatoLam) (m : katoNAH M E' χp hχp 1),
      Z.spTw χp hχp ζ (l • m) = katoEvNat ψm ζ l • Z.spTw χp hχp ζ m)
    (hsemm : ∀ (ζ : katoOddChar) (l : KatoLam) (m : katoNAH M E' χm hχm 1),
      Z.spTw χm hχm ζ (l • m) = katoEvNat ψm ζ l • Z.spTw χm hχm ζ m)
    (hPp : KatoYPrintedCharsDy Z χp hχp d ψ ψbp
      (katoZDDyNat Z χo hχo ψbp χp hχp hfacp d ψ hψ) (Z.spTw χp hχp))
    (hPm : KatoYPrintedCharsDy Z χm hχm d ψ ψbm
      (katoZDDyNat Z χo hχo ψbm χm hχm hfacm d ψ hψ) (Z.spTw χm hχm))
    (s : KatoLam) (hs : s • katoZDTwClass Z χo hχo ψ hψ 1 = 0) :
    s ∈ Ideal.span {deltaSub} ∧ s ∈ Ideal.span {deltaAdd} := by
  have hinf : Infinite katoOddChar := infinite_katoOddChar
  have hC : ∀ (ζ : katoOddChar) (a : ℤ_[2]), katoEvPSNat (katoOddCharInv ζ) (PowerSeries.C a) =
      ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp (PadicInt.Coe.ringHom (p := 2))) a :=
    fun ζ a => katoEvPSNat_C (katoOddCharInv ζ) a
  have hX : Function.Injective fun ζ : katoOddChar => katoEvPSNat (katoOddCharInv ζ) PowerSeries.X :=
    fun ζ ζ' h => katoOddCharInv_injective (katoEvPointNat_injective (by
      have h' : katoEvPSNat (katoOddCharInv ζ) PowerSeries.X =
          katoEvPSNat (katoOddCharInv ζ') PowerSeries.X := h
      rwa [katoEvPSNat_X, katoEvPSNat_X] at h'))
  have hfinp : {ζ | katoSpDy Z χo hχo ψbp χp hχp hfacp ζ (katoZDTwClass Z χo hχo ψ hψ 1) = 0}.Finite := by
    simp only [katoSpDy_class]
    exact spTw_finite_of_printedGen Z hPp.toGen
  have hfinm : {ζ | katoSpDy Z χo hχo ψbm χm hχm hfacm ζ (katoZDTwClass Z χo hχo ψ hψ 1) = 0}.Finite := by
    simp only [katoSpDy_class]
    exact spTw_finite_of_printedGen Z hPm.toGen
  have hp := katoAug_tau_eq_zero_of_smul_eq_zero (katoZDTwClass Z χo hχo ψ hψ 1)
    ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp (PadicInt.Coe.ringHom (p := 2)))
    (fun ζ => katoEvPSNat (katoOddCharInv ζ)) hC hX _ _
    (katoSpDy_smul_nat Z χo hχo ψm ψbp χp hχp hfacp hsemp) hfinp s hs
  have hm := katoAug_tau_eq_zero_of_smul_eq_zero (katoZDTwClass Z χo hχo ψ hψ 1)
    ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp (PadicInt.Coe.ringHom (p := 2)))
    (fun ζ => katoEvPSNat (katoOddCharInv ζ)) hC hX _ _
    (katoSpDy_smul_nat Z χo hχo ψm ψbm χm hχm hfacm hsemm) hfinm s hs
  refine ⟨?_, ?_⟩
  · exact mem_span_deltaSub_of_psiTau_deltaAdd_minus ψbm hψbm
      (mem_span_deltaAdd_of_psiTau_minus ψm hψm (mem_span_deltaSub_of_katoAug_eq_zero hm))
  · exact mem_span_deltaAdd_of_psiTau_deltaAdd_plus ψbp hψbp
      (mem_span_deltaAdd_of_psiTau_minus ψm hψm (mem_span_deltaSub_of_katoAug_eq_zero hp))

/-- **`KatoSpAnn` at every class twisted from `z₁`, from the natural normalization** (PROVED):
from the semilinearity of the specializations at the companions `χ_p`, `χ_m` along `katoEvNat`
and the printed bundles there, `KatoSpAnn` holds at `katoZDDyNat … ψ̄ χ …` for every `ψ̄`, `χ`,
with any specialization `Z.spTw χ`. -/
theorem katoSpAnn_of_natural (ψm : FullGroup 1 →* ℤˣ) (hψm : ψm (-1) = -1) {d : ℕ+}
    (ψ : (ZMod d)ˣ →* ℤˣ) (hψ : ∀ σ, χo σ = ψ (katoCycD d σ))
    (ψbp ψbm : FullGroup 1 →* ℤˣ) (hψbp : ψbp (-1) = 1) (hψbm : ψbm (-1) = -1)
    (χp : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχp : IsOpen (χp.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacp : ∀ σ, χp σ = χo σ * katoDyChar ψbp σ)
    (χm : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχm : IsOpen (χm.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacm : ∀ σ, χm σ = χo σ * katoDyChar ψbm σ)
    (hsemp : ∀ (ζ : katoOddChar) (l : KatoLam) (m : katoNAH M E' χp hχp 1),
      Z.spTw χp hχp ζ (l • m) = katoEvNat ψm ζ l • Z.spTw χp hχp ζ m)
    (hsemm : ∀ (ζ : katoOddChar) (l : KatoLam) (m : katoNAH M E' χm hχm 1),
      Z.spTw χm hχm ζ (l • m) = katoEvNat ψm ζ l • Z.spTw χm hχm ζ m)
    (hPp : KatoYPrintedCharsDy Z χp hχp d ψ ψbp
      (katoZDDyNat Z χo hχo ψbp χp hχp hfacp d ψ hψ) (Z.spTw χp hχp))
    (hPm : KatoYPrintedCharsDy Z χm hχm d ψ ψbm
      (katoZDDyNat Z χo hχo ψbm χm hχm hfacm d ψ hψ) (Z.spTw χm hχm))
    (ψb : FullGroup 1 →* ℤˣ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ) :
    KatoSpAnn Z χ hχ (katoZDDyNat Z χo hχo ψb χ hχ hfac d ψ hψ) :=
  katoSpAnn_of_ann Z χo hχo ψb χ hχ hfac ψ hψ fun s hs =>
    ann_katoZDTwClass_of_natural Z χo hχo ψm hψm ψ hψ ψbp ψbm hψbp hψbm χp hχp hfacp χm hχm hfacm
      hsemp hsemm hPp hPm s hs

end Instance

end ZInQ.Manuscript.RC.Even.AppE
