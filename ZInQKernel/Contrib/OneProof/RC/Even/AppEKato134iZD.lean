import ZInQKernel.Contrib.OneProof.K16Kato134Dyadic
import ZInQKernel.Contrib.OneProof.K16KatoZDTwOne
import ZInQKernel.Contrib.OneProof.K16KatoNorm812cWrap
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKato134i
import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroDyZD

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): hypothesis (i) of Kato's Theorem 13.4 at `χ_odd`

Kato, Astérisque 295, Theorem 13.4, hypothesis (i): `Z_𝔮 ≠ 0` for every prime `𝔮` of height `0` of
`Λ = ℤ₂[[ℤ₂^×]]` (`KatoLam`). The node's form is `ZInQ.Contrib.K16Kato134.Kato134i`, which is stated
for `z₁` in `𝐇¹(T ⊗ ℤ₂[(ℤ/1)^×])` (`katoZSHgen … 1`). Here `z₁` is the `D = 1` member
`katoZDTwClass Z χ_odd hχ_odd ψ hψ 1` of the Euler system of `T₂E′(χ_odd)` on the zeta-system node `Z`.

`KatoLam` has two minimal primes: one contains `deltaSub = [−1] − 1`, the other `deltaAdd = [−1] + 1`
(`deltaSub_mem_or_deltaAdd_mem`). Nonvanishing at a prime containing `deltaSub` comes from
specializations along `katoAug` (odd characters `χ′`). Nonvanishing at a prime containing `deltaAdd`
comes from specializations along `katoAug ∘ τ_{ψ̄}` with `ψ̄(−1) = −1`. Both are produced by
`y_{2^∞} ≠ 0`-type finiteness (Kato 9.7, 6.6, 13.5 (2) on the node's data, the shared twist link,
`hsmul`) at the classes `katoZDDyNat` of the two companion characters `χ_odd · ψ̄ ∘ κ₈`, `ψ̄(−1) = ±1`,
transported to `z₁` along lane (b)'s Shapiro and tower isomorphisms and lane (a)'s dyadic twist.

All results are PROVED.

* `katoPsiTau_fullSign`, `katoPsiTauLam_C_deltaG`, `katoPsiTauLam_symm_C_deltaG`: `τ_{ψ̄}([−1]) = ψ̄(−1)·[−1]`.
* `mem_span_deltaSub_of_psiTau_plus`, `mem_span_deltaAdd_of_psiTau_minus`: for `ψ̄(−1) = ±1`,
  `τ(s) ∈ (deltaSub)` forces `s ∈ (deltaSub)`, resp. `s ∈ (deltaAdd)`.
* `mkLinearMap_ne_zero_of_twisted`, `mkLinearMap_ne_zero_of_twisted_pair`: nonvanishing at a prime
  from a family of specializations along `katoAug ∘ τ`; at every prime from two such families.
* `katoSpDy`, `katoSpDy_smul`, `katoSpDy_class`: the specializations of `z₁` through the twist to
  `χ = χ_odd · ψ̄ ∘ κ₈`, their semilinearity, and their values at `z₁` (those of `katoZDDyNat`).
* **`kato134i_katoZDTwClass`**: `Kato134i (katoRTTwistRep E′ χ_odd) _ M (katoZDTwClass Z χ_odd _ ψ hψ 1)`.
-/

open scoped TensorProduct

noncomputable section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.KatoDeltaComponent ZInQ.Contrib.K16Kato134
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular

/-! ## The dyadic twist on `[−1]` -/

section Sign

variable (ψb : FullGroup 1 →* ℤˣ)

/-- **`τ_{ψ̄}([−1]) = ψ̄(−1) · [−1]`** in the full Iwasawa algebra (PROVED). -/
theorem katoPsiTau_fullSign :
    katoPsiTau ψb fullSign = (((ψb (-1) : ℤˣ) : ℤ) : fullIwasawaRing) * fullSign := by
  apply Subtype.ext
  funext k
  change seqRingLimProj fullTransition k (katoPsiTau ψb fullSign) =
    seqRingLimProj fullTransition k ((((ψb (-1) : ℤˣ) : ℤ) : fullIwasawaRing) * fullSign)
  rw [katoPsiTau_proj, map_mul, map_intCast]
  change katoTwistBy (katoPsiNu ψb k k) (MonoidAlgebra.of (ZMod (2 ^ k)) (FullGroup k) (-1)) =
    ((((ψb (-1) : ℤˣ) : ℤ) : fullLevel k)) * MonoidAlgebra.of (ZMod (2 ^ k)) (FullGroup k) (-1)
  rw [MonoidAlgebra.of_apply, katoTwistBy_single, one_mul, katoPsiNu_apply,
    MonoidAlgebra.intCast_def, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  congr 1
  rcases k with _ | k
  · have : Subsingleton (ZMod (2 ^ 0)) := ZMod.subsingleton_iff.mpr (by norm_num)
    exact Subsingleton.elim _ _
  · have hneg : katoKOGroupRed (by omega : 1 ≤ k + 1) (-1 : FullGroup (k + 1)) = -1 := by
      apply Units.ext
      simp [katoKOGroupRed]
    rw [katoPsiC_succ, hneg]

/-- **`τ_{ψ̄}(C δ) = ψ̄(−1) · C δ`** in `KatoLam` (PROVED). -/
theorem katoPsiTauLam_C_deltaG :
    katoPsiTauLam ψb (PowerSeries.C deltaG) =
      (((ψb (-1) : ℤˣ) : ℤ) : KatoLam) * PowerSeries.C deltaG := by
  apply katoFullEquiv.injective
  rw [katoFullEquiv_psiTauLam, show deltaG = MonoidAlgebra.single deltaGen 1 from rfl,
    katoFullEquiv_C_deltaGen, katoPsiTau_fullSign, map_mul, map_intCast, katoFullEquiv_C_deltaGen]

/-- **`τ_{ψ̄}⁻¹(C δ) = ψ̄(−1) · C δ`** (PROVED). -/
theorem katoPsiTauLam_symm_C_deltaG :
    (katoPsiTauLam ψb).symm (PowerSeries.C deltaG) =
      (((ψb (-1) : ℤˣ) : ℤ) : KatoLam) * PowerSeries.C deltaG := by
  rw [RingEquiv.symm_apply_eq, map_mul, map_intCast, katoPsiTauLam_C_deltaG, ← mul_assoc,
    ← Int.cast_mul, katoPsi_units_mul_self, Int.cast_one, one_mul]

theorem katoPsiTauLam_symm_deltaSub :
    (katoPsiTauLam ψb).symm deltaSub =
      (((ψb (-1) : ℤˣ) : ℤ) : KatoLam) * PowerSeries.C deltaG - 1 := by
  change (katoPsiTauLam ψb).symm (PowerSeries.C (deltaG - 1)) = _
  rw [map_sub, map_one, map_sub, map_one, katoPsiTauLam_symm_C_deltaG]

/-- **`ψ̄(−1) = 1`: `τ(s) ∈ (deltaSub)` forces `s ∈ (deltaSub)`** (PROVED). -/
theorem mem_span_deltaSub_of_psiTau_plus (h : ψb (-1) = 1) {s : KatoLam}
    (hs : katoPsiTauLam ψb s ∈ Ideal.span {deltaSub}) : s ∈ Ideal.span {deltaSub} := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hs
  have hs' : s = (katoPsiTauLam ψb).symm t * (katoPsiTauLam ψb).symm deltaSub := by
    rw [← map_mul, ht, RingEquiv.symm_apply_apply]
  have hd : (katoPsiTauLam ψb).symm deltaSub = deltaSub := by
    rw [katoPsiTauLam_symm_deltaSub, h, Units.val_one, Int.cast_one, one_mul]
    change PowerSeries.C deltaG - 1 = PowerSeries.C (deltaG - 1)
    rw [map_sub, map_one]
  rw [hs', hd]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- **`ψ̄(−1) = −1`: `τ(s) ∈ (deltaSub)` forces `s ∈ (deltaAdd)`** (PROVED). -/
theorem mem_span_deltaAdd_of_psiTau_minus (h : ψb (-1) = -1) {s : KatoLam}
    (hs : katoPsiTauLam ψb s ∈ Ideal.span {deltaSub}) : s ∈ Ideal.span {deltaAdd} := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hs
  have hs' : s = (katoPsiTauLam ψb).symm t * (katoPsiTauLam ψb).symm deltaSub := by
    rw [← map_mul, ht, RingEquiv.symm_apply_apply]
  have hd : (katoPsiTauLam ψb).symm deltaSub = -deltaAdd := by
    rw [katoPsiTauLam_symm_deltaSub, h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul]
    change -PowerSeries.C deltaG - 1 = -PowerSeries.C (deltaG + 1)
    rw [map_add, map_one]
    ring
  rw [hs', hd, mul_neg]
  exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

end Sign

/-! ## Nonvanishing at a prime from twisted specializations -/

section Twisted

variable {H : Type} [AddCommGroup H] [Module KatoLam H]

/-- **One family along `katoAug ∘ τ`** (PROVED): if `katoAug (τ s) = 0` forces `s ∈ 𝔮`, the image
of `z` in `H_𝔮` is nonzero. -/
theorem mkLinearMap_ne_zero_of_twisted (z : H) {F : Type} [Field F] [CharZero F]
    (ι₀ : ℤ_[2] →+* F) {ι : Type} [Infinite ι] (ev : ι → PowerSeries ℤ_[2] →+* F)
    (hC : ∀ i (a : ℤ_[2]), ev i (PowerSeries.C a) = ι₀ a)
    (hX : Function.Injective fun i => ev i PowerSeries.X) (τ : KatoLam →+* KatoLam)
    (sp : ι → H →+ F) (hsp : ∀ i (l : KatoLam) (m : H), sp i (l • m) = ev i (katoAug (τ l)) • sp i m)
    (hfin : {i | sp i z = 0}.Finite) (𝔮 : Ideal KatoLam) [𝔮.IsPrime]
    (h𝔮 : ∀ s : KatoLam, katoAug (τ s) = 0 → s ∈ 𝔮) :
    LocalizedModule.mkLinearMap 𝔮.primeCompl H z ≠ 0 := by
  intro h0
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff 𝔮.primeCompl
    (LocalizedModule.mkLinearMap 𝔮.primeCompl H)).mp h0
  have hs𝔮 : (s : KatoLam) ∉ 𝔮 := s.2
  have hsz : (s : KatoLam) • z = 0 := hs
  have haug : katoAug (τ (s : KatoLam)) ≠ 0 := fun ha => hs𝔮 (h𝔮 _ ha)
  have hcover : (Set.univ : Set ι) ⊆
      {i | ev i (katoAug (τ (s : KatoLam))) = 0} ∪ {i | sp i z = 0} := by
    intro i _
    have h1 := hsp i s z
    rw [hsz, map_zero] at h1
    rcases smul_eq_zero.mp h1.symm with h2 | h2
    · exact Or.inl h2
    · exact Or.inr h2
  exact Set.infinite_univ (((finite_setOf_ev_eq_zero ι₀ ev hC hX haug).union hfin).subset hcover)

/-- **Two families: nonvanishing at every prime** (PROVED). The first family covers the primes
containing `deltaSub`, the second those containing `deltaAdd`. -/
theorem mkLinearMap_ne_zero_of_twisted_pair (z : H) {F : Type} [Field F] [CharZero F]
    (ι₀ : ℤ_[2] →+* F) {ιp ιm : Type} [Infinite ιp] [Infinite ιm]
    (evp : ιp → PowerSeries ℤ_[2] →+* F) (hCp : ∀ i (a : ℤ_[2]), evp i (PowerSeries.C a) = ι₀ a)
    (hXp : Function.Injective fun i => evp i PowerSeries.X) (τp : KatoLam →+* KatoLam)
    (spp : ιp → H →+ F)
    (hspp : ∀ i (l : KatoLam) (m : H), spp i (l • m) = evp i (katoAug (τp l)) • spp i m)
    (hfinp : {i | spp i z = 0}.Finite)
    (hτp : ∀ s : KatoLam, katoAug (τp s) = 0 → s ∈ Ideal.span {deltaSub})
    (evm : ιm → PowerSeries ℤ_[2] →+* F) (hCm : ∀ i (a : ℤ_[2]), evm i (PowerSeries.C a) = ι₀ a)
    (hXm : Function.Injective fun i => evm i PowerSeries.X) (τm : KatoLam →+* KatoLam)
    (spm : ιm → H →+ F)
    (hspm : ∀ i (l : KatoLam) (m : H), spm i (l • m) = evm i (katoAug (τm l)) • spm i m)
    (hfinm : {i | spm i z = 0}.Finite)
    (hτm : ∀ s : KatoLam, katoAug (τm s) = 0 → s ∈ Ideal.span {deltaAdd})
    (𝔮 : Ideal KatoLam) [𝔮.IsPrime] :
    LocalizedModule.mkLinearMap 𝔮.primeCompl H z ≠ 0 := by
  rcases deltaSub_mem_or_deltaAdd_mem 𝔮 with h | h
  · exact mkLinearMap_ne_zero_of_twisted z ι₀ evp hCp hXp τp spp hspp hfinp 𝔮
      fun s hs => (Ideal.span_singleton_le_iff_mem 𝔮).mpr h (hτp s hs)
  · exact mkLinearMap_ne_zero_of_twisted z ι₀ evm hCm hXm τm spm hspm hfinm 𝔮
      fun s hs => (Ideal.span_singleton_le_iff_mem 𝔮).mpr h (hτm s hs)

end Twisted

/-! ## The specializations of `z₁` through the dyadic twist -/

section Instance

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- The trivial dyadic character gives the trivial character (PROVED). -/
theorem katoDyChar_one_apply (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoDyChar (1 : FullGroup 1 →* ℤˣ) σ = 1 := by
  rw [katoDyChar_spec]
  rfl

/-- **`χ_odd = χ_odd · 1 ∘ κ₈`**: the factorization for the companion `ψ̄ = 1`, `χ = χ_odd`
(PROVED). -/
theorem hfac_dyChar_one : ∀ σ, χo σ = χo σ * katoDyChar (1 : FullGroup 1 →* ℤˣ) σ := fun σ => by
  rw [katoDyChar_one_apply, mul_one]

/-- **The specialization of `𝐇¹(T₂E′(χ_odd) ⊗ ℤ₂[(ℤ/1)^×])` at `χ′` through the twist to
`χ = χ_odd · ψ̄ ∘ κ₈`**: augmentation, lane (a)'s twist `Ψ`, the tower isomorphism, then
`Z.spTw χ`. -/
def katoSpDy (ψb : FullGroup 1 →* ℤˣ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ) (ζ : AppE.katoOddChar) :
    katoZSHgen (ellTate E' katoGTOmega) (katoRTTwistRep E' χo) (katoRTTwistRep_cont χo hχo) M 1 →+
      AlgebraicClosure ℚ_[2] :=
  (Z.spTw χ hχ ζ).comp ((katoTwTowerLamEquiv M χ hχ).toLinearMap.toAddMonoidHom.comp
    ((katoPsiTwEquivLam M ψb (katoDyChar ψb) (katoDyChar_spec ψb) (ellTate E' katoGTOmega)
      (katoRTTwistRep E' χo) (katoRTTwistRep E' χ) (katoDy_hρ χo ψb χ hfac)
      (katoRTTwistRep_cont χo hχo) (katoRTTwistRep_cont χ hχ) 1).toLinearMap.toAddMonoidHom.comp
      (katoLinEquivLam (katoShapAugEquiv (katoRTTwistRep_cont χo hχo) M)).toLinearMap.toAddMonoidHom))

/-- **Semilinearity of `katoSpDy` along `katoAug ∘ τ_{ψ̄}`** (PROVED from `hsmul` at `χ`). -/
theorem katoSpDy_smul (ψb : FullGroup 1 →* ℤˣ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ)
    (hsmul : ∀ (ζ : AppE.katoOddChar) (l : KatoLam) (m : katoNAH M E' χ hχ 1),
      Z.spTw χ hχ ζ (l • m) = katoEv ζ l • Z.spTw χ hχ ζ m)
    (ζ : AppE.katoOddChar) (l : KatoLam)
    (m : katoZSHgen (ellTate E' katoGTOmega) (katoRTTwistRep E' χo) (katoRTTwistRep_cont χo hχo)
      M 1) :
    katoSpDy Z χo hχo ψb χ hχ hfac ζ (l • m) =
      katoEvPS ζ (katoAug ((katoPsiTauLam ψb : KatoLam →+* KatoLam) l)) •
        katoSpDy Z χo hχo ψb χ hχ hfac ζ m := by
  simp only [katoSpDy, AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe]
  rw [map_smul, LinearEquiv.map_smulₛₗ, map_smul, hsmul]
  rfl

/-- **The value of `katoSpDy` at `z₁` is the specialization of `katoZDDyNat`** (PROVED: lane (b)'s
`katoZDDyNat_eq_psi`). -/
theorem katoSpDy_class (ψb : FullGroup 1 →* ℤˣ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ) {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ)
    (hψ : ∀ σ, χo σ = ψ (katoCycD d σ)) (ζ : AppE.katoOddChar) :
    katoSpDy Z χo hχo ψb χ hχ hfac ζ (katoZDTwClass Z χo hχo ψ hψ 1) =
      Z.spTw χ hχ ζ (katoZDDyNat Z χo hχo ψb χ hχ hfac d ψ hψ) := by
  rw [katoZDDyNat_eq_psi]
  rfl

/-- **Kato, Theorem 13.4, hypothesis (i), at `χ_odd`** (PROVED from the inputs at the two companion
characters `χ_p = χ_odd · ψ̄_p ∘ κ₈`, `ψ̄_p(−1) = 1`, and `χ_m = χ_odd · ψ̄_m ∘ κ₈`, `ψ̄_m(−1) = −1`):
`hsmul` (OPEN) and `KatoYPrintedCharsDy` (Kato 9.7, 6.6, 13.5 (2) on the node's data, the shared
twist link, the admissibility of `c, d_s`, the choice of `ξ`, `N ≠ 0`, `d` odd) at each. -/
theorem kato134i_katoZDTwClass {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ)
    (hψ : ∀ σ, χo σ = ψ (katoCycD d σ))
    (ψbp ψbm : FullGroup 1 →* ℤˣ) (hψbp : ψbp (-1) = 1) (hψbm : ψbm (-1) = -1)
    (χp : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχp : IsOpen (χp.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacp : ∀ σ, χp σ = χo σ * katoDyChar ψbp σ)
    (χm : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχm : IsOpen (χm.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacm : ∀ σ, χm σ = χo σ * katoDyChar ψbm σ)
    (hsmulp : ∀ (ζ : AppE.katoOddChar) (l : KatoLam) (m : katoNAH M E' χp hχp 1),
      Z.spTw χp hχp ζ (l • m) = katoEv ζ l • Z.spTw χp hχp ζ m)
    (hsmulm : ∀ (ζ : AppE.katoOddChar) (l : KatoLam) (m : katoNAH M E' χm hχm 1),
      Z.spTw χm hχm ζ (l • m) = katoEv ζ l • Z.spTw χm hχm ζ m)
    (hPp : KatoYPrintedCharsDy Z χp hχp d ψ ψbp
      (katoZDDyNat Z χo hχo ψbp χp hχp hfacp d ψ hψ) (Z.spTw χp hχp))
    (hPm : KatoYPrintedCharsDy Z χm hχm d ψ ψbm
      (katoZDDyNat Z χo hχo ψbm χm hχm hfacm d ψ hψ) (Z.spTw χm hχm)) :
    Kato134i (katoRTTwistRep E' χo) (katoRTTwistRep_cont χo hχo) M
      (katoZDTwClass Z χo hχo ψ hψ 1) := by
  intro 𝔮 _ _
  have hinf : Infinite AppE.katoOddChar := infinite_katoOddChar
  have hC : ∀ (ζ : AppE.katoOddChar) (a : ℤ_[2]), katoEvPS ζ (PowerSeries.C a) =
      ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp (PadicInt.Coe.ringHom (p := 2))) a :=
    fun ζ a => katoEvPS_C ζ a
  have hX : Function.Injective fun ζ : AppE.katoOddChar => katoEvPS ζ PowerSeries.X :=
    fun ζ ζ' h => katoEvPoint_injective (by
      have h' : katoEvPS ζ PowerSeries.X = katoEvPS ζ' PowerSeries.X := h
      rwa [katoEvPS_X, katoEvPS_X] at h')
  have hfinp : {ζ | katoSpDy Z χo hχo ψbp χp hχp hfacp ζ (katoZDTwClass Z χo hχo ψ hψ 1) = 0}.Finite := by
    simp only [katoSpDy_class]
    exact spTw_finite_of_printedGen Z hPp.toGen
  have hfinm : {ζ | katoSpDy Z χo hχo ψbm χm hχm hfacm ζ (katoZDTwClass Z χo hχo ψ hψ 1) = 0}.Finite := by
    simp only [katoSpDy_class]
    exact spTw_finite_of_printedGen Z hPm.toGen
  exact mkLinearMap_ne_zero_of_twisted_pair (katoZDTwClass Z χo hχo ψ hψ 1)
    ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp (PadicInt.Coe.ringHom (p := 2)))
    katoEvPS hC hX (katoPsiTauLam ψbp : KatoLam →+* KatoLam)
    (katoSpDy Z χo hχo ψbp χp hχp hfacp) (katoSpDy_smul Z χo hχo ψbp χp hχp hfacp hsmulp) hfinp
    (fun s hs => mem_span_deltaSub_of_psiTau_plus ψbp hψbp (mem_span_deltaSub_of_katoAug_eq_zero hs))
    katoEvPS hC hX (katoPsiTauLam ψbm : KatoLam →+* KatoLam)
    (katoSpDy Z χo hχo ψbm χm hχm hfacm) (katoSpDy_smul Z χo hχo ψbm χm hχm hfacm hsmulm) hfinm
    (fun s hs => mem_span_deltaAdd_of_psiTau_minus ψbm hψbm (mem_span_deltaSub_of_katoAug_eq_zero hs))
    𝔮

end Instance

end ZInQ.Manuscript.RC.Even.AppE
