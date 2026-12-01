import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroAnn
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKato134iZDXi

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): Kato 13.4 (i) at `χ_odd` from the annihilator form

Edition of `kato134i_katoZDTwClassXi` (`AppEKato134iZDXi.lean`, unchanged) with the OPEN input
`hsmul` at the two companion characters replaced by its annihilator form at the class actually used,
`KatoSpAnn` at the dyadic class `katoZDDyNat` (`AppEYNonzeroAnn.lean`; `KatoSpAnn.of_hsmul` derives it
from `hsmul`). All results are PROVED.

* `mkLinearMap_ne_zero_of_twisted_ann`, `mkLinearMap_ne_zero_of_twisted_pair_ann`: as
  `mkLinearMap_ne_zero_of_twisted(_pair)`, with `s • z = 0 → ev_i(katoAug (τ s)) • sp_i(z) = 0` in
  place of the semilinearity of the `sp_i`.
* `katoSpDy_ann`: from `KatoSpAnn` at `katoZDDyNat`, `s • z₁ = 0` gives
  `katoEvPS ζ (katoAug (τ_{ψ̄} s)) • katoSpDy ζ z₁ = 0` (lane (a)'s twist is semilinear along `τ_{ψ̄}`,
  the other identifications are linear).
* `kato134i_katoZDTwClassXi_ann`: Kato 13.4 (i) at `katoZDTwClass Z χ_odd hχ_odd ψ hψ 1` from
  `KatoSpAnn` and `KatoYPrintedCharsDyXi` at `χ_p` (`ψ̄_p(−1) = 1`) and `χ_m` (`ψ̄_m(−1) = −1`).
-/

open scoped TensorProduct

noncomputable section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.KatoDeltaComponent ZInQ.Contrib.K16Kato134
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular

section Twisted

variable {H : Type} [AddCommGroup H] [Module KatoLam H]

/-- **One family along `katoAug ∘ τ`, from the annihilator form** (PROVED): as
`mkLinearMap_ne_zero_of_twisted`. -/
theorem mkLinearMap_ne_zero_of_twisted_ann (z : H) {F : Type} [Field F] [CharZero F]
    (ι₀ : ℤ_[2] →+* F) {ι : Type} [Infinite ι] (ev : ι → PowerSeries ℤ_[2] →+* F)
    (hC : ∀ i (a : ℤ_[2]), ev i (PowerSeries.C a) = ι₀ a)
    (hX : Function.Injective fun i => ev i PowerSeries.X) (τ : KatoLam →+* KatoLam)
    (sp : ι → H →+ F) (hann : ∀ s : KatoLam, s • z = 0 → ∀ i, ev i (katoAug (τ s)) • sp i z = 0)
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
    rcases smul_eq_zero.mp (hann s hsz i) with h2 | h2
    · exact Or.inl h2
    · exact Or.inr h2
  exact Set.infinite_univ (((finite_setOf_ev_eq_zero ι₀ ev hC hX haug).union hfin).subset hcover)

/-- **Two families, from the annihilator form: nonvanishing at every prime** (PROVED): as
`mkLinearMap_ne_zero_of_twisted_pair`. -/
theorem mkLinearMap_ne_zero_of_twisted_pair_ann (z : H) {F : Type} [Field F] [CharZero F]
    (ι₀ : ℤ_[2] →+* F) {ιp ιm : Type} [Infinite ιp] [Infinite ιm]
    (evp : ιp → PowerSeries ℤ_[2] →+* F) (hCp : ∀ i (a : ℤ_[2]), evp i (PowerSeries.C a) = ι₀ a)
    (hXp : Function.Injective fun i => evp i PowerSeries.X) (τp : KatoLam →+* KatoLam)
    (spp : ιp → H →+ F)
    (hannp : ∀ s : KatoLam, s • z = 0 → ∀ i, evp i (katoAug (τp s)) • spp i z = 0)
    (hfinp : {i | spp i z = 0}.Finite)
    (hτp : ∀ s : KatoLam, katoAug (τp s) = 0 → s ∈ Ideal.span {deltaSub})
    (evm : ιm → PowerSeries ℤ_[2] →+* F) (hCm : ∀ i (a : ℤ_[2]), evm i (PowerSeries.C a) = ι₀ a)
    (hXm : Function.Injective fun i => evm i PowerSeries.X) (τm : KatoLam →+* KatoLam)
    (spm : ιm → H →+ F)
    (hannm : ∀ s : KatoLam, s • z = 0 → ∀ i, evm i (katoAug (τm s)) • spm i z = 0)
    (hfinm : {i | spm i z = 0}.Finite)
    (hτm : ∀ s : KatoLam, katoAug (τm s) = 0 → s ∈ Ideal.span {deltaAdd})
    (𝔮 : Ideal KatoLam) [𝔮.IsPrime] :
    LocalizedModule.mkLinearMap 𝔮.primeCompl H z ≠ 0 := by
  rcases deltaSub_mem_or_deltaAdd_mem 𝔮 with h | h
  · exact mkLinearMap_ne_zero_of_twisted_ann z ι₀ evp hCp hXp τp spp hannp hfinp 𝔮
      fun s hs => (Ideal.span_singleton_le_iff_mem 𝔮).mpr h (hτp s hs)
  · exact mkLinearMap_ne_zero_of_twisted_ann z ι₀ evm hCm hXm τm spm hannm hfinm 𝔮
      fun s hs => (Ideal.span_singleton_le_iff_mem 𝔮).mpr h (hτm s hs)

end Twisted

section Instance

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **The annihilator form through the dyadic twist** (PROVED): from `KatoSpAnn` at the class
`katoZDDyNat`, `s • z₁ = 0` gives `katoEvPS ζ (katoAug (τ_{ψ̄} s)) • katoSpDy ζ z₁ = 0`. -/
theorem katoSpDy_ann (ψb : FullGroup 1 →* ℤˣ) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfac : ∀ σ, χ σ = χo σ * katoDyChar ψb σ) {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ)
    (hψ : ∀ σ, χo σ = ψ (katoCycD d σ))
    (hann : KatoSpAnn Z χ hχ (katoZDDyNat Z χo hχo ψb χ hχ hfac d ψ hψ)) (s : KatoLam)
    (hs : s • katoZDTwClass Z χo hχo ψ hψ 1 = 0) (ζ : AppE.katoOddChar) :
    katoEvPS ζ (katoAug ((katoPsiTauLam ψb : KatoLam →+* KatoLam) s)) •
      katoSpDy Z χo hχo ψb χ hχ hfac ζ (katoZDTwClass Z χo hχo ψ hψ 1) = 0 := by
  have h1 : (katoTwTowerLamEquiv M χ hχ) ((katoPsiTwEquivLam M ψb (katoDyChar ψb)
      (katoDyChar_spec ψb) (ellTate E' katoGTOmega) (katoRTTwistRep E' χo) (katoRTTwistRep E' χ)
      (katoDy_hρ χo ψb χ hfac) (katoRTTwistRep_cont χo hχo) (katoRTTwistRep_cont χ hχ) 1)
      ((katoLinEquivLam (katoShapAugEquiv (katoRTTwistRep_cont χo hχo) M))
        (s • katoZDTwClass Z χo hχo ψ hψ 1))) = 0 := by
    rw [hs, map_zero, map_zero, map_zero]
  rw [map_smul, LinearEquiv.map_smulₛₗ, map_smul] at h1
  have hT : (katoPsiTauLam ψb : KatoLam →+* KatoLam) s •
      katoZDDyNat Z χo hχo ψb χ hχ hfac d ψ hψ = 0 := by
    rw [katoZDDyNat_eq_psi]
    exact h1
  rw [katoSpDy_class]
  exact hann _ hT ζ

/-- **Kato, Theorem 13.4, hypothesis (i), at `χ_odd`, from the annihilator form** (PROVED; as
`kato134i_katoZDTwClassXi`, with `KatoSpAnn` at the dyadic classes of the two companion characters
in place of `hsmul`). -/
theorem kato134i_katoZDTwClassXi_ann {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ)
    (hψ : ∀ σ, χo σ = ψ (katoCycD d σ))
    (ψbp ψbm : FullGroup 1 →* ℤˣ) (hψbp : ψbp (-1) = 1) (hψbm : ψbm (-1) = -1)
    (χp : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχp : IsOpen (χp.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacp : ∀ σ, χp σ = χo σ * katoDyChar ψbp σ)
    (χm : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχm : IsOpen (χm.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (hfacm : ∀ σ, χm σ = χo σ * katoDyChar ψbm σ)
    (hannp : KatoSpAnn Z χp hχp (katoZDDyNat Z χo hχo ψbp χp hχp hfacp d ψ hψ))
    (hannm : KatoSpAnn Z χm hχm (katoZDDyNat Z χo hχo ψbm χm hχm hfacm d ψ hψ))
    (hPp : KatoYPrintedCharsDyXi Z χp hχp d ψ ψbp
      (katoZDDyNat Z χo hχo ψbp χp hχp hfacp d ψ hψ) (Z.spTw χp hχp))
    (hPm : KatoYPrintedCharsDyXi Z χm hχm d ψ ψbm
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
    exact spTw_finite_of_printedGenXi Z hPp.toGen
  have hfinm : {ζ | katoSpDy Z χo hχo ψbm χm hχm hfacm ζ (katoZDTwClass Z χo hχo ψ hψ 1) = 0}.Finite := by
    simp only [katoSpDy_class]
    exact spTw_finite_of_printedGenXi Z hPm.toGen
  exact mkLinearMap_ne_zero_of_twisted_pair_ann (katoZDTwClass Z χo hχo ψ hψ 1)
    ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp (PadicInt.Coe.ringHom (p := 2)))
    katoEvPS hC hX (katoPsiTauLam ψbp : KatoLam →+* KatoLam)
    (katoSpDy Z χo hχo ψbp χp hχp hfacp)
    (fun s hs ζ => katoSpDy_ann Z χo hχo ψbp χp hχp hfacp ψ hψ hannp s hs ζ) hfinp
    (fun s hs => mem_span_deltaSub_of_psiTau_plus ψbp hψbp (mem_span_deltaSub_of_katoAug_eq_zero hs))
    katoEvPS hC hX (katoPsiTauLam ψbm : KatoLam →+* KatoLam)
    (katoSpDy Z χo hχo ψbm χm hχm hfacm)
    (fun s hs ζ => katoSpDy_ann Z χo hχo ψbm χm hχm hfacm ψ hψ hannm s hs ζ) hfinm
    (fun s hs => mem_span_deltaAdd_of_psiTau_minus ψbm hψbm (mem_span_deltaSub_of_katoAug_eq_zero hs))
    𝔮

end Instance

end ZInQ.Manuscript.RC.Even.AppE
