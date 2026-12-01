import ZInQKernel.Contrib.OneProof.RC.Even.AppEKato134iZD
import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroDyZDXi

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): Kato 13.4 (i) at `χ_odd`, on the `ξ`-form of 9.7

Edition for v2 of `kato134i_katoZDTwClass` (`AppEKato134iZD.lean`, unchanged). The printed bundles at
the two companion characters are `KatoYPrintedCharsDyXi`: Theorem 9.7 enters only in its
`ξ`-combination form at the node's parameters (`ZD.KatoThm9_7Xi`), which follows from the
per-coordinate form (`ZD.katoThm9_7Xi_of_thm9_7`) and is what the native local objects provide.
Everything else (the inputs `hsmul`, the other printed fields, the transport and the
two-minimal-primes argument) is as in `kato134i_katoZDTwClass`.

* `kato134i_katoZDTwClassXi` (PROVED): Kato 13.4 (i) at `katoZDTwClass Z χ_odd hχ_odd ψ hψ 1` from
  `hsmul` and `KatoYPrintedCharsDyXi` at `χ_p` (`ψ̄_p(−1) = 1`) and `χ_m` (`ψ̄_m(−1) = −1`).
-/

open scoped TensorProduct

noncomputable section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.KatoDeltaComponent ZInQ.Contrib.K16Kato134
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular

section Instance

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **Kato, Theorem 13.4, hypothesis (i), at `χ_odd`, on the `ξ`-form of Theorem 9.7** (PROVED; as
`kato134i_katoZDTwClass`, with `KatoYPrintedCharsDyXi` at the two companion characters). -/
theorem kato134i_katoZDTwClassXi {d : ℕ+} (ψ : (ZMod d)ˣ →* ℤˣ)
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
