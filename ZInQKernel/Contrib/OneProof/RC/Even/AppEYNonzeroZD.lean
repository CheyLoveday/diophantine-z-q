import ZInQKernel.Contrib.OneProof.K16KatoZDE1
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoLocalization
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoEval

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): `y_{2^∞} ≠ 0` on the data-only zeta node

The port of `AppEYNonzero.lean` to the data-only node `KatoZetaData W M`. There the characters are
the odd finite-order characters `katoOddChar` of `G_∞` (by `χ′(5) = ζ`) and the specializations
`Z.spTw` take values in `ℚ̄₂ = AlgebraicClosure ℚ_[2]`. The evaluations are Kato's
`σ ↦ κ(σ)⁻¹χ′(σ)⁻¹` (13.7), defined algebraically as `katoEv` (`AppEKatoEval.lean`), so the
infinitude of the characters and the properties of the evaluations are PROVED.

* `katoZDYMj_ne_zero` (PROVED; tex 7209–7222). Assume the specializations are semilinear along
  `katoEv` (`hsmul`, the transcription of "(13.7.1) factors through `𝐇¹/𝔭𝐇¹`") and only finitely
  many of them vanish at `y_{2^∞}` (`hfin`; derived from Kato 9.7 + 6.6 + 13.5 (2) by
  `spTw_y_finite_of_printed` once those are stated on `KatoZetaData`). Then `y_{2^∞} ≠ 0` in `Mj`,
  for any localization `R` of the cyclotomic Iwasawa ring with `2` and not `0` among its
  denominators.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **`y_{2^∞} ≠ 0` in `Mj` on the data-only node** (PROVED from `hsmul` and `hfin`;
tex 7209–7222). -/
theorem katoZDYMj_ne_zero (Z : KatoZetaData W M)
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
    {R : Type} [CommRing R] [Algebra cycIwasawaRing R] (S' : Submonoid cycIwasawaRing)
    [IsLocalization S' R] (h2 : iwasawaEquiv (2 : PowerSeries ℤ_[2]) ∈ S')
    (h0 : (0 : cycIwasawaRing) ∉ S') {Mj : Type} [AddCommGroup Mj] [Module R Mj]
    (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1) (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (hsmul : ∀ (ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar) (l : KatoLam)
      (m : katoNAH M E' χ hχ 1), Z.spTw χ hχ ζ (l • m) = katoEv ζ l • Z.spTw χ hχ ζ m)
    (hfin : {ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar |
      Z.spTw χ hχ ζ (katoZDYNat Z χ hχ D ψ hψ) = 0}.Finite) :
    katoZDYMj Z e D ψ hψ ≠ 0 := by
  have hinf : Infinite ZInQ.Manuscript.RC.Even.AppE.katoOddChar := infinite_katoOddChar
  have htm : (1 : R) ⊗ₜ[KatoLam] katoZDYNat Z χ hχ D ψ hψ ≠ 0 :=
    tmul_ne_zero_of_katoLam iwasawaEquiv.toRingHom iwasawaEquiv.bijective
      (fun a => RingHom.congr_fun (katoNA_hψ R) a) S' h2 h0
      ((algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).comp (PadicInt.Coe.ringHom (p := 2)))
      katoEvPS (fun ζ a => katoEvPS_C ζ a)
      (fun ζ ζ' h => katoEvPoint_injective (by
        have h' : katoEvPS ζ PowerSeries.X = katoEvPS ζ' PowerSeries.X := h
        rwa [katoEvPS_X, katoEvPS_X] at h'))
      (Z.spTw χ hχ) (fun ζ l m => hsmul ζ l m) (katoZDYNat Z χ hχ D ψ hψ) hfin
  intro h0'
  apply htm
  rw [← katoZDYMj_apply Z e D ψ hψ, h0', map_zero]

end ZInQ.Manuscript.RC.Even.AppE
