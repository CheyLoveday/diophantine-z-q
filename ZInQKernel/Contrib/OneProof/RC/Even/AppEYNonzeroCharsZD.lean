import ZInQKernel.Contrib.OneProof.RC.Even.AppEYNonzeroPrintedZD
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoChars

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): `y_{2^∞} ≠ 0` with the characters constructed

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, ¶7, first bullet (tex 7209–7222). Here the
characters `χ_x χ′` of the finiteness step are the constructed Dirichlet characters
`katoChr D ψ ζ` (`AppEKatoChars.lean`), indexed by Kato's odd finite-order characters `ζ` of
`G_∞`. So the bookkeeping fields of `KatoYPrintedZD` are PROVED: the support of the levels in
`prime(2Nd)` (`side`, `two_mem`), the distinctness of the primitive characters (`chr_inj`), and
the number-field data of the link (`K = ℚ̄`, `ℚ̄ → ℚ̄₂`, `ℚ̄ → ℂ`, `χK = katoChiK D ψ ζ`).

* `KatoYPrintedChars`: the remaining inputs. They are Kato 9.7, 6.6 and 13.5 (2), the shared twist
  link at the constructed characters, the admissibility of `c, d_s`, the choice of `ξ`, `N ≠ 0`,
  and `D` odd.
* `KatoYPrintedChars.toPrinted` (PROVED): they give `KatoYPrintedZD` with `chr = katoChr D ψ`.
* `katoZDYMj_ne_zero_chars` (PROVED): `y_{2^∞} ≠ 0` from `hsmul` and `KatoYPrintedChars`.
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.ExpStar

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The inputs of `y ≠ 0` with the characters constructed** (printed statements on the node's
data, the shared link, and conjuncts of the cited setting; tex 7210–7217). -/
structure KatoYPrintedChars (Z : KatoZetaData W M) (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))) (D : ℕ+)
    (ψ : (ZMod D)ˣ →* ℤˣ) (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (sp : ZInQ.Manuscript.RC.Even.AppE.katoOddChar → katoNAH M E' χ hχ 1 →+
      AlgebraicClosure ℚ_[2]) : Prop where
  /-- Kato, Thm. 9.7, p. 189 (PRINTED, asserted on the node's data; lane (d)). -/
  h97 : ZD.KatoThm9_7 Z
  /-- Kato, Thm. 6.6 (1), p. 163 (PRINTED, asserted on the node's data; lane (d)). -/
  h66 : ZD.KatoThm6_6 Z
  /-- Kato, Thm. 13.5 (2), p. 227 (PRINTED, asserted on the node's data). -/
  h135 : KatoThm13_5_2 Z.LS
  /-- The shared twist link (TRANSCRIPTION, tex 7211–7212) at the constructed character `χ_x χ′`,
  for the local class of the fixed combination `ξ`. -/
  link : ∀ ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar,
    ∃ g : TensorProduct ℚ (AlgebraicClosure ℚ_[2]) (CyclotomicField (katoChrLevel D ζ : ℕ) ℚ),
      katoTwistLinkOf Z (katoChrLevel D ζ : ℕ)
        (zlocXiZD Z (katoChrLevel D ζ : ℕ) (Z.c : ℤ) (Z.ds : ℤ) (katoSpecS W D))
        katoQbarToF (katoChiK D ψ ζ) g (sp ζ (katoZDYNat Z χ hχ D ψ hψ))
  /-- The admissibility of `c, d_s` (part of the cited existential). -/
  hcd_disj : Disjoint ((Z.c : ℤ) * (Z.ds : ℤ)).natAbs.primeFactors (katoSpecS W D)
  hcd_six : Int.gcd ((Z.c : ℤ) * (Z.ds : ℤ)) 6 = 1
  hd_N : Int.gcd (Z.ds : ℤ) W.N = 1
  hc_one : (Z.c : ℤ) ≡ 1 [ZMOD W.N]
  hd_one : (Z.ds : ℤ) ≡ 1 [ZMOD W.N]
  hc_gt : 1 < |(Z.c : ℤ)|
  hd_gt : 1 < |(Z.ds : ℤ)|
  /-- The choice of `ξ` (Kato 13.6–13.7; tex 6923–6929). -/
  xi : ∀ ε : ℂ, ε ^ 2 = 1 → ZD.pmPart Z ε ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) ≠ 0
  /-- The newform setting. -/
  hN : W.N ≠ 0
  /-- `χ_x` has odd conductor `D` (no dyadic part). -/
  hD : Odd (D : ℕ)

/-- **The bookkeeping of the characters** (PROVED): `KatoYPrintedChars` gives `KatoYPrintedZD`
with `chr = katoChr D ψ`. -/
theorem KatoYPrintedChars.toPrinted {Z : KatoZetaData W M}
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))} {D : ℕ+}
    {ψ : (ZMod D)ˣ →* ℤˣ} {hψ : ∀ σ, χ σ = ψ (katoCycD D σ)}
    {sp : ZInQ.Manuscript.RC.Even.AppE.katoOddChar → katoNAH M E' χ hχ 1 →+
      AlgebraicClosure ℚ_[2]}
    (h : KatoYPrintedChars Z χ hχ D ψ hψ sp) :
    KatoYPrintedZD Z χ hχ D ψ hψ sp (katoChr D ψ) where
  h97 := h.h97
  h66 := h.h66
  h135 := h.h135
  link ζ := by
    obtain ⟨g, hg⟩ := h.link ζ
    exact ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, katoQbarToF, katoQbarToC,
      katoChiK D ψ ζ, g, fun b => katoChr_apply D ψ ζ b, hg⟩
  side ζ := by
    refine ⟨⟨2, two_mem_primeFactors D W.N h.hN⟩,
      fun q hq => Nat.prime_of_mem_primeFactors hq, ?_⟩
    have hlev : ((katoChr D ψ ζ).1 : ℕ) * W.N =
        (D : ℕ) * 2 ^ ((katoOddCharLevel ζ + 1) + 1) * W.N := by
      rw [show (katoChr D ψ ζ).1 = katoChrLevel D ζ from rfl, katoChrLevel_coe]
    rw [hlev]
    exact primeFactors_level_subset D (katoOddCharLevel ζ + 1) W.N h.hN
  two_mem := two_mem_primeFactors D W.N h.hN
  hcd_disj := h.hcd_disj
  hcd_six := h.hcd_six
  hd_N := h.hd_N
  hc_one := h.hc_one
  hd_one := h.hd_one
  hc_gt := h.hc_gt
  hd_gt := h.hd_gt
  xi := h.xi
  hN := h.hN
  chr_inj := katoChr_injective D ψ h.hD

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc

/-- **`y_{2^∞} ≠ 0` with the characters constructed** (PROVED from `hsmul` and
`KatoYPrintedChars`; tex 7209–7222). -/
theorem katoZDYMj_ne_zero_chars (Z : KatoZetaData W M)
    {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}
    {R : Type} [CommRing R] [Algebra cycIwasawaRing R] (S' : Submonoid cycIwasawaRing)
    [IsLocalization S' R] (h2 : iwasawaEquiv (2 : PowerSeries ℤ_[2]) ∈ S')
    (h0 : (0 : cycIwasawaRing) ∉ S') {Mj : Type} [AddCommGroup Mj] [Module R Mj]
    (e : Mj ≃ₗ[R] R ⊗[KatoLam] katoNAH M E' χ hχ 1) (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ, χ σ = ψ (katoCycD D σ))
    (hsmul : ∀ (ζ : ZInQ.Manuscript.RC.Even.AppE.katoOddChar) (l : KatoLam)
      (m : katoNAH M E' χ hχ 1), Z.spTw χ hχ ζ (l • m) = katoEv ζ l • Z.spTw χ hχ ζ m)
    (hP : KatoYPrintedChars Z χ hχ D ψ hψ (Z.spTw χ hχ)) :
    katoZDYMj Z e D ψ hψ ≠ 0 :=
  katoZDYMj_ne_zero_of_printed Z S' h2 h0 e D ψ hψ hsmul (katoChr D ψ) hP.toPrinted

end ZInQ.Manuscript.RC.Even.AppE
