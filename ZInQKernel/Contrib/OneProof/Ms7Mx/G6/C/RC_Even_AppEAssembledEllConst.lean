import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllConst
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEZeroIffKato
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_CharEvalHeightOne
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEEllKatoHCyc

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllConst` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
universe w
namespace ZInQ.Manuscript.RC.Even.Assembled

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.AppE ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Manuscript.RC.Even.ZeroIff ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 CategoryTheory
/-- **`const` and `zero_iff` at one constituent, from one witness** (PROVED: assembly). -/
theorem ell_const_zeroIffNC [HasDerivedCategory.{w} AddCommGrpCat.{0}] {ℓ N : ℕ} {hℓ : ℓ ≠ 0}
    {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic] {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
    (K : EllKatoUniformNC ℓ N hℓ hNp L cE) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    [(ellE ℓ (fam.h x)).IsElliptic]
    (H : EllSixTermHyp (h := fam.h x) hNp (unusedPrimes fam.support (fam.h x)))
    (Kx : EllKatoConstituentNC K fam x H.invv H.invR H.h1' H.hloc' H.C H.eM) (hℓodd : Odd ℓ)
    {A : Subring (PowerSeries ℚ_[2])} {M : EvenWedgeModel A fam.b cE}
    {hΛ : ∀ l : PowerSeries ℤ_[2], Outer.coeLam l ∈ A} {ΛG : Type} [CommRing ΛG]
    {toOuter : ΛG →+* Outer.LamTwoGroupRing fam.b} {E : EvenCommonModel M hΛ ΛG toOuter}
    {σ₀ : ΛG →+* ℤ_[2]}
    (Cc : E.CentralAt x σ₀ H.C.P H.C.H2p (H.C.a Kx.t₀) Kx.b H.C.p₀ H.C.lH2p)
    (Cg : ℤ)
    (hgB : ∀ h : ℤ, h ≠ 0 →
      ((Nat.log 2 (Nat.card (AddCommGroup.primaryComponent
        (qtwist (Ecurve ℓ) h).toAffine.Point 2)) : ℕ) : ℤ) ≤ Cg) :
    (central (charEval M.u x) = 0 ↔ L.Lstar (fam.h x) = 0) ∧
    (L.Lstar (fam.h x) ≠ 0 →
      ∃ O : ConstituentOutputConcrete ℓ (fam.h x) (activePrimes (fam.h x) N)
        (unusedPrimes fam.support (fam.h x)) (2 * N).primeFactors K.CE Cg 2 K.Ce,
        O.len.v2u = (central (charEval M.u x)).valuation ∧
        O.v2L = padicValRat 2 (L.Lstar (fam.h x)) ∧ O.len.s = shaLen (Ecurve ℓ) (fam.h x)) :=
  ⟨ellZeroIff_of_katoNC Kx hℓodd H.ep H.joint.2.2.2.2.2.1 H.hpr H.hLR H.hcz Cc,
    fun hL => ellConst_of_sixTermHypNC H Kx hℓodd Cg hgB hL Cc⟩

end ZInQ.Manuscript.RC.Even.Assembled
