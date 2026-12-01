import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoHCyc
import ZInQKernel.Contrib.OneProof.RC.Even.AppEZeroIffKato
import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonCentral
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterLamGroup
import ZInQKernel.Contrib.OneProof.GaloisSixTermWitness
import ZInQKernel.Contrib.OneProof.RC.Even.EllGlobalTorsBound
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterLamHalf
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterLamGroupHalf

/-!
# Theorem 5.3, App E for `E_ℓ`: `const` and `zero_iff` from one canonical six-term witness

At a corank-zero constituent `x`, the six-term hypotheses `H : EllSixTermHyp` give the canonical
witness `(H.invv, H.invR, H.h1', H.hloc', H.C, H.eM)` (`Classical.choose` only for the invariant
maps). For Kato's constituent data `Kx` at that witness and the central conjunct `Cc` of the common
model, the receivers' `zero_iff` (lane (e)'s `ellZeroIff_of_kato`) and `const` (lane (d)'s
`ellConst_of_sixTermHyp`) hold. The SAME `H`, `Kx` and `Cc` feed both (`ell_const_zeroIff`).

The uniform global-torsion bound `hgB` comes from `ell_hgB` (PROVED): the points inject at `2`, and
the local `2`-primary torsion at `2` of every twist is bounded uniformly.
-/

noncomputable section

universe w

namespace ZInQ.Manuscript.RC.Even.Assembled

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.AppE ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Manuscript.RC.Even.ZeroIff ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 CategoryTheory

/-- **The uniform global-torsion bound** (PROVED): `log₂ #(E_ℓ^h)(ℚ)[2^∞] ≤ Cg` for every `h ≠ 0`. -/
theorem ell_hgB {ℓ : ℕ} (hℓ : ℓ ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (hM2 : MilneADT_I_3_3 2) :
    ∃ Cg : ℤ, ∀ h : ℤ, h ≠ 0 →
      ((Nat.log 2 (Nat.card (AddCommGroup.primaryComponent
        (qtwist (Ecurve ℓ) h).toAffine.Point 2)) : ℕ) : ℤ) ≤ Cg := by
  obtain ⟨C, hC⟩ := ellLocalTorsLen_fixed_bounded ℓ N
  refine ⟨C, fun h hh => ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin := ellLocalPrimary_finite hℓ hh 2 hM2
  exact_mod_cast (natLog_card_primary_le_local _ hfin).trans (hC h hh 2 (two_mem_fix hN))

/-- **`const` and `zero_iff` at one constituent, from one witness** (PROVED: assembly). -/
theorem ell_const_zeroIff [HasDerivedCategory.{w} AddCommGrpCat.{0}] {ℓ N : ℕ} {hℓ : ℓ ≠ 0}
    {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic] {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
    (K : EllKatoUniform ℓ N hℓ hNp L cE) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    [(ellE ℓ (fam.h x)).IsElliptic]
    (H : EllSixTermHyp (h := fam.h x) hNp (unusedPrimes fam.support (fam.h x)))
    (Kx : EllKatoConstituent K fam x H.invv H.invR H.h1' H.hloc' H.C H.eM)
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
  ⟨ellZeroIff_of_kato Kx H.ep H.joint.2.2.2.2.2.1 H.hpr H.hLR H.hcz Cc,
    fun hL => ellConst_of_sixTermHyp H Kx Cg hgB hL Cc⟩

end ZInQ.Manuscript.RC.Even.Assembled
