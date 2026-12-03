import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoHCyc
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEEllKatoConstituent

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoHCyc` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

universe w
noncomputable section
namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE
attribute [local instance] gsDataSDecEq
variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}

/-- **The receivers' `const` conclusion at one constituent, from the six-term witness** (PROVED:
assembly). Every six-term input of `ellConst_of_katoNC` is taken from `H`: `H.s_eq`, `H.i_eq`, `H.G_eq`,
`H.g_eq`, `H.r₁_le`, `H.finite_L₂J₂`, and Milne ADT I 3.3 from `H.hpr`. -/
theorem ellConst_of_sixTermHypNC [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    {K : EllKatoUniformNC ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
    [(ellE ℓ (fam.h x)).IsElliptic]
    (H : EllSixTermHyp (h := fam.h x) hNp (unusedPrimes fam.support (fam.h x)))
    (Kx : EllKatoConstituentNC K fam x H.invv H.invR H.h1' H.hloc' H.C H.eM) (hℓodd : Odd ℓ)
    (Cg : ℤ)
    (hgB : ∀ h : ℤ, h ≠ 0 →
      ((Nat.log 2 (Nat.card (AddCommGroup.primaryComponent (qtwist (Ecurve ℓ) h).toAffine.Point 2)) :
        ℕ) : ℤ) ≤ Cg)
    (hL : L.Lstar (fam.h x) ≠ 0)
    {A : Subring (PowerSeries ℚ_[2])} {Mw : EvenWedgeModel A fam.b cE}
    {hΛ : ∀ l : PowerSeries ℤ_[2], ZInQ.Manuscript.RC.Even.Outer.coeLam l ∈ A} {ΛG : Type}
    [CommRing ΛG] {toOuter : ΛG →+* ZInQ.Manuscript.RC.Even.Outer.LamTwoGroupRing fam.b}
    {E : EvenCommonModel Mw hΛ ΛG toOuter} {σ₀ : ΛG →+* ℤ_[2]}
    (Cc : E.CentralAt x σ₀ H.C.P H.C.H2p (H.C.a Kx.t₀) Kx.b H.C.p₀ H.C.lH2p) :
    ∃ O : ConstituentOutputConcrete ℓ (fam.h x) (activePrimes (fam.h x) N)
      (unusedPrimes fam.support (fam.h x)) (2 * N).primeFactors K.CE Cg 2 K.Ce,
      O.len.v2u = (central (charEval Mw.u x)).valuation ∧
      O.v2L = padicValRat 2 (L.Lstar (fam.h x)) ∧ O.len.s = shaLen (Ecurve ℓ) (fam.h x) := by
  have _inst := H.finite_L₂J₂
  exact ellConst_of_katoNC Kx hℓodd (fun v _ => milneADT_I_3_3_of_printed v (H.hpr ⟨v, Fact.out⟩))
    Cg hgB H.s_eq H.i_eq H.G_eq H.g_eq H.r₁_le hL Cc

end ZInQ.Manuscript.RC.Even.ExpStar
