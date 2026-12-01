import ZInQKernel.Contrib.OneProof.RC.Even.AppEZeroIffEllC
import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoConstituent

/-!
# Theorem 5.3, Lane RC11-even: `zero_iff` for `E_ℓ` from the shared Kato structure

Lane (d) defines the per-constituent Kato data `EllKatoConstituent K fam x invv invR h1 hloc C eM`
(over the uniform data `K : EllKatoUniform ℓ N hℓ hNp L cE`). It is parametrized by the six-term
witness `(invv, invR, h1, hloc)` of `centralLength_ell_corankZero_exposed` (adapter edition C),
its central length datum `C`, and the identification `eM : C.M ≃ H¹(G_S, T)`. Lane (d) proves
the following from it:
* `Kx.dexp` (a definition) on the local limit at two, with `Kx.dexpKerLeKummer`;
* the (K3) zero criterion `Kx.dexp_eq_zero_iff`, on the ξ-combination class;
* the central criterion `Kx.central_eq_zero_iff Cc`, from the common model's central conjuncts
  `Cc : E.CentralAt …`.

This file feeds these into corank-zero duality:
* `ellZeroIff_of_kato` (PROVED): the receivers' `zero_iff` at one corank-zero constituent `x`,
  through `zero_iff_ell_at'`. Compact Selmer torsion is proved inside, from edition C's
  `compactSelmerTorsion_ell_of_corankZero'`. Besides `Kx` and `Cc`, the inputs are six-term
  inputs:
  * the Weil family `ep`;
  * `KummerSelfAnnihilatingPR` for the same `invv`, `invR`, a conjunct of the joint
    hypotheses returned with the witness;
  * Milne ADT I Lemma 3.3 printed (`hpr`) and the real-place form
    (`hLR : MilneADT_I_3_7_real`, proved natively by `milneADT_I_3_7_real_proved`);
  * `CorankZero`.
  Milne's Prop. 8.1(c) comes from `Kx.hM`.
* `ellZeroIff_fam_of_kato` (PROVED): the receivers' field `zero_iff` for `E = Ecurve ℓ`. The data
  at each corank-zero constituent are an existential, with the central conjuncts as a
  `Nonempty`.

Using the same six-term witness (`invv`, `invR`, `h1`, `hloc`, `C`, `eM`, `ep`) and the same
`Kx` as the field `const` (lane (d)'s `ellConst_of_kato`) is an assembly obligation, not a Lean
constraint. Both are obtained once, from the witness of `centralLength_ell_corankZero_exposed`
(for instance by one `obtain`, or by `Classical.choose` of its existential).
-/

noncomputable section

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT

namespace ZInQ.Manuscript.RC.Even.ZeroIff

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Manuscript.RC.Even.AppE
  ZInQ.Contrib.CloudB3RC53

attribute [local instance] gsDataSDecEq

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- **`zero_iff` at one corank-zero constituent, from the shared Kato structure** (PROVED:
`zero_iff_ell_at'` with `dexp := Kx.dexp`, `z := eM Kx.z`, `hcen := Kx.central_eq_zero_iff Cc`,
`hinj := Kx.dexpKerLeKummer`, `hK3 := Kx.dexp_eq_zero_iff`). -/
theorem ellZeroIff_of_kato {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N}
    {x : Fin fam.b → ZMod 2} [(ellE ℓ (fam.h x)).IsElliptic]
    {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
    {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
    {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
    {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
    {C : CentralLengthGalois}
    {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
    (Kx : EllKatoConstituent K fam x invv invR h1 hloc C eM)
    (ep : ∀ n, WeilPairingData (famS N fam x) (ellE ℓ (fam.h x)) n)
    (hPR : KummerSelfAnnihilatingPR _ (ellE ℓ (fam.h x))
      (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) ep invv invR)
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hLR : MilneADT_I_3_7_real)
    (hcz : CorankZero (Ecurve ℓ) (fam.h x))
    {A : Subring (PowerSeries ℚ_[2])} {Mw : EvenWedgeModel A fam.b cE}
    {hΛ : ∀ l : PowerSeries ℤ_[2], ZInQ.Manuscript.RC.Even.Outer.coeLam l ∈ A} {ΛG : Type}
    [CommRing ΛG] {toOuter : ΛG →+* ZInQ.Manuscript.RC.Even.Outer.LamTwoGroupRing fam.b}
    {E : EvenCommonModel Mw hΛ ΛG toOuter} {σ₀ : ΛG →+* ℤ_[2]}
    (Cc : E.CentralAt x σ₀ C.P C.H2p (C.a Kx.t₀) Kx.b C.p₀ C.lH2p) :
    central (charEval Mw.u x) = 0 ↔ L.Lstar (fam.h x) = 0 :=
  zero_iff_ell_at' hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)) Kx.hM invv
    invR h1 hloc ep hPR hpr hLR hcz Kx.dexp (eM Kx.z) (Kx.central_eq_zero_iff Cc)
    Kx.dexpKerLeKummer Kx.dexp_eq_zero_iff

/-- **The receivers' field `zero_iff` for `E = Ecurve ℓ`, from the shared Kato structure**
(PROVED: `ellZeroIff_of_kato` at each corank-zero constituent). The common model `E` and the
central specializations `σ₀` are fixed. At each corank-zero constituent the data are:
* the six-term witness, `C` and `eM`;
* the Kato data `Kx`;
* the Weil family `ep`, with `KummerSelfAnnihilatingPR` for the witness;
* the central conjuncts, as a `Nonempty`. -/
theorem ellZeroIff_fam_of_kato (K : EllKatoUniform ℓ N hℓ hNp L cE) (fam : BinaryFamily N)
    {A : Subring (PowerSeries ℚ_[2])} {Mw : EvenWedgeModel A fam.b cE}
    {hΛ : ∀ l : PowerSeries ℤ_[2], ZInQ.Manuscript.RC.Even.Outer.coeLam l ∈ A} {ΛG : Type}
    [CommRing ΛG] {toOuter : ΛG →+* ZInQ.Manuscript.RC.Even.Outer.LamTwoGroupRing fam.b}
    (E : EvenCommonModel Mw hΛ ΛG toOuter) (σ₀ : (Fin fam.b → ZMod 2) → ΛG →+* ℤ_[2])
    (hpr : ∀ p : Nat.Primes, MilneADT_I_3_3_printed (p : ℕ))
    (hLR : MilneADT_I_3_7_real)
    (hdata : ∀ x, CorankZero (Ecurve ℓ) (fam.h x) →
      ∃ (_ : (ellE ℓ (fam.h x)).IsElliptic)
        (invv : ∀ v : placesS (famS N fam x),
          Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
        (invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
          ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
        (h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS)
        (hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal)
        (C : CentralLengthGalois)
        (eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L)
        (Kx : EllKatoConstituent K fam x invv invR h1 hloc C eM)
        (ep : ∀ n, WeilPairingData (famS N fam x) (ellE ℓ (fam.h x)) n),
        KummerSelfAnnihilatingPR _ (ellE ℓ (fam.h x))
          (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) ep invv invR ∧
        Nonempty (E.CentralAt x (σ₀ x) C.P C.H2p (C.a Kx.t₀) Kx.b C.p₀ C.lH2p)) :
    ∀ x, CorankZero (Ecurve ℓ) (fam.h x) →
      (central (charEval Mw.u x) = 0 ↔ L.Lstar (fam.h x) = 0) := by
  intro x hx
  obtain ⟨_, invv, invR, h1, hloc, C, eM, Kx, ep, hPR, ⟨Cc⟩⟩ := hdata x hx
  exact ellZeroIff_of_kato Kx ep hPR hpr hLR hx Cc

end ZInQ.Manuscript.RC.Even.ZeroIff
