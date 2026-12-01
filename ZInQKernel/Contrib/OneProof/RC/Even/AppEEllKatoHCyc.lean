import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoConstituent
import ZInQKernel.Contrib.OneProof.RC.Even.AppEL2Embed
import ZInQKernel.Contrib.OneProof.GaloisHCyc

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): `hcyc` discharged, and `const` from the six-term witness

The per-constituent structure `EllKatoConstituent` (lane (d) checkpoint 7) carries the field `hcyc`:
the global `H¹` is cyclic modulo torsion at the constituent. This file discharges it at the six-term
lane's canonical witness `H : EllSixTermHyp hNp U` (`H.invv`, `H.invR`, `H.C`, `H.eM`). The proof is
the six-term `EllSixTermHyp.hcyc` (the restriction to `L₂` has torsion kernel at corank zero), fed with
the local embedding `L₂_embed_Z₂` of `L₂` into `ℤ₂`, built from the constituent's dual exponential:

* `ellCmp` (abbreviation): the comparison of local modules at `2` (Milne hypotheses).
* `ellDexp_killsKummer`, `ellDexp_kerLeKummer` (PROVED): the kernel properties of `ellDexp`, the
  same chain as `EllKatoConstituent.dexpKillsKummer` / `dexpKerLeKummer`, available before the
  structure is built.
* `ellKato_hcyc` (PROVED): the field `hcyc` at the witness `H`. The assembly sets
  `hcyc := ellKato_hcyc K fam x H` (and `hM := H.hM`).
* `ellConst_of_sixTermHyp` (PROVED: assembly): `ellConst_of_kato` with every six-term input taken
  from `H`.
-/

universe w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] gsDataSDecEq

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- The comparison of the local modules at `2` at a constituent (Milne hypotheses). -/
abbrev ellCmp (K : EllKatoUniform ℓ N hℓ hNp L cE) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    [(ellE ℓ (fam.h x)).IsElliptic]
    (invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
    (hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal)
    (hM : MilneEC2Prop81C (ellE ℓ (fam.h x)) (famS N fam x)) :
    (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L
      ≃ₗ[ℤ_[2]] (K.loc2 (fam.h x) (fam.odd x)).H :=
  compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
    (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) hM
    (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (K.loc2 (fam.h x) (fam.odd x)).hfin

section Kernel

variable (K : EllKatoUniform ℓ N hℓ hNp L cE) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
  [(ellE ℓ (fam.h x)).IsElliptic]
  (invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂)
  (hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal)
  (hM : MilneEC2Prop81C (ellE ℓ (fam.h x)) (famS N fam x))

theorem ellDexp_eq_bk (y : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L) :
    ellDexp K fam x invv invR hloc hM y =
      ((K.loc2 (fam.h x) (fam.odd x)).BK.comap (ellCmp K fam x invv invR hloc hM)).expStarV
        (((K.loc2 (fam.h x) (fam.odd x)).BK.comap (ellCmp K fam x invv invR hloc hM)).rat y) :=
  (K.loc2 (fam.h x) (fam.odd x)).hdexp (ellCmp K fam x invv invR hloc hM y)

/-- **`exp*` kills `K₂`** for the six-term dual exponential at a constituent (PROVED from the printed
leaves, through `compareLocal`: `dexpKillsKummer_comap`). -/
theorem ellDexp_killsKummer :
    DexpKillsKummer (ellDexp K fam x invv invR hloc hM)
      (K₂ (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))) :=
  (K.loc2 (fam.h x) (fam.odd x)).dexpKillsKummer_comap (ellCmp K fam x invv invR hloc hM)
    (map_K₂_compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) hM
      (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
      (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
      (K.loc2 (fam.h x) (fam.odd x)).hfin)

/-- **`ker exp* ≤ K₂`** for the six-term dual exponential at a constituent (PROVED from the printed
leaves, through `compareLocal`: `dexpKerLeKummer_comap`; no torsion-freeness hypothesis). -/
theorem ellDexp_kerLeKummer :
    DexpKerLeKummer (ellDexp K fam x invv invR hloc hM)
      (K₂ (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))) :=
  (K.loc2 (fam.h x) (fam.odd x)).dexpKerLeKummer_comap (ellCmp K fam x invv invR hloc hM)
    (map_K₂_compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) hM
      (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
      (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
      (K.loc2 (fam.h x) (fam.odd x)).hfin)

end Kernel

/-- **The field `hcyc` at the six-term witness** (PROVED): the six-term `EllSixTermHyp.hcyc`, with
the injective `L₂ → ℤ₂` of `L₂_embed_Z₂` built from the constituent's dual exponential. -/
theorem ellKato_hcyc [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (K : EllKatoUniform ℓ N hℓ hNp L cE) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    [(ellE ℓ (fam.h x)).IsElliptic]
    (H : EllSixTermHyp (h := fam.h x) hNp (unusedPrimes fam.support (fam.h x))) :
    ∃ g : H.C.M, ∀ y : H.C.M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] H.C.M :=
  H.hcyc _ (Classical.choose_spec (L₂_embed_Z₂ (famS N fam x) (ellE ℓ (fam.h x)) H.invv H.invR
    H.hloc' (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
    (ellDexp K fam x H.invv H.invR H.hloc' H.hM)
    (ellDexp_killsKummer K fam x H.invv H.invR H.hloc' H.hM)
    (ellDexp_kerLeKummer K fam x H.invv H.invR H.hloc' H.hM)))

/-- **The receivers' `const` conclusion at one constituent, from the six-term witness** (PROVED:
assembly). Every six-term input of `ellConst_of_kato` is taken from `H`: `H.s_eq`, `H.i_eq`, `H.G_eq`,
`H.g_eq`, `H.r₁_le`, `H.finite_L₂J₂`, and Milne ADT I 3.3 from `H.hpr`. -/
theorem ellConst_of_sixTermHyp [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
    [(ellE ℓ (fam.h x)).IsElliptic]
    (H : EllSixTermHyp (h := fam.h x) hNp (unusedPrimes fam.support (fam.h x)))
    (Kx : EllKatoConstituent K fam x H.invv H.invR H.h1' H.hloc' H.C H.eM) (Cg : ℤ)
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
  exact ellConst_of_kato Kx (fun v _ => milneADT_I_3_3_of_printed v (H.hpr ⟨v, Fact.out⟩)) Cg hgB
    H.s_eq H.i_eq H.G_eq H.g_eq H.r₁_le hL Cc

end ZInQ.Manuscript.RC.Even.ExpStar
