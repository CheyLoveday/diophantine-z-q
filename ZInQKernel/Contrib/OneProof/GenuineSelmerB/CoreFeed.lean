import ZInQKernel.Contrib.OneProof.GenuineSelmerB.Core
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.GenuineSR

/-!
# Feeding the restated base-zero core with the genuine staged chains

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376) on the inner-limit
data of Lemma `ex:arith-common-coordinate` (tex 4142–4194, 4385–4451) at the address `x = 0`.

The chain fields of `BaseZeroCoreChain` are exactly the inner-limit data of a
`GenuineStageSTURS` witness at `x = 0`: the stage matrices `Q.pre.mats`, the family's
ultrafilter, the leaf's Frobenius data `leafFrobΛ`, their identities `Q.pre.mats_hs`, and
`hprim := Q.hprim` (the limit coordinate `Q.pre.limV … 0` is `chainV … 0` of the same chain,
by definition). `coreChainOfGenuineSR` builds the restated core from such a witness and
the remaining leaves (central comparison, Kummer data, retained boundary), so the core can be fed
the data of a shared package of staged chains instead of free matrices.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerB

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroLeaf
  ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {G : Set ℕ}
  {HC : ∀ s, s ∈ G → StageClassesAtS P s}

/-- **`hprim` of the restated core from a genuine witness** (tex 4153, 4185–4193): the limit
coordinate of the witness's chain at step `0` has `t`-expansion `u_{prim,x}`. PROVED. -/
theorem hprim_of_genuineSR (Q : GenuineStageSTURS P h28 hI hInj U hU G HC) :
    IsTExpansion ((fracChain Q.pre.mats U).chainV (fracChain_holds Q.pre.mats hU
      (leafFrobΛ C Fam x P.ps) P.ps.length (Q.pre.mats_hs U Q.hG)) 0) (D.uPrim Fam x) :=
  Q.hprim

/-- The central fibre of the step-0 model of a genuine witness. Definition. -/
abbrev centralFibreOf (Q : GenuineStageSTURS P h28 hI hInj U hU G HC) :=
  fourMap rhoT (baseCx Q.pre.mats hU (leafFrobΛ C Fam x P.ps) P.ps.length (Q.pre.mats_hs U Q.hG))

/-- **The restated base-zero core from a genuine witness at `x = 0`** (tex 4330–4376): the chain
fields are those of the witness; the central comparison with `K₀`, the Kummer data and the
retained boundary (4.5) for the witness's central cycle are the remaining inputs. Definition. -/
def coreChainOfGenuineSR {P0 : StagedPresentation C D Fam 0 Ψ}
    [∀ s, DecidableEq (Places C.K (P0.S₀ s))] {HC0 : ∀ s, s ∈ G → StageClassesAtS P0 s}
    (Q : GenuineStageSTURS P0 h28 hI hInj U hU G HC0)
    (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (Pt : (curveOver ℓ K).toAffine.Point) (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n))
    (hdiv : GlobalDivisionTowers S (curveOver ℓ K))
    (central : CentralKummerDims (centralFibreOf Q) (kummerK0 hE K S hFull))
    (iota : kummerH1Q hE K S hFull →ₗ[ℚ_[2]] (Fin (baseRank Q.pre.m0 Q.pre.m1) → ℚ_[2]))
    (hiota : Function.Injective iota)
    (limit : InnerLimit45Base Pt (baseRank Q.pre.m0 Q.pre.m1) (centralCycle Q.pre.mats U))
    (hkappa : ∀ R, limit.kappa R = iota (ratKummer hE K S hFull hdiv R)) :
    BaseZeroCoreChain D Fam hE K Pt where
  m0 := Q.pre.m0
  m1 := Q.pre.m1
  m2 := Q.pre.m2
  c := Q.pre.mats
  U := U
  hU := hU
  f := leafFrobΛ C Fam 0 P0.ps
  n := P0.ps.length
  hs := Q.pre.mats_hs U Q.hG
  hprim := hprim_of_genuineSR Q
  S := S
  hFull := hFull
  hdiv := hdiv
  central := central
  iota := iota
  hiota := hiota
  limit := limit
  hkappa := hkappa

end ZInQ.Contrib.OneProof.GenuineSelmerB
