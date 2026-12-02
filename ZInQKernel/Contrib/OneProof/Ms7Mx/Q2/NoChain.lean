import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.StageChain
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Core

/-!
# Q2′, part 5: the no-chain slots

Lemma 8.8 (M: tex 3951–3968, 4150, 4391–4451, 5315–5353) for the retained models of `C_∅`, the
no-chain slots. The generic stage pin of parts 1–4 is instantiated at

* the stage complexes `X s = C_∅ = Ms7E9.cx0 N s` (`N = noChainPresOf I`);
* the retained stages `ncGs` and the retained starting states `ncSt` (lane (a)'s E9 no-chain
  core);
* the stage matrices `Tᵢ s` = the constant coefficients of the chain matrices `ncC s`
  (`ncT0`–`ncT2`), whose ultralimits over `ℚ₂` are the central fibre of the limit chain.

* `constantCoeff_surjInv` (PROVED): reduction modulo `2^s` of the constant coefficient of a lift
  from the stage ring is the fibre map `fib0`;
* **`ncFibreMatch`** (PROVED): the stage matrices reduce modulo `2^s` to the fibre `t = 0` of the
  retained starting states (the chain matrices are lifts of the starting matrices);
* **`nc_centralKummerDims`** (PROVED): `CentralKummerDims C K₀` for `K₀ = C_K ⊗ ℚ₂`, `C_K`
  the central twist of a genuine Kummer datum with `cal`'s shape, from
  - the stage comparisons `ιₛ` of the no-chain slots (`StageMaps`),
  - the homology of the stage cones (`StageConeH`),
  - isomorphisms of the homology of `C_K` with that of the compact Kummer complex over the field
    of the stage complexes (the field transport),
  - `C`'s differentials the images over `ℚ₂` of the ultralimits of the stage matrices.

Kinds: definitions and PROVED; no hypotheses are posited.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open CategoryTheory Matrix Filter NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC (RCData Family Addr)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC.Limits (stageIdeal ulimMat)
open ZInQ.Manuscript.RC.Wiring (StageRing CMState cD1 cD2 TateCoef GenuineFamilyMovingCharacter
  ChainMat stageLift)
open ZInQ.Manuscript.RC53Assist.CentralKummer (rationalKummerComplex compactKummerComplex)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz fib0 CMState.fibre0)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (ρQ)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect)
open ZInQ.Contrib.OneProof.GenuineSelmerB (CentralKummerDims)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Contrib.OneProof.Ms4Repair (CCLData)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)
open ZInQ.Contrib.OneProof.Ms7E9 (cx0 st0Mat)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs StartPin0 NoChainPrints noChainPresOf ncShape
  ncGs ncGs_eventually ncSt ncC)

/-- **The constant coefficient of a lift, modulo `2^s`, is the fibre map** `fib0`. PROVED. -/
theorem constantCoeff_surjInv (s : ℕ) (y : StageRing s) :
    Ideal.Quotient.mk (twoAdicStage s) (PowerSeries.constantCoeff
      (Function.surjInv (Ideal.Quotient.mk_surjective (I := stageIdeal s)) y)) = fib0 s y := by
  conv_rhs => rw [← Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := stageIdeal s)) y]
  rfl

section NoChain

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  (I : NoChainInputs (D := D) (x := x) G) (cd : CCLData C) (hcomp : CompanionFact D)
  (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (P : ∀ s, StartPin0 (noChainPresOf I) s)
  (pr : NoChainPrints) (hsplit : MovingPrimesSplit G.toFamily) (U : Ultrafilter ℕ)
  (hU : (U : Filter ℕ) ≤ cofinite)

/-- The stage matrix `T₀ s` of the no-chain slots: constant coefficients of the chain matrix
`ncC s` in degree `0`. Definition. -/
def ncT0 (s : ℕ) : Matrix (cD1 (ncShape I cd hcomp hrk P pr hsplit U hU).1
    (ncShape I cd hcomp hrk P pr hsplit U hU).2.1 0)
    (Fin (ncShape I cd hcomp hrk P pr hsplit U hU).1) ℤ_[2] :=
  (ncC I cd hcomp hrk P pr hsplit U hU s).d0.map PowerSeries.constantCoeff

/-- The stage matrix `T₁ s` of the no-chain slots. Definition. -/
def ncT1 (s : ℕ) : Matrix (cD2 (ncShape I cd hcomp hrk P pr hsplit U hU).2.1
    (ncShape I cd hcomp hrk P pr hsplit U hU).2.2 0)
    (cD1 (ncShape I cd hcomp hrk P pr hsplit U hU).1
      (ncShape I cd hcomp hrk P pr hsplit U hU).2.1 0) ℤ_[2] :=
  (ncC I cd hcomp hrk P pr hsplit U hU s).d1.map PowerSeries.constantCoeff

/-- The stage matrix `T₂ s` of the no-chain slots. Definition. -/
def ncT2 (s : ℕ) : Matrix (Fin (ncShape I cd hcomp hrk P pr hsplit U hU).2.2)
    (cD2 (ncShape I cd hcomp hrk P pr hsplit U hU).2.1
      (ncShape I cd hcomp hrk P pr hsplit U hU).2.2 0) ℤ_[2] :=
  (ncC I cd hcomp hrk P pr hsplit U hU s).d2.map PowerSeries.constantCoeff

/-- At a retained stage the chain matrix is the lift of the starting matrices. PROVED. -/
theorem ncC_of_mem {s : ℕ} (hs : s ∈ ncGs I cd hcomp hrk P pr hsplit U hU) :
    ncC I cd hcomp hrk P pr hsplit U hU s =
      stageLift s (st0Mat (ncSt I cd hcomp hrk P pr hsplit U hU s hs)) := by
  simp only [ncC, hs, dite_true]

/-- **The stage matrices of the no-chain slots reduce to the fibre `t = 0` of the retained
starting states** (tex 4391–4451: the chain matrices are the lifts of the starting matrices).
PROVED. -/
theorem ncFibreMatch :
    StageFibreMatch (ncSt I cd hcomp hrk P pr hsplit U hU) (ncT0 I cd hcomp hrk P pr hsplit U hU)
      (ncT1 I cd hcomp hrk P pr hsplit U hU) (ncT2 I cd hcomp hrk P pr hsplit U hU) where
  h0 s hs := by
    ext a b
    simp only [redAt, ncT0, ncC_of_mem I cd hcomp hrk P pr hsplit U hU hs, Matrix.map_apply]
    exact constantCoeff_surjInv s _
  h1 s hs := by
    ext a b
    simp only [redAt, ncT1, ncC_of_mem I cd hcomp hrk P pr hsplit U hU hs, Matrix.map_apply]
    exact constantCoeff_surjInv s _
  h2 s hs := by
    ext a b
    simp only [redAt, ncT2, ncC_of_mem I cd hcomp hrk P pr hsplit U hU hs, Matrix.map_apply]
    exact constantCoeff_surjInv s _

open ZInQ.Contrib.RC53Assist.CalibrationIntegral (compactCentralComplex centralCurve
  centralFullTorsion) in
/-- **`CentralKummerDims` for the no-chain slots** (Lemma 8.8 at `t = 0`, tex 3951–3968,
5315–5353): for the central twist `C_K₁` of a genuine Kummer datum `G₁` with `cal`'s cohomology
shape, given the stage comparisons `ιₛ` of the no-chain slots from the compact Kummer complex
`C_K` over the field of the stage complexes, the homology of the stage cones killed by `μₛ ∣ 2^b`,
isomorphisms `Hⁿ(C_K₁) ≃ Hⁿ(C_K)` (the field transport), and a central fibre `C` whose
differentials are the images over `ℚ₂` of the ultralimits of the stage matrices, `C` realizes
`K₀₁ = C_K₁ ⊗ ℚ₂` in dimensions `(0, 1, 1, 0)`. PROVED. -/
theorem nc_centralKummerDims {K₁ : Type} [Field K₁] [NumberField K₁] {E₀ : WeierstrassCurve ℚ}
    {hZ : ℤ} (B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps)
    (G₁ : ZInQ.Contrib.RC53Assist.Calibration.GenuineKummerData K₁ E₀ hZ)
    (hsh : ZInQ.Contrib.RC53Assist.CalibrationModel.CalibrationCohomologyShape
      (compactCentralComplex G₁))
    {S : Set (HeightOneSpectrum (𝓞 C.K))} {W : WeierstrassCurve C.K} [W.IsElliptic]
    {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion C.K S W (2 ^ n)}
    (e : ∀ n : ℤ, (compactCentralComplex G₁).homology n ≃ₗ[ℤ_[2]]
      (compactKummerComplex S W hFull).homology n)
    (Iota : StageMaps S W hFull (fun s => cx0 (noChainPresOf I) s)
      (ncGs I cd hcomp hrk P pr hsplit U hU)) {b : ℕ}
    (Z : StageConeH (ncSt I cd hcomp hrk P pr hsplit U hU) Iota
      (kummerPerfect_ofHomologyEquiv (kummerPerfect_of_genuine B G₁ hsh) e)
      (ncT0 I cd hcomp hrk P pr hsplit U hU) (ncT1 I cd hcomp hrk P pr hsplit U hU)
      (ncT2 I cd hcomp hrk P pr hsplit U hU) b)
    {Cq : FourCx ℚ_[2] (Fin (ncShape I cd hcomp hrk P pr hsplit U hU).1)
      (cD1 (ncShape I cd hcomp hrk P pr hsplit U hU).1
        (ncShape I cd hcomp hrk P pr hsplit U hU).2.1 0)
      (cD2 (ncShape I cd hcomp hrk P pr hsplit U hU).2.1
        (ncShape I cd hcomp hrk P pr hsplit U hU).2.2 0)
      (Fin (ncShape I cd hcomp hrk P pr hsplit U hU).2.2)}
    (hC0 : Cq.d0 = (ulimMat U (ncT0 I cd hcomp hrk P pr hsplit U hU)).map ρQ)
    (hC1 : Cq.d1 = (ulimMat U (ncT1 I cd hcomp hrk P pr hsplit U hU)).map ρQ)
    (hC2 : Cq.d2 = (ulimMat U (ncT2 I cd hcomp hrk P pr hsplit U hU)).map ρQ) :
    CentralKummerDims Cq (rationalKummerComplex G₁.S (centralCurve G₁) (centralFullTorsion G₁)) :=
  centralKummerDims_of_stage_homologyEquiv
    (stageInverse_of_cone ((Z.toStageCone (ncFibreMatch I cd hcomp hrk P pr hsplit U hU))) U)
    (ncGs_eventually I cd hcomp hrk P pr hsplit U hU) hU hC0 hC1 hC2 e

end NoChain

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
