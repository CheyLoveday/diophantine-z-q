import ZInQKernel.Contrib.OneProof.Ms7E4.StageInverse

/-!
# Sweep A: carrier sizes forced by the stage disk model

A stage disk model pins two-sided inverse coordinate changes `P_i`, `Q_i`
over `ℤ/2^s` between the retained stage coordinates and the Kummer model
extended by the two singular disks. At every stage with `ℤ/2^s` nontrivial this
forces the carrier sizes below: the degree-one and degree-two coordinates of
the stage carry exactly four more generators than the Kummer model (two rank-two
disks), and the outer degrees agree. The count is the two Tate generators at
each of the two places over the moving prime, matching the rank convention of
the other inputs.
-/

namespace ZInQ.Contrib.OneProof.Ms7Final.SweepA

open Matrix

theorem card_eq_of_two_sided_inverse' {R : Type*} [CommRing R] [Nontrivial R]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : Matrix m n R) (Q : Matrix n m R) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    Fintype.card m = Fintype.card n := by
  let e : (n → R) ≃ₗ[R] (m → R) :=
    { toLinearMap := Matrix.toLin' P
      invFun := Matrix.toLin' Q
      left_inv := fun v => by
        change (Matrix.toLin' Q) ((Matrix.toLin' P) v) = v
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hQP, Matrix.toLin'_one]
        rfl
      right_inv := fun v => by
        change (Matrix.toLin' P) ((Matrix.toLin' Q) v) = v
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hPQ, Matrix.toLin'_one]
        rfl }
  have h := e.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  exact h.symm

open ZInQ.Contrib.OneProof.Ms7E4
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open ZInQ.Contrib.OneProof.Ms3StageMaps

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite} {G : Set ℕ}
  {HC : ∀ s, s ∈ G → StageClassesAtS P s}
  {K : Type} [Field K] [NumberField K] [(curveOver ℓ K).IsElliptic]
  {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))}
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S (curveOver ℓ K) (2 ^ n)}
  {Q : GenuineStageSTURS P h28 hI hInj U hU G HC}
  {hP : KummerPerfect S (curveOver ℓ K) hFull}
  {I : StageMapsInput Q K S hFull}

/-- The carrier sizes forced by one stage disk model. -/
theorem stageDiskModel_cards {s : ℕ} {hs : s ∈ G} [Nontrivial (Rz s)]
    (M : StageDiskModel hP I s hs) :
    Fintype.card (Fin Q.pre.m0) = Fintype.card (A0 hP) ∧
      Fintype.card (cD1 Q.pre.m0 Q.pre.m1 0) = Fintype.card (A1 hP) + 4 ∧
      Fintype.card (cD2 Q.pre.m1 Q.pre.m2 0) = Fintype.card (A2 hP) + 4 ∧
      Fintype.card (Fin Q.pre.m2) = Fintype.card (A3 hP) := by
  refine ⟨card_eq_of_two_sided_inverse' M.P0 M.Q0 M.hPQ0 M.hQP0, ?_, ?_,
    card_eq_of_two_sided_inverse' M.P3 M.Q3 M.hPQ3 M.hQP3⟩
  · rw [card_eq_of_two_sided_inverse' M.P1 M.Q1 M.hPQ1 M.hQP1, Fintype.card_sum]
    simp
  · rw [card_eq_of_two_sided_inverse' M.P2 M.Q2 M.hPQ2 M.hQP2, Fintype.card_sum]
    simp

end ZInQ.Contrib.OneProof.Ms7Final.SweepA
