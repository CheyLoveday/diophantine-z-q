import ZInQKernel.Contrib.OneProof.ThetaSide.Arithmetic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.ThetaSide_Faithful

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.ThetaSide.Arithmetic` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower
namespace ZInQ.Manuscript.RC.ThetaBound

open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin
/-- `m = |h_*|` (PROVED: `h_*` is negative). -/
theorem hmAtNC {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstanceNC W) :
    ((W.hstar.natAbs : ℕ) : ℤ) = -W.hstar :=
  Int.ofNat_natAbs_of_nonpos I.hgp.1.le

section Setup

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} (s : StageKummer.SetupNC I L)
/-- **The discriminant data at every detecting prime** (PROVED): `m = |h_*|` is `≡ 3 (mod 4)`,
squarefree, `-m ≡ 1 (mod 8)`, `-m` is a square at the odd level primes (genus partner), and
`(-m/p) = (h_*/p) = -1` at the detecting prime `p`. -/
theorem discAtNC (i : ℕ) :
    DiscriminantData W.hstar.natAbs (StageKummer.level ℓ) (s.q.stage i).p := by
  obtain ⟨hneg, h4, hsf, -, hsq, -⟩ := I.hgp
  have hm : ((W.hstar.natAbs : ℕ) : ℤ) = -W.hstar := Int.ofNat_natAbs_of_nonpos hneg.le
  have hneg' : -((W.hstar.natAbs : ℕ) : ℤ) = W.hstar := by rw [hm, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · exact Int.squarefree_natAbs.mpr hsf
  · rw [hneg']
    have h8 := (hsq 2 Nat.prime_two (dvd_mul_right 2 _)).2.1 rfl
    exact h8
  · intro q hq2 hqN
    rw [hneg']
    rw [AtkinPin.stageLevel_eq] at hqN
    have hsqq := hsq q.val q.prop (dvd_mul_of_dvd_right hqN 2)
    have : Fact q.val.Prime := ⟨q.prop⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    refine (legendreSym.eq_one_iff q.val ?_).mpr (hsqq.2.2 hq2)
    intro h0
    exact hsqq.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  · rw [hneg']
    obtain ⟨hp, _, _, _, _, _, _, _, _, _, _, hleg⟩ := (s.q.stage i).arithmetic
    have : Fact (s.q.stage i).p.Prime := ⟨hp⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact hleg

end Setup

end ZInQ.Manuscript.RC.ThetaBound
