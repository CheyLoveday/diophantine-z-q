import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Final_Pre
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2ThetaRows_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEKatoRouteATwist
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2AppFLocal_Route
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Final_W7Constituents
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.Even

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Module Submodule
attribute [local instance] Nat.fact_prime_two
/-- **(E.9) from (3.2) at `G = 1`** (tex 7780–7786: "Equations (E.5) and (E.8), already with
`G = 1`, yield (E.9). No binary-family dimension is needed for this lower bound"; PROVED). The
forward rank-zero theorem supplies the corank-zero hypothesis, and every continuation of
`L(E^{(h)}, s)` exists by modularity (`hcont`). -/
theorem evenLowerBound_of_evenScalar32NBNC {E : WeierstrassCurve ℚ} {N : ℕ}
    {L : CentralNormalizationNC E} (h32 : EvenScalar32NC E N L) (hfwd : ForwardRankZeroOdd E)
    (hcont : ∀ h : ℤ, h ≠ 0 → Odd h → ∃ F, IsLContinuation (qtwist E h) F)
    (hTM : ZInQ.Manuscript.RC.BirchManin.TwistOddModel E) :
    EvenLowerBoundNC E L := by
  obtain ⟨Cev, C, h32⟩ := h32
  refine ⟨(Cev : ℤ) + C, fun h hodd hsq hL => ?_⟩
  have hh : h ≠ 0 := fun h0 => by simp [h0] at hodd
  obtain ⟨F, hF⟩ := hcont h hh hodd
  have hcz : CorankZero E h := hfwd h hh hodd ((L.lstar_ne_zero_iff hh (hTM h hodd) hF).mp hL)
  obtain ⟨u, hint, hzero, hbd⟩ := h32 (BinaryFamily.single N h hodd hsq)
  have : IsEmpty (Fin (BinaryFamily.single N h hodd hsq).b) := by
    change IsEmpty (Fin 0); infer_instance
  have : Unique (Fin (BinaryFamily.single N h hodd hsq).b → ZMod 2) := Pi.uniqueOfIsEmpty _
  set x : Fin (BinaryFamily.single N h hodd hsq).b → ZMod 2 := default with hxdef
  have hx : charEval u x = u x := by
    simp only [charEval]
    rw [Fintype.sum_unique]
    simp only [chi, dotProduct, Finset.univ_eq_empty, Finset.sum_empty, ite_true, Int.cast_one,
      one_smul]
    exact congrArg u (Subsingleton.elim _ _)
  have hcz' : CorankZero E ((BinaryFamily.single N h hodd hsq).h x) := hcz
  have hL' : L.Lstar ((BinaryFamily.single N h hodd hsq).h x) ≠ 0 := hL
  have hne : central (charEval u x) ≠ 0 := fun h0 => hL' ((hzero x hcz').mp h0)
  have hb := hbd x hcz' hL'
  have hv : -(Cev : ℤ) ≤ (central (charEval u x)).valuation := by
    rw [hx] at hne ⊢
    exact valuation_central_ge (hint x) hne
  change |(central (charEval u x)).valuation - (padicValRat 2 (L.Lstar h) - 2 * (omega h : ℤ) -
    (shaLen E h : ℤ))| ≤ C at hb
  have := (abs_le.mp hb).2
  linarith

end ZInQ.Manuscript.RC.Even
