import ZInQKernel.Contrib.OneProof.RC.ModelGeneric8.Interface
import ZInQKernel.Contrib.OneProof.RC.ModelTarget.Read

/-! **The special-fibre moduli action at the consumer's field** (rc-model-generic8, item 2 (g)).

`StageSamePlace` instantiates `GoodRowWire.SamePlaceData` at `K = ResidueAt (StageKummer.place s i)`
(`RC/GoodRowWire/Row.lean`), the residue field of the valuation subring of `Qbar` at a
`FrobeniusPlace`, with the `LocalIntegers ell`-algebra structure `ModelTarget.resRing ell K`. This
file states `ModelGeneric7.atkinLevel_moduli_special` there, for every `FrobeniusPlace v` at `ell`:
`IsAlgClosed` and `CharP` are the tree's instances (`RC/WitnessSpec/CurveAtPlace.lean`),
`DecidableEq` is classical, `(N : K) ≠ 0` and `(2 : K) ≠ 0` follow from `htame` and `h₅`, and
`#K ≤ 𝔠` is `mk_residueAt_le` (`RC/ModelGeneric8/Cardinal.lean`). -/

set_option autoImplicit false

noncomputable section

namespace ZInQ.Manuscript.RC.ModelGeneric8

open AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.ModelTorsion
  WeierstrassCurve.ModelLevels
open ZInQ.Manuscript.RC.WitnessSpec ZInQ.Manuscript.RC.PMGeometry ZInQ.Contrib.ChebFD.C10
open scoped TauCeti.ExactDivisor

variable {ell N : ℕ} [Fact ell.Prime] [NeZero N]

theorem residueAt_natCast_ne_zero {g : GQ} (v : FrobeniusPlace g ell) (htame : ¬ ell ∣ N * N.totient) :
    (N : ResidueAt v) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (ResidueAt v) ell]
  exact fun h => htame (h.mul_right _)

theorem residueAt_two_ne_zero {g : GQ} (v : FrobeniusPlace g ell) (h₅ : 5 ≤ ell) :
    (2 : ResidueAt v) ≠ 0 := by
  have h : ((2 : ℕ) : ResidueAt v) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ResidueAt v) ell]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  exact_mod_cast h

/-- **`atkinLevel_moduli_special` at `K = ResidueAt v`**, for every Frobenius place `v` at `ell`,
under the `LocalIntegers ell`-algebra structure `ModelTarget.resRing ell K`. -/
theorem atkinLevel_moduli_special_residueAt (h₅ : 5 ≤ ell) (htame : ¬ ell ∣ N * N.totient)
    (h₂ : 2 ≤ N) {g : GQ} (v : FrobeniusPlace g ell)
    {q e Q : ℕ} (hq : q.Prime) (he : 0 < e) (hQe : Q = q ^ e) (hQ : Q ∥ N) :
    letI := (ModelTarget.resRing ell (ResidueAt v)).toAlgebra
    letI := Classical.decEq (ResidueAt v)
    ∀ (x : Pinned.Y0LevelAlgebra h₅ htame h₂ →ₐ[LocalIntegers ell] ResidueAt v)
      (E : WeierstrassCurve (ResidueAt v)) [hE : E.IsElliptic]
      (C : CyclicSubgroups E.toAffine.Point N),
      (Quot.mk _ ⟨E, hE, C⟩ : PairClasses (ResidueAt v) N) = Pinned.Y0LevelPoints h₅ htame h₂ x →
      ∃ (hE' : (E.cyclicQuotientCurve (ModelGeneric6.smulSubgroup (N / Q) C.1) Q).IsElliptic)
        (ι : (E.cyclicQuotientCurve (ModelGeneric6.smulSubgroup (N / Q) C.1) Q).toAffine.FunctionField
          →ₐ[ResidueAt v] E.toAffine.FunctionField)
        (hι : ι.toRingHom.IsIntegral)
        (g : E.toAffine.Point →+
          (E.cyclicQuotientCurve (ModelGeneric6.smulSubgroup (N / Q) C.1) Q).toAffine.Point)
        (hg : g.ker = ModelGeneric6.smulSubgroup (N / Q) C.1),
        AlgebraicCurve.FiniteAlong (ResidueAt v) ι ∧
          AlgebraicCurve.finrankAlong (ResidueAt v) ι = Q ∧ ModelGeneric6.IsSeam ι hι g ∧
          Pinned.Y0LevelPoints h₅ htame h₂ (x.comp (ModelGeneric7.atkinLevelAlg h₅ htame h₂ hQ)) =
            Quot.mk _ ⟨_, hE', ModelGeneric6.atkinImage E hq he hQe
              (Nat.mul_div_cancel' hQ.dvd).symm hQ.coprime (residueAt_natCast_ne_zero v htame)
              (residueAt_two_ne_zero v h₅) C g hg⟩ := by
  letI := (ModelTarget.resRing ell (ResidueAt v)).toAlgebra
  letI := Classical.decEq (ResidueAt v)
  intro x E hE C hEC
  exact ModelGeneric7.atkinLevel_moduli_special h₅ htame h₂ (mk_residueAt_le v)
    (residueAt_natCast_ne_zero v htame) (residueAt_two_ne_zero v h₅) hq he hQe hQ x E C hEC

end ZInQ.Manuscript.RC.ModelGeneric8

#print axioms ZInQ.Manuscript.RC.ModelGeneric8.residueAt_natCast_ne_zero
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.residueAt_two_ne_zero
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.atkinLevel_moduli_special_residueAt
