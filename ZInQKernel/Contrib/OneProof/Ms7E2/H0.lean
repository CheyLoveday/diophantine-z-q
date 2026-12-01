import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Switch

/-!
# Degree-zero vanishing in the switching diagrams

The retained finite-plane comparison transports degree-zero cohomology
(manuscript 4448–4450, 4877–4882). Consequently the quadratic switch needs
no independent degree-zero-vanishing input once its old comparison and the
configuration's degree-zero vanishing have been retained.

The scalar-evaluation argument is the degree-zero part of (5.2), with the
fixed scalar of 4766–4776. Its evaluation and detecting data are explicit;
they are not constructed from a choice of zero evaluation maps.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E2

open Matrix Module
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches ZInQ.Contrib.OneProof.Ms3Switches

/-- A retained homotopy equivalence transports vanishing of degree zero,
including after coefficient change. -/
theorem h0_eq_bot_of_homotopy
    {R k : Type*} [CommRing R] [Field k]
    {ι0 ι1 ι2 ι3 κ0 κ1 κ2 κ3 : Type*}
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    [Fintype κ0] [Fintype κ1] [Fintype κ2] [Fintype κ3]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [DecidableEq κ0] [DecidableEq κ1] [DecidableEq κ2] [DecidableEq κ3]
    {L : FourCx R ι0 ι1 ι2 ι3} {L' : FourCx R κ0 κ1 κ2 κ3}
    (H : FourCxHtpyEquiv L L') (ρ : R →+* k)
    (h0 : LinearMap.ker (L.d0.map ρ).mulVecLin = ⊥) :
    LinearMap.ker (L'.d0.map ρ).mulVecLin = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  have h := H.h0_eq_map ρ
  rw [h0, finrank_bot] at h
  exact h.symm

/-- Exact degree-zero evaluation data: the scalar instance of (5.2),
and injectivity of evaluation on degree-zero cycles (4651–4704).
This is a data interface, not a new assertion about arithmetic cochains. -/
structure ScalarH0Witness {k : Type*} [Field k]
    {ι0 ι1 : Type*} [Fintype ι0] [Fintype ι1] (d : Matrix ι1 ι0 k) where
  E0 : Matrix (Fin 2) ι0 k
  E1 : Matrix (Fin 2) ι1 k
  a : k
  ha : a - 1 ≠ 0
  boundary : E1 * d = (a - 1) • E0
  detect : LinearMap.ker d.mulVecLin ⊓ LinearMap.ker E0.mulVecLin = ⊥

/-- The scalar boundary identity and detecting comparison kill degree zero.
No characteristic-two scalar argument is asserted. -/
theorem scalar_h0_eq_bot
    {k : Type*} [Field k] {ι0 ι1 : Type*}
    [Fintype ι0] [Fintype ι1] (d : Matrix ι1 ι0 k)
    (W : ScalarH0Witness d) : LinearMap.ker d.mulVecLin = ⊥ := by
  apply le_antisymm
  · intro x hx
    have hd : d *ᵥ x = 0 := hx
    have hp : (W.a - 1) • (W.E0 *ᵥ x) = 0 := by
      have h := congrArg (fun M => M *ᵥ x) W.boundary
      rw [← mulVec_mulVec, hd, mulVec_zero, smul_mulVec] at h
      exact h.symm
    have he : W.E0 *ᵥ x = 0 := (smul_eq_zero.mp hp).resolve_left W.ha
    have hm : x ∈ LinearMap.ker d.mulVecLin ⊓ LinearMap.ker W.E0.mulVecLin := ⟨hx, he⟩
    rw [W.detect] at hm
    exact hm
  · exact bot_le

/-- The scalar witness has a nonzero, nondegenerate example. This is only
a satisfiability check; these matrices are never supplied to an arithmetic adapter. -/
theorem scalarH0Witness_nonvacuous :
    Nonempty (ScalarH0Witness (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  refine ⟨{
    E0 := 1
    E1 := 1
    a := 2
    ha := by norm_num
    boundary := by norm_num
    detect := ?_
  }⟩
  have h : (1 : Matrix (Fin 2) (Fin 2) ℚ).mulVecLin = LinearMap.id := by
    ext v i
    simp
  rw [h, LinearMap.ker_id, bot_inf_eq]

/-- Empty degree zero causes no non-vacuity obstruction. -/
theorem h0_empty_source {k : Type*} [Field k]
    {ι0 ι1 : Type*} [Fintype ι0] [IsEmpty ι0]
    (d : Matrix ι1 ι0 k) : LinearMap.ker d.mulVecLin = ⊥ := by
  apply le_antisymm
  · intro x _
    change x = 0
    exact Subsingleton.elim _ _
  · exact bot_le

/-- The finite-plane comparison supplies the previously separate quadratic
`h0` field. It uses the old configuration's vanishing, not an inference from
isotropy or from generic rank alone. -/
theorem quadratic_h0_of_oldF
    {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
    {D : RCData ℓ} {F : Family} {x : Addr F.b}
    {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ Filter.cofinite}
    {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
    {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
    {A : AddressPackage C D F x Ψ U hU h28 hI}
    {P : Ideal Lambda} [P.IsPrime] {Tc : Finset A.P.ι}
    {c : QCfg (C := C) P}
    {v : ℕ → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers C.K)}
    (X : TiedAt A Tc c.V v) (HF : FourCxHtpyEquiv c.L.C X.cxF) :
    LinearMap.ker ((X.lim.map (toRes P)).e0.mulVecLin) = ⊥ := by
  have hF := h0_eq_bot_of_homotopy HF (toRes P) c.hH0
  have e : X.cxF.d0.map (toRes P) =
      fromRows ((X.lim.map (toRes P)).e0)
        (0 : Matrix (Fin 2) X.ι0 (ResAt P)) := by
    ext (i | i) j <;> simp [SwData.cxF, SwData.map]
  rw [e, ker_fromRows_zero] at hF
  exact hF

end ZInQ.Contrib.OneProof.Ms7E2
