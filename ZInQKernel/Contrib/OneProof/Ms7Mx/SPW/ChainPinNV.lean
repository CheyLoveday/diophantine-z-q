import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StagePinS
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ChainText

/-!
# Non-vacuity of the chain stage objects at the headline's chain slots (S2-chain, lane a3-iii)

Rule 7 for `StagePinS` at the re-based chain frame (SV2's `stagedFrameT I = stagedFrame I.textPres`),
at the presentation of a chain slot of the headline's data (`chainTextInputsOf J`,
`J : Ms4Address.PresentationInputs G`), at every stage and in particular at `s = 1` (where the
untruncated isotropy is empty):

* `textPres_finite_ι`, `textPres_S_finite`, `two_mem_textS` (PROVED): the support hypotheses of
  `stagePinS` hold at every chain slot (`S₀′` finite from SV2's `textPres_S₀_finite` with main's
  `nc_level_ne_zero`; finitely many chain places since there is no pad; the places above `2`
  divide `2N`; the level is used by name only);
* **`stagePinS_slot_nonempty`**, **`stagePinS_slot_one`** (PROVED): `Nonempty (StagePinS … s)` at
  the slot's re-based presentation, conditional only on the counted `hPT`, `hGD`, `hML`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open ZInQ.Contrib.OneProof.Ms7Mx.E6 ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

omit [(Ecurve ℓ).IsElliptic] in
/-- The chain indices are finite (no pad: every index is relaxed at a step). PROVED. -/
theorem textPres_finite_ι (I : ChainTextInputs C D F x G) : Finite I.P.ι :=
  Finite.of_surjective (fun i : Fin I.P.ps.length => I.P.pidx i) fun p => by
    obtain ⟨i, hi, rfl⟩ := I.noPads p
    exact ⟨⟨i, hi⟩, rfl⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- **The staged support of the re-based presentation is finite.** PROVED. -/
theorem textPres_S_finite (I : ChainTextInputs C D F x G) (s : ℕ) : (I.textPres.S s).Finite := by
  have := textPres_finite_ι I
  exact (I.textPres_S₀_finite (ZInQ.Contrib.OneProof.Ms7Mx.E9.nc_level_ne_zero G.toFamily) s).union
    (Set.finite_range I.P.pl)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The places above `2` lie in the staged support** (they divide `2N`). PROVED. -/
theorem two_mem_textS (I : ChainTextInputs C D F x G) (s : ℕ) (v : HeightOneSpectrum (𝓞 C.K))
    (hv : (2 : 𝓞 C.K) ∈ v.asIdeal) : v ∈ I.textPres.S s := by
  refine Or.inl ?_
  change v ∈ I.P.S₀ s
  rw [I.hS₀ s]
  refine Or.inl (Or.inl ?_)
  change ((2 * newformLevel (Ecurve ℓ) : ℕ) : 𝓞 C.K) ∈ v.asIdeal
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact v.asIdeal.mul_mem_right _ hv

/-- **Rule 7: the chain stage objects exist at every stage at every chain slot** of the
headline's data, conditional only on the counted rows `hPT`, `hGD`, `hML`. PROVED. -/
theorem stagePinS_slot_nonempty (J : PresentationInputs (C := C) (D := D) (x := x) G)
    (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MilneLocalDualityPrintLevelwiseSign) (s : ℕ) :
    Nonempty (StagePinS (chainTextInputsOf J).textPres s) :=
  stagePinS_nonempty (chainTextInputsOf J).textPres hPT hGD (chainTextInputsOf J).htc
    (textPres_S_finite (chainTextInputsOf J)) (two_mem_textS (chainTextInputsOf J))
    (chainTextInputsOf J).hpl hML s

/-- **Rule 7 at `s = 1`** (`F₂`, `E[2]`, `β = e₂`: the untruncated isotropy is empty there; the
truncated one and the trace exist). PROVED. -/
theorem stagePinS_slot_one (J : PresentationInputs (C := C) (D := D) (x := x) G)
    (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MilneLocalDualityPrintLevelwiseSign) :
    Nonempty (StagePinS (chainTextInputsOf J).textPres 1) :=
  stagePinS_slot_nonempty J hPT hGD hML 1

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
