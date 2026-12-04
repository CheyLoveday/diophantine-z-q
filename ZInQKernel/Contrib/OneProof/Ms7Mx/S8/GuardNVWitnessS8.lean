import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.GuardNVS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrDataS8
import ZInQKernel.Contrib.OneProof.GuardUnused.Clearing
import ZInQKernel.Contrib.OneProof.Ms4Repair.CoreGaps
import ZInQKernel.Contrib.OneProof.Ms4Address.Companion
import ZInQKernel.Contrib.OneProof.Ms7E11.Hconj
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.CalibrationLeaf_ConductorPrimes

/-!
# Rule-15 witness for the widened source guard over the phase-2 package, on both branches

Manuscript `diophantine_zq.tex`, the source guard (tex 3433–3436, 3770, 4401) at the families of the
headline (tex 4142–4194: a chain when `U_x ≠ ∅`, no chain when `U_x = ∅`, tex 4150–4153).

* **`guardNVS8_chain`** (PROVED): the chain branch. At every final family carrying three primes
  `q₁, q₂, q₃` and two addresses with `λ`-patterns `(1,0,1)` and `(0,1,1)`, the pulled-back final
  family `F'` (main's `GuardUnused.exists_final_no_allActive`) has an unused prime at every address,
  hence `F'.Q ≠ ∅`; from presentation inputs at an address of `F'`, a source meets `E3GuardS8`
  through its relaxed disjunct, and the genuine disjunct fails there.
* **`guardNVS8_chain_pkg`** (PROVED): the same at the S8 companion package `w6hPkgS8`, with the
  presentation inputs DISCHARGED by main's `Ms4Repair.charPresentationInputs` (moving-conjugation
  inversion from `Ms7E11.movingConjInversion_of_finrank_eq_two`, the coefficient field being
  imaginary quadratic).
* **`guardNVS8_noChain`** (PROVED, hypothesis form): the no-chain branch at a final family with
  `F.Q ≠ ∅` and an all-active address `x` (`U_x = ∅`, `h_x ≠ 1`) with presentation inputs at `x`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (GenuineSelmerPackageV2)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The chain branch of the guard's rule-15 witness** (generic package; presentation inputs at the
pulled-back family as a hypothesis). PROVED. -/
theorem guardNVS8_chain (pkg : GenuineSelmerPackageV2 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {q1 q2 q3 : ℕ} (h1 : q1 ∈ F.Q) (h2 : q2 ∈ F.Q)
    (h3 : q3 ∈ F.Q) {u w : Addr F.b} (hu1 : F.lam q1 u = 1) (hu2 : F.lam q2 u = 0)
    (hu3 : F.lam q3 u = 1) (hw1 : F.lam q1 w = 0) (hw2 : F.lam q2 w = 1) (hw3 : F.lam q3 w = 1)
    (hI : ∀ (F' : Family) (hF' : W.toRCData.FinalFamilyAt Co Ce F'),
      (∀ y : Addr F'.b, (unusedAt F' y).Nonempty) → ∃ x : Addr F'.b,
        Nonempty (ZInQ.Contrib.OneProof.Ms4Address.PresentationInputs (D := W.toRCData) (x := x)
          (pkg.fam Co Ce F' hF').Ψ))
    (hP : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hW : StageSupport W)
    (N : Type) [Fintype N] [DecidableEq N] :
    ∃ (F' : Family) (hF' : W.toRCData.FinalFamilyAt Co Ce F') (src : HomotopyFamilySource F'.b N),
      E3GuardS8 pkg hF' src ∧ ¬ E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src ∧
        ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv.E3Gap_relaxedUnivSource pkg.C W.toRCData F'
          (pkg.fam Co Ce F' hF').Ψ.toFamily src ∧
        F'.Q.Nonempty ∧ ∀ y : Addr F'.b, (unusedAt F' y).Nonempty := by
  obtain ⟨F', hF', hun⟩ :=
    ZInQ.Contrib.OneProof.GuardUnused.exists_final_no_allActive W.toRCData hF h1 h2 h3 hu1 hu2 hu3
      hw1 hw2 hw3
  obtain ⟨x, ⟨I⟩⟩ := hI F' hF' hun
  obtain ⟨src, hs⟩ := E3GuardS8_nonempty_of_prints hF' I hP hM hadm hW N
  have hng := ZInQ.Contrib.OneProof.GuardUnused.not_genuineStageSource_of_unused
    (C := pkg.C) (D := W.toRCData) src hun
  exact ⟨F', hF', src, hs, hng, hs.resolve_left hng,
    (hun x).mono (Finset.filter_subset _ _), hun⟩

/-- **The chain branch at the S8 companion package**, with the presentation inputs at the pulled-back
family discharged by main's `Ms4Repair.charPresentationInputs` (address `0`, which has an unused
prime; moving-conjugation inversion from the imaginary-quadratic coefficient field). PROVED. -/
theorem guardNVS8_chain_pkg (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →
      p ∈ W.toRCData.S)
    (hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (hcm : CMjInteger)
    (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hT : FrobeniusTrace (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hIw : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : W6hAddrDataS8 W hcomp hS2N hS hcm hadm hT h28 hIw S)
    (hcf : CompanionFact W.toRCData) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {q1 q2 q3 : ℕ} (h1 : q1 ∈ F.Q) (h2 : q2 ∈ F.Q)
    (h3 : q3 ∈ F.Q) {u w : Addr F.b} (hu1 : F.lam q1 u = 1) (hu2 : F.lam q2 u = 0)
    (hu3 : F.lam q3 u = 1) (hw1 : F.lam q1 w = 0) (hw2 : F.lam q2 w = 1) (hw3 : F.lam q3 w = 1)
    (hP : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hW : StageSupport W)
    (N : Type) [Fintype N] [DecidableEq N] :
    ∃ (F' : Family) (hF' : W.toRCData.FinalFamilyAt Co Ce F') (src : HomotopyFamilySource F'.b N),
      E3GuardS8 (w6hPkgS8 hcomp hS2N hS hcm hadm hT h28 hIw S addr).toGenuineSelmerPackageV2 hF' src ∧
        ¬ E3Gap_genuineStageSource (C := companionCoef ℓ W.toRCData.kfin S) (D := W.toRCData) src ∧
        F'.Q.Nonempty ∧ ∀ y : Addr F'.b, (unusedAt F' y).Nonempty := by
  obtain ⟨F', hF', src, hs, hng, -, hQ, hun⟩ :=
    guardNVS8_chain (w6hPkgS8 hcomp hS2N hS hcm hadm hT h28 hIw S addr).toGenuineSelmerPackageV2 hF
      h1 h2 h3 hu1 hu2 hu3 hw1 hw2 hw3
      (fun F' hF' hun => ⟨0, ⟨ZInQ.Contrib.OneProof.Ms4Repair.charPresentationInputs _
        (w6hFamΨ_hexNB hcomp hS2N hF'.1 hS hcm hadm hT) hcf hF'.1 hS2N hadm.1
        (fun q hq h3q => ZInQ.Manuscript.RC.CalibrationLeaf.prime_dvd_two_mul_newformLevelNB hM hadm
          hq h3q) (hun 0)
        (ZInQ.Contrib.OneProof.Ms7E11.movingConjInversion_of_finrank_eq_two _
          (ZInQ.Contrib.OneProof.Ms4Address.finrank_companion hcomp.1))⟩⟩)
      hP hM hadm hW N
  exact ⟨F', hF', src, hs, hng, hQ, hun⟩

/-- **The no-chain branch of the guard's rule-15 witness** (hypothesis form, as ruled): at a final
family with `F.Q ≠ ∅` and an all-active address `x` (`U_x = ∅`, `h_x ≠ 1`) carrying presentation
inputs, a source meets `E3GuardS8`. PROVED. -/
theorem guardNVS8_noChain (pkg : GenuineSelmerPackageV2 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (hQ : F.Q.Nonempty) {x : Addr F.b}
    (hx : unusedAt F x = ∅) (hh : F.h x ≠ 1)
    (I : ZInQ.Contrib.OneProof.Ms4Address.PresentationInputs (D := W.toRCData) (x := x)
      (pkg.fam Co Ce F hF).Ψ)
    (hP : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hW : StageSupport W)
    (N : Type) [Fintype N] [DecidableEq N] :
    ∃ src : HomotopyFamilySource F.b N,
      E3GuardS8 pkg hF src ∧ F.Q.Nonempty ∧ unusedAt F x = ∅ ∧ F.h x ≠ 1 := by
  obtain ⟨src, hs⟩ := E3GuardS8_nonempty_of_prints hF I hP hM hadm hW N
  exact ⟨src, hs, hQ, hx, hh⟩

end ZInQ.Contrib.OneProof.Ms7Mx.S8
