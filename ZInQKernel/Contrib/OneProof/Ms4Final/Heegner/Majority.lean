import ZInQKernel.Contrib.OneProof.Ms3Coherence.Package

/-!
# The fixed orientation at `N` read along the ultrafilter, and the stage coherence

Manuscript `diophantine_zq.tex`, tex 2914–2917 ("Choose the CM points `x_d ∈ X₀(N)(H_d)` by
compatible proper ideal lattices and the fixed orientations at `N`"), tex 2937–2946 (another CM
convention changes the points by an Atkin–Lehner sign and a cuspidal term), tex 3912–3921 ((4.5)
at the stages `i`, read through the retained stages) and tex 4401–4406 (one fixed nonprincipal
ultrafilter).

The package's stage inputs at the retained stages `t + 1` of the address `0` carry the Heegner
datum `E2ChainInputsS.datum` (a choice made inside the tree). Every such datum is oriented at
conductor one by some `β mod 2N` (`exists_orientedAtOne`). There are finitely many classes
`mod 2N`, so exactly one class `β*` is taken by `U`-many retained stages. That class is the
fixed orientation of tex 2915–2917: the stages carrying it are `U`-many, which is all that (4.5)
and its limit read (tex 3919–3921, 4401–4406). The specified point is the conductor-one trace
`P = Tr_{H_1/K} y_1` of one of these stages; by the printed orientation leaf (Gross 1984, UNREAD)
it is the conductor-one trace of every stage with orientation `β*`, so at those stages the
trace of lane E2's actual point is the weighted point `W_r = (a_r − 2) P` of the split-norm stage
of `P` (tex 3912–3916). No statement about the orientation of any choice is assumed.

* `level_ne_zero` (PROVED): `N ≠ 0` (`(N, D_K) = 1` and `D_K = k`, `k < 0`, `k ≡ 1 mod 4`);
* `stageOrient`, `stageOrient_spec` (definition, PROVED): the orientation of a stage datum;
* `orientClass`, `majClass`, `majClass_spec` (definitions, PROVED): its class `mod 2N` and the
  class taken by `U`-many stages;
* `majSet`, `majSet_eventually` (definition, PROVED): the retained stages of that class;
* `baseT`, `baseT_mem`, `baseT_maj` (definition, PROVED): one of them;
* `majAnchor`, `majPoint`, `majStage` (definitions): its anchor, its conductor-one trace `P` and
  the split-norm stages of `P` at the moving primes;
* **`majStage_coherent`** (PROVED, printed orientation leaf): `E2TraceCoherence` at every stage
  of the class against `majStage`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Final

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.MsHeegnerStages
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.PrintsArith (Qbar HeegnerPointData CCLThm2_15AppliedWithUnits)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms2Heegner (E2TraceCoherence GrossHeegnerOrbitOrientation
  pkg_hr6 pkg_hrs retainedI InputsOverCompanion)
open ZInQ.Contrib.OneProof.Ms3Interface (E2AnchorPin)
open ZInQ.Contrib.OneProof.Ms3Coherence (OrientedAtOne exists_orientedAtOne
  pkg_coprime_level_discr datum_normRelations e2TraceCoherence_of_oriented
  admissible_of_anchor split_of_anchor)

open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The level is nonzero** (PROVED: `(N, D_K) = 1` with `D_K = k`, and `|k| = 1` is excluded by
`k < 0`, `k ≡ 1 mod 4`; tex 2595–2603). -/
theorem level_ne_zero (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (hcomp : CompanionFactSeven W.toRCData) :
    newformLevel (Ecurve ℓ) ≠ 0 := by
  intro h0
  have hc := pkg_coprime_level_discr pkg hF hcomp
  rw [h0, Nat.coprime_zero_left] at hc
  have hd : discr pkg.C.K = W.toRCData.kfin :=
    discr_of_sqrt (pkg.toGenuineSelmerPackage.at_ hF 0).P.hr
      (pkg.toGenuineSelmerPackage.at_ hF 0).P.hgen (retainedI pkg hF).hk0
      (retainedI pkg hF).hksq (retainedI pkg hF).hk4
  rw [hd] at hc
  have hk0 := (retainedI pkg hF).hk0
  have hk4 := (retainedI pkg hF).hk4
  rcases Int.natAbs_eq W.toRCData.kfin with h | h <;> rw [hc] at h <;> omega

/-- `2N ≠ 0` as an instance argument (PROVED). -/
theorem neZero_twoN (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (hcomp : CompanionFactSeven W.toRCData) :
    NeZero (2 * newformLevel (Ecurve ℓ)) :=
  ⟨Nat.mul_ne_zero two_ne_zero (level_ne_zero pkg hF hcomp)⟩

/-- **The orientation at `N` is a class `mod 2N`** (PROVED). -/
theorem orientedAtOne_of_modEq {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve ℚ}
    {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ} {β β' : ℤ} {D : HeegnerPointData E}
    (h : OrientedAtOne K p ι β D) (hβ : β ≡ β' [ZMOD 2 * (newformLevel E : ℤ)]) :
    OrientedAtOne K p ι β' D := by
  obtain ⟨A, B, C', hH, hB, hy⟩ := h
  exact ⟨A, B, C', hH, hB.trans hβ, hy⟩

section Stages

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
  {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K}

/-- **The orientation of a stage datum at conductor one** (definition: a choice from
`exists_orientedAtOne`, tex 2915–2917). -/
def stageOrient (pin : E2AnchorPin pkg hF cp emb κ) (t : ℕ)
    (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs) : ℤ :=
  Classical.choose (exists_orientedAtOne (pin.stage_fullAnchor t h))

theorem stageOrient_spec (pin : E2AnchorPin pkg hF cp emb κ) (t : ℕ)
    (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs) :
    OrientedAtOne pkg.C.K cp emb (stageOrient pin t h)
      ((pkg.toGenuineSelmerPackage.at_ hF 0).I t h).datum :=
  Classical.choose_spec (exists_orientedAtOne (pin.stage_fullAnchor t h))

/-- **The class `mod 2N` of the orientation of the stage `s`** (definition; `0` off the
retained stages, which no statement reads). -/
def orientClass (pin : E2AnchorPin pkg hF cp emb κ) :
    ℕ → ZMod (2 * newformLevel (Ecurve ℓ))
  | 0 => 0
  | t + 1 => if h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs then
      ((stageOrient pin t h : ℤ) : ZMod (2 * newformLevel (Ecurve ℓ))) else 0

theorem orientClass_succ (pin : E2AnchorPin pkg hF cp emb κ) {t : ℕ}
    (h : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs) :
    orientClass pin (t + 1) =
      ((stageOrient pin t h : ℤ) : ZMod (2 * newformLevel (Ecurve ℓ))) := by
  simp only [orientClass, h, ↓reduceDIte]

/-- **The orientation class taken by `U`-many stages** (PROVED: the image of a nonprincipal
ultrafilter in a finite set is principal). -/
theorem exists_majClass (hcomp : CompanionFactSeven W.toRCData)
    (pin : E2AnchorPin pkg hF cp emb κ) :
    ∃ c : ZMod (2 * newformLevel (Ecurve ℓ)),
      ∀ᶠ s in ((pkg.fam Co Ce F hF).U : Filter ℕ), orientClass pin s = c := by
  have := neZero_twoN pkg hF hcomp
  obtain ⟨c, hc⟩ := Ultrafilter.eq_pure_of_finite ((pkg.fam Co Ce F hF).U.map (orientClass pin))
  refine ⟨c, ?_⟩
  have h : ({c} : Set (ZMod (2 * newformLevel (Ecurve ℓ)))) ∈
      (pkg.fam Co Ce F hF).U.map (orientClass pin) := by
    rw [hc]
    exact Ultrafilter.mem_pure.2 rfl
  exact Ultrafilter.mem_map.1 h

/-- The class taken by `U`-many stages (definition: a choice). -/
def majClass (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPin pkg hF cp emb κ) :
    ZMod (2 * newformLevel (Ecurve ℓ)) :=
  Classical.choose (exists_majClass hcomp pin)

theorem majClass_spec (hcomp : CompanionFactSeven W.toRCData)
    (pin : E2AnchorPin pkg hF cp emb κ) :
    ∀ᶠ s in ((pkg.fam Co Ce F hF).U : Filter ℕ), orientClass pin s = majClass hcomp pin :=
  Classical.choose_spec (exists_majClass hcomp pin)

/-- **The retained stages of the fixed orientation** (definition). -/
def majSet (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPin pkg hF cp emb κ) :
    Set ℕ :=
  {s | s ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs ∧ orientClass pin s = majClass hcomp pin}

theorem majSet_subset (hcomp : CompanionFactSeven W.toRCData)
    (pin : E2AnchorPin pkg hF cp emb κ) :
    majSet hcomp pin ⊆ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs :=
  fun _ hs => hs.1

/-- **They are `U`-many** (PROVED). -/
theorem majSet_eventually (hcomp : CompanionFactSeven W.toRCData)
    (pin : E2AnchorPin pkg hF cp emb κ) :
    ∀ᶠ s in ((pkg.fam Co Ce F hF).U : Filter ℕ), s ∈ majSet hcomp pin :=
  ((pkg.toGenuineSelmerPackage.at_ hF 0).Q.hG).and (majClass_spec hcomp pin)

/-- One stage of the fixed orientation (definition: a choice). -/
def baseS (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPin pkg hF cp emb κ) : ℕ :=
  Classical.choose (majSet_eventually hcomp pin).exists

theorem baseS_mem (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPin pkg hF cp emb κ) :
    baseS hcomp pin ∈ majSet hcomp pin :=
  Classical.choose_spec (majSet_eventually hcomp pin).exists

/-- Its index `t` with `s = t + 1` (definition). -/
def baseT (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPin pkg hF cp emb κ) : ℕ :=
  baseS hcomp pin - 1

theorem baseT_succ (hcomp : CompanionFactSeven W.toRCData)
    (pin : E2AnchorPin pkg hF cp emb κ) : baseT hcomp pin + 1 = baseS hcomp pin := by
  have := (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.hpos _ (baseS_mem hcomp pin).1
  unfold baseT
  omega

theorem baseT_mem (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPin pkg hF cp emb κ) :
    baseT hcomp pin + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs := by
  rw [baseT_succ]
  exact (baseS_mem hcomp pin).1

theorem baseT_maj (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPin pkg hF cp emb κ) :
    orientClass pin (baseT hcomp pin + 1) = majClass hcomp pin := by
  rw [baseT_succ]
  exact (baseS_mem hcomp pin).2

/-- **The anchor of the datum of that stage** (PROVED: under the pin it is anchored by the common
`(cp, emb, κ)`). -/
theorem majAnchor (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPin pkg hF cp emb κ) :
    FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ
      ((pkg.toGenuineSelmerPackage.at_ hF 0).I _ (baseT_mem hcomp pin)).datum :=
  pin.stage_fullAnchor _ (baseT_mem hcomp pin)

/-- **The specified point** `P = Tr_{H_1/K} y_1` of the stage datum of the fixed orientation
(tex 2915–2917, 3904, 4345). Definition. -/
def majPoint (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPin pkg hF cp emb κ) :
    ((Ecurve ℓ).baseChange pkg.C.K).toAffine.Point :=
  anchorBasePoint (majAnchor hcomp pin)

/-- **The split-norm stages of the specified point at the moving primes** ((4.1) at `(1, r_s)`,
tex 2924–2932, 3912–3916): `splitNormStageOfAnchor` of the datum of the fixed orientation.
Definition. -/
def majStage (hcomp : CompanionFactSeven W.toRCData) (hM : InputsOverCompanion pkg hF)
    (pin : E2AnchorPin pkg hF cp emb κ) (s : ℕ) : SplitNormStage (majPoint hcomp pin) :=
  haveI := movingPrime_neZero (pkg.fam Co Ce F hF).Ψ s
  splitNormStageOfAnchor (datum_normRelations _) (majAnchor hcomp pin)
    ((pkg.fam Co Ce F hF).Ψ.r s)
    (admissible_of_anchor (majAnchor hcomp pin) ((pkg.fam Co Ce F hF).Ψ.r_prime s)
      (pkg_hr6 hcomp hM s))
    (split_of_anchor (majAnchor hcomp pin) (pkg_hrs hcomp hM s))

/-- **A stage of the fixed orientation has the orientation of the base stage's datum**
(PROVED: equal classes `mod 2N`). -/
theorem base_oriented (hcomp : CompanionFactSeven W.toRCData) (pin : E2AnchorPin pkg hF cp emb κ)
    {t : ℕ} (hs : t + 1 ∈ majSet hcomp pin) :
    OrientedAtOne pkg.C.K cp emb (stageOrient pin t hs.1)
      ((pkg.toGenuineSelmerPackage.at_ hF 0).I _ (baseT_mem hcomp pin)).datum := by
  have h1 : orientClass pin (t + 1) =
      ((stageOrient pin t hs.1 : ℤ) : ZMod (2 * newformLevel (Ecurve ℓ))) :=
    orientClass_succ pin hs.1
  have h2 : orientClass pin (baseT hcomp pin + 1) =
      ((stageOrient pin _ (baseT_mem hcomp pin) : ℤ) :
        ZMod (2 * newformLevel (Ecurve ℓ))) :=
    orientClass_succ pin (baseT_mem hcomp pin)
  have heq : ((stageOrient pin _ (baseT_mem hcomp pin) : ℤ) :
      ZMod (2 * newformLevel (Ecurve ℓ))) = ((stageOrient pin t hs.1 : ℤ) :
        ZMod (2 * newformLevel (Ecurve ℓ))) := by
    rw [← h1, ← h2, hs.2, baseT_maj]
  rw [ZMod.intCast_eq_intCast_iff] at heq
  refine orientedAtOne_of_modEq (stageOrient_spec pin _ (baseT_mem hcomp pin)) ?_
  have hc : ((2 * newformLevel (Ecurve ℓ) : ℕ) : ℤ) = 2 * (newformLevel (Ecurve ℓ) : ℤ) := by
    push_cast
    ring
  rw [hc] at heq
  exact heq

/-- **The stage coherence at the stages of the fixed orientation** (tex 2914–2936, 3912–3916):
at a retained stage `t + 1` whose datum has the fixed orientation, the trace of lane E2's actual
point of the stage is the weighted point `W_{r_{t+1}}` of the split-norm stage of the specified
point. Kind: PROVED from the pin (`d = r_{t+1}`, common `(cp, emb, κ)`), the norm relations of
both data, the printed orientation leaf and `(N, D_K) = 1`. -/
theorem majStage_coherent (hcomp : CompanionFactSeven W.toRCData)
    (hM : InputsOverCompanion pkg hF) (pin : E2AnchorPin pkg hF cp emb κ)
    (gross : GrossHeegnerOrbitOrientation pkg.C.K (Ecurve ℓ) cp emb κ) {t : ℕ}
    (hs : t + 1 ∈ majSet hcomp pin) :
    E2TraceCoherence t ((pkg.toGenuineSelmerPackage.at_ hF 0).I t hs.1)
      (majStage hcomp hM pin (t + 1)).W := by
  have := movingPrime_neZero (pkg.fam Co Ce F hF).Ψ (t + 1)
  exact e2TraceCoherence_of_oriented ((pkg.toGenuineSelmerPackage.at_ hF 0).I t hs.1)
    (pin.cp_eq t hs.1) (pin.emb_eq t hs.1) (pin.κ_eq t hs.1) (datum_normRelations _)
    (majAnchor hcomp pin) gross (pkg_coprime_level_discr pkg hF hcomp)
    (stageOrient_spec pin t hs.1) (base_oriented hcomp pin hs) (pin.d_eq t hs.1)
    ((pkg.fam Co Ce F hF).Ψ.r_prime (t + 1)) (pkg_hr6 hcomp hM (t + 1))
    (pkg_hrs hcomp hM (t + 1))

end Stages

end ZInQ.Contrib.OneProof.Ms4Final
