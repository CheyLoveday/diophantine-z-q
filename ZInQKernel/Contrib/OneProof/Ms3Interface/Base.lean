import ZInQKernel.Contrib.OneProof.Ms2Final.Final

/-!
# The canonical base data carrying the partition certificate and the genus indices

Manuscript `diophantine_zq.tex`: the seed partition (Definition 7.8, tex 2176–2186), the genus
instance of (3.4) (tex 2343–2353, 2403–2440), the stage primes of the odd staged instance
(tex 8366–8368: the place for `l₀` excludes two, all bad primes, the support of `D_w h_*` and
any other finite set) and the specialization of Proposition F.2 (p. 112).

Four interface conditions of the final leaves are discharged here by construction of the data:

* `partition`: the base `base3` carries the contraction certificate of the source table of its
  own pre datum (as `pre2Base`); the certificate reads only the support, so it is unchanged by
  the bound theta coefficient and by the genus indices, and the bridge `pre2Gap_partition` holds
  on the canonical theta-bound data (`partition3`, PROVED);
* `hr`, `sel`: the base carries the genus indices `j_gen`, `j_rc` of the genus instance from the
  printed leaves (`GenusData.genusOddInstance_of_leaves`), so that its pre datum IS the genus
  datum (`base3_pre_eq`, PROVED); a stage setup whose genus instance is that instance
  (`SetupPins3.hI`) has the rational scale and the row-total selection (`hr3`, `sel3`, PROVED
  from `hr_genusData`, `sel_genusData`);
* `hB` and `R.tame`: the exclusion set of the stages is the support together with the primes of
  `N φ(N)` (`SetupPins3.hB`); then the support lies in the exclusion set (`hB3`, PROVED) and the
  tame exclusion of the pinned model holds (`tame3`, PROVED). The address condition
  `supportOfK ⊆ J.B` of the odd staged instance is `hB3` itself.

The condition `Cond3` under which the genus indices are installed holds at every admissible `ℓ`
and genus partner `h` as soon as a stage setup exists (`cond3_of_setup`, PROVED): the support
conventions are those of the canonical data and the final `k` properties are fields of every
genus instance.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Interface

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.GenusData (GenusLeaves GenusConventions genusData
  genusOddInstance_of_leaves)
open ZInQ.Manuscript.RC.Ms2ThetaRows (TameExclusion)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup dataM pinLstar)
open ZInQ.Contrib.OneProof.Ms2Final (pre2Base pre2Gap_partition pre2_supportSpec)

/-! ## The base data -/

variable (Lv : GenusLeaves) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
  (C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)

/-- The pre datum of the canonical data over the certificate-carrying base `pre2Base`
(definition). -/
abbrev W0 (ℓ : ℕ) (h : ℤ) : WData ℓ := (dataM (pre2Base D₀ C₀ T) C₀ T ℓ h).withHstar h

/-- The condition under which the genus instance from the leaves exists on `W0`: `ℓ > 0` and the
support conventions (definition, a Prop). -/
abbrev Cond3 (ℓ : ℕ) (h : ℤ) : Prop := 0 < ℓ ∧ GenusConventions (W0 D₀ C₀ T ℓ h)

open scoped Classical in
/-- **The canonical base data** (definition): the base `pre2Base D₀ C₀ T` (the partition
certificate installed) with the genus indices `j_gen`, `j_rc` of the genus datum
`genusData Lv ℓ (W0 …) (C₀ ℓ)` installed where `Cond3` holds. Every other field is that of
`pre2Base D₀ C₀ T`. -/
def base3 : ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  { pre2Base D₀ C₀ T ℓ h with
    jgen := if hc : Cond3 D₀ C₀ T ℓ h then
        (genusData Lv hc.1 (W0 D₀ C₀ T ℓ h) hc.2 (C₀ ℓ)).jgen
      else (pre2Base D₀ C₀ T ℓ h).jgen
    jrc := if hc : Cond3 D₀ C₀ T ℓ h then
        (genusData Lv hc.1 (W0 D₀ C₀ T ℓ h) hc.2 (C₀ ℓ)).jrc
      else (pre2Base D₀ C₀ T ℓ h).jrc }

/-- **Where `Cond3` holds, the pre datum of the canonical data IS the genus datum** (PROVED). -/
theorem base3_pre_eq {ℓ : ℕ} {h : ℤ} (hc : Cond3 D₀ C₀ T ℓ h) :
    genusData Lv hc.1 (W0 D₀ C₀ T ℓ h) hc.2 (C₀ ℓ) =
      (dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h := by
  simp only [dataM, canonDataK, pinLstar, WData.withHstar, base3]
  rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
  rfl

/-! ## The partition bridge on the canonical theta-bound data -/

/-- **The partition bridge holds on the canonical theta-bound data** (PROVED), for every family of
stage setups `Θ` of the pre data: the partition predicate is the certificate of `pre2Base`,
which reads only the support. -/
theorem partition3
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    {ℓ : ℕ} (hℓ : 0 < ℓ) (h : ℤ) :
    pre2Gap_partition
      ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h)
      (pre2_supportSpec (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T hℓ h) := by
  funext d
  show (if hℓ : 0 < ℓ then _ else _) = _
  simp only [hℓ, ↓reduceDIte]
  rfl

/-! ## The pins of the stage setups -/

/-- **The pins of the stage setups** (Prop, a specification of the data `Θ`):

* `hI`: where `Cond3` holds, the genus instance of the setup is the genus instance from the
  printed leaves (on the genus datum, which is the pre datum by `base3_pre_eq`);
* `hB`: the exclusion set of the stages is the support of the pre datum together with the primes
  of `N φ(N)` (tex 8366–8368; Proposition F.2, p. 112). -/
structure SetupPins3
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h)) :
    Prop where
  hI : ∀ (ℓ : ℕ) (h : ℤ) (hc : Cond3 D₀ C₀ T ℓ h),
    HEq (Θ ℓ h).I (genusOddInstance_of_leaves Lv hc.1 (W0 D₀ C₀ T ℓ h) hc.2 (C₀ ℓ))
  hB : ∀ (ℓ : ℕ) (h : ℤ), (Θ ℓ h).s.B = supportOfK (kSelection C₀ T) ℓ h ∪
    (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors

variable {Lv D₀ C₀ T}

/-! ## Transport of the genus-instance properties -/

/-- The rational scale is carried along an identification of instances (PROVED). -/
theorem hr_of_heq {ℓ : ℕ} {W W' : WData ℓ} (e : W' = W) {I : GenusOddInstance W}
    {I' : GenusOddInstance W'} (hI : HEq I I') (h : ∃ c : ℚ, (c : ℂ) = I'.κ) :
    ∃ c : ℚ, (c : ℂ) = I.κ := by
  subst e
  obtain rfl := eq_of_heq hI
  exact h

/-- The row-total selection is carried along an identification of instances (PROVED). -/
theorem sel_of_heq {ℓ : ℕ} {W W' : WData ℓ} (e : W' = W) {I : GenusOddInstance W}
    {I' : GenusOddInstance W'} (hI : HEq I I') (h : ∀ D, W'.prepared D → (I'.selG D).isSome) :
    ∀ D, W.prepared D → (I.selG D).isSome := by
  subst e
  obtain rfl := eq_of_heq hI
  exact h

/-! ## The condition from a setup -/

/-- **`Cond3` at an admissible `ℓ` and a genus partner `h`** (PROVED): the support conventions of
the canonical pre datum (`stageSupport_canonDataK`), the genus partner, and the final `k`
properties, which are fields of the genus instance of any stage setup of the pre datum. -/
theorem cond3_of_setup (P : Prints)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    {ℓ : ℕ} (hℓ : 0 < ℓ) {h : ℤ} (hG : IsGenusPartner ℓ h) : Cond3 D₀ C₀ T ℓ h :=
  ⟨hℓ, ⟨stageSupport_canonDataK (pinLstar (pre2Base D₀ C₀ T) C₀)
      (MsFinalGlue.kSpecM P C₀ T) ℓ h, hG,
    ⟨(Θ ℓ h).I.hk0, (Θ ℓ h).I.hksq, (Θ ℓ h).I.hk4, (Θ ℓ h).I.hk2N, (Θ ℓ h).I.hkcop⟩⟩⟩

/-- **The rational scale of the pinned setups** (PROVED, `hr_genusData`). -/
theorem hr3 (P : Prints)
    {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h)}
    (pins : SetupPins3 Lv D₀ C₀ T Θ) {ℓ : ℕ} (hℓ : 0 < ℓ) {h : ℤ} (hG : IsGenusPartner ℓ h) :
    ∃ c : ℚ, (c : ℂ) = (Θ ℓ h).I.κ :=
  hr_of_heq (base3_pre_eq Lv D₀ C₀ T (cond3_of_setup P Θ hℓ hG))
    (pins.hI ℓ h (cond3_of_setup P Θ hℓ hG))
    (hr_genusData Lv hℓ _ (cond3_of_setup P Θ hℓ hG).2 (C₀ ℓ))

/-- **The row-total selection of the pinned setups** (PROVED, `sel_genusData`). -/
theorem sel3 (P : Prints)
    {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h)}
    (pins : SetupPins3 Lv D₀ C₀ T Θ) {ℓ : ℕ} (hℓ : 0 < ℓ) {h : ℤ} (hG : IsGenusPartner ℓ h) :
    ∀ D, ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h).prepared D →
      ((Θ ℓ h).I.selG D).isSome :=
  sel_of_heq (base3_pre_eq Lv D₀ C₀ T (cond3_of_setup P Θ hℓ hG))
    (pins.hI ℓ h (cond3_of_setup P Θ hℓ hG))
    (sel_genusData Lv hℓ _ (cond3_of_setup P Θ hℓ hG).2 (C₀ ℓ))

/-- **The support lies in the exclusion set of the pinned setups** (PROVED): the field `hB` of
the final leaves, and the address condition of the odd staged instance. -/
theorem hB3
    {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h)}
    (pins : SetupPins3 Lv D₀ C₀ T Θ) (ℓ : ℕ) (h : ℤ) :
    supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B := by
  rw [pins.hB ℓ h]
  exact Finset.subset_union_left

/-- **The tame exclusion of the pinned setups** (PROVED): the primes of `N φ(N)` lie in the
exclusion set, so no stage prime divides `N φ(N)`. -/
theorem tame3
    {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h)}
    (pins : SetupPins3 Lv D₀ C₀ T Θ) (ℓ : ℕ) (h : ℤ) [NeZero (StageKummer.level ℓ)] :
    TameExclusion (Θ ℓ h).s := by
  unfold TameExclusion
  rw [pins.hB ℓ h]
  exact Finset.subset_union_right

end ZInQ.Contrib.OneProof.Ms3Interface
