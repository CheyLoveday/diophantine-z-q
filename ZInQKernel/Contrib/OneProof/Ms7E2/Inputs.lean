import ZInQKernel.Contrib.OneProof.Ms7E2.H0
import ZInQKernel.Contrib.OneProof.Ms7E2.Coordinates

/-!
# Exact switching inputs and the slot adapter

The gap statements retain the manuscript's actual number fields, places,
local cochains, retained homotopies, derivative classes, and determinant
coordinates. No printed Chebotarev theorem is introduced here: the prime
selection gaps are manuscript/interface statements (4748–4833, 5087–5114).

The quadratic degree-zero field is proved from the retained old comparison.
All other arithmetic inputs are explicitly retained. At a no-chain slot the
existing padless derivative-model interface remains an exact open gap.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E2

open NumberField IsDedekindDomain Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches ZInQ.Contrib.OneProof.Ms3Switches
open ZInQ.Contrib.OneProof.MsProp96 (actualStartStage)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (CoordStep toFracAt)

section Address

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
  {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite}
  {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  (A : AddressPackage C D F x Ψ U hU h28 hI)

/-- M/I, 3298–3364: the specified retained derivative model maps
quasi-isomorphically to the actual local cochains. -/
def LocalComparisonGap : Prop :=
  ∀ s (V : Finset (HeightOneSpectrum (𝓞 C.K))) (v : HeightOneSpectrum (𝓞 C.K)),
    IsInertPlace v → v ∉ A.P.S s ∪ (V : Set (HeightOneSpectrum (𝓞 C.K))) →
    LocTrivial A s V v → ∃ iL, SplitLocalModelAt A.P s V v iL

variable (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1) (T : Finset A.P.ι)

/-- M/I, 4748–4833 and 4994–5002: a common finite compositum and
representative realizing the local hypotheses and rank-two detection.
This is not labelled as the printed statement of Chebotarev. -/
def NonquadraticChebotarevGap (hne : A.uPrimG ≠ 0) : Prop :=
  ∀ c : Cfg (C := C), NqReach A P hP T hne c →
    1 < (c.L.stage P hP).fiberDim (resAt P) →
    ∃ (Ms : ℕ → Type) (_ : ∀ s, Field (Ms s)) (_ : ∀ s, NumberField (Ms s))
      (_ : ∀ s, IsGalois ℚ (Ms s)) (ι : ∀ s, C.K →ₐ[ℚ] Ms s)
      (σ : ∀ s, Ms s ≃ₐ[ℚ] Ms s),
      (∀ s, ∃ y : C.K, σ s (ι s y) ≠ ι s y) ∧
      ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K), (∀ s, Realizes (ι s) (σ s) (v s)) →
        (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
        (∀ s, LocTrivial A s (c.V s) (v s)) ∧
          ∀ X : TiedAt A T c.V v, SwData.finPlane ≤ (X.lim.map (toRes P)).relImg

/-- M/I, 4391–4406 and 4444–4450: retained models tied to the actual
strict, finite and singular derivative Selmer complexes. -/
def NonquadraticRetainedGap (hne : A.uPrimG ≠ 0) : Prop :=
  ∀ c : Cfg (C := C), NqReach A P hP T hne c →
    ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K),
      (∀ s, IsInertPlace (v s)) →
      (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
      ∀ (iL : ∀ s, GHom (splitAt A.P s (c.V s) (v s))
        (localCx (StageRing s) (GKS C.K (supp' A.P s (c.V s) (v s)))
          (Gv' A.P s (c.V s) (v s)) (loc' A.P s (c.V s) (v s))
          (famM' A.P s (c.V s) (v s) s) none)),
        (∀ s, SplitLocalModelAt A.P s (c.V s) (v s) (iL s)) →
          ∃ X : TiedAt A T c.V v, X.iL = iL

/-- M/I, 4877–4882 and 4448–4450: the retained finite-plane complex
is the reached old configuration up to the specified homotopies. -/
def OldFiniteComparisonGap (hne : A.uPrimG ≠ 0) : Prop :=
  ∀ c : Cfg (C := C), NqReach A P hP T hne c →
    ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K),
      (∀ s, IsInertPlace (v s)) →
      (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
      ∀ X : TiedAt A T c.V v, Nonempty (FourCxHtpyEquiv c.L.C X.cxF)

/-- M/I, 4844–4906 and 5137–5153: the actual derivative, including
(4.2), paired functional and common strict determinant comparison. -/
def NonquadraticDerivativeGap (hne : A.uPrimG ≠ 0) : Prop :=
  ∀ c : Cfg (C := C), NqReach A P hP T hne c →
    ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K),
      (∀ s, IsInertPlace (v s)) →
      (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
      ∀ (X : TiedAt A T c.V v) (HF : FourCxHtpyEquiv c.L.C X.cxF),
        SwData.finPlane ≤ (X.lim.map (toRes P)).relImg →
        ∃ N : NewCfg X (zFin A T HF),
          Nonempty (RetainedDeterminantIdentification (toFracAt P)
            (c.L.stage P hP).u (N.toLim.stage P hP).u)

/-- The exact nonquadratic input list; no arithmetic gap is hidden. -/
structure NonquadraticInputs (hne : A.uPrimG ≠ 0) : Prop where
  cheb : NonquadraticChebotarevGap A P hP T hne
  localModel : LocalComparisonGap A
  retained : NonquadraticRetainedGap A P hP T hne
  oldF : OldFiniteComparisonGap A P hP T hne
  newCfg : NonquadraticDerivativeGap A P hP T hne
  hK : Module.finrank ℚ C.K = 2

variable {A P hP T}

/-- The exact nonquadratic gaps produce the original switching inputs. -/
theorem nonquadraticLeaves_of_inputs {hne : A.uPrimG ≠ 0}
    (I : NonquadraticInputs A P hP T hne) : NqLeaves A P hP T hne where
  cheb := I.cheb
  localModel := I.localModel
  retained := I.retained
  oldF := I.oldF
  newCfg c hc v hin hout X HF hdet := by
    obtain ⟨N, ⟨J⟩⟩ := I.newCfg c hc v hin hout X HF hdet
    exact ⟨N, ⟨J.toCoordStep⟩⟩
  hK := I.hK

/-- The named gaps add no satisfiability requirement to the original leaf. -/
theorem nonquadraticInputs_of_leaves {hne : A.uPrimG ≠ 0}
    (I : NqLeaves A P hP T hne) : NonquadraticInputs A P hP T hne where
  cheb := I.cheb
  localModel := I.localModel
  retained := I.retained
  oldF := I.oldF
  newCfg c hc v hin hout X HF hdet := by
    obtain ⟨N, ⟨J⟩⟩ := I.newCfg c hc v hin hout X HF hdet
    exact ⟨N, ⟨RetainedDeterminantIdentification.ofCoordStep J⟩⟩
  hK := I.hK

/-- M/I, 5010–5024 and 4766–4776: the actual conjugation on the
retained start, with vanishing of its fibre degree zero. -/
def StartConjugationGap (hne : A.uPrimG ≠ 0) : Prop :=
  Nonempty (StartConj (A := A) (P := P) hne)

/-- M/I, 5087–5114: common finite realization detecting the prescribed
quadratic signs. No residual irreducibility is asserted. -/
def QuadraticChebotarevGap {hne : A.uPrimG ≠ 0}
    (S : StartConj (A := A) (P := P) hne) : Prop :=
  ∀ c : QCfg (C := C) P, QReach (hP := hP) (Tc := T) S c →
    1 < (c.L.stage P hP).fiberDim (resAt P) → ∀ b : Bool,
    ∃ (Ms : ℕ → Type) (_ : ∀ s, Field (Ms s)) (_ : ∀ s, NumberField (Ms s))
      (_ : ∀ s, IsGalois ℚ (Ms s)) (ι : ∀ s, C.K →ₐ[ℚ] Ms s)
      (σ : ∀ s, Ms s ≃ₐ[ℚ] Ms s),
      (∀ s, ∃ y : C.K, σ s (ι s y) ≠ ι s y) ∧
      ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K), (∀ s, Realizes (ι s) (σ s) (v s)) →
        (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
        (∀ s, LocTrivial A s (c.V s) (v s)) ∧
          ∀ (X : TiedAt A T c.V v) (T' : ℕ → InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3)
            (_ : ∀ᶠ i in (U : Filter ℕ),
              (T' i).HoldsMod (ZInQ.Manuscript.RC.Limits.stageIdeal i) (X.Dst i))
            (HF : FourCxHtpyEquiv c.L.C X.cxF),
            HF.f1 * orient b c.τ1 = sigF (limT T') * HF.f1 →
            HF.g1 * sigF (limT T') = orient b c.τ1 * HF.g1 →
            ((if b then 0 < c.sp else 0 < c.sm) →
              ∃ f ∈ (X.lim.map (toRes P)).UF,
                ((limT T').map (toRes P)).J *ᵥ f = f ∧ f ≠ 0) ∧
            (0 < c.sp ∧ 0 < c.sm →
              ∃ f ∈ (X.lim.map (toRes P)).UF,
                ((limT T').map (toRes P)).J *ᵥ f = -f ∧ f ≠ 0)

/-- M/I, 4391–4406: retained derivative models at reached quadratic configurations. -/
def QuadraticRetainedGap {hne : A.uPrimG ≠ 0}
    (S : StartConj (A := A) (P := P) hne) : Prop :=
  ∀ c : QCfg (C := C) P, QReach (hP := hP) (Tc := T) S c →
    ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K),
      (∀ s, IsInertPlace (v s)) →
      (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
      ∀ (iL : ∀ s, GHom (splitAt A.P s (c.V s) (v s))
        (localCx (StageRing s) (GKS C.K (supp' A.P s (c.V s) (v s)))
          (Gv' A.P s (c.V s) (v s)) (loc' A.P s (c.V s) (v s))
          (famM' A.P s (c.V s) (v s) s) none)),
        (∀ s, SplitLocalModelAt A.P s (c.V s) (v s) (iL s)) →
          ∃ X : TiedAt A T c.V v, X.iL = iL

/-- M/I, 4877–4882, 4448–4450 and 5010–5058: retained old comparison
and actual conjugate transport, with no coefficient substitution. -/
def QuadraticTransportGap {hne : A.uPrimG ≠ 0}
    (S : StartConj (A := A) (P := P) hne) : Prop :=
  ∀ c : QCfg (C := C) P, QReach (hP := hP) (Tc := T) S c →
    ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K), (∀ s, IsInertPlace (v s)) →
      (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
      ∀ (X : TiedAt A T c.V v) (b : Bool),
        ∃ (HF : FourCxHtpyEquiv c.L.C X.cxF)
          (T' : ℕ → InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3)
          (_ : ∀ᶠ i in (U : Filter ℕ),
            (T' i).HoldsMod (ZInQ.Manuscript.RC.Limits.stageIdeal i) (X.Dst i)),
          HF.f1 * orient b c.τ1 = sigF (limT T') * HF.f1 ∧
            HF.g1 * sigF (limT T') = orient b c.τ1 * HF.g1

/-- M/I, 4844–4906 and 5137–5153: actual quadratic derivative class
with (4.2), paired functional and common strict determinant factor. -/
def QuadraticDerivativeGap {hne : A.uPrimG ≠ 0}
    (S : StartConj (A := A) (P := P) hne) : Prop :=
  ∀ c : QCfg (C := C) P, QReach (hP := hP) (Tc := T) S c →
    ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K), (∀ s, IsInertPlace (v s)) →
      (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
      ∀ (X : TiedAt A T c.V v) (HF : FourCxHtpyEquiv c.L.C X.cxF)
        (T' : ℕ → InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3),
        (∃ f ∈ (X.lim.map (toRes P)).UF,
          ((limT T').map (toRes P)).J *ᵥ f = f ∧ f ≠ 0) →
        ∃ N : NewCfg X (zFin A T HF),
          Nonempty (RetainedDeterminantIdentification (toFracAt P)
            (c.L.stage P hP).u (N.toLim.stage P hP).u)

/-- The quadratic inputs with the redundant `h0` field removed. -/
structure QuadraticInputs {hne : A.uPrimG ≠ 0}
    (S : StartConj (A := A) (P := P) hne) : Prop where
  cheb : QuadraticChebotarevGap (hP := hP) (T := T) S
  localModel : LocalComparisonGap A
  retained : QuadraticRetainedGap (hP := hP) (T := T) S
  transport : QuadraticTransportGap (hP := hP) (T := T) S
  newCfg : QuadraticDerivativeGap (hP := hP) (T := T) S
  hK : Module.finrank ℚ C.K = 2

/-- The old comparison proves the missing degree-zero field and supplies
all original quadratic switching inputs. -/
theorem quadraticLeaves_of_inputs {hne : A.uPrimG ≠ 0}
    {S : StartConj (A := A) (P := P) hne}
    (I : QuadraticInputs (hP := hP) (T := T) S) : QLeaves (hP := hP) (Tc := T) S where
  cheb := I.cheb
  localModel := I.localModel
  retained := I.retained
  transport := I.transport
  h0 c hc v hin hout X := by
    obtain ⟨HF, _, _, _, _⟩ := I.transport c hc v hin hout X true
    exact quadratic_h0_of_oldF X HF
  newCfg c hc v hin hout X HF T' hdet := by
    obtain ⟨N, ⟨J⟩⟩ := I.newCfg c hc v hin hout X HF T' hdet
    exact ⟨N, ⟨J.toCoordStep⟩⟩
  hK := I.hK

/-- Forgetting the redundant field shows that no new input can make a
previously satisfiable quadratic case uninhabitable. -/
theorem quadraticInputs_of_leaves {hne : A.uPrimG ≠ 0}
    {S : StartConj (A := A) (P := P) hne}
    (I : QLeaves (hP := hP) (Tc := T) S) : QuadraticInputs (hP := hP) (T := T) S where
  cheb := I.cheb
  localModel := I.localModel
  retained := I.retained
  transport := I.transport
  newCfg c hc v hin hout X HF T' hdet := by
    obtain ⟨N, ⟨J⟩⟩ := I.newCfg c hc v hin hout X HF T' hdet
    exact ⟨N, ⟨RetainedDeterminantIdentification.ofCoordStep J⟩⟩
  hK := I.hK

/-- The new quadratic list is equivalent to the old list, with one fewer field. -/
theorem quadraticInputs_iff_leaves {hne : A.uPrimG ≠ 0}
    {S : StartConj (A := A) (P := P) hne} :
    QuadraticInputs (hP := hP) (T := T) S ↔ QLeaves (hP := hP) (Tc := T) S :=
  ⟨quadraticLeaves_of_inputs, quadraticInputs_of_leaves⟩

variable (A)

/-- The exact per-address switching gaps, with quadratic `h0` discharged. -/
def SwitchInputsAt (full : Bool) : Prop :=
  ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
    ∀ hne : A.uPrimG ≠ 0,
      (actualStartStage A P hP hne).fiberDim (resAt P) ≠ 1 →
        NonquadraticInputs A P hP (chainSupp A full) hne ∨
          ∃ S : StartConj (A := A) (P := P) hne,
            QuadraticInputs (hP := hP) (T := chainSupp A full) S

/-- The adapter to the exact original per-address switching input. -/
theorem switchLeavesAt_of_inputs {full : Bool} (I : SwitchInputsAt A full) :
    SwitchLeavesAt A full := by
  intro P _ hP h2 hne hdim
  rcases I P hP h2 hne hdim with I | ⟨S, I⟩
  · exact Or.inl (nonquadraticLeaves_of_inputs I)
  · exact Or.inr ⟨S, quadraticLeaves_of_inputs I⟩

/-- Satisfiability is preserved at every address and every parameter. -/
theorem switchInputsAt_of_leaves {full : Bool} (I : SwitchLeavesAt A full) :
    SwitchInputsAt A full := by
  intro P _ hP h2 hne hdim
  rcases I P hP h2 hne hdim with I | ⟨S, I⟩
  · exact Or.inl (nonquadraticInputs_of_leaves I)
  · exact Or.inr ⟨S, quadraticInputs_of_leaves I⟩

/-- No new satisfiability burden, including at the empty derivative support. -/
theorem switchInputsAt_iff_leaves {full : Bool} :
    SwitchInputsAt A full ↔ SwitchLeavesAt A full :=
  ⟨switchLeavesAt_of_inputs A, switchInputsAt_of_leaves A⟩

/-- Non-vacuity at a zero coordinate is a logical check only; it does not
supply a zero coordinate or a model to an arithmetic consumer. -/
theorem switchInputsAt_of_zero (full : Bool) (hz : A.uPrimG = 0) :
    SwitchInputsAt A full := by
  intro P _ hP h2 hne
  exact False.elim (hne hz)

variable {A}

/-- M/I, 4150, 4391–4406 and 4976–5194: the existing no-chain switching
statement. Its tie to actual padless derivative models is still missing.
This definition preserves, rather than strengthens, the original requirement. -/
def NoChainSwitchGap (N : NoChainAddress C D F x U hU) : Prop :=
  NoChainSwitchLeaves N

/-- Slot input: no pads are introduced for the empty family or unused set. -/
def SlotInputs : AddrSlot C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => SwitchInputsAt A false
  | .noChain N => NoChainSwitchGap N

/-- Exact slot adapter, with no change to the no-chain requirement. -/
theorem slotLeaves_of_inputs (B : AddrSlot C D F x Ψ U hU h28 hI) (I : SlotInputs B) :
    SlotSwitchLeaves B := by
  cases B with
  | chain A hn => exact switchLeavesAt_of_inputs A I
  | noChain N => exact I

/-- The old leaf supplies the new slot list for every parameter and family. -/
theorem slotInputs_of_leaves (B : AddrSlot C D F x Ψ U hU h28 hI)
    (I : SlotSwitchLeaves B) : SlotInputs B := by
  cases B with
  | chain A hn => exact switchInputsAt_of_leaves A I
  | noChain N => exact I

/-- In particular the empty-family no-chain slot is definitionally unchanged. -/
theorem slotInputs_noChain_iff (N : NoChainAddress C D F x U hU) :
    SlotInputs (AddrSlot.noChain N : AddrSlot C D F x Ψ U hU h28 hI) ↔
      NoChainSwitchLeaves N := Iff.rfl

/-- Non-vacuity of the zero no-chain coordinate does not assert that an
actual arithmetic coordinate is zero. -/
theorem noChainGap_of_zero (N : NoChainAddress C D F x U hU) (hz : uPrimL N.L = 0) :
    NoChainSwitchGap N := by
  intro P _ hP h2 hne
  exact False.elim (hne hz)

end Address

section Package

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- The named switching gaps over the package with slots. -/
def SwitchInputsE (pkg : GenuineSelmerPackageE W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    SlotInputs ((pkg.fam Co Ce F hF).addr x)

/-- Adapter producing the exact `sw` consumed by the final theorem. -/
theorem ms7e2_sw (pkg : GenuineSelmerPackageE W) (I : SwitchInputsE pkg) :
    SwitchLeavesE pkg :=
  fun Co Ce F hF x => slotLeaves_of_inputs _ (I Co Ce F hF x)

/-- Every original package leaf supplies the reduced input list; there
is no new satisfiability obstruction at any parameter or at the empty family. -/
theorem switchInputsE_of_leaves (pkg : GenuineSelmerPackageE W) (I : SwitchLeavesE pkg) :
    SwitchInputsE pkg :=
  fun Co Ce F hF x => slotInputs_of_leaves _ (I Co Ce F hF x)

/-- Exact equivalence, usable for the degenerate-case satisfiability pass. -/
theorem switchInputsE_iff_leaves (pkg : GenuineSelmerPackageE W) :
    SwitchInputsE pkg ↔ SwitchLeavesE pkg :=
  ⟨ms7e2_sw pkg, switchInputsE_of_leaves pkg⟩

/-- The package regularity leaf obtained from the reduced switching inputs. -/
theorem ms7e2_prim_regular (pkg : GenuineSelmerPackageE W) (I : SwitchInputsE pkg) :
    PrimRegularityInputsHPK W.toRCData :=
  primRegularityInputsHPK_of_switchLeavesE (ms7e2_sw pkg I)

end Package

end ZInQ.Contrib.OneProof.Ms7E2
