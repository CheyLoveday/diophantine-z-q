import ZInQKernel.Contrib.OneProof.Ms2Switches.StagedDerivative
import ZInQKernel.Contrib.OneProof.Ms2Switches.Main

/-!
# The switch diagrams tied to the actual derivative Selmer complexes of the stages

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4399: "It admits a
bounded finite free model with actual inclusion, projection and contraction homotopy. Every fixed
finite diagram of maps and homotopies, including the duality and local-condition data used here,
transports to these models"), Lemma `ex:limits-derivative-switch` and Proposition
`ex:limits-uniform-lower-bound` (tex 5108–5112: "Finite Chebotarev and the exact matrix identity
(5.4) realize this choice by a new inert prime, avoiding every previously used prime").

The switch data of `NqSwitch` / `QData` carry stage diagrams `Dst s` over `Λ`. Here they are tied
to the actual stage objects of the package's presentation:

* `IsInertPlace v`: `v` lies above a rational prime `ℓ` inert in `K` (residue field of `ℓ²`
  elements; the output of `exists_inert_prime_mul` for a Frobenius moving `K`);
* **`StageTie`** (definition): retained models (`RetainedModel`: actual inclusion, projection and
  contraction homotopy) of the actual strict, finite and singular derivative Selmer complexes of the
  stage (`derivSelStr/F/S`, chain support `T`, earlier derivative places `V` with their singular
  conditions, the new place `v`), in bases in which their differentials are the reductions of the
  stage diagram's matrices, and in which the transported change-of-condition maps `C_str → C_F`,
  `C_str → C_S` (`f ↦ p' f i`) are the standard inclusions in degree one;
* `TiedNqSwitch`, `TiedQData`: the switch data with, at `U`-many stages, an inert new place outside
  the support and the earlier derivative places, the split-model comparison at it, and the tie;
* `TiedNqChain`, `TiedQChain`, **`TiedSwitchConfigs pkg`** and
  **`switchPrimesRegular_of_tiedSwitchConfigs`** (PROVED): the tied configurations give
  `SwitchPrimesRegular pkg`.

The tie is recorded, not used, by the proof of regularity (which uses the identities, the fibre
links, the detection and the coordinate steps of the switch data). The retained duality matrices are
not tied here to the actual Selmer pairing of the stage complexes, and the relaxed model is not
tied; both remain open.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Switches

open NumberField IsDedekindDomain Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage)
open ZInQ.Contrib.OneProof.MsProp96 (actualStartStage actualStartStage_u SwitchPrimesRegular)

/-- **`v` lies above a rational prime inert in `K`** (tex 4888, 5108–5109). Kind: definition. -/
def IsInertPlace {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ ℓ : ℕ, ℓ.Prime ∧ v.asIdeal.comap (algebraMap ℤ (𝓞 K)) = Ideal.span {(ℓ : ℤ)} ∧
    Nat.card (𝓞 K ⧸ v.asIdeal) = ℓ ^ 2

section Tie

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {Fam : Family}
  {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The tie of a stage diagram to the actual derivative Selmer complexes of the stage** (tex
4391–4399, 4834–4882): see the module docstring. Kind: definition. -/
def StageTie (s : ℕ) (V : Finset (HeightOneSpectrum (𝓞 C.K))) (v : HeightOneSpectrum (𝓞 C.K))
    (iLV : EarlierComparisons P s V v)
    (iL : GHom (splitAt P s V v)
      (localCx (StageRing s) (GKS C.K (supp' P s V v)) (Gv' P s V v) (loc' P s V v)
        (famM' P s V v s) none))
    (T : Finset P.ι) {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (Dst : SwData Lambda ι0 ι1 ι2 ι3) : Prop :=
  ∃ (RMstr : RetainedModel (selCx (derivSelStr P s V v iLV iL T)) ι0 ι1 ι2 ι3)
    (RMF : RetainedModel (selCx (derivSelF P s V v iLV iL T)) ι0 (ι1 ⊕ Fin 2) ι2 ι3)
    (RMS : RetainedModel (selCx (derivSelS P s V v iLV iL T)) ι0 (ι1 ⊕ Fin 2) ι2 ι3),
    matIn RMstr.b.e0 RMstr.b.e1 (RMstr.Y.d 0 1 rfl) = Dst.e0.map (stageMk s) ∧
    matIn RMstr.b.e1 RMstr.b.e2 (RMstr.Y.d 1 2 rfl) = Dst.e1.map (stageMk s) ∧
    matIn RMstr.b.e2 RMstr.b.e3 (RMstr.Y.d 2 3 rfl) = Dst.e2.map (stageMk s) ∧
    matIn RMF.b.e0 RMF.b.e1 (RMF.Y.d 0 1 rfl) =
      (fromRows Dst.e0 (0 : Matrix (Fin 2) ι0 Lambda)).map (stageMk s) ∧
    matIn RMF.b.e1 RMF.b.e2 (RMF.Y.d 1 2 rfl) = (fromCols Dst.e1 Dst.gF).map (stageMk s) ∧
    matIn RMF.b.e2 RMF.b.e3 (RMF.Y.d 2 3 rfl) = Dst.e2.map (stageMk s) ∧
    matIn RMS.b.e0 RMS.b.e1 (RMS.Y.d 0 1 rfl) =
      (fromRows Dst.e0 (0 : Matrix (Fin 2) ι0 Lambda)).map (stageMk s) ∧
    matIn RMS.b.e1 RMS.b.e2 (RMS.Y.d 1 2 rfl) = (fromCols Dst.e1 Dst.gS).map (stageMk s) ∧
    matIn RMS.b.e2 RMS.b.e3 (RMS.Y.d 2 3 rfl) = Dst.e2.map (stageMk s) ∧
    matIn RMstr.b.e1 RMF.b.e1 (RMF.R.p.f 1 1 rfl ∘ₗ
      (selStrToF (baseCond P s V v T iLV) iL).f 1 1 rfl ∘ₗ RMstr.R.i.f 1 1 rfl) =
      fromRows (1 : Matrix ι1 ι1 (StageRing s)) 0 ∧
    matIn RMstr.b.e1 RMS.b.e1 (RMS.R.p.f 1 1 rfl ∘ₗ
      (selStrToS (baseCond P s V v T iLV) iL).f 1 1 rfl ∘ₗ RMstr.R.i.f 1 1 rfl) =
      fromRows (1 : Matrix ι1 ι1 (StageRing s)) 0

end Tie

section Package

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  (A : AddressPackage C D F x Ψ U hU h28 hI) (𝔭 : Ideal Lambda) [𝔭.IsPrime]

/-- **The stage data of a switch tied to the package's presentation** (tex 4391–4399, 4808–4830,
5108–5112): the family's ultrafilter; at each stage the earlier derivative places `V s`, the new
place `v s` above an inert prime outside the support and `V s`, the split-model comparisons; at
`U`-many stages the local split-model property and the tie of the diagram `Dst s` (full chain
support). Kind: definition (data). -/
structure StageData {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] (U' : Ultrafilter ℕ)
    (Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3) : Type 1 where
  hUeq : U' = U
  V : ℕ → Finset (HeightOneSpectrum (𝓞 C.K))
  v : ℕ → HeightOneSpectrum (𝓞 C.K)
  hv : ∀ s, v s ∉ A.P.S s ∪ (V s : Set (HeightOneSpectrum (𝓞 C.K)))
  hinert : ∀ s, IsInertPlace (v s)
  iLV : ∀ s, EarlierComparisons A.P s (V s) (v s)
  iL : ∀ s, GHom (splitAt A.P s (V s) (v s))
    (localCx (StageRing s) (GKS C.K (supp' A.P s (V s) (v s))) (Gv' A.P s (V s) (v s))
      (loc' A.P s (V s) (v s)) (famM' A.P s (V s) (v s) s) none)
  hloc : ∀ᶠ s in (U : Filter ℕ), SplitLocalModelAt A.P s (V s) (v s) (iL s)
  tie : ∀ᶠ s in (U : Filter ℕ),
    StageTie A.P s (V s) (v s) (iLV s) (iL s) (chainT A.P.pidx A.P.ps.length) (Dst s)

/-- **A nonquadratic switch tied to the package.** Kind: definition (data). -/
structure TiedNqSwitch (S S' : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt 𝔭)) :
    Type 1 where
  X : NqSwitch 𝔭 S S'
  T : StageData A X.U X.Dst

/-- **A quadratic switch's data tied to the package.** Kind: definition (data). -/
structure TiedQData (S S' : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt 𝔭)) :
    Type 1 where
  X : QData 𝔭 S S'
  T : StageData A X.U X.Dst

/-- **Nonquadratic switching configurations tied to the package.** Kind: definition (data). -/
structure TiedNqChain (S₀ : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt 𝔭)) :
    Type 2 where
  Cfg : Type
  st : Cfg → TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt 𝔭)
  c₀ : Cfg
  hc₀ : st c₀ = S₀
  hz : ∀ c, ∃ i, (st c).z i ≠ 0
  step : ∀ c, 1 < (st c).fiberDim (resAt 𝔭) → ∃ c', Nonempty (TiedNqSwitch A 𝔭 (st c) (st c'))

/-- Forget the tie. Kind: definition. -/
def TiedNqChain.untie {A} {𝔭 : Ideal Lambda} [𝔭.IsPrime]
    {S₀ : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt 𝔭)}
    (Ch : TiedNqChain (C := C) (D := D) (F := F) (x := x) (Ψ := Ψ) (U := U) (hU := hU)
      (h28 := h28) (hI := hI) A 𝔭 S₀) : NqChain 𝔭 S₀ where
  Cfg := Ch.Cfg
  st := Ch.st
  c₀ := Ch.c₀
  hc₀ := Ch.hc₀
  hz := Ch.hz
  step c hs := by
    obtain ⟨c', ⟨Y⟩⟩ := Ch.step c hs
    exact ⟨c', ⟨Y.X⟩⟩

/-- **Quadratic switching configurations tied to the package.** Kind: definition (data). -/
structure TiedQChain (S₀ : TwoTermStage (ZInQ.Contrib.CloudB3RC53.UniformSwitch.toFracAt 𝔭)) :
    Type 2 where
  Ch : QChain S₀
  tiedMixed : ∀ c, 0 < Ch.sp c ∧ 0 < Ch.sm c → 1 < (Ch.st c).fiberDim (resAt 𝔭) →
    ∃ c', ∃ Y : QMixed (Ch.st c) (Ch.st c') (Ch.sp c) (Ch.sm c) (Ch.sp c') (Ch.sm c'),
      Nonempty (StageData A Y.X.U Y.X.Dst)
  tiedSingle : ∀ c, ¬ (0 < Ch.sp c ∧ 0 < Ch.sm c) → 1 < (Ch.st c).fiberDim (resAt 𝔭) →
    ∃ c' a b, ∃ Y : QSingle (Ch.st c) (Ch.st c') a b,
      Nonempty (StageData A Y.X.U Y.X.Dst) ∧
      ((Ch.sp c' = a ∧ Ch.sm c' = b) ∨ (Ch.sp c' = b ∧ Ch.sm c' = a))

end Package

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **Switching configurations tied to the package at every switch-needed prime.**
Kind: definition. -/
def TiedSwitchConfigs (pkg : GenuineSelmerPackage W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1), P ≠ Ideal.span {2} →
      ∀ hne : (pkg.at_ hF x).uPrimG ≠ 0,
        (actualStartStage (pkg.at_ hF x) P hP hne).fiberDim (resAt P) ≠ 1 →
          Nonempty (TiedNqChain (pkg.at_ hF x) P (actualStartStage (pkg.at_ hF x) P hP hne)) ∨
            Nonempty (TiedQChain (pkg.at_ hF x) P (actualStartStage (pkg.at_ hF x) P hP hne))

/-- Tied configurations are configurations. Kind: PROVED. -/
theorem switchConfigs_of_tied {pkg : GenuineSelmerPackage W} (h : TiedSwitchConfigs pkg) :
    SwitchConfigs pkg := by
  intro Co Ce F hF x P _ hP h2 hne h1
  rcases h Co Ce F hF x P hP h2 hne h1 with ⟨⟨Ch⟩⟩ | ⟨⟨Ch⟩⟩
  · exact Or.inl ⟨Ch.untie⟩
  · exact Or.inr ⟨Ch.Ch⟩

/-- **The residual statement of Proposition 9.6 from the tied switching configurations.**
Kind: PROVED. -/
theorem switchPrimesRegular_of_tiedSwitchConfigs {pkg : GenuineSelmerPackage W}
    (h : TiedSwitchConfigs pkg) : SwitchPrimesRegular pkg :=
  switchPrimesRegular_of_switchConfigs (switchConfigs_of_tied h)

/-- **The package leaf from the tied switching configurations.** Kind: PROVED. -/
theorem primRegularG_of_tiedSwitchConfigs {pkg : GenuineSelmerPackage W}
    (h : TiedSwitchConfigs pkg) : PrimRegularG pkg :=
  primRegularG_of_switchConfigs (switchConfigs_of_tied h)

end ZInQ.Contrib.OneProof.Ms2Switches
