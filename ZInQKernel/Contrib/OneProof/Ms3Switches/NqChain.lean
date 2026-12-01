import ZInQKernel.Contrib.OneProof.Ms3Switches.Tied
import ZInQKernel.Contrib.OneProof.Ms3Switches.Inert

/-!
# The nonquadratic switching configurations of Proposition 9.6, built from the actual objects

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity" (tex 4976–5002, 5137–5158), with Lemma `ex:limits-kernel-detection`
(tex 4748–4833), Lemma `ex:limits-inner-limit` (tex 4391–4451) and Lemma
`ex:limits-derivative-switch` (tex 4834–4933).

The process of the manuscript at a height-one prime `𝔭 ≠ (2)`: start at the package's limit model
of `C_∅` (`startCfg`); while the fibre dimension exceeds one, choose by finite Chebotarev a new
inert prime at each stage, avoiding the support and every earlier derivative prime; at it take the
actual strict, finite and singular derivative Selmer complexes of the stage (`StagedDerivative`),
their retained models (Lemma 9.3), and switch to the singular plane, whose limit model with the
derivative class is the next configuration.

* `Cfg A` (data): a configuration: a limit model and the earlier derivative places at each stage;
* `Realizes ι σ v`: the place `v` of `K` lies below an inert Frobenius place of `σ`;
* `LocTrivial A s V v`: the hypothesis of the local model at a new inert prime (tex 3298–3309): the
  decomposition group acts trivially on the coefficients `M_s` and `q ≡ 1 (mod 2^{s+2})`;
* `NqReach A 𝔭 hP hne c` (inductive): `c` is the start, or arises from a reached configuration by a
  switch of the process (new places realizing the Chebotarev choice, tied data, the comparison `HF`,
  rank-two detection, the new configuration with the derivative class);
* `NqLeaves A 𝔭 hP hne` (the remaining inputs, each at the reached configurations only):
  - `cheb` (Lemma 9.4 and tex 4994–5002, 5108–5112): a Chebotarev element at every stage whose
    realizing places satisfy `LocTrivial` and give rank-two detection;
  - `localModel` (tex 3298–3347): the split local model is a quasi-isomorphism at such a place;
  - `retained` (Lemma 9.3, tex 4391–4406): tied retained diagrams exist at the chosen places;
  - `oldF` (tex 4877–4882, 4448–4450): `C_F` (unramified condition at the new place) is the old
    configuration up to retained homotopy;
  - `newCfg` (Lemma 9.5, tex 4900–4933, 5137–5153): the derivative class gives the new
    configuration, with the coordinate step;
  - `hK`: the coefficient field is quadratic;
* **`nqStep`** (PROVED): from a reached configuration of fibre dimension `> 1`, a built switch with
  its stage data (the new inert places from `exists_inertPlaces_stagewise`, `hinert` from
  `isInertPlace_placeOf`, `hloc` from `localModel`, `HS` the identity; `nqSwitchOf`, `nqNextCfg`);
  the chain itself is `NqLeaves.chain` (`Configs`).

Kinds: definitions and PROVED.
-/

noncomputable section

open NumberField IsDedekindDomain Matrix

namespace ZInQ.Contrib.OneProof.Ms3Switches

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage CoordStep toFracAt)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches
open ZInQ.Manuscript.RC.SelmerComplex
open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.OneProof.MsProp96 (actualStartStage fcMap fcMap_hz fcMap_hlam)
open scoped PowerSeries.WithPiTopology

attribute [local instance] Classical.propDecidable

/-- **`v` realizes `σ`**: it lies below a place of `M` at which `σ` is an inert Frobenius element.
Kind: definition. -/
def Realizes {K : Type} [Field K] [NumberField K] {M : Type} [Field M] [NumberField M]
    (ι : K →ₐ[ℚ] M) (σ : M ≃ₐ[ℚ] M) (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ p : ℕ, ∃ Q : Ideal (𝓞 M), ∃ _ : Q.IsPrime, IsInertFrobPlace (imK ι) σ p Q ∧
    v.asIdeal = below ι Q

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  (A : AddressPackage C D F x Ψ U hU h28 hI)

/-- **A configuration of the process**: a limit model and the derivative places used before, at
each stage. Kind: definition (data). -/
structure Cfg where
  L : LimCfg
  V : ℕ → Finset (HeightOneSpectrum (𝓞 C.K))

/-- **The hypothesis of the local model at a new inert place** (tex 3298–3309, (H12)): the
decomposition group acts trivially on the coefficients `M_s`, and the residue field has
`q ≡ 1 (mod 2^{s+2})` elements. Kind: definition. -/
def LocTrivial (s : ℕ) (V : Finset (HeightOneSpectrum (𝓞 C.K)))
    (v : HeightOneSpectrum (𝓞 C.K)) : Prop :=
  (∀ (g : Gv' A.P s V v none) (m : famM' A.P s V v s), (loc' A.P s V v none g) • m = m) ∧
    2 ^ (s + 2) ∣ Nat.card (𝓞 C.K ⧸ v.asIdeal) - 1

variable (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1) (T : Finset A.P.ι)

/-- The finite coordinate of the old class in `C_F` of a switch. Kind: definition. -/
def zFin {L : LimCfg} {V : ℕ → Finset (HeightOneSpectrum (𝓞 C.K))}
    {v : ℕ → HeightOneSpectrum (𝓞 C.K)} {X : TiedAt A T V v} (HF : FourCxHtpyEquiv L.C X.cxF) :
    Fin 2 → Lambda :=
  fun i => (HF.f1 *ᵥ L.z) (Sum.inr i)

/-- **The configurations reached by the nonquadratic process** (tex 4976–5002, 5137–5158).
Kind: definition. -/
inductive NqReach (hne : A.uPrimG ≠ 0) : Cfg (C := C) → Prop
  | start : NqReach hne ⟨startCfg A hne, fun _ => ∅⟩
  | step {c : Cfg (C := C)} (hc : NqReach hne c) (v : ℕ → HeightOneSpectrum (𝓞 C.K))
      (hv : ∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K))))
      (hin : ∀ s, IsInertPlace (v s)) (X : TiedAt A T c.V v) (HF : FourCxHtpyEquiv c.L.C X.cxF)
      (hdet : SwData.finPlane ≤ (X.lim.map (toRes P)).relImg) (N : NewCfg X (zFin A T HF))
      (hcoord : Nonempty (CoordStep (toFracAt P) (c.L.stage P hP).u (N.toLim.stage P hP).u)) :
      NqReach hne ⟨N.toLim, fun s => insert (v s) (c.V s)⟩

/-- **The remaining inputs of the nonquadratic switching configurations** at one address and one
height-one prime (see the module docstring for the tags and tex lines). Kind: definition. -/
structure NqLeaves (hne : A.uPrimG ≠ 0) : Prop where
  /-- (M) Lemma 9.4 and Proposition 9.6 (tex 4748–4833, 4994–5002, 5108–5112): at a reached
  configuration of fibre dimension `> 1`, an element of a finite Galois compositum at every stage,
  moving `K`, all of whose realizing places outside the support and the earlier derivative places
  satisfy the local hypothesis and give rank-two detection for all tied data -/
  cheb : ∀ c : Cfg (C := C), NqReach A P hP T hne c → 1 < (c.L.stage P hP).fiberDim (resAt P) →
    ∃ (Ms : ℕ → Type) (_ : ∀ s, Field (Ms s)) (_ : ∀ s, NumberField (Ms s))
      (_ : ∀ s, IsGalois ℚ (Ms s)) (ι : ∀ s, C.K →ₐ[ℚ] Ms s) (σ : ∀ s, Ms s ≃ₐ[ℚ] Ms s),
      (∀ s, ∃ y : C.K, σ s (ι s y) ≠ ι s y) ∧
      ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K), (∀ s, Realizes (ι s) (σ s) (v s)) →
        (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
        (∀ s, LocTrivial A s (c.V s) (v s)) ∧
          ∀ X : TiedAt A T c.V v, SwData.finPlane ≤ (X.lim.map (toRes P)).relImg
  /-- (M) the local model at a new inert place (tex 3298–3347): the split model maps
  quasi-isomorphically to the actual local cochains -/
  localModel : ∀ s (V : Finset (HeightOneSpectrum (𝓞 C.K))) (v : HeightOneSpectrum (𝓞 C.K)),
    IsInertPlace v →
    v ∉ A.P.S s ∪ (V : Set (HeightOneSpectrum (𝓞 C.K))) → LocTrivial A s V v →
    ∃ iL, SplitLocalModelAt A.P s V v iL
  /-- (M) Lemma 9.3 (tex 4391–4406): tied retained diagrams of the actual derivative Selmer
  complexes exist at the chosen places -/
  retained : ∀ c : Cfg (C := C), NqReach A P hP T hne c → ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K),
    (∀ s, IsInertPlace (v s)) → (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
    ∀ (iL : ∀ s, GHom (splitAt A.P s (c.V s) (v s))
        (localCx (StageRing s) (GKS C.K (supp' A.P s (c.V s) (v s))) (Gv' A.P s (c.V s) (v s))
          (loc' A.P s (c.V s) (v s)) (famM' A.P s (c.V s) (v s) s) none)),
      (∀ s, SplitLocalModelAt A.P s (c.V s) (v s) (iL s)) →
        ∃ X : TiedAt A T c.V v, X.iL = iL
  /-- (M) tex 4877–4882, 4448–4450: the finite-plane complex is the old configuration up to
  retained homotopy -/
  oldF : ∀ c : Cfg (C := C), NqReach A P hP T hne c → ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K),
    (∀ s, IsInertPlace (v s)) → (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
    ∀ X : TiedAt A T c.V v, Nonempty (FourCxHtpyEquiv c.L.C X.cxF)
  /-- (M) Lemma 9.5 (tex 4900–4933, 5137–5153): after detection, the derivative class gives the new
  configuration, and the class-functional coordinate is transported -/
  newCfg : ∀ c : Cfg (C := C), NqReach A P hP T hne c → ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K),
    (∀ s, IsInertPlace (v s)) → (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
    ∀ (X : TiedAt A T c.V v) (HF : FourCxHtpyEquiv c.L.C X.cxF),
      SwData.finPlane ≤ (X.lim.map (toRes P)).relImg →
      ∃ N : NewCfg X (zFin A T HF),
        Nonempty (CoordStep (toFracAt P) (c.L.stage P hP).u (N.toLim.stage P hP).u)
  /-- (G) the coefficient field is quadratic (for the final package it is `ℚ(√k)`) -/
  hK : Module.finrank ℚ C.K = 2

variable {A P hP T}

/-- The reached configurations. Kind: definition. -/
abbrev RCfg (hne : A.uPrimG ≠ 0) : Type 1 := {c : Cfg (C := C) // NqReach A P hP T hne c}

/-- **The built switch of tied data** (tex 4994–5002, 5137–5153): the stage diagrams of `X`, the
comparison `HF`, the identity `HS` onto the new configuration, the detection and the coordinate
step.
Kind: definition. -/
def nqSwitchOf {L : LimCfg} {V : ℕ → Finset (HeightOneSpectrum (𝓞 C.K))}
    {v : ℕ → HeightOneSpectrum (𝓞 C.K)} (X : TiedAt A T V v) (HF : FourCxHtpyEquiv L.C X.cxF)
    {zF : Fin 2 → Lambda} (N : NewCfg X zF)
    (hdet : SwData.finPlane ≤ (X.lim.map (toRes P)).relImg)
    (hcoord : Nonempty (CoordStep (toFracAt P) (L.stage P hP).u (N.toLim.stage P hP).u)) :
    BuiltNqSwitch P hP L N.toLim where
  ι0 := X.ι0
  ι1 := X.ι1
  ι2 := X.ι2
  ι3 := X.ι3
  U := U
  hU := hU
  Dst := X.Dst
  hst := X.hst
  HF := HF
  HS := N.hS
  detect := hdet
  coord := hcoord

/-- The next reached configuration. Kind: definition. -/
def nqNextCfg {hne : A.uPrimG ≠ 0} (c : RCfg (P := P) (hP := hP) (T := T) hne)
    (v : ℕ → HeightOneSpectrum (𝓞 C.K))
    (hv : ∀ s, v s ∉ A.P.S s ∪ (c.1.V s : Set (HeightOneSpectrum (𝓞 C.K))))
    (hin : ∀ s, IsInertPlace (v s)) (X : TiedAt A T c.1.V v) (HF : FourCxHtpyEquiv c.1.L.C X.cxF)
    (hdet : SwData.finPlane ≤ (X.lim.map (toRes P)).relImg) (N : NewCfg X (zFin A T HF))
    (hcoord : Nonempty (CoordStep (toFracAt P) (c.1.L.stage P hP).u (N.toLim.stage P hP).u)) :
    RCfg (P := P) (hP := hP) (T := T) hne :=
  ⟨⟨N.toLim, fun s => insert (v s) (c.1.V s)⟩, NqReach.step c.2 v hv hin X HF hdet N hcoord⟩

/-- **One step of the nonquadratic process** (tex 4994–5002, 5137–5153): from a reached
configuration of fibre dimension `> 1`, a reached configuration and a built switch to it, with its
stage data tied to the package. Kind: PROVED. -/
theorem nqStep {hne : A.uPrimG ≠ 0} (Lv : NqLeaves A P hP T hne)
    (c : RCfg (P := P) (hP := hP) (T := T) hne)
    (hs : 1 < (c.1.L.stage P hP).fiberDim (resAt P)) :
    ∃ c' : RCfg (P := P) (hP := hP) (T := T) hne, ∃ B : BuiltNqSwitch P hP c.1.L c'.1.L,
      Nonempty (StageDataAt A T B.U B.Dst) := by
  obtain ⟨Ms, _, _, _, ι, σ, hσ, hgood⟩ := Lv.cheb c.1 c.2 hs
  obtain ⟨v, hv⟩ := exists_inertPlaces_stagewise Lv.hK Ms ι σ hσ
    (fun s => A.P.S s ∪ (c.1.V s : Set (HeightOneSpectrum (𝓞 C.K))))
    (fun s => (stageSupport_finite A s).union (c.1.V s).finite_toSet)
  have hout : ∀ s, v s ∉ A.P.S s ∪ (c.1.V s : Set (HeightOneSpectrum (𝓞 C.K))) :=
    fun s => (hv s).1
  have hin : ∀ s, IsInertPlace (v s) := fun s => (hv s).2.1
  have hreal : ∀ s, Realizes (ι s) (σ s) (v s) := fun s => (hv s).2.2
  obtain ⟨hloc, hdet⟩ := hgood v hreal hout
  choose iL hiL using fun s => Lv.localModel s (c.1.V s) (v s) (hin s) (hout s) (hloc s)
  obtain ⟨X, -⟩ := Lv.retained c.1 c.2 v hin hout iL hiL
  obtain ⟨HF⟩ := Lv.oldF c.1 c.2 v hin hout X
  obtain ⟨N, hcoord⟩ := Lv.newCfg c.1 c.2 v hin hout X HF (hdet X)
  exact ⟨nqNextCfg c v hout hin X HF (hdet X) N hcoord, nqSwitchOf X HF N (hdet X) hcoord,
    ⟨X.stageDataAt hout hin⟩⟩

end ZInQ.Contrib.OneProof.Ms3Switches
