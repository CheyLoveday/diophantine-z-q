import ZInQKernel.Contrib.OneProof.Ms2Final.Final

/-!
# Stage pins for the repair matrices of the central fibre

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986), (5.7c) (tex 5251–5353, in particular
5315–5335: "This comparison is retained before the inner limit. The field `K` and `C_K` are fixed,
while the two moving Frobenius matrices and the comparison maps may vary with `i` … Pass to their
limit at every coefficient precision using the same retained finite diagram"), Lemma 9.1
(tex 4391–4451).

In `W8aEq35Inputs.central` (through `CentralComparisonRep`) and in `W8aStageRest`, the repair
matrices `T₀, T₁, T₂ : ℕ → Matrix … ℤ₂` are free sequences constrained only by their ultralimit
(`hC0`–`hC2`). Here they are pinned stagewise, add-only:

* **the matrix pin** (definitions): `T_s` is the constant coefficient (`t ↦ 0`) of the genuine
  stage-`s` matrices: for (3.5), of the lifted retained stage models of the ring instance
  (`riStageT0`–`riStageT2`); for the clearing, of the augmented stage family models of the
  retained source, lifted along `liftA` (`oldStageT0`–`oldStageT2`). The ultralimit conditions
  `hC0`–`hC2` are then PROVED (`riFibre_d0_eq` …, `oldFibre_d0_eq` …);
* **the comparison pin** over a named input: `StageComparisonInput Z G X c₀ c₁ c₂ c₃` carries the
  stagewise comparison maps `ιₛ : C_K ⊗ ℤ/2^s → Xₛ` of Lemma 8.8 into the genuine stage complex
  `Xₛ` at `t = 0`, and its pin says the comparison matrices `fₛ,ₙ` of the repaired data are the
  stage composites `cₙ ∘ ιₛ ∘ (j ⊗ 1)`, `cₙ` the model coordinates of the retained projection.
  For (3.5), `Xₛ` is the base change along `t ↦ 0` of the primitive stage complex `riCx P s` and
  `cₙ` the coordinates of the retained model's projection (`riStageX`, `riStageCoord0` …); for
  the clearing, `Xₛ` is the base change along augmentation and `t ↦ 0` of the source complex and
  `cₙ` the old coordinates of the adapted model's projection (`famStageX`, `famStageCoord0` …).

Restatements (data) and PROVED adapters to the old structures:

* `CentralComparisonRep3 pkg r` (definition, `Prop`) and **`CentralComparisonRep3.toRep`**
  (PROVED): `CentralComparisonRep pkg r`;
* `W8aEq35Inputs3 W` (data) and **`W8aEq35Inputs3.toW8a`** (definition): `W8aEq35Inputs W`;
* for the clearing, only the ingredients (the pinned stage matrices `oldStageT0`–`oldStageT2` of
  a retained source with their PROVED ultralimit conditions `oldFibre_d0_eq` …, and the genuine
  stage complexes and coordinates `famStageX`, `famStageCoord0` …); no restatement of the
  clearing structures is given here.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Interface

open Matrix Filter NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage ulim_constantCoeff)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock blockEquiv Rz fib0)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (KummerRepair ρQ CentralComparisonRep)
open ZInQ.Manuscript.RC.Wiring (StageRing RetainedModel)
open scoped PowerSeries.WithPiTopology

/-! ### The named stage-comparison input -/

section Generic

variable {β0 β1 β2 β3 : Type} [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3]
  {F : Type} [Field F] [NumberField F] {C : FourCx ℚ_[2] β0 β1 β2 β3} {U : Ultrafilter ℕ}
  {T0 : ℕ → Matrix β1 β0 ℤ_[2]} {T1 : ℕ → Matrix β2 β1 ℤ_[2]} {T2 : ℕ → Matrix β3 β2 ℤ_[2]}
  {S : Set (HeightOneSpectrum (𝓞 F))} {W : WeierstrassCurve F} [W.IsElliptic]
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion F S W (2 ^ n)}

/-- **The stagewise comparison maps of Lemma 8.8, and the pin of the repaired comparisons to the
stage composites** (tex 3895–3986, 5315–5335). For repaired data `Z` (a finite free model `M` of
`C_K` with `j : M → C_K` and comparison matrices `cmp s`), a set `G` of retained stages, the
genuine stage complexes `X s` over `ℤ₂/2^s` at `t = 0` and their model coordinates `cₙ s` in
degree `n` (the retained projection read in the model bases): the comparison
`ιₛ : C_K ⊗ ℤ/2^s → X s` (a chain map of complexes over `ℤ₂/2^s`; Lemma 8.8 at the stage), and,
at `U`-many retained stages, in each degree `n = 0 … 3`, for `y` in the block model of
`M ⊗ ℤ/2^s`: `cₙ s (ιₛ ((j ⊗ 1) y)) = fₛ,ₙ y`. The maps `ιₛ` are the input of the Lemma 8.8 stage
lane; `X` and `c` are fixed by the consumer (`riStageX`, `famStageX`). Kind: definition (data). -/
structure StageComparisonInput (Z : KummerRepair C U T0 T1 T2 S W hFull) (G : Set ℕ)
    (X : ∀ s, s ∈ G → GCx (Rz s))
    (c0 : ∀ s (hs : s ∈ G), (X s hs).X 0 →ₗ[Rz s] (β0 → Rz s))
    (c1 : ∀ s (hs : s ∈ G), (X s hs).X 1 →ₗ[Rz s] (β1 → Rz s))
    (c2 : ∀ s (hs : s ∈ G), (X s hs).X 2 →ₗ[Rz s] (β2 → Rz s))
    (c3 : ∀ s (hs : s ∈ G), (X s hs).X 3 →ₗ[Rz s] (β3 → Rz s)) : Type 1 where
  /-- the stage comparison `C_K ⊗ ℤ/2^s → X s` (Lemma 8.8 at the stage `s`) -/
  ι : ∀ s (hs : s ∈ G), GHom (bcCx (Rz s) (selCx (tateKummerSelData S W hFull))) (X s hs)
  /-- degree `0`: the comparison matrix is the stage composite -/
  pin0 : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
    ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 0,
      c0 s hs ((ι s hs).f 0 0 rfl ((bcHom (Rz s) Z.j).f 0 0 rfl (blockEquiv (Rz s) Z.M 0 y))) =
        ((Z.cmp s).f0.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y
  /-- degree `1` -/
  pin1 : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
    ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 1,
      c1 s hs ((ι s hs).f 1 1 rfl ((bcHom (Rz s) Z.j).f 1 1 rfl (blockEquiv (Rz s) Z.M 1 y))) =
        ((Z.cmp s).f1.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y
  /-- degree `2` -/
  pin2 : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
    ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 2,
      c2 s hs ((ι s hs).f 2 2 rfl ((bcHom (Rz s) Z.j).f 2 2 rfl (blockEquiv (Rz s) Z.M 2 y))) =
        ((Z.cmp s).f2.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y
  /-- degree `3` -/
  pin3 : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
    ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 3,
      c3 s hs ((ι s hs).f 3 3 rfl ((bcHom (Rz s) Z.j).f 3 3 rfl (blockEquiv (Rz s) Z.M 3 y))) =
        ((Z.cmp s).f3.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y

/-- **Coordinates of a base-changed basis**: `B ⊗[A] Y --1 ⊗ e--> B ⊗[A] (ι → A) ≅ (ι → B)`.
Definition. -/
def bcCoord {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {Y : Type} [AddCommGroup Y]
    [Module A Y] {ι : Type} [Fintype ι] [DecidableEq ι] (e : Y ≃ₗ[A] (ι → A)) :
    B ⊗[A] Y →ₗ[B] (ι → B) :=
  (TensorProduct.piScalarRight A B B ι).toLinearMap ∘ₗ e.toLinearMap.baseChange B

end Generic

/-! ### (3.5): the ring-instance stages -/

section Eq35

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.OneProof.MsRetarget (riFibre riClass centralQL riModel0)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.CalPoint (GlobalDivisionTowers rationalKummerClass)
open ZInQ.Manuscript.RC.Limits (ulimMat ulim)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- `t ↦ 0` from the stage ring to `ℤ₂/2^s`, as an algebra structure (`fib0`). Definition. -/
abbrev stageFibAlg (s : ℕ) : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra

/-- **The genuine stage matrices of the ring instance `r` at `t = 0`, degree `0`** (the matrix
pin; tex 4401–4406, 4444–4448, 3912–3916): the constant coefficients of the lifted retained
stage model `stageModel s` of the instance. Definition. -/
def riStageT0 (pkg : RingInstancePackage W) (r : RingInstance W) (s : ℕ) :
    Matrix (Fin ((pkg.inst r).data.a 1)) (Fin ((pkg.inst r).data.a 0)) ℤ_[2] :=
  ((pkg.inst r).data.stageModel s).d0.map PowerSeries.constantCoeff

/-- Degree `1`. Definition. -/
def riStageT1 (pkg : RingInstancePackage W) (r : RingInstance W) (s : ℕ) :
    Matrix (Fin ((pkg.inst r).data.a 2)) (Fin ((pkg.inst r).data.a 1)) ℤ_[2] :=
  ((pkg.inst r).data.stageModel s).d1.map PowerSeries.constantCoeff

/-- Degree `2`. Definition. -/
def riStageT2 (pkg : RingInstancePackage W) (r : RingInstance W) (s : ℕ) :
    Matrix (Fin ((pkg.inst r).data.a 3)) (Fin ((pkg.inst r).data.a 2)) ℤ_[2] :=
  ((pkg.inst r).data.stageModel s).d2.map PowerSeries.constantCoeff

/-- **The central fibre of the ring instance is the ultralimit of the pinned stage matrices,
degree `0`** (tex 4444–4448, then `t ↦ 0`). PROVED. -/
theorem riFibre_d0_eq (pkg : RingInstancePackage W) (r : RingInstance W) :
    (riFibre pkg r).d0 = (ulimMat (pkg.inst r).data.U (riStageT0 pkg r)).map ρQ := by
  refine Matrix.ext fun a b => ?_
  change centralQL (ulim (pkg.inst r).data.U fun s => ((pkg.inst r).data.stageModel s).d0 a b) =
    ρQ (ulim (pkg.inst r).data.U fun s =>
      PowerSeries.constantCoeff (((pkg.inst r).data.stageModel s).d0 a b))
  rw [ulim_constantCoeff]
  rfl

/-- Degree `1`. PROVED. -/
theorem riFibre_d1_eq (pkg : RingInstancePackage W) (r : RingInstance W) :
    (riFibre pkg r).d1 = (ulimMat (pkg.inst r).data.U (riStageT1 pkg r)).map ρQ := by
  refine Matrix.ext fun a b => ?_
  change centralQL (ulim (pkg.inst r).data.U fun s => ((pkg.inst r).data.stageModel s).d1 a b) =
    ρQ (ulim (pkg.inst r).data.U fun s =>
      PowerSeries.constantCoeff (((pkg.inst r).data.stageModel s).d1 a b))
  rw [ulim_constantCoeff]
  rfl

/-- Degree `2`. PROVED. -/
theorem riFibre_d2_eq (pkg : RingInstancePackage W) (r : RingInstance W) :
    (riFibre pkg r).d2 = (ulimMat (pkg.inst r).data.U (riStageT2 pkg r)).map ρQ := by
  refine Matrix.ext fun a b => ?_
  change centralQL (ulim (pkg.inst r).data.U fun s => ((pkg.inst r).data.stageModel s).d2 a b) =
    ρQ (ulim (pkg.inst r).data.U fun s =>
      PowerSeries.constantCoeff (((pkg.inst r).data.stageModel s).d2 a b))
  rw [ulim_constantCoeff]
  rfl

/-- **The genuine stage complex of the ring instance at `t = 0`** (tex 3912–3916, 4391–4399): the
base change along `t ↦ 0` (`fib0`) of the primitive stage complex `riCx P s`. Definition. -/
def riStageX (pkg : RingInstancePackage W) (r : RingInstance W) (s : ℕ)
    (_ : s ∈ (pkg.inst r).data.G) : GCx (Rz s) :=
  letI := stageFibAlg s
  letI := (pkg.inst r).data.dec s
  bcCx (Rz s) (riCx (pkg.inst r).data.P s)

/-- **The model coordinates of the retained projection at `t = 0`, degree `0`**: the base change
of the retained model's projection `p`, read in the base change of its basis. Definition. -/
def riStageCoord0 (pkg : RingInstancePackage W) (r : RingInstance W) (s : ℕ)
    (hs : s ∈ (pkg.inst r).data.G) :
    (riStageX pkg r s hs).X 0 →ₗ[Rz s] (Fin ((pkg.inst r).data.a 0) → Rz s) :=
  letI := stageFibAlg s
  letI := (pkg.inst r).data.dec s
  bcCoord ((pkg.inst r).data.RM s hs).b.e0 ∘ₗ
    (bcHom (Rz s) ((pkg.inst r).data.RM s hs).R.p).f 0 0 rfl

/-- Degree `1`. Definition. -/
def riStageCoord1 (pkg : RingInstancePackage W) (r : RingInstance W) (s : ℕ)
    (hs : s ∈ (pkg.inst r).data.G) :
    (riStageX pkg r s hs).X 1 →ₗ[Rz s] (Fin ((pkg.inst r).data.a 1) → Rz s) :=
  letI := stageFibAlg s
  letI := (pkg.inst r).data.dec s
  bcCoord ((pkg.inst r).data.RM s hs).b.e1 ∘ₗ
    (bcHom (Rz s) ((pkg.inst r).data.RM s hs).R.p).f 1 1 rfl

/-- Degree `2`. Definition. -/
def riStageCoord2 (pkg : RingInstancePackage W) (r : RingInstance W) (s : ℕ)
    (hs : s ∈ (pkg.inst r).data.G) :
    (riStageX pkg r s hs).X 2 →ₗ[Rz s] (Fin ((pkg.inst r).data.a 2) → Rz s) :=
  letI := stageFibAlg s
  letI := (pkg.inst r).data.dec s
  bcCoord ((pkg.inst r).data.RM s hs).b.e2 ∘ₗ
    (bcHom (Rz s) ((pkg.inst r).data.RM s hs).R.p).f 2 2 rfl

/-- Degree `3`. Definition. -/
def riStageCoord3 (pkg : RingInstancePackage W) (r : RingInstance W) (s : ℕ)
    (hs : s ∈ (pkg.inst r).data.G) :
    (riStageX pkg r s hs).X 3 →ₗ[Rz s] (Fin ((pkg.inst r).data.a 3) → Rz s) :=
  letI := stageFibAlg s
  letI := (pkg.inst r).data.dec s
  bcCoord ((pkg.inst r).data.RM s hs).b.e3 ∘ₗ
    (bcHom (Rz s) ((pkg.inst r).data.RM s hs).R.p).f 3 3 rfl

/-- **Lemma 8.8 at the ring instance `r` on the repaired route, with stage pins** (tex 3895–3986,
5315–5335): as `CentralComparisonRep pkg r`, with the ultrafilter the instance's own, the stage
matrices the genuine ones (`riStageT0`–`riStageT2`; their ultralimit conditions are PROVED), and the
comparison matrices of the repaired data pinned to the stage composites through a
`StageComparisonInput` over the genuine stage complexes `riStageX` and the retained coordinates
`riStageCoord0`–`riStageCoord3`. Kind: definition. -/
def CentralComparisonRep3 (pkg : RingInstancePackage W) (r : RingInstance W) : Prop :=
  ∃ (E' : WeierstrassCurve (pkg.inst r).data.P.K) (_ : E'.IsElliptic)
    (_ : DecidableEq (pkg.inst r).data.P.K)
    (S : Set (HeightOneSpectrum (𝓞 (pkg.inst r).data.P.K)))
    (hFull : ∀ n : ℕ, FullTorsion (pkg.inst r).data.P.K S E' (2 ^ n))
    (hdiv : GlobalDivisionTowers S E')
    (Z : KummerRepair (riFibre pkg r) (pkg.inst r).data.U (riStageT0 pkg r) (riStageT1 pkg r)
      (riStageT2 pkg r) S E' hFull)
    (_ : Nonempty (StageComparisonInput Z (pkg.inst r).data.G (riStageX pkg r)
      (riStageCoord0 pkg r) (riStageCoord1 pkg r) (riStageCoord2 pkg r) (riStageCoord3 pkg r)))
    (Pt : E'.toAffine.Point) (m : ℚ_[2]),
    E' = (ZInQ.Manuscript.RC.Etw ℓ r.h).baseChange (pkg.inst r).data.P.K ∧
      (Z.toRealization (pkg.inst r).data.hU (riFibre_d0_eq pkg r) (riFibre_d1_eq pkg r)
        (riFibre_d2_eq pkg r)).e1 (m • rationalKummerClass S E' hFull hdiv Pt) = riClass pkg r

/-- **It gives `CentralComparisonRep pkg r`** (the ultrafilter, the stage matrices and the
ultralimit conditions supplied; the comparison pin forgotten). Kind: PROVED. -/
theorem CentralComparisonRep3.toRep {pkg : RingInstancePackage W} {r : RingInstance W}
    (h : CentralComparisonRep3 pkg r) : CentralComparisonRep pkg r := by
  obtain ⟨E', hE', hD, S, hFull, hdiv, Z, -, Pt, m, hE, hcls⟩ := h
  refine ⟨E', hE', hD, S, hFull, hdiv, _, (pkg.inst r).data.hU, _, _, _, Z, riFibre_d0_eq pkg r,
    riFibre_d1_eq pkg r, riFibre_d2_eq pkg r, Pt, m, hE, ?_⟩
  convert hcls using 0

open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedPackage) in
/-- **The (3.5) inputs with stage-pinned repair data** (tex 2441–2446, 3895–3986, 4391–4451): as
`W8aEq35Inputs`, with `central` the stage-pinned `CentralComparisonRep3`. Kind: definition
(data). -/
structure W8aEq35Inputs3 (W : WData ℓ) : Type 1 where
  pr : RIPrints
  ret : RetainedPackage W pr
  central : ∀ r, CentralComparisonRep3 ret.toPackage r
  cal : ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ r, Nonempty (MsEq35.CalibrationAtPackage ret.toPackage vL G₀ r)
  hreg : ∀ r : Eq35Leaf.RingInstance W, RegularityInputsILP ℓ r.h r.k (ret.toPackage.uprim r)
  hout : ∀ A, MsEq35.OuterPinnedNoGen ret.toPackage A

/-- **`W8aEq35Inputs W` from the stage-pinned inputs.** Kind: definition. -/
def W8aEq35Inputs3.toW8a (I : W8aEq35Inputs3 W) : ZInQ.Contrib.OneProof.Ms2Final.W8aEq35Inputs W where
  pr := I.pr
  ret := I.ret
  central := fun r => (I.central r).toRep
  cal := I.cal
  hreg := I.hreg
  hout := I.hout

end Eq35

/-! ### The clearing: the stages of the augmented old complex -/

section Clearing

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (FullPreComplex FullCore augR)
open ZInQ.Manuscript.RC.Determinant (SignGroup aug)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA ulimA liftA aug_ulimGA ulimA_apply)
open ZInQ.Contrib.OneProof.MsFamilySelmer (FamModels)
open ZInQ.Contrib.OneProof.MsRetarget (oldFibre centralQ)
open ZInQ.Contrib.OneProof.Ms2Retained (RetainedFamilySource)
open ZInQ.Manuscript.RC.Limits (ulimMat ulim)

variable {b : ℕ}

/-- **The `t = 0` value of a stage entry of a family model, lifted to `ℤ₂`** (tex 4444–4448, then
augmentation and `t ↦ 0`): the constant coefficient of the chosen lift `liftA s` of the
augmentation. Its class modulo `2^s` does not depend on the lift. Definition. -/
def stageEntry0 (s : ℕ) (a : MonoidAlgebra (ZInQ.Manuscript.RC.Limits.StageA s) (SignGroup b)) :
    ℤ_[2] :=
  PowerSeries.constantCoeff (liftA s (aug a))

/-- **The genuine stage matrices of the augmented old complex at `t = 0`, degree `0`** (the matrix
pin; tex 5251–5313, 5315–5335, 4401–4451): for a model `C` pinned to the inner limit of stage
family models `Mst`, the entries of `c⁰` of the stage-`s` family model, augmented, at `t = 0`.
Definition. -/
def oldStageT0 (Mst : FamModels b) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (C : FullPreComplex (MonoidAlgebra ZInQ.Manuscript.RC.Determinant.Lam (SignGroup b)))
    (hC : C = Mst.limit (ulimGA U hU)) (s : ℕ) :
    Matrix (Fin C.m0 ⊕ Unit ⊕ Fin C.m1) (Fin C.m0) ℤ_[2] := by
  subst hC
  exact (Mst.c0 s).map (stageEntry0 s)

/-- Degree `1` (the block `P` of `d¹`). Definition. -/
def oldStageT1 (Mst : FamModels b) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (C : FullPreComplex (MonoidAlgebra ZInQ.Manuscript.RC.Determinant.Lam (SignGroup b)))
    (hC : C = Mst.limit (ulimGA U hU)) (s : ℕ) :
    Matrix (Fin C.m1 ⊕ Unit ⊕ Fin C.m2) (Fin C.m0 ⊕ Unit ⊕ Fin C.m1) ℤ_[2] := by
  subst hC
  exact (Mst.P s).map (stageEntry0 s)

/-- Degree `2` (the block `U` of `d²`). Definition. -/
def oldStageT2 (Mst : FamModels b) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (C : FullPreComplex (MonoidAlgebra ZInQ.Manuscript.RC.Determinant.Lam (SignGroup b)))
    (hC : C = Mst.limit (ulimGA U hU)) (s : ℕ) :
    Matrix (Fin C.m2) (Fin C.m1 ⊕ Unit ⊕ Fin C.m2) ℤ_[2] := by
  subst hC
  exact (Mst.U s).map (stageEntry0 s)

/-- The augmentation at `t = 0` of a stage limit over `Λ[G]` is the ultralimit of the lifted
`t = 0` stage entries. Kind: PROVED. -/
theorem centralQ_aug_ulimGA (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (x : ∀ i, MonoidAlgebra (ZInQ.Manuscript.RC.Limits.StageA i) (SignGroup b)) :
    centralQ (augR b (ulimGA U hU x)) = ρQ (ulim U fun i => stageEntry0 i (x i)) := by
  change ((PowerSeries.constantCoeff (aug (ulimGA U hU x)) : ℤ_[2]) : ℚ_[2]) = _
  rw [aug_ulimGA, ulimA_apply, ← ulim_constantCoeff]
  rfl

/-- **The central fibre of the augmented old complex is the ultralimit of the pinned stage
matrices, degree `0`** (tex 5251–5313, 4444–4448). PROVED. -/
theorem oldFibre_d0_eq {Qn : Type} [Fintype Qn] [DecidableEq Qn] {dK hK cE tK : ℕ}
    (core : FullCore Qn b dK hK cE tK) (Mst : FamModels b) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (hC : core.C = Mst.limit (ulimGA U hU)) :
    (oldFibre core).d0 = (ulimMat U (oldStageT0 Mst U hU core.C hC)).map ρQ := by
  change (core.C.c0.map (augR b)).map centralQ = _
  generalize core.C = C at hC ⊢
  subst hC
  exact Matrix.ext fun a c => centralQ_aug_ulimGA U hU fun i => Mst.c0 i a c

/-- Degree `1`. PROVED. -/
theorem oldFibre_d1_eq {Qn : Type} [Fintype Qn] [DecidableEq Qn] {dK hK cE tK : ℕ}
    (core : FullCore Qn b dK hK cE tK) (Mst : FamModels b) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (hC : core.C = Mst.limit (ulimGA U hU)) :
    (oldFibre core).d1 = (ulimMat U (oldStageT1 Mst U hU core.C hC)).map ρQ := by
  change (core.C.P.map (augR b)).map centralQ = _
  generalize core.C = C at hC ⊢
  subst hC
  exact Matrix.ext fun a c => centralQ_aug_ulimGA U hU fun i => Mst.P i a c

/-- Degree `2`. PROVED. -/
theorem oldFibre_d2_eq {Qn : Type} [Fintype Qn] [DecidableEq Qn] {dK hK cE tK : ℕ}
    (core : FullCore Qn b dK hK cE tK) (Mst : FamModels b) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (hC : core.C = Mst.limit (ulimGA U hU)) :
    (oldFibre core).d2 = (ulimMat U (oldStageT2 Mst U hU core.C hC)).map ρQ := by
  change (core.C.U.map (augR b)).map centralQ = _
  generalize core.C = C at hC ⊢
  subst hC
  exact Matrix.ext fun a c => centralQ_aug_ulimGA U hU fun i => Mst.U i a c

/-- The augmentation followed by `t ↦ 0`, `(StageRing s)[G] → ℤ₂/2^s`, as an algebra structure.
Definition. -/
abbrev famFibAlg (s b : ℕ) :
    Algebra (ZInQ.Manuscript.RC.MsFamilySelmer.FamRing s b) (Rz s) :=
  ((fib0 s).comp (aug (O := StageRing s) (G := SignGroup b)).toRingHom).toAlgebra

/-- **The genuine stage complex of a retained family source at `t = 0`** (tex 5251–5313,
5315–5335): the base change of the stage complex `X s` along augmentation and `t ↦ 0`.
Definition. -/
def famStageX {N : Type} [Fintype N] [DecidableEq N] (src : RetainedFamilySource b N) (s : ℕ)
    (_ : s ∈ src.G) : GCx (Rz s) :=
  letI := famFibAlg s b
  bcCx (Rz s) (src.X s)

/-- **The old model coordinates of the adapted model's projection at `t = 0`, degree `0`.**
Definition. -/
def famStageCoord0 {N : Type} [Fintype N] [DecidableEq N] (src : RetainedFamilySource b N)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (C : FullPreComplex (MonoidAlgebra ZInQ.Manuscript.RC.Determinant.Lam (SignGroup b)))
    (hC : C = src.models.limit (ulimGA U hU)) (s : ℕ) (hs : s ∈ src.G) :
    (famStageX src s hs).X 0 →ₗ[Rz s] (Fin C.m0 → Rz s) := by
  subst hC
  exact (letI := famFibAlg s b
    bcCoord (src.RM s hs).b.e0 ∘ₗ (bcHom (Rz s) (src.RM s hs).R.p).f 0 0 rfl)

/-- Degree `1`: the old coordinates (`Sum.inl`) of the full-condition basis. Definition. -/
def famStageCoord1 {N : Type} [Fintype N] [DecidableEq N] (src : RetainedFamilySource b N)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (C : FullPreComplex (MonoidAlgebra ZInQ.Manuscript.RC.Determinant.Lam (SignGroup b)))
    (hC : C = src.models.limit (ulimGA U hU)) (s : ℕ) (hs : s ∈ src.G) :
    (famStageX src s hs).X 1 →ₗ[Rz s] (Fin C.m0 ⊕ Unit ⊕ Fin C.m1 → Rz s) := by
  subst hC
  exact (letI := famFibAlg s b
    LinearMap.funLeft (Rz s) (Rz s) Sum.inl ∘ₗ
      bcCoord (src.RM s hs).b.e1 ∘ₗ (bcHom (Rz s) (src.RM s hs).R.p).f 1 1 rfl)

/-- Degree `2`: the old coordinates (`Sum.inl`). Definition. -/
def famStageCoord2 {N : Type} [Fintype N] [DecidableEq N] (src : RetainedFamilySource b N)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (C : FullPreComplex (MonoidAlgebra ZInQ.Manuscript.RC.Determinant.Lam (SignGroup b)))
    (hC : C = src.models.limit (ulimGA U hU)) (s : ℕ) (hs : s ∈ src.G) :
    (famStageX src s hs).X 2 →ₗ[Rz s] (Fin C.m1 ⊕ Unit ⊕ Fin C.m2 → Rz s) := by
  subst hC
  exact (letI := famFibAlg s b
    LinearMap.funLeft (Rz s) (Rz s) Sum.inl ∘ₗ
      bcCoord (src.RM s hs).b.e2 ∘ₗ (bcHom (Rz s) (src.RM s hs).R.p).f 2 2 rfl)

/-- Degree `3`. Definition. -/
def famStageCoord3 {N : Type} [Fintype N] [DecidableEq N] (src : RetainedFamilySource b N)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (C : FullPreComplex (MonoidAlgebra ZInQ.Manuscript.RC.Determinant.Lam (SignGroup b)))
    (hC : C = src.models.limit (ulimGA U hU)) (s : ℕ) (hs : s ∈ src.G) :
    (famStageX src s hs).X 3 →ₗ[Rz s] (Fin C.m2 → Rz s) := by
  subst hC
  exact (letI := famFibAlg s b
    bcCoord (src.RM s hs).b.e3 ∘ₗ (bcHom (Rz s) (src.RM s hs).R.p).f 3 3 rfl)

end Clearing

end ZInQ.Contrib.OneProof.Ms3Interface
