import ZInQKernel.Contrib.OneProof.Ms3StageMaps.StagePin

/-!
# Q2′: repaired central-fibre data for stage complexes with retained models

Manuscript `diophantine_zq.tex`, Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986: the
comparison `i : K₀ → R₀` at the fibre `t = 0` of each stage), (5.7c) (tex 5315–5353) and Lemma 9.1
(`ex:limits-inner-limit`, tex 4391–4451).

The tree reduces the field `central` of a base-zero core (`CentralKummerDims C K₀`) to repaired
data (`Ms2CentralFibre.KummerRepair`). That data is a finite free model of the integral compact
Kummer complex `C_K`, plus retained stagewise comparisons modulo `2^s` with the `t = 0` stage
matrices. The ultralimit and the passage to `ℚ₂` are proved there (`KummerRepair.toRealization`).
`Ms3StageMaps.StagePin` builds the repaired data for the base-zero package from two stage inputs.
This file does the same for **any** sequence of stage complexes `X s` over `StageRing s` with
retained models `st s : CMState m0 m1 m2 (X s) 0`. It also adds the rational dimensions of `K₀`,
read off the cohomology shape of `C_K`.

* `finrank_extendScalars_padic`, `finrank_rationalKummer`, `rationalKummer_dims` (PROVED): the
  `ℚ₂`-dimensions of `Hⁿ(K₀)`, `K₀ = rationalKummerComplex S W hFull`, are the `ℤ₂`-ranks of
  `Hⁿ(C_K)`; with the shape of `C_K` they are `(0, 1, 1, 0)`;
* `centralKummerDims_ofIso`, `kummerPerfect_ofIso`, `rationalKummerIsoOf`,
  `kummerPerfect_of_genuine`, `kummerPerfect_of_genuine_iso` (PROVED / definition): transport
  along isomorphisms of `K₀` and of `C_K`, and `KummerPerfect` for the central twist of a genuine
  Kummer datum (or a complex isomorphic to it) from its finiteness and shape;
* `StageMaps` (definition, the input): the stage comparisons
  `ιₛ : C_K ⊗ ℤ₂/2^s → (fibre t = 0 of X s)`;
* `compAt`, `compMat0`–`compMat3`, `cmpWith` (definitions): the genuine composite
  `p ∘ ιₛ ∘ (j ⊗ 1)` through the retract of the fibre `t = 0` of `st s`, its matrices, and their
  integral lifts;
* `StageInverse` (definition, the input): a `λₛ`-homotopy inverse modulo `2^s` with `λₛ ∣ 2^B`;
* **`repair_of_stage`** (definition): `KummerRepair C U T₀ T₁ T₂ S W hFull`;
* **`centralKummerDims_of_stage`** (PROVED): `CentralKummerDims C K₀` for a central fibre `C`
  whose differentials are the images over `ℚ₂` of the ultralimits of `T₀, T₁, T₂`;
* **`centralKummerDims_of_stage_iso`** (PROVED): the same for `K₀₁ = C_K₁ ⊗ ℚ₂` given an
  isomorphism `C_K₁ ≅ C_K` (for the no-chain slots, `C_K₁` is the central twist over
  `QuadraticField kfin` and `C_K` its transport to the field of the stage complexes).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open CategoryTheory Matrix Filter NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Manuscript.RC.Limits (ulim ulimMat)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC.Wiring (StageRing CMState shapeBlock cD1 cD2)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData rationalKummerComplex
  compactKummerComplex rationalKummerHomologyIso)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock blockEquiv Rz fib0 CMState.fibre0)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CmpMats KummerRepair ρQ)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect kummerModel kummerModelHom
  kummerModelHom_quasiIso liftMat MA0 MA1 MA2 MA3 ulim_ne_zero_of_dvd)
open ZInQ.Contrib.OneProof.MsLemma88 (CentralRealization centralKummerDims_of_realization)
open ZInQ.Contrib.OneProof.GenuineSelmerB (CentralKummerDims)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)

/-! ### Rational dimensions of `K₀` -/

section Dims

/-- The rank of `ℚ₂ ⊗ M` over `ℚ₂` is the rank of `M` over `ℤ₂`. PROVED. -/
theorem finrank_tensor_padic (M : Type) [AddCommGroup M] [Module ℤ_[2] M] :
    Module.finrank ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] M) = Module.finrank ℤ_[2] M := by
  rw [IsFractionRing.finrank_right_eq ℤ_[2] ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] M)]
  exact IsLocalizedModule.finrank_eq (nonZeroDivisors ℤ_[2]) (TensorProduct.mk ℤ_[2] ℚ_[2] M 1)
    le_rfl

/-- **Extension of scalars along `ℤ₂ → ℚ₂` preserves the rank.** PROVED. -/
theorem finrank_extendScalars_padic (M : ModuleCat.{0} ℤ_[2]) :
    Module.finrank ℚ_[2] ((ModuleCat.extendScalars PadicInt.Coe.ringHom).obj M) =
      Module.finrank ℤ_[2] M := by
  have e : ((ModuleCat.extendScalars PadicInt.Coe.ringHom).obj M) ≃ₗ[ℚ_[2]]
      (ℚ_[2] ⊗[ℤ_[2]] M) := LinearEquiv.refl _ _
  rw [e.finrank_eq]
  exact finrank_tensor_padic M

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic]
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}

/-- **The `ℚ₂`-dimension of `Hⁿ(K₀)` is the `ℤ₂`-rank of `Hⁿ(C_K)`** (`K₀ = C_K ⊗ ℚ₂`, a
flat base change). PROVED. -/
theorem finrank_rationalKummer (n : ℤ) :
    Module.finrank ℚ_[2] ((rationalKummerComplex S W hFull).homology n) =
      Module.finrank ℤ_[2] ((compactKummerComplex S W hFull).homology n) := by
  rw [(rationalKummerHomologyIso S W hFull n).toLinearEquiv.finrank_eq]
  exact finrank_extendScalars_padic _

/-- **The dimensions `(0, 1, 1, 0)` of `Hⁿ(K₀)`**, from the cohomology shape of `C_K`. PROVED. -/
theorem rationalKummer_dims (hP : KummerPerfect S W hFull) :
    Module.finrank ℚ_[2] ((rationalKummerComplex S W hFull).homology 0) = 0 ∧
      Module.finrank ℚ_[2] ((rationalKummerComplex S W hFull).homology 1) = 1 ∧
      Module.finrank ℚ_[2] ((rationalKummerComplex S W hFull).homology 2) = 1 ∧
      Module.finrank ℚ_[2] ((rationalKummerComplex S W hFull).homology 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [finrank_rationalKummer]
    have := hP.shape.outside 0 (Or.inl (by norm_num))
    exact Module.finrank_zero_of_subsingleton
  · rw [finrank_rationalKummer]
    exact hP.shape.rank_one
  · rw [finrank_rationalKummer]
    exact hP.shape.rank_two
  · rw [finrank_rationalKummer]
    exact hP.shape.rank_three

/-- **`CentralKummerDims` is invariant under isomorphisms of `K₀`.** PROVED. -/
theorem centralKummerDims_ofIso {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
    {C : FourCx ℚ_[2] ι0 ι1 ι2 ι3} {K₀ K₁ : CochainComplex (ModuleCat.{0} ℚ_[2]) ℤ}
    (h : CentralKummerDims C K₀) (e : K₀ ≅ K₁) : CentralKummerDims C K₁ := by
  have hi : ∀ n : ℤ, K₀.homology n ≃ₗ[ℚ_[2]] K₁.homology n := fun n =>
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ_[2]) (ComplexShape.up ℤ) n).mapIso
      e).toLinearEquiv
  obtain ⟨e0⟩ := h.qi0
  obtain ⟨e1⟩ := h.qi1
  obtain ⟨e2⟩ := h.qi2
  obtain ⟨e3⟩ := h.qi3
  exact ⟨(hi 0).symm.finrank_eq.trans h.dim0, (hi 1).symm.finrank_eq.trans h.dim1,
    (hi 2).symm.finrank_eq.trans h.dim2, (hi 3).symm.finrank_eq.trans h.dim3,
    ⟨(hi 0).symm.trans e0⟩, ⟨(hi 1).symm.trans e1⟩, ⟨(hi 2).symm.trans e2⟩,
    ⟨(hi 3).symm.trans e3⟩⟩

/-- **`KummerPerfect` transports along an isomorphism of compact Kummer complexes.** PROVED. -/
theorem kummerPerfect_ofIso {K' : Type} [Field K'] [NumberField K']
    {S' : Set (HeightOneSpectrum (𝓞 K'))} {W' : WeierstrassCurve K'} [W'.IsElliptic]
    {hFull' : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K' S' W' (2 ^ n)}
    (hP : KummerPerfect S W hFull)
    (e : compactKummerComplex S W hFull ≅ compactKummerComplex S' W' hFull') :
    KummerPerfect S' W' hFull' := by
  have hi : ∀ n : ℤ, (compactKummerComplex S W hFull).homology n ≃ₗ[ℤ_[2]]
      (compactKummerComplex S' W' hFull').homology n := fun n =>
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ_[2]) (ComplexShape.up ℤ) n).mapIso
      e).toLinearEquiv
  refine ⟨fun n => (hP.finite n).equiv (hi n), ⟨fun n hn => ?_, ?_, ?_, ?_⟩⟩
  · have := hP.shape.outside n hn
    exact (hi n).symm.toEquiv.subsingleton
  · exact (hi 1).symm.finrank_eq.trans hP.shape.rank_one
  · exact (hi 2).symm.finrank_eq.trans hP.shape.rank_two
  · exact (hi 3).symm.finrank_eq.trans hP.shape.rank_three

/-- **`K₀` along an isomorphism of compact Kummer complexes**: extension of scalars to `ℚ₂` of an
isomorphism `C_K ≅ C_K'` is an isomorphism `K₀ ≅ K₀'`. Definition. -/
def rationalKummerIsoOf {K' : Type} [Field K'] [NumberField K']
    {S' : Set (HeightOneSpectrum (𝓞 K'))} {W' : WeierstrassCurve K'} [W'.IsElliptic]
    {hFull' : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K' S' W' (2 ^ n)}
    (e : compactKummerComplex S W hFull ≅ compactKummerComplex S' W' hFull') :
    rationalKummerComplex S W hFull ≅ rationalKummerComplex S' W' hFull' :=
  ((ModuleCat.extendScalars PadicInt.Coe.ringHom).mapHomologicalComplex
    (ComplexShape.up ℤ)).mapIso e

end Dims

open ZInQ.Contrib.RC53Assist.CalibrationIntegral (compactCentralComplex centralCurve
  centralFullTorsion) in
/-- **`KummerPerfect` for the central twist of a genuine Kummer datum**, from the finiteness of
its integral cohomology (`hfinite_of_genuine`) and its cohomology shape. PROVED. -/
theorem kummerPerfect_of_genuine {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ}
    {hZ : ℤ} (B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps)
    (G : ZInQ.Contrib.RC53Assist.Calibration.GenuineKummerData K E₀ hZ)
    (hsh : CalibrationCohomologyShape (compactCentralComplex G)) :
    KummerPerfect G.S (centralCurve G) (centralFullTorsion G) :=
  ⟨ZInQ.Manuscript.RC.CalibrationLeaf.hfinite_of_genuine B G, hsh⟩

open ZInQ.Contrib.RC53Assist.CalibrationIntegral (compactCentralComplex) in
/-- **`KummerPerfect` for a compact Kummer complex isomorphic to the central one** (for the
no-chain slots: the central twist transported to the field `C.K`). PROVED. -/
theorem kummerPerfect_of_genuine_iso {K : Type} [Field K] [NumberField K]
    {E₀ : WeierstrassCurve ℚ} {hZ : ℤ} (B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps)
    (G : ZInQ.Contrib.RC53Assist.Calibration.GenuineKummerData K E₀ hZ)
    (hsh : CalibrationCohomologyShape (compactCentralComplex G)) {K' : Type} [Field K']
    [NumberField K'] {S' : Set (HeightOneSpectrum (𝓞 K'))} {W' : WeierstrassCurve K'}
    [W'.IsElliptic] {hFull' : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K' S' W' (2 ^ n)}
    (e : compactCentralComplex G ≅ compactKummerComplex S' W' hFull') :
    KummerPerfect S' W' hFull' :=
  kummerPerfect_ofIso (kummerPerfect_of_genuine B G hsh) e

/-! ### Stage comparisons for stage complexes with retained models -/

section Stage

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic]
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}
  {m0 m1 m2 : ℕ} {X : ∀ s : ℕ, GCx (StageRing s)}

variable (S W hFull X) in
/-- **The stage comparisons of Lemma 8.8** (M: tex 3951–3968, 5315–5335): at each retained stage
`s ∈ G`, a chain map `ιₛ : C_K ⊗ ℤ₂/2^s → (fibre t = 0 of X s)` over `ℤ₂/2^s`. For the stage
Selmer complexes it is inflation to the stage support, the change of the local condition at the
places of the moving prime, and the unchanged old conditions (tex 3933–3938, 5315–5324).
Definition (the input). -/
structure StageMaps (G : Set ℕ) where
  /-- the stage comparison -/
  ι : ∀ s, s ∈ G → GHom (bcCx (Rz s) (selCx (tateKummerSelData S W hFull)))
    (ZInQ.Contrib.OneProof.MsHeegnerStages.GCx.baseChange (fib0 s) (X s))

variable {G : Set ℕ} (st : ∀ s : ℕ, s ∈ G → CMState m0 m1 m2 (X s) 0)
  (I : StageMaps S W hFull X G)

/-- **The genuine composite** `p ∘ ιₛ ∘ (j ⊗ 1)` on the block model of `M ⊗ ℤ/2^s`, in degree `n`:
`j`, the stage comparison `ιₛ`, and the projection `p` of the retract of the fibre `t = 0` of the
retained model `st s`. Definition. -/
def compAt (M : BlockComplex ℤ_[2]) (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (s : ℕ) (hs : s ∈ G) (n : ℤ) :
    (bcBlock (algebraMap ℤ_[2] (Rz s)) M).toGCx.X n →ₗ[Rz s]
      (shapeBlock m0 m1 m2 0 (CMState.fibre0 (st s hs)).d0 (CMState.fibre0 (st s hs)).d1
        (CMState.fibre0 (st s hs)).d2 (CMState.fibre0 (st s hs)).h10
        (CMState.fibre0 (st s hs)).h21).toGCx.X n :=
  ((CMState.fibre0 (st s hs)).R.p.f n n rfl).comp (((I.ι s hs).f n n rfl).comp
    (((bcHom (Rz s) j).f n n rfl).comp (blockEquiv (Rz s) M n).toLinearMap))

/-- The matrix of the genuine composite in degree `0`. Definition. -/
def compMat0 (M : BlockComplex ℤ_[2]) (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (s : ℕ) (hs : s ∈ G) : Matrix (Fin m0) (MA0 M) (Rz s) :=
  LinearMap.toMatrix' (compAt st I M j s hs 0 : (MA0 M → Rz s) →ₗ[Rz s] (Fin m0 → Rz s))

/-- The matrix of the genuine composite in degree `1`. Definition. -/
def compMat1 (M : BlockComplex ℤ_[2]) (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (s : ℕ) (hs : s ∈ G) : Matrix (cD1 m0 m1 0) (MA1 M) (Rz s) :=
  LinearMap.toMatrix' (compAt st I M j s hs 1 :
    (MA1 M → Rz s) →ₗ[Rz s] (cD1 m0 m1 0 → Rz s))

/-- The matrix of the genuine composite in degree `2`. Definition. -/
def compMat2 (M : BlockComplex ℤ_[2]) (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (s : ℕ) (hs : s ∈ G) : Matrix (cD2 m1 m2 0) (MA2 M) (Rz s) :=
  LinearMap.toMatrix' (compAt st I M j s hs 2 :
    (MA2 M → Rz s) →ₗ[Rz s] (cD2 m1 m2 0 → Rz s))

/-- The matrix of the genuine composite in degree `3`. Definition. -/
def compMat3 (M : BlockComplex ℤ_[2]) (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (s : ℕ) (hs : s ∈ G) : Matrix (Fin m2) (MA3 M) (Rz s) :=
  LinearMap.toMatrix' (compAt st I M j s hs 3 : (MA3 M → Rz s) →ₗ[Rz s] (Fin m2 → Rz s))

variable (hP : KummerPerfect S W hFull)

/-- The comparison at a retained stage: `fₛ` the integral lifts of the matrices of the genuine
composite, and given `g`, `h`, `k`, `λ`. Definition. -/
def cmpWith (s : ℕ) (hs : s ∈ G)
    (g0 : Matrix (MA0 (kummerModel hP)) (Fin m0) ℤ_[2])
    (g1 : Matrix (MA1 (kummerModel hP)) (cD1 m0 m1 0) ℤ_[2])
    (g2 : Matrix (MA2 (kummerModel hP)) (cD2 m1 m2 0) ℤ_[2])
    (g3 : Matrix (MA3 (kummerModel hP)) (Fin m2) ℤ_[2])
    (h1 : Matrix (MA0 (kummerModel hP)) (MA1 (kummerModel hP)) ℤ_[2])
    (h2 : Matrix (MA1 (kummerModel hP)) (MA2 (kummerModel hP)) ℤ_[2])
    (h3 : Matrix (MA2 (kummerModel hP)) (MA3 (kummerModel hP)) ℤ_[2])
    (k1 : Matrix (Fin m0) (cD1 m0 m1 0) ℤ_[2]) (k2 : Matrix (cD1 m0 m1 0) (cD2 m1 m2 0) ℤ_[2])
    (k3 : Matrix (cD2 m1 m2 0) (Fin m2) ℤ_[2]) (lam : ℤ_[2]) :
    CmpMats (MA0 (kummerModel hP)) (MA1 (kummerModel hP)) (MA2 (kummerModel hP))
      (MA3 (kummerModel hP)) (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2) where
  f0 := liftMat s (compMat0 st I (kummerModel hP) (kummerModelHom hP) s hs)
  f1 := liftMat s (compMat1 st I (kummerModel hP) (kummerModelHom hP) s hs)
  f2 := liftMat s (compMat2 st I (kummerModel hP) (kummerModelHom hP) s hs)
  f3 := liftMat s (compMat3 st I (kummerModel hP) (kummerModelHom hP) s hs)
  g0 := g0
  g1 := g1
  g2 := g2
  g3 := g3
  h1 := h1
  h2 := h2
  h3 := h3
  k1 := k1
  k2 := k2
  k3 := k3
  lam := lam

variable (T0 : ℕ → Matrix (cD1 m0 m1 0) (Fin m0) ℤ_[2])
  (T1 : ℕ → Matrix (cD2 m1 m2 0) (cD1 m0 m1 0) ℤ_[2])
  (T2 : ℕ → Matrix (Fin m2) (cD2 m1 m2 0) ℤ_[2]) (U : Ultrafilter ℕ)

/-- **The `λₛ`-homotopy inverse of the genuine composite modulo `2^s`** (M: tex 5315–5353): at
`U`-many retained stages, matrices `g, h, k` and a scalar `λₛ` with `λₛ ∣ 2^B`, such that the
identities of a comparison hold modulo `2^s` against the stage matrices `T₀, T₁, T₂`, with `fₛ` the
matrices of the genuine composite. At `t = 0` the stage complex differs from `C_K` by the singular
disks `[ℤ₂² --Φ − r--> ℤ₂²]` at the places over the moving prime, so the inverse exists only up to
`λₛ` (tex 5318–5334). Definition (the input). -/
structure StageInverse where
  g0 : ∀ s, s ∈ G → Matrix (MA0 (kummerModel hP)) (Fin m0) ℤ_[2]
  g1 : ∀ s, s ∈ G → Matrix (MA1 (kummerModel hP)) (cD1 m0 m1 0) ℤ_[2]
  g2 : ∀ s, s ∈ G → Matrix (MA2 (kummerModel hP)) (cD2 m1 m2 0) ℤ_[2]
  g3 : ∀ s, s ∈ G → Matrix (MA3 (kummerModel hP)) (Fin m2) ℤ_[2]
  h1 : ∀ s, s ∈ G → Matrix (MA0 (kummerModel hP)) (MA1 (kummerModel hP)) ℤ_[2]
  h2 : ∀ s, s ∈ G → Matrix (MA1 (kummerModel hP)) (MA2 (kummerModel hP)) ℤ_[2]
  h3 : ∀ s, s ∈ G → Matrix (MA2 (kummerModel hP)) (MA3 (kummerModel hP)) ℤ_[2]
  k1 : ∀ s, s ∈ G → Matrix (Fin m0) (cD1 m0 m1 0) ℤ_[2]
  k2 : ∀ s, s ∈ G → Matrix (cD1 m0 m1 0) (cD2 m1 m2 0) ℤ_[2]
  k3 : ∀ s, s ∈ G → Matrix (cD2 m1 m2 0) (Fin m2) ℤ_[2]
  lam : ∀ s, s ∈ G → ℤ_[2]
  /-- the bound `v₂(λₛ) ≤ B` -/
  B : ℕ
  hlam : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G, lam s hs ∣ 2 ^ B
  /-- the identities modulo `2^s` -/
  holds : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
    (cmpWith st I hP s hs (g0 s hs) (g1 s hs) (g2 s hs) (g3 s hs) (h1 s hs) (h2 s hs) (h3 s hs)
      (k1 s hs) (k2 s hs) (k3 s hs) (lam s hs)).Holds
      (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2 (T0 s) (T1 s) (T2 s)
      (twoAdicStage s)

variable {st I hP T0 T1 T2 U} (J : StageInverse st I hP T0 T1 T2 U)

open Classical in
/-- The comparison at every stage: at a retained stage `cmpWith`; outside the retained set (a
`U`-null set) the entries are zero, which no ultralimit sees. Definition. -/
def cmpSeq (s : ℕ) : CmpMats (MA0 (kummerModel hP)) (MA1 (kummerModel hP))
    (MA2 (kummerModel hP)) (MA3 (kummerModel hP)) (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2) :=
  if hs : s ∈ G then
    cmpWith st I hP s hs (J.g0 s hs) (J.g1 s hs) (J.g2 s hs) (J.g3 s hs) (J.h1 s hs) (J.h2 s hs)
      (J.h3 s hs) (J.k1 s hs) (J.k2 s hs) (J.k3 s hs) (J.lam s hs)
  else ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem cmpSeq_of_mem {s : ℕ} (hs : s ∈ G) :
    cmpSeq J s = cmpWith st I hP s hs (J.g0 s hs) (J.g1 s hs) (J.g2 s hs) (J.g3 s hs)
      (J.h1 s hs) (J.h2 s hs) (J.h3 s hs) (J.k1 s hs) (J.k2 s hs) (J.k3 s hs) (J.lam s hs) := by
  simp only [cmpSeq, hs, dite_true]

variable (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) (hU : (U : Filter ℕ) ≤ cofinite)

/-- **The repaired data from the stage inputs** (tex 3951–3968, 5315–5353): `M = M_K` and `j` of
`KummerPerfect`, the quasi-isomorphism of `j`, the comparisons whose maps are the genuine stage
composites, their identities modulo `2^s`, and `lim λₛ ≠ 0` from `λₛ ∣ 2^B`. Definition. -/
def repair_of_stage (C : FourCx ℚ_[2] (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2)) :
    KummerRepair C U T0 T1 T2 S W hFull where
  M := kummerModel hP
  j := kummerModelHom hP
  qis := kummerModelHom_quasiIso hP
  cmp := cmpSeq J
  holds := (J.holds.and hG).mono fun s ⟨h, hs⟩ => by
    rw [cmpSeq_of_mem J hs]
    exact h hs
  lam_ne := by
    refine ulim_ne_zero_of_dvd hU (fun s => (cmpSeq J s).lam) J.B ((J.hlam.and hG).mono ?_)
    rintro s ⟨h, hs⟩
    rw [cmpSeq_of_mem J hs]
    exact h hs

/-- **`CentralKummerDims C K₀` from the stage inputs** (tex 3951–3974, 4350–4352), for a central
fibre `C` whose differentials are the images over `ℚ₂` of the ultralimits of the stage matrices,
with `K₀ = rationalKummerComplex S W hFull`. PROVED. -/
theorem centralKummerDims_of_stage (J : StageInverse st I hP T0 T1 T2 U)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) (hU : (U : Filter ℕ) ≤ cofinite)
    {C : FourCx ℚ_[2] (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2)}
    (hC0 : C.d0 = (ulimMat U T0).map ρQ) (hC1 : C.d1 = (ulimMat U T1).map ρQ)
    (hC2 : C.d2 = (ulimMat U T2).map ρQ) :
    CentralKummerDims C (rationalKummerComplex S W hFull) := by
  obtain ⟨d0, d1, d2, d3⟩ := rationalKummer_dims hP
  exact centralKummerDims_of_realization d0 d1 d2 d3
    ((repair_of_stage J hG hU C).toRealization hU hC0 hC1 hC2)

/-- **`CentralKummerDims` for a second compact Kummer complex isomorphic to `C_K`**: the stage
inputs over `(K, S, W)` and an isomorphism `C_K₁ ≅ C_K` (for the no-chain slots: the transport of
the central twist along `QuadraticField kfin ≃ C.K`) give `CentralKummerDims C K₀₁` with
`K₀₁ = C_K₁ ⊗ ℚ₂`. PROVED. -/
theorem centralKummerDims_of_stage_iso (J : StageInverse st I hP T0 T1 T2 U)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) (hU : (U : Filter ℕ) ≤ cofinite)
    {C : FourCx ℚ_[2] (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2)}
    (hC0 : C.d0 = (ulimMat U T0).map ρQ) (hC1 : C.d1 = (ulimMat U T1).map ρQ)
    (hC2 : C.d2 = (ulimMat U T2).map ρQ) {K₁ : Type} [Field K₁] [NumberField K₁]
    {S₁ : Set (HeightOneSpectrum (𝓞 K₁))} {W₁ : WeierstrassCurve K₁} [W₁.IsElliptic]
    {hFull₁ : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K₁ S₁ W₁ (2 ^ n)}
    (e : compactKummerComplex S₁ W₁ hFull₁ ≅ compactKummerComplex S W hFull) :
    CentralKummerDims C (rationalKummerComplex S₁ W₁ hFull₁) :=
  centralKummerDims_ofIso (centralKummerDims_of_stage J hG hU hC0 hC1 hC2)
    (rationalKummerIsoOf e).symm

end Stage

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
