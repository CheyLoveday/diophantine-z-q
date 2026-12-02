import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.Inverse

/-!
# Q2′, part 4: the chain identities of the stage cones

Lemma 8.8 (M: tex 5315–5353, 4391–4451). The `StageCone` input of part 3 asks for the chain-map
identities of the genuine composite `fₛ` and the complex identities of the stage matrices modulo
`2^s`. Both hold by construction, for any stage complexes with retained models, once the stage
matrices reduce to the matrices of the fibre `t = 0` of the retained models:

* `compAt_comm` (PROVED): the genuine composite `p ∘ ιₛ ∘ (j ⊗ 1)` commutes with the
  differentials (its three factors are chain maps; the block identification commutes with the
  differentials, `blockEquiv_comm`);
* `compMat_comm0`–`compMat_comm2` (PROVED): the same for the matrices `compMat0`–`compMat3`;
* `StageConeH` (definition, the input): the annihilators `μₛ ∣ 2^b` and the homology of the stage
  cones killed by `μₛ`;
* **`StageConeH.toStageCone`** (definition): the `StageCone` of part 3, given that the stage
  matrices reduce modulo `2^s` to the fibre `t = 0` of the retained models.

Kinds: definitions and PROVED; no hypotheses are posited.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open CategoryTheory Matrix Filter NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC.Wiring (StageRing CMState shapeBlock cD1 cD2)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock blockEquiv blockEquiv_comm Rz
  fib0 CMState.fibre0)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect kummerModel kummerModelHom MA0 MA1 MA2
  MA3)

section Chain

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic]
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}
  {m0 m1 m2 : ℕ} {X : ∀ s : ℕ, GCx (StageRing s)}
  {G : Set ℕ} (st : ∀ s : ℕ, s ∈ G → CMState m0 m1 m2 (X s) 0)
  (I : StageMaps S W hFull X G)

/-- **The genuine composite commutes with the differentials** (tex 5315–5335): `p`, `ιₛ` and
`j ⊗ 1` are chain maps and the block identification commutes with the differentials. PROVED. -/
theorem compAt_comm (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull))) (s : ℕ) (hs : s ∈ G) (n : ℤ)
    (x : (bcBlock (algebraMap ℤ_[2] (Rz s)) M).toGCx.X n) :
    compAt st I M j s hs (n + 1) ((bcBlock (algebraMap ℤ_[2] (Rz s)) M).toGCx.d n (n + 1) rfl x) =
      (shapeBlock m0 m1 m2 0 (CMState.fibre0 (st s hs)).d0 (CMState.fibre0 (st s hs)).d1
        (CMState.fibre0 (st s hs)).d2 (CMState.fibre0 (st s hs)).h10
        (CMState.fibre0 (st s hs)).h21).toGCx.d n (n + 1) rfl (compAt st I M j s hs n x) := by
  simp only [compAt, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [← blockEquiv_comm (B := Rz s) M n (n + 1) rfl x,
    (bcHom (Rz s) j).comm n (n + 1) n (n + 1) rfl rfl rfl rfl,
    (I.ι s hs).comm n (n + 1) n (n + 1) rfl rfl rfl rfl,
    (CMState.fibre0 (st s hs)).R.p.comm n (n + 1) n (n + 1) rfl rfl rfl rfl]

/-- The genuine composite in degree `0`, as a map of coordinate spaces. Definition. -/
abbrev compL0 (M : BlockComplex ℤ_[2]) (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (s : ℕ) (hs : s ∈ G) : (MA0 M → Rz s) →ₗ[Rz s] (Fin m0 → Rz s) :=
  compAt st I M j s hs 0

/-- The genuine composite in degree `1`, as a map of coordinate spaces. Definition. -/
abbrev compL1 (M : BlockComplex ℤ_[2]) (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (s : ℕ) (hs : s ∈ G) : (MA1 M → Rz s) →ₗ[Rz s] (cD1 m0 m1 0 → Rz s) :=
  compAt st I M j s hs 1

/-- The genuine composite in degree `2`, as a map of coordinate spaces. Definition. -/
abbrev compL2 (M : BlockComplex ℤ_[2]) (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (s : ℕ) (hs : s ∈ G) : (MA2 M → Rz s) →ₗ[Rz s] (cD2 m1 m2 0 → Rz s) :=
  compAt st I M j s hs 2

/-- The genuine composite in degree `3`, as a map of coordinate spaces. Definition. -/
abbrev compL3 (M : BlockComplex ℤ_[2]) (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (s : ℕ) (hs : s ∈ G) : (MA3 M → Rz s) →ₗ[Rz s] (Fin m2 → Rz s) :=
  compAt st I M j s hs 3

/-- **The chain identity of `fₛ` in degrees `0 → 1`.** PROVED. -/
theorem compMat_comm0 (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull))) (s : ℕ) (hs : s ∈ G) :
    compMat1 st I M j s hs * M.d0.map (algebraMap ℤ_[2] (Rz s)) =
      (CMState.fibre0 (st s hs)).d0 * compMat0 st I M j s hs := by
  have key : (compL1 st I M j s hs).comp (M.d0.map (algebraMap ℤ_[2] (Rz s))).mulVecLin =
      ((CMState.fibre0 (st s hs)).d0).mulVecLin.comp (compL0 st I M j s hs) :=
    LinearMap.ext fun x => compAt_comm st I M j s hs 0 x
  have h := congrArg LinearMap.toMatrix' key
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at h
  simp only [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h
  exact h

/-- **The chain identity of `fₛ` in degrees `1 → 2`.** PROVED. -/
theorem compMat_comm1 (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull))) (s : ℕ) (hs : s ∈ G) :
    compMat2 st I M j s hs * M.d1.map (algebraMap ℤ_[2] (Rz s)) =
      (CMState.fibre0 (st s hs)).d1 * compMat1 st I M j s hs := by
  have key : (compL2 st I M j s hs).comp (M.d1.map (algebraMap ℤ_[2] (Rz s))).mulVecLin =
      ((CMState.fibre0 (st s hs)).d1).mulVecLin.comp (compL1 st I M j s hs) :=
    LinearMap.ext fun x => compAt_comm st I M j s hs 1 x
  have h := congrArg LinearMap.toMatrix' key
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at h
  simp only [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h
  exact h

/-- **The chain identity of `fₛ` in degrees `2 → 3`.** PROVED. -/
theorem compMat_comm2 (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull))) (s : ℕ) (hs : s ∈ G) :
    compMat3 st I M j s hs * M.d2.map (algebraMap ℤ_[2] (Rz s)) =
      (CMState.fibre0 (st s hs)).d2 * compMat2 st I M j s hs := by
  have key : (compL3 st I M j s hs).comp (M.d2.map (algebraMap ℤ_[2] (Rz s))).mulVecLin =
      ((CMState.fibre0 (st s hs)).d2).mulVecLin.comp (compL2 st I M j s hs) :=
    LinearMap.ext fun x => compAt_comm st I M j s hs 2 x
  have h := congrArg LinearMap.toMatrix' key
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at h
  simp only [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h
  exact h

end Chain

/-! ### The stage cones from the homology of the stage cones -/

section Cones

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic]
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}
  {m0 m1 m2 : ℕ} {X : ∀ s : ℕ, GCx (StageRing s)}
  {G : Set ℕ} (st : ∀ s : ℕ, s ∈ G → CMState m0 m1 m2 (X s) 0)
  (I : StageMaps S W hFull X G) (hP : KummerPerfect S W hFull)
  (T0 : ℕ → Matrix (cD1 m0 m1 0) (Fin m0) ℤ_[2])
  (T1 : ℕ → Matrix (cD2 m1 m2 0) (cD1 m0 m1 0) ℤ_[2])
  (T2 : ℕ → Matrix (Fin m2) (cD2 m1 m2 0) ℤ_[2])

/-- Reduction modulo `2^s` is the algebra map to `ℤ₂/2^s`. PROVED. -/
theorem redAt_eq_map_algebraMap (s : ℕ) {m n : Type} (A : Matrix m n ℤ_[2]) :
    redAt s A = A.map (algebraMap ℤ_[2] (Rz s)) := by
  ext a b
  rfl

/-- **The stage matrices reduce to the fibre `t = 0` of the retained models**: modulo `2^s`, at
every retained stage, the stage matrices `Tᵢ s` are the matrices of the fibre `t = 0` of the
retained model `st s`. Definition (the input; for the no-chain slots it holds by construction of
the chain matrices as lifts of the starting matrices). -/
structure StageFibreMatch : Prop where
  h0 : ∀ s (hs : s ∈ G), redAt s (T0 s) = (CMState.fibre0 (st s hs)).d0
  h1 : ∀ s (hs : s ∈ G), redAt s (T1 s) = (CMState.fibre0 (st s hs)).d1
  h2 : ∀ s (hs : s ∈ G), redAt s (T2 s) = (CMState.fibre0 (st s hs)).d2

/-- **The homology of the stage cones** (M: tex 5315–5353): at each retained stage `s`, a scalar
`μₛ ∣ 2^b` killing the homology of the cone of `fₛ` over `ℤ₂/2^s` (the fields `H0`–`H4` of
`StageCone`). Definition (the input). -/
structure StageConeH (b : ℕ) where
  /-- the annihilator -/
  μ : ∀ s, s ∈ G → ℤ_[2]
  hμ : ∀ s (hs : s ∈ G), μ s hs ∣ 2 ^ b
  H0 : ∀ s (hs : s ∈ G) (x : MA0 (kummerModel hP) → Rz s),
    coneD0 (redAt s (kummerModel hP).d0)
      (compMat0 st I (kummerModel hP) (kummerModelHom hP) s hs) *ᵥ x = 0 →
    Ideal.Quotient.mk (twoAdicStage s) (μ s hs) • x = 0
  H1 : ∀ s (hs : s ∈ G) (x : MA1 (kummerModel hP) ⊕ Fin m0 → Rz s),
    coneD1 (redAt s (kummerModel hP).d1)
      (compMat1 st I (kummerModel hP) (kummerModelHom hP) s hs) (redAt s (T0 s)) *ᵥ x = 0 →
    ∃ y : MA0 (kummerModel hP) → Rz s,
      coneD0 (redAt s (kummerModel hP).d0)
        (compMat0 st I (kummerModel hP) (kummerModelHom hP) s hs) *ᵥ y =
        Ideal.Quotient.mk (twoAdicStage s) (μ s hs) • x
  H2 : ∀ s (hs : s ∈ G) (x : MA2 (kummerModel hP) ⊕ cD1 m0 m1 0 → Rz s),
    coneD2 (redAt s (kummerModel hP).d2)
      (compMat2 st I (kummerModel hP) (kummerModelHom hP) s hs) (redAt s (T1 s)) *ᵥ x = 0 →
    ∃ y : MA1 (kummerModel hP) ⊕ Fin m0 → Rz s,
      coneD1 (redAt s (kummerModel hP).d1)
        (compMat1 st I (kummerModel hP) (kummerModelHom hP) s hs) (redAt s (T0 s)) *ᵥ y =
        Ideal.Quotient.mk (twoAdicStage s) (μ s hs) • x
  H3 : ∀ s (hs : s ∈ G) (x : MA3 (kummerModel hP) ⊕ cD2 m1 m2 0 → Rz s),
    coneD3 (compMat3 st I (kummerModel hP) (kummerModelHom hP) s hs) (redAt s (T2 s)) *ᵥ x = 0 →
    ∃ y : MA2 (kummerModel hP) ⊕ cD1 m0 m1 0 → Rz s,
      coneD2 (redAt s (kummerModel hP).d2)
        (compMat2 st I (kummerModel hP) (kummerModelHom hP) s hs) (redAt s (T1 s)) *ᵥ y =
        Ideal.Quotient.mk (twoAdicStage s) (μ s hs) • x
  H4 : ∀ s (hs : s ∈ G) (x : Fin m2 → Rz s),
    ∃ y : MA3 (kummerModel hP) ⊕ cD2 m1 m2 0 → Rz s,
      coneD3 (compMat3 st I (kummerModel hP) (kummerModelHom hP) s hs) (redAt s (T2 s)) *ᵥ y =
        Ideal.Quotient.mk (twoAdicStage s) (μ s hs) • x

variable {st I hP T0 T1 T2} {b : ℕ}

/-- **The stage cones from their homology**: the chain identities of `fₛ` (`compMat_comm0`–`2`)
and the complex identities of the stage matrices hold by construction once the stage matrices
reduce to the fibre `t = 0` of the retained models. Definition. -/
def StageConeH.toStageCone (F : StageFibreMatch st T0 T1 T2)
    (Z : StageConeH st I hP T0 T1 T2 b) : StageCone st I hP T0 T1 T2 b where
  μ := Z.μ
  hμ := Z.hμ
  hA10 := (kummerModel hP).d1_d0
  hA21 := (kummerModel hP).d2_d1
  hT10 := fun s hs => by
    rw [F.h1 s hs, F.h0 s hs]
    exact (CMState.fibre0 (st s hs)).h10
  hT21 := fun s hs => by
    rw [F.h2 s hs, F.h1 s hs]
    exact (CMState.fibre0 (st s hs)).h21
  hc0 := fun s hs => by
    rw [F.h0 s hs, redAt_eq_map_algebraMap]
    exact compMat_comm0 st I (kummerModel hP) (kummerModelHom hP) s hs
  hc1 := fun s hs => by
    rw [F.h1 s hs, redAt_eq_map_algebraMap]
    exact compMat_comm1 st I (kummerModel hP) (kummerModelHom hP) s hs
  hc2 := fun s hs => by
    rw [F.h2 s hs, redAt_eq_map_algebraMap]
    exact compMat_comm2 st I (kummerModel hP) (kummerModelHom hP) s hs
  H0 := Z.H0
  H1 := Z.H1
  H2 := Z.H2
  H3 := Z.H3
  H4 := Z.H4

end Cones

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
