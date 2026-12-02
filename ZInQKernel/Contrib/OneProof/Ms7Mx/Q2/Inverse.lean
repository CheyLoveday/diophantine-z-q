import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.Contract

/-!
# Q2′, part 3: the stage inverse from the homology of the stage cones

Lemma 8.8 (M: tex 5315–5353). At a retained stage `s`, the genuine composite
`fₛ : M ⊗ ℤ/2^s → T_s` (`compMat0`–`compMat3`) is compared with the stage matrices `T_s`. If the
homology of the cone of `fₛ` over `ℤ₂/2^s` is killed by the image of `μₛ ∈ ℤ₂` with
`μₛ ∣ 2^b`, the part-2 algebra (`lamInverse_of_coneHomology`) gives a `μₛ⁵`-homotopy inverse over
`ℤ₂/2^s`; its integral lifts satisfy the identities of a comparison modulo `2^s`
(`holds_of_lamInverse`). This file packages that as the `StageInverse` input of part 1.

* `matIn_of_map_eq_zero`, `red_sub`, `red_add`, `red_mul`, `red_smul_one` (PROVED): reduction
  modulo `2^s` of integral matrices;
* **`holds_of_lamInverse`** (PROVED): the lifts of a `λ`-homotopy inverse over `ℤ₂/2^s` satisfy
  `CmpMats.Holds` modulo `2^s`;
* `StageCone` (definition, the input): at each retained stage, `μₛ ∣ 2^b`, the chain-map and
  complex identities modulo `2^s`, and the homology of the cone of `fₛ` killed by `μₛ`;
* **`stageInverse_of_cone`** (definition): the `StageInverse` of part 1, with `λₛ = μₛ⁵` and
  `B = 5 b`;
* `kummerPerfect_ofHomologyEquiv`, `rationalHomologyEquivOf`, `centralKummerDims_ofHomologyEquiv`,
  **`centralKummerDims_of_stage_homologyEquiv`** (PROVED / definition): the part-1 transport along
  isomorphisms of the homology of `C_K` (a quasi-isomorphism suffices), for the field transport
  of the no-chain slots.

Kinds: definitions and PROVED; no hypotheses are posited.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open CategoryTheory Matrix Filter NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC.Wiring (StageRing CMState cD1 cD2)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CmpMats MatIn)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect kummerModel kummerModelHom liftMat
  liftMat_map MA0 MA1 MA2 MA3)

/-! ### Reduction modulo `2^s` -/

section Reduce

/-- A matrix whose reduction modulo `2^s` vanishes has its entries in `2^s ℤ₂`. PROVED. -/
theorem matIn_of_map_eq_zero {m n : Type} (s : ℕ) {M : Matrix m n ℤ_[2]}
    (h : M.map (Ideal.Quotient.mk (twoAdicStage s)) = 0) : MatIn (twoAdicStage s) M := by
  intro a b
  have e := congrFun (congrFun h a) b
  rw [Matrix.map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem] at e
  exact e

/-- Reduction of a difference. PROVED. -/
theorem red_sub {m n : Type} (s : ℕ) (M N : Matrix m n ℤ_[2]) :
    (M - N).map (Ideal.Quotient.mk (twoAdicStage s)) =
      M.map (Ideal.Quotient.mk (twoAdicStage s)) - N.map (Ideal.Quotient.mk (twoAdicStage s)) := by
  ext a b
  simp

/-- Reduction of a sum. PROVED. -/
theorem red_add {m n : Type} (s : ℕ) (M N : Matrix m n ℤ_[2]) :
    (M + N).map (Ideal.Quotient.mk (twoAdicStage s)) =
      M.map (Ideal.Quotient.mk (twoAdicStage s)) + N.map (Ideal.Quotient.mk (twoAdicStage s)) := by
  ext a b
  simp

/-- Reduction of a product. PROVED. -/
theorem red_mul {l m n : Type} [Fintype m] (s : ℕ) (M : Matrix l m ℤ_[2]) (N : Matrix m n ℤ_[2]) :
    (M * N).map (Ideal.Quotient.mk (twoAdicStage s)) =
      M.map (Ideal.Quotient.mk (twoAdicStage s)) * N.map (Ideal.Quotient.mk (twoAdicStage s)) :=
  Matrix.map_mul

/-- Reduction of a scalar matrix. PROVED. -/
theorem red_smul_one {m : Type} [DecidableEq m] (s : ℕ) (c : ℤ_[2]) :
    (c • (1 : Matrix m m ℤ_[2])).map (Ideal.Quotient.mk (twoAdicStage s)) =
      (Ideal.Quotient.mk (twoAdicStage s) c) • (1 : Matrix m m (Rz s)) := by
  ext a b
  by_cases h : a = b
  · subst h
    simp
  · simp [h]

variable {α0 α1 α2 α3 β0 β1 β2 β3 : Type} [Fintype α0] [Fintype α1] [Fintype α2] [Fintype α3]
  [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3] [DecidableEq α0] [DecidableEq α1]
  [DecidableEq α2] [DecidableEq α3] [DecidableEq β0] [DecidableEq β1] [DecidableEq β2]
  [DecidableEq β3]

/-- **The lifts of a `λ`-homotopy inverse over `ℤ₂/2^s` satisfy the identities of a comparison
modulo `2^s`.** Given `fₛ` over `ℤ₂/2^s` commuting with the reduced differentials and a
`λ`-homotopy inverse of it for the reduced complexes, with `λ` the reduction of `lam`, the
comparison made of the integral lifts holds modulo `2^s`. PROVED. -/
theorem holds_of_lamInverse (s : ℕ) {A0 : Matrix α1 α0 ℤ_[2]} {A1 : Matrix α2 α1 ℤ_[2]}
    {A2 : Matrix α3 α2 ℤ_[2]} {T0 : Matrix β1 β0 ℤ_[2]} {T1 : Matrix β2 β1 ℤ_[2]}
    {T2 : Matrix β3 β2 ℤ_[2]} {F0 : Matrix β0 α0 (Rz s)} {F1 : Matrix β1 α1 (Rz s)}
    {F2 : Matrix β2 α2 (Rz s)} {F3 : Matrix β3 α3 (Rz s)} {lam : ℤ_[2]}
    (hc0 : F1 * A0.map (Ideal.Quotient.mk (twoAdicStage s)) =
      T0.map (Ideal.Quotient.mk (twoAdicStage s)) * F0)
    (hc1 : F2 * A1.map (Ideal.Quotient.mk (twoAdicStage s)) =
      T1.map (Ideal.Quotient.mk (twoAdicStage s)) * F1)
    (hc2 : F3 * A2.map (Ideal.Quotient.mk (twoAdicStage s)) =
      T2.map (Ideal.Quotient.mk (twoAdicStage s)) * F2)
    (L : LamInverse (A0.map (Ideal.Quotient.mk (twoAdicStage s)))
      (A1.map (Ideal.Quotient.mk (twoAdicStage s))) (A2.map (Ideal.Quotient.mk (twoAdicStage s)))
      (T0.map (Ideal.Quotient.mk (twoAdicStage s))) (T1.map (Ideal.Quotient.mk (twoAdicStage s)))
      (T2.map (Ideal.Quotient.mk (twoAdicStage s))) F0 F1 F2 F3
      (Ideal.Quotient.mk (twoAdicStage s) lam)) :
    CmpMats.Holds
      { f0 := liftMat s F0, f1 := liftMat s F1, f2 := liftMat s F2, f3 := liftMat s F3,
        g0 := liftMat s L.g0, g1 := liftMat s L.g1, g2 := liftMat s L.g2, g3 := liftMat s L.g3,
        h1 := liftMat s L.h1, h2 := liftMat s L.h2, h3 := liftMat s L.h3,
        k1 := liftMat s L.k1, k2 := liftMat s L.k2, k3 := liftMat s L.k3, lam := lam }
      A0 A1 A2 T0 T1 T2 (twoAdicStage s) := by
  constructor <;> refine matIn_of_map_eq_zero s ?_ <;>
    simp only [red_sub, red_add, red_mul, red_smul_one, liftMat_map]
  · rw [hc0, sub_self]
  · rw [hc1, sub_self]
  · rw [hc2, sub_self]
  · rw [L.d0, sub_self]
  · rw [L.d1, sub_self]
  · rw [L.d2, sub_self]
  · rw [L.e0, sub_self]
  · rw [L.e1, sub_self]
  · rw [L.e2, sub_self]
  · rw [L.e3, sub_self]
  · rw [L.e0', sub_self]
  · rw [L.e1', sub_self]
  · rw [L.e2', sub_self]
  · rw [L.e3', sub_self]

end Reduce

/-! ### The stage inverse from the stage cones -/

section StageCones

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic]
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}
  {m0 m1 m2 : ℕ} {X : ∀ s : ℕ, GCx (StageRing s)}
  {G : Set ℕ} (st : ∀ s : ℕ, s ∈ G → CMState m0 m1 m2 (X s) 0)
  (I : StageMaps S W hFull X G) (hP : KummerPerfect S W hFull)
  (T0 : ℕ → Matrix (cD1 m0 m1 0) (Fin m0) ℤ_[2])
  (T1 : ℕ → Matrix (cD2 m1 m2 0) (cD1 m0 m1 0) ℤ_[2])
  (T2 : ℕ → Matrix (Fin m2) (cD2 m1 m2 0) ℤ_[2])

/-- The reduction modulo `2^s` of an integral matrix (notation for this section).
Definition. -/
abbrev redAt (s : ℕ) {m n : Type} (M : Matrix m n ℤ_[2]) : Matrix m n (Rz s) :=
  M.map (Ideal.Quotient.mk (twoAdicStage s))

/-- **The stage cones** (M: tex 5315–5353): at each retained stage `s`, a scalar `μₛ ∣ 2^b`, the
chain-map identities of the genuine composite `fₛ` and the complex identities of the stage
matrices modulo `2^s`, and the homology of the cone of `fₛ` over `ℤ₂/2^s` killed by `μₛ`: `μₛ`
kills the cycles of the lowest degree, and `μₛ` times every cycle of each higher degree is a
boundary. At `t = 0` the cone of `fₛ` is (up to the models) the sum of the local quotients at the
places of the moving prime (disks killed by `det(Φ − N(w))`) and at the places of `h` off `2N`
(killed by a bound independent of `s`), tex 5318–5334. Definition (the input). -/
structure StageCone (b : ℕ) where
  /-- the annihilator -/
  μ : ∀ s, s ∈ G → ℤ_[2]
  hμ : ∀ s (hs : s ∈ G), μ s hs ∣ 2 ^ b
  hA10 : (kummerModel hP).d1 * (kummerModel hP).d0 = 0
  hA21 : (kummerModel hP).d2 * (kummerModel hP).d1 = 0
  hT10 : ∀ s, s ∈ G → redAt s (T1 s) * redAt s (T0 s) = 0
  hT21 : ∀ s, s ∈ G → redAt s (T2 s) * redAt s (T1 s) = 0
  hc0 : ∀ s (hs : s ∈ G), compMat1 st I (kummerModel hP) (kummerModelHom hP) s hs *
    redAt s (kummerModel hP).d0 = redAt s (T0 s) *
      compMat0 st I (kummerModel hP) (kummerModelHom hP) s hs
  hc1 : ∀ s (hs : s ∈ G), compMat2 st I (kummerModel hP) (kummerModelHom hP) s hs *
    redAt s (kummerModel hP).d1 = redAt s (T1 s) *
      compMat1 st I (kummerModel hP) (kummerModelHom hP) s hs
  hc2 : ∀ s (hs : s ∈ G), compMat3 st I (kummerModel hP) (kummerModelHom hP) s hs *
    redAt s (kummerModel hP).d2 = redAt s (T2 s) *
      compMat2 st I (kummerModel hP) (kummerModelHom hP) s hs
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

variable {st I hP T0 T1 T2} {b : ℕ} (Z : StageCone st I hP T0 T1 T2 b)

/-- The `μₛ⁵`-homotopy inverse over `ℤ₂/2^s` at a retained stage (chosen). Definition. -/
def StageCone.inv (s : ℕ) (hs : s ∈ G) :
    LamInverse (redAt s (kummerModel hP).d0) (redAt s (kummerModel hP).d1)
      (redAt s (kummerModel hP).d2) (redAt s (T0 s)) (redAt s (T1 s)) (redAt s (T2 s))
      (compMat0 st I (kummerModel hP) (kummerModelHom hP) s hs)
      (compMat1 st I (kummerModel hP) (kummerModelHom hP) s hs)
      (compMat2 st I (kummerModel hP) (kummerModelHom hP) s hs)
      (compMat3 st I (kummerModel hP) (kummerModelHom hP) s hs)
      (Ideal.Quotient.mk (twoAdicStage s) (Z.μ s hs ^ 5)) := by
  rw [map_pow]
  exact Classical.choice (lamInverse_of_coneHomology
    (by rw [redAt, redAt, ← Matrix.map_mul, Z.hA10, Matrix.map_zero _ (map_zero _)])
    (by rw [redAt, redAt, ← Matrix.map_mul, Z.hA21, Matrix.map_zero _ (map_zero _)])
    (Z.hT10 s hs) (Z.hT21 s hs) (Z.hc0 s hs) (Z.hc1 s hs) (Z.hc2 s hs) _
    (Z.H0 s hs) (Z.H1 s hs) (Z.H2 s hs) (Z.H3 s hs) (Z.H4 s hs))

variable (U : Ultrafilter ℕ)

/-- **The stage inverse from the stage cones**: the integral lifts of `StageCone.inv`, with
`λₛ = μₛ⁵` and `B = 5 b`. Definition. -/
def stageInverse_of_cone : StageInverse st I hP T0 T1 T2 U where
  g0 s hs := liftMat s (Z.inv s hs).g0
  g1 s hs := liftMat s (Z.inv s hs).g1
  g2 s hs := liftMat s (Z.inv s hs).g2
  g3 s hs := liftMat s (Z.inv s hs).g3
  h1 s hs := liftMat s (Z.inv s hs).h1
  h2 s hs := liftMat s (Z.inv s hs).h2
  h3 s hs := liftMat s (Z.inv s hs).h3
  k1 s hs := liftMat s (Z.inv s hs).k1
  k2 s hs := liftMat s (Z.inv s hs).k2
  k3 s hs := liftMat s (Z.inv s hs).k3
  lam s hs := Z.μ s hs ^ 5
  B := b * 5
  hlam := Eventually.of_forall fun s hs => by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (Z.hμ s hs) 5
  holds := Eventually.of_forall fun s hs =>
    holds_of_lamInverse s (Z.hc0 s hs) (Z.hc1 s hs) (Z.hc2 s hs) (Z.inv s hs)

end StageCones

/-! ### Transport along homology isomorphisms -/

section HomologyTransport

open ZInQ.Manuscript.RC53Assist.CentralKummer (rationalKummerComplex compactKummerComplex
  rationalKummerHomologyIso)
open ZInQ.Contrib.OneProof.GenuineSelmerB (CentralKummerDims)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Manuscript.RC.Limits (ulimMat)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (ρQ)

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic]
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}
  {K₁ : Type} [Field K₁] [NumberField K₁] {S₁ : Set (HeightOneSpectrum (𝓞 K₁))}
  {W₁ : WeierstrassCurve K₁} [W₁.IsElliptic]
  {hFull₁ : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K₁ S₁ W₁ (2 ^ n)}

/-- **`KummerPerfect` transports along isomorphisms of the homology of `C_K`** (for the no-chain
slots: from the central twist over `QuadraticField kfin`, where `cal` gives the shape, to its
transport to the field of the stage complexes). PROVED. -/
theorem kummerPerfect_ofHomologyEquiv (hP : KummerPerfect S₁ W₁ hFull₁)
    (e : ∀ n : ℤ, (compactKummerComplex S₁ W₁ hFull₁).homology n ≃ₗ[ℤ_[2]]
      (compactKummerComplex S W hFull).homology n) :
    KummerPerfect S W hFull := by
  refine ⟨fun n => (hP.finite n).equiv (e n), ⟨fun n hn => ?_, ?_, ?_, ?_⟩⟩
  · have := hP.shape.outside n hn
    exact (e n).symm.toEquiv.subsingleton
  · exact (e 1).symm.finrank_eq.trans hP.shape.rank_one
  · exact (e 2).symm.finrank_eq.trans hP.shape.rank_two
  · exact (e 3).symm.finrank_eq.trans hP.shape.rank_three

/-- **The homology of `K₀` along isomorphisms of the homology of `C_K`**: extension of scalars to
`ℚ₂` (flat). Definition. -/
def rationalHomologyEquivOf
    (e : ∀ n : ℤ, (compactKummerComplex S₁ W₁ hFull₁).homology n ≃ₗ[ℤ_[2]]
      (compactKummerComplex S W hFull).homology n) (n : ℤ) :
    (rationalKummerComplex S₁ W₁ hFull₁).homology n ≃ₗ[ℚ_[2]]
      (rationalKummerComplex S W hFull).homology n :=
  (rationalKummerHomologyIso S₁ W₁ hFull₁ n ≪≫
    (ModuleCat.extendScalars PadicInt.Coe.ringHom).mapIso (e n).toModuleIso ≪≫
      (rationalKummerHomologyIso S W hFull n).symm).toLinearEquiv

/-- **`CentralKummerDims` transports along isomorphisms of the homology of `K₀`.** PROVED. -/
theorem centralKummerDims_ofHomologyEquiv {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1]
    [Fintype ι2] {C : FourCx ℚ_[2] ι0 ι1 ι2 ι3} {K₀ K₂ : CochainComplex (ModuleCat.{0} ℚ_[2]) ℤ}
    (h : CentralKummerDims C K₀) (e : ∀ n : ℤ, K₀.homology n ≃ₗ[ℚ_[2]] K₂.homology n) :
    CentralKummerDims C K₂ := by
  obtain ⟨e0⟩ := h.qi0
  obtain ⟨e1⟩ := h.qi1
  obtain ⟨e2⟩ := h.qi2
  obtain ⟨e3⟩ := h.qi3
  exact ⟨(e 0).symm.finrank_eq.trans h.dim0, (e 1).symm.finrank_eq.trans h.dim1,
    (e 2).symm.finrank_eq.trans h.dim2, (e 3).symm.finrank_eq.trans h.dim3,
    ⟨(e 0).symm.trans e0⟩, ⟨(e 1).symm.trans e1⟩, ⟨(e 2).symm.trans e2⟩,
    ⟨(e 3).symm.trans e3⟩⟩

variable {m0 m1 m2 : ℕ} {X : ∀ s : ℕ, GCx (StageRing s)} {G : Set ℕ}
  {st : ∀ s : ℕ, s ∈ G → CMState m0 m1 m2 (X s) 0} {I : StageMaps S W hFull X G}
  {hP : KummerPerfect S W hFull} {T0 : ℕ → Matrix (cD1 m0 m1 0) (Fin m0) ℤ_[2]}
  {T1 : ℕ → Matrix (cD2 m1 m2 0) (cD1 m0 m1 0) ℤ_[2]}
  {T2 : ℕ → Matrix (Fin m2) (cD2 m1 m2 0) ℤ_[2]} {U : Ultrafilter ℕ}

/-- **`CentralKummerDims` for a second compact Kummer complex with the same homology as `C_K`**:
the stage inputs over `(K, S, W)` and isomorphisms `Hⁿ(C_K₁) ≃ Hⁿ(C_K)` give
`CentralKummerDims C K₀₁` with `K₀₁ = C_K₁ ⊗ ℚ₂` (for the no-chain slots, `C_K₁` is `cal`'s
central twist over `QuadraticField kfin` and `C_K` its transport to the field of the stage
complexes; a quasi-isomorphism suffices). PROVED. -/
theorem centralKummerDims_of_stage_homologyEquiv (J : StageInverse st I hP T0 T1 T2 U)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) (hU : (U : Filter ℕ) ≤ cofinite)
    {C : FourCx ℚ_[2] (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2)}
    (hC0 : C.d0 = (ulimMat U T0).map ρQ) (hC1 : C.d1 = (ulimMat U T1).map ρQ)
    (hC2 : C.d2 = (ulimMat U T2).map ρQ)
    (e : ∀ n : ℤ, (compactKummerComplex S₁ W₁ hFull₁).homology n ≃ₗ[ℤ_[2]]
      (compactKummerComplex S W hFull).homology n) :
    CentralKummerDims C (rationalKummerComplex S₁ W₁ hFull₁) :=
  centralKummerDims_ofHomologyEquiv (centralKummerDims_of_stage J hG hU hC0 hC1 hC2)
    fun n => (rationalHomologyEquivOf e n).symm

end HomologyTransport

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
