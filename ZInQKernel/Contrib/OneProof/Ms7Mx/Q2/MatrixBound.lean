import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.Transfers
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.StageChain
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.ConeBound

/-!
# Q2′, part 17: the stage cones from a bound on the stage comparison (piece CP4b1)

Lemma 8.8 (M: tex 5315–5353). The homology of the stage cones (`StageConeH`, part 4) is reduced
to one bound per retained stage on the stage comparison `ιₛ` alone: the other factors of the
genuine composite `p ∘ ιₛ ∘ (j ⊗ 1)` are cohomology isomorphisms (part 16).

* `homologyBound_of_ghomBound` (PROVED): a cohomology bound for a chain map of block complexes is
  the matrix bound `HomologyBound` of its matrices.
* `compGHom` (definition), `compGHom_f` (PROVED): the genuine composite as a chain map; in each
  degree it is `compAt`.
* `compGHom_bound` (PROVED): a bound `μ` on `ιₛ` is a bound `μ` on the composite, given that
  `j ⊗ 1` is a cohomology isomorphism.
* `homologyBound_compMat` (PROVED): the matrix bound for the matrices `compMat0`–`compMat3`.
* **`stageConeH_of_bound`** (definition): `StageConeH` with annihilators `μₛ²`, from bounds `μₛ`
  on the stage comparisons with `μₛ² ∣ 2^b` and the reduction of the stage matrices to the fibre
  `t = 0` of the retained models.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open Matrix NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom selCx)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (ghomComp)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC.Wiring (StageRing CMState shapeBlock cD1 cD2)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock Rz fib0 CMState.fibre0)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect kummerModel kummerModelHom)

section Block

variable {R : Type} [CommRing R]

/-- **A cohomology bound for a chain map of block complexes, in matrix form.** PROVED. -/
theorem homologyBound_of_ghomBound {D E : BlockComplex R} (F : GHom D.toGCx E.toGCx) {μ : R}
    (hF : GHomBound F μ) :
    HomologyBound D.d0 D.d1 D.d2 E.d0 E.d1 E.d2
      (LinearMap.toMatrix' (F.f 0 0 rfl : (Fin D.m0 → R) →ₗ[R] (Fin E.m0 → R)))
      (LinearMap.toMatrix' (F.f 1 1 rfl :
        (Fin D.m0 ⊕ Unit ⊕ Fin D.m1 → R) →ₗ[R] (Fin E.m0 ⊕ Unit ⊕ Fin E.m1 → R)))
      (LinearMap.toMatrix' (F.f 2 2 rfl :
        (Fin D.m1 ⊕ Unit ⊕ Fin D.m2 → R) →ₗ[R] (Fin E.m1 ⊕ Unit ⊕ Fin E.m2 → R)))
      (LinearMap.toMatrix' (F.f 3 3 rfl : (Fin D.m2 → R) →ₗ[R] (Fin E.m2 → R))) μ where
  inj0 p hp hFp := by
    obtain ⟨x', hx'⟩ := hF.1 (-1) 0 (by norm_num) p hp ⟨0, by
      rw [map_zero]
      exact (LinearMap.toMatrix'_mulVec _ p).symm.trans hFp⟩
    have h0 : x' = 0 := funext fun e => Empty.elim e
    rw [h0, map_zero] at hx'
    exact hx'.symm
  inj1 p hp q hq := hF.1 0 1 rfl p hp ⟨q, (LinearMap.toMatrix'_mulVec _ p).symm.trans hq⟩
  inj2 p hp q hq := hF.1 1 2 rfl p hp ⟨q, (LinearMap.toMatrix'_mulVec _ p).symm.trans hq⟩
  inj3 p q hq := hF.1 2 3 rfl p rfl ⟨q, (LinearMap.toMatrix'_mulVec _ p).symm.trans hq⟩
  surj0 q hq := by
    obtain ⟨x, y', hx, hxy⟩ := hF.2 (-1) 0 (by norm_num) q hq
    have h0 : y' = 0 := funext fun e => Empty.elim e
    rw [h0, map_zero, add_zero] at hxy
    exact ⟨x, hx, (LinearMap.toMatrix'_mulVec
      (show (Fin D.m0 → R) →ₗ[R] (Fin E.m0 → R) from F.f 0 0 rfl) x).trans hxy⟩
  surj1 q hq := by
    obtain ⟨x, y', hx, hxy⟩ := hF.2 0 1 rfl q hq
    exact ⟨x, y', hx, (congrArg (fun z => z + E.d0 *ᵥ y') (LinearMap.toMatrix'_mulVec
      (show (Fin D.m0 ⊕ Unit ⊕ Fin D.m1 → R) →ₗ[R] (Fin E.m0 ⊕ Unit ⊕ Fin E.m1 → R) from
        F.f 1 1 rfl) x)).trans hxy⟩
  surj2 q hq := by
    obtain ⟨x, y', hx, hxy⟩ := hF.2 1 2 rfl q hq
    exact ⟨x, y', hx, (congrArg (fun z => z + E.d1 *ᵥ y') (LinearMap.toMatrix'_mulVec
      (show (Fin D.m1 ⊕ Unit ⊕ Fin D.m2 → R) →ₗ[R] (Fin E.m1 ⊕ Unit ⊕ Fin E.m2 → R) from
        F.f 2 2 rfl) x)).trans hxy⟩
  surj3 q := by
    obtain ⟨x, y', -, hxy⟩ := hF.2 2 3 rfl q rfl
    exact ⟨x, y', (congrArg (fun z => z + E.d2 *ᵥ y') (LinearMap.toMatrix'_mulVec
      (show (Fin D.m2 → R) →ₗ[R] (Fin E.m2 → R) from F.f 3 3 rfl) x)).trans hxy⟩

end Block

/-! ### The genuine composite -/

section Stage

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic]
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}
  {m0 m1 m2 : ℕ} {X : ∀ s : ℕ, GCx (StageRing s)}
  {G : Set ℕ} (st : ∀ s : ℕ, s ∈ G → CMState m0 m1 m2 (X s) 0)
  (I : StageMaps S W hFull X G)

/-- **The genuine composite as a chain map**: the block identification, `j ⊗ 1`, the stage
comparison `ιₛ`, and the projection of the retract of the fibre `t = 0`. Definition. -/
def compGHom (M : BlockComplex ℤ_[2]) (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (s : ℕ) (hs : s ∈ G) :
    GHom (bcBlock (algebraMap ℤ_[2] (Rz s)) M).toGCx
      (shapeBlock m0 m1 m2 0 (CMState.fibre0 (st s hs)).d0 (CMState.fibre0 (st s hs)).d1
        (CMState.fibre0 (st s hs)).d2 (CMState.fibre0 (st s hs)).h10
        (CMState.fibre0 (st s hs)).h21).toGCx :=
  ghomComp (ghomComp (ghomComp (blockGHom (Rz s) M) (bcHom (Rz s) j)) (I.ι s hs))
    (CMState.fibre0 (st s hs)).R.p

/-- In each degree the chain map is the genuine composite `compAt`. PROVED. -/
theorem compGHom_f (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull))) (s : ℕ) (hs : s ∈ G) (n : ℤ) :
    (compGHom st I M j s hs).f n n rfl = compAt st I M j s hs n :=
  rfl

/-- **A bound on the stage comparison is a bound on the genuine composite**, given that `j ⊗ 1`
is a cohomology isomorphism (the block identification and the projection of the retract are).
PROVED. -/
theorem compGHom_bound (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull))) (s : ℕ) (hs : s ∈ G) {μ : Rz s}
    (hj : GHomBound (bcHom (Rz s) j) 1) (hι : GHomBound (I.ι s hs) μ) :
    GHomBound (compGHom st I M j s hs) μ :=
  GHomBound.comp_iso (GHomBound.iso_comp (GHomBound.comp_iso (blockGHom_bound (Rz s) M) hj) hι)
    (GRetract.p_bound (CMState.fibre0 (st s hs)).R)

/-- **The matrix bound for the matrices of the genuine composite.** PROVED. -/
theorem homologyBound_compMat (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull))) (s : ℕ) (hs : s ∈ G) {μ : Rz s}
    (hB : GHomBound (compGHom st I M j s hs) μ) :
    HomologyBound (M.d0.map (algebraMap ℤ_[2] (Rz s))) (M.d1.map (algebraMap ℤ_[2] (Rz s)))
      (M.d2.map (algebraMap ℤ_[2] (Rz s))) (CMState.fibre0 (st s hs)).d0
      (CMState.fibre0 (st s hs)).d1 (CMState.fibre0 (st s hs)).d2 (compMat0 st I M j s hs)
      (compMat1 st I M j s hs) (compMat2 st I M j s hs) (compMat3 st I M j s hs) μ :=
  homologyBound_of_ghomBound _ hB

variable (hP : KummerPerfect S W hFull)
  (T0 : ℕ → Matrix (cD1 m0 m1 0) (Fin m0) ℤ_[2])
  (T1 : ℕ → Matrix (cD2 m1 m2 0) (cD1 m0 m1 0) ℤ_[2])
  (T2 : ℕ → Matrix (Fin m2) (cD2 m1 m2 0) ℤ_[2])

/-- **The homology of the stage cones from bounds on the stage comparisons** (M: tex 5315–5353):
if `μₛ` bounds the map on cohomology of `ιₛ` at each retained stage and `μₛ² ∣ 2^b`, the homology
of the stage cones is killed by `μₛ²`. Definition. -/
def stageConeH_of_bound (F : StageFibreMatch st T0 T1 T2) (b : ℕ) (μ₀ : ∀ s, s ∈ G → ℤ_[2])
    (hμ₀ : ∀ s (hs : s ∈ G), μ₀ s hs * μ₀ s hs ∣ 2 ^ b)
    (hι : ∀ s (hs : s ∈ G),
      GHomBound (I.ι s hs) (Ideal.Quotient.mk (twoAdicStage s) (μ₀ s hs))) :
    StageConeH st I hP T0 T1 T2 b where
  μ s hs := μ₀ s hs * μ₀ s hs
  hμ := hμ₀
  H0 s hs x hx := by
    have hB := homologyBound_compMat st I (kummerModel hP) (kummerModelHom hP) s hs
      (compGHom_bound st I (kummerModel hP) (kummerModelHom hP) s hs
        (kummerModelHom_bc_bound hP s) (hι s hs))
    rw [redAt_eq_map_algebraMap s (kummerModel hP).d0] at hx
    rw [map_mul]
    exact cone_H0 hB x hx
  H1 s hs x hx := by
    have hB := homologyBound_compMat st I (kummerModel hP) (kummerModelHom hP) s hs
      (compGHom_bound st I (kummerModel hP) (kummerModelHom hP) s hs
        (kummerModelHom_bc_bound hP s) (hι s hs))
    rw [redAt_eq_map_algebraMap s (kummerModel hP).d1, F.h0 s hs] at hx
    rw [redAt_eq_map_algebraMap s (kummerModel hP).d0, map_mul]
    exact cone_H1 hB (compMat_comm0 st I (kummerModel hP) (kummerModelHom hP) s hs) x hx
  H2 s hs x hx := by
    have hB := homologyBound_compMat st I (kummerModel hP) (kummerModelHom hP) s hs
      (compGHom_bound st I (kummerModel hP) (kummerModelHom hP) s hs
        (kummerModelHom_bc_bound hP s) (hι s hs))
    rw [redAt_eq_map_algebraMap s (kummerModel hP).d2, F.h1 s hs] at hx
    rw [redAt_eq_map_algebraMap s (kummerModel hP).d1, F.h0 s hs, map_mul]
    exact cone_H2 hB (compMat_comm1 st I (kummerModel hP) (kummerModelHom hP) s hs) x hx
  H3 s hs x hx := by
    have hB := homologyBound_compMat st I (kummerModel hP) (kummerModelHom hP) s hs
      (compGHom_bound st I (kummerModel hP) (kummerModelHom hP) s hs
        (kummerModelHom_bc_bound hP s) (hι s hs))
    rw [F.h2 s hs] at hx
    rw [redAt_eq_map_algebraMap s (kummerModel hP).d2, F.h1 s hs, map_mul]
    exact cone_H3 hB (compMat_comm2 st I (kummerModel hP) (kummerModelHom hP) s hs) x hx
  H4 s hs x := by
    have hB := homologyBound_compMat st I (kummerModel hP) (kummerModelHom hP) s hs
      (compGHom_bound st I (kummerModel hP) (kummerModelHom hP) s hs
        (kummerModelHom_bc_bound hP s) (hι s hs))
    rw [F.h2 s hs, map_mul]
    exact cone_H4 hB x

end Stage

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
