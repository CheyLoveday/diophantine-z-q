import ZInQKernel.Contrib.OneProof.MsProp96.Start
import ZInQKernel.Contrib.OneProof.MsProp96.Finite

/-!
# The actual start stage has fibre dimension one at all but finitely many height-one primes

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`: "Semicontinuity
bounds that kernel by the central dimension one" (tex 4934), the paragraph "Height-one
regularity" (tex 4976–4993), and "Whenever the dimension exceeds one, one or two switches give a
strict drop by two" (tex 5157–5158).

Everything here is about the actual objects: the limit model `limitCx A` over `Λ`, its image
`startCx A 𝔭` over `Λ_𝔭`, and the actual start stage `actualStartStage A 𝔭 h𝔭 hne` obtained by
cancelling the degree-zero and degree-three disks.

PROVED here:

* linear algebra over a field: `le_rank_iff_exists_minor` (the rank is at least `r` iff some
  `r × r` minor is nonzero), `rank_map_le_rank_map_fractionRing` (the rank of a reduction is at
  most the generic rank), `matrix_rank_add_finrank_ker` (rank–nullity),
  `rank_fromBlocks_zero_zero_zero`, `rank_eq_rank_of_adapted` (the rank of `d¹` equals the rank of
  the surviving block in adapted bases);
* `CancelData.rank_map_d1`: for any cancellation datum and any ring map to a field, the rank of
  the image of `d¹` equals the rank of the image of the surviving block (independent of the
  adapted bases);
* **`actualStartStage_fiberDim`**: the fibre dimension of the actual start stage at `𝔭` plus the
  rank of `d¹ ⊗ k(𝔭)` (the limit model reduced along `Λ → Λ_𝔭 → k(𝔭)`) is `m₁ + 1`;
* **`limitCx_rank_generic`**: over `Frac Λ` the rank of `d¹` is `m₁` (from `u_prim ≠ 0`, by the
  cancellation over the fraction field and its rank-one generic kernel);
* `exists_minor_limitCx`: a nonzero `m₁ × m₁` minor of `d¹` over `Λ`;
* `actualStartStage_fiberDim_eq_one_of_not_mem`: at a height-one prime not containing that
  minor, the fibre dimension is one;
* **`finite_exceptional_actual`**: the height-one primes at which the fibre dimension of the
  actual start stage differs from one form a finite set;
* **`regularAt_uPrimG_of_fiberDim`**: at a height-one prime with fibre dimension one,
  `u_prim` is regular (terminal integrality).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsProp96

open Matrix Module
open NumberField IsDedekindDomain IsLocalRing
open Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage toFracAt toFracAt_injective
  one_le_fiberDim_of_primitiveKernel)

/-! ### Rank and minors over a field -/

section RankMinor

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

/-- A matrix of rank at least `r` has `r` linearly independent rows. Kind: PROVED. -/
theorem exists_rows_linearIndependent (A : Matrix m n K) {r : ℕ} (hr : r ≤ A.rank) :
    ∃ f : Fin r → m, LinearIndependent K (A.submatrix f id).row := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.row
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : A.rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hli]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := κ)
    (by rw [Fintype.card_fin]; omega)
  refine ⟨a ∘ e, ?_⟩
  have : (A.submatrix (a ∘ e) id).row = (A.row ∘ a) ∘ e := by
    ext i j; rfl
  rw [this]
  exact hli.comp e e.injective

/-- `r` linearly independent rows have rank `r`. Kind: PROVED. -/
theorem rank_eq_of_rows_linearIndependent {r : ℕ} (B : Matrix (Fin r) n K)
    (h : LinearIndependent K B.row) : B.rank = r := by
  rw [rank_eq_finrank_span_row, finrank_span_eq_card h, Fintype.card_fin]

/-- **Rank and minors**: over a field, the rank of a rectangular matrix is at least `r` iff some
`r × r` minor is nonzero. Kind: PROVED. -/
theorem le_rank_iff_exists_minor (A : Matrix m n K) (r : ℕ) :
    r ≤ A.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (A.submatrix f g).det ≠ 0 := by
  classical
  constructor
  · intro hr
    obtain ⟨f, hf⟩ := exists_rows_linearIndependent A hr
    set B := A.submatrix f id
    have hB : Bᵀ.rank = r := by
      rw [rank_transpose]; exact rank_eq_of_rows_linearIndependent B hf
    obtain ⟨g, hg⟩ := exists_rows_linearIndependent Bᵀ hB.ge
    have hu : IsUnit (Bᵀ.submatrix g id) := linearIndependent_row_iff_isUnit.1 hg
    refine ⟨f, g, ?_⟩
    have : Bᵀ.submatrix g id = (A.submatrix f g)ᵀ := by ext i j; rfl
    rw [this, isUnit_iff_isUnit_det, det_transpose] at hu
    exact hu.ne_zero
  · rintro ⟨f, g, h⟩
    have hu : IsUnit (A.submatrix f g) := (isUnit_iff_isUnit_det _).2 (Ne.isUnit h)
    calc r = (A.submatrix f g).rank := by rw [rank_of_isUnit _ hu, Fintype.card_fin]
      _ ≤ A.rank := rank_submatrix_le A f g

/-- **The rank of a reduction is at most the generic rank**: for a domain `R`, a ring map `f`
from `R` to a field and a matrix over `R`, the rank of its image under `f` is at most the rank of
its image in `Frac R`. Kind: PROVED. -/
theorem rank_map_le_rank_map_fractionRing {R : Type*} [CommRing R] [IsDomain R] {k : Type*}
    [Field k] (f : R →+* k) (A : Matrix m n R) :
    (A.map f).rank ≤ (A.map (algebraMap R (FractionRing R))).rank := by
  obtain ⟨p, q, h⟩ := (le_rank_iff_exists_minor (A.map f) _).1 le_rfl
  refine (le_rank_iff_exists_minor _ _).2 ⟨p, q, ?_⟩
  rw [submatrix_map, show ((A.submatrix p q).map f).det = f (A.submatrix p q).det from
    (RingHom.map_det _ _).symm] at h
  rw [submatrix_map, show ((A.submatrix p q).map (algebraMap R (FractionRing R))).det =
    algebraMap R (FractionRing R) (A.submatrix p q).det from (RingHom.map_det _ _).symm]
  intro h0
  apply h
  have : (A.submatrix p q).det = 0 :=
    IsFractionRing.injective R (FractionRing R) (by rw [h0, map_zero])
  rw [this, map_zero]

omit [Fintype m] in
/-- Rank–nullity for a matrix over a field. Kind: PROVED. -/
theorem matrix_rank_add_finrank_ker (A : Matrix m n K) :
    A.rank + finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n := by
  rw [← finrank_fintype_fun_eq_card K]
  exact LinearMap.finrank_range_add_finrank_ker A.mulVecLin

end RankMinor

/-! ### The rank of `d¹` in adapted bases -/

section Adapted

variable {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

omit [DecidableEq ι0] [DecidableEq ι3] in
/-- The rank of `[[0, 0], [0, D]]` is the rank of `D`. Kind: PROVED. -/
theorem rank_fromBlocks_zero_zero_zero {R : Type*} [CommRing R] [StrongRankCondition R] {n : ℕ}
    (D : Matrix (Fin n) (Fin n) R) :
    (fromBlocks (0 : Matrix ι3 ι0 R) 0 0 D).rank = D.rank := by
  apply le_antisymm
  · have e : fromBlocks (0 : Matrix ι3 ι0 R) 0 0 D =
        ((fromRows (0 : Matrix ι3 (Fin n) R) (1 : Matrix (Fin n) (Fin n) R) :
          Matrix (ι3 ⊕ Fin n) (Fin n) R) * D) *
        (fromCols (0 : Matrix (Fin n) ι0 R) (1 : Matrix (Fin n) (Fin n) R) :
          Matrix (Fin n) (ι0 ⊕ Fin n) R) := by
      ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Matrix.one_apply]
    rw [e]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have e : D = ((fromCols (0 : Matrix (Fin n) ι3 R) (1 : Matrix (Fin n) (Fin n) R) :
        Matrix (Fin n) (ι3 ⊕ Fin n) R) * fromBlocks (0 : Matrix ι3 ι0 R) 0 0 D) *
        (fromRows (0 : Matrix ι0 (Fin n) R) (1 : Matrix (Fin n) (Fin n) R) :
          Matrix (ι0 ⊕ Fin n) (Fin n) R) := by
      ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
    conv_lhs => rw [e]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

omit [DecidableEq ι0] [DecidableEq ι3] in
/-- **The rank in adapted bases**: if invertible changes of basis bring `M` to `[[0, 0], [0, D]]`,
then `M` and `D` have the same rank. Kind: PROVED. -/
theorem rank_eq_rank_of_adapted {k : Type*} [Field k] {n : ℕ} (M : Matrix ι2 ι1 k)
    (T1 T1i : Matrix ι1 ι1 k) (T2 T2i : Matrix ι2 ι2 k) (h1 : T1 * T1i = 1) (h2 : T2 * T2i = 1)
    (e1 : ι1 ≃ ι0 ⊕ Fin n) (e2 : ι2 ≃ ι3 ⊕ Fin n) (D : Matrix (Fin n) (Fin n) k)
    (hb : (T2 * M * T1i).submatrix e2.symm e1.symm = fromBlocks 0 0 0 D) :
    M.rank = D.rank := by
  have hu1 : IsUnit T1i.det := isUnit_det_of_left_inverse h1
  have hu2 : IsUnit T2.det := isUnit_det_of_right_inverse h2
  calc M.rank = (T2 * M * T1i).rank := by
        rw [rank_mul_eq_left_of_isUnit_det _ _ hu1, rank_mul_eq_right_of_isUnit_det _ _ hu2]
    _ = ((T2 * M * T1i).submatrix e2.symm e1.symm).rank := (rank_submatrix _ _ _).symm
    _ = D.rank := by rw [hb, rank_fromBlocks_zero_zero_zero]

/-- **The rank of `d¹` after any ring map to a field equals that of the surviving block**, for any
cancellation datum (so independent of the adapted bases). Kind: PROVED. -/
theorem CancelData.rank_map_d1 {R : Type*} [CommRing R] {C : FourCx R ι0 ι1 ι2 ι3} {n : ℕ}
    (cd : CancelData C n) {k : Type*} [Field k] (f : R →+* k) :
    (C.d1.map f).rank = (cd.D.map f).rank := by
  apply rank_eq_rank_of_adapted (C.d1.map f) (cd.T1.map f) (cd.T1i.map f) (cd.T2.map f)
    (cd.T2i.map f) ?_ ?_ cd.e1 cd.e2
  · rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.submatrix_map, cd.hb1]
    ext (i | i) (j | j) <;> simp
  · rw [← Matrix.map_mul, cd.h1]; exact Matrix.map_one _ f.map_zero f.map_one
  · rw [← Matrix.map_mul, cd.h2]; exact Matrix.map_one _ f.map_zero f.map_one

end Adapted

/-! ### The actual start stage -/

section Package

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  (A : AddressPackage C D F x Ψ U hU h28 hI)

/-- The reduction map `Λ → Λ_𝔭 → k(𝔭)`. Kind: definition. -/
abbrev phiAt (P : Ideal Lambda) [P.IsPrime] : Lambda →+* ResAt P :=
  (resAt P).comp (algebraMap Lambda (Localization.AtPrime P))

/-- **The fibre dimension of the actual start stage through the limit model** (tex 4976–4993):
at a height-one prime `𝔭`, the fibre dimension of the actual start stage plus the rank of
`d¹ ⊗ k(𝔭)` (the `Λ`-level limit model reduced along `Λ → Λ_𝔭 → k(𝔭)`) is `m₁ + 1`. The right
side does not depend on the adapted bases chosen in the cancellation. Kind: PROVED. -/
theorem actualStartStage_fiberDim (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1)
    (hne : A.uPrimG ≠ 0) :
    (actualStartStage A P hP hne).fiberDim (resAt P) +
        ((limitCx A).d1.map (phiAt P)).rank = A.Q.pre.m1 + 1 := by
  set cd := (startCancel A P hP hne).some
  have hrank : ((limitCx A).d1.map (phiAt P)).rank = (cd.D.map (resAt P)).rank := by
    rw [← cd.rank_map_d1 (resAt P)]
    simp [startCx, fcMap, Matrix.map_map, Function.comp_def]
  have hD : (actualStartStage A P hP hne).D = cd.D := rfl
  rw [hrank, add_comm]
  unfold TwoTermStage.fiberDim
  rw [hD]
  have h := matrix_rank_add_finrank_ker (cd.D.map (resAt P))
  rw [Fintype.card_fin] at h
  exact h

/-- **The generic rank of `d¹` is `m₁`** (tex 4928–4934): over `Frac Λ`, when `u_prim ≠ 0`, the
degree-zero and degree-three disks of the generic limit model cancel and leave a square block of
size `m₁ + 1` whose kernel is spanned by the actual class. Kind: PROVED. -/
theorem limitCx_rank_generic (hne : A.uPrimG ≠ 0) :
    ((limitCx A).d1.map lamToF).rank = A.Q.pre.m1 := by
  set C' := fcMap (limitCx A) lamToF
  obtain ⟨h⟩ := limit_contraction A hne
  have hd0 := injective_d0_of_contraction _ _ _ _ _ h
  have hd2 := injective_d2T_of_contraction _ _ _ _ _ h
  obtain ⟨cd⟩ := nonempty_cancelData C' hd0 hd2 (A.Q.pre.m1 + 1)
    (by simp [Fintype.card_sum]; omega) (by simp [Fintype.card_sum]; omega)
  obtain ⟨hz0, hker, -⟩ := kernel_cancel C' _ _ _ _ h cd.T1 cd.T1i cd.T2 cd.T2i cd.h1 cd.h2 cd.e1
    cd.e2 cd.A0 cd.A3 cd.D cd.hb0 cd.hb1 cd.hb2 cd.hA3
  set v := fun k => (cd.T1 *ᵥ (lamToF ∘ limZ A)) (cd.e1.symm (Sum.inr k))
  have hDv : cd.D *ᵥ v = 0 := cd.hDz (fcMap_hz _ _ (limZ_cycle A))
  have hspan : LinearMap.ker cd.D.mulVecLin = (FractionRing Lambda) ∙ v := by
    ext y
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hy
      obtain ⟨a, rfl⟩ := hker y hy
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      rw [mulVec_smul, hDv, smul_zero]
  have hk : finrank (FractionRing Lambda) (LinearMap.ker cd.D.mulVecLin) = 1 := by
    rw [hspan, finrank_span_singleton hz0]
  have hr := matrix_rank_add_finrank_ker cd.D
  rw [hk, Fintype.card_fin] at hr
  have hc := cd.rank_map_d1 (RingHom.id (FractionRing Lambda))
  simp only [RingHom.coe_id, Matrix.map_id] at hc
  change ((limitCx A).d1.map lamToF).rank = _ at hc
  omega

/-- **A nonzero `m₁ × m₁` minor of `d¹` over `Λ`** (from the generic rank). Kind: PROVED. -/
theorem exists_minor_limitCx (hne : A.uPrimG ≠ 0) :
    ∃ (f : Fin A.Q.pre.m1 → cD2 A.Q.pre.m1 A.Q.pre.m2 0)
      (g : Fin A.Q.pre.m1 → cD1 A.Q.pre.m0 A.Q.pre.m1 0),
      ((limitCx A).d1.submatrix f g).det ≠ 0 := by
  obtain ⟨f, g, h⟩ := (le_rank_iff_exists_minor ((limitCx A).d1.map lamToF) A.Q.pre.m1).1
    (limitCx_rank_generic A hne).ge
  refine ⟨f, g, fun h0 => h ?_⟩
  rw [submatrix_map, show (((limitCx A).d1.submatrix f g).map lamToF).det =
    lamToF ((limitCx A).d1.submatrix f g).det from (RingHom.map_det _ _).symm, h0, map_zero]

/-- **Fibre dimension one away from the minor** (tex 4934, 5157–5158): at a height-one prime not
containing a nonzero `m₁ × m₁` minor of `d¹`, the actual start stage has fibre dimension one.
Kind: PROVED. -/
theorem actualStartStage_fiberDim_eq_one_of_not_mem (P : Ideal Lambda) [P.IsPrime]
    (hP : P.height = 1) (hne : A.uPrimG ≠ 0) (f : Fin A.Q.pre.m1 → cD2 A.Q.pre.m1 A.Q.pre.m2 0)
    (g : Fin A.Q.pre.m1 → cD1 A.Q.pre.m0 A.Q.pre.m1 0)
    (hm : ((limitCx A).d1.submatrix f g).det ∉ P) :
    (actualStartStage A P hP hne).fiberDim (resAt P) = 1 := by
  have hsum := actualStartStage_fiberDim A P hP hne
  have hu : IsUnit (algebraMap Lambda (Localization.AtPrime P)
      ((limitCx A).d1.submatrix f g).det) :=
    IsLocalization.map_units (Localization.AtPrime P) (⟨_, hm⟩ : P.primeCompl)
  have hφ : phiAt P ((limitCx A).d1.submatrix f g).det ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu
  have hge : A.Q.pre.m1 ≤ ((limitCx A).d1.map (phiAt P)).rank := by
    refine (le_rank_iff_exists_minor _ _).2 ⟨f, g, ?_⟩
    rwa [submatrix_map, show (((limitCx A).d1.submatrix f g).map (phiAt P)).det =
      phiAt P ((limitCx A).d1.submatrix f g).det from (RingHom.map_det _ _).symm]
  have hle : ((limitCx A).d1.map (phiAt P)).rank ≤ A.Q.pre.m1 := by
    calc ((limitCx A).d1.map (phiAt P)).rank ≤ ((limitCx A).d1.map lamToF).rank :=
          rank_map_le_rank_map_fractionRing (phiAt P) (limitCx A).d1
      _ = A.Q.pre.m1 := limitCx_rank_generic A hne
  omega

/-- **Finitely many exceptional height-one primes for the actual start stage** (tex 4934,
5157–5158): when `u_prim ≠ 0`, the height-one primes at which the fibre dimension of the actual
start stage differs from one form a finite set (they all contain one nonzero `m₁ × m₁` minor of
`d¹`). Kind: PROVED. -/
theorem finite_exceptional_actual (hne : A.uPrimG ≠ 0) :
    {P : Ideal Lambda | ∃ _ : P.IsPrime, ∃ hP : P.height = 1,
      (actualStartStage A P hP hne).fiberDim (resAt P) ≠ 1}.Finite := by
  obtain ⟨f, g, hm⟩ := exists_minor_limitCx A hne
  refine (finite_heightOne_primes_mem hm).subset ?_
  rintro P ⟨hPr, hP, hdim⟩
  exact ⟨hPr, hP, by_contra fun hmP =>
    hdim (actualStartStage_fiberDim_eq_one_of_not_mem A P hP hne f g hmP)⟩

/-- **Regularity of `u_prim` where the fibre dimension is one** (tex 5159–5189, terminal
integrality). Kind: PROVED. -/
theorem regularAt_uPrimG_of_fiberDim (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1)
    (hne : A.uPrimG ≠ 0) (h1 : (actualStartStage A P hP hne).fiberDim (resAt P) = 1) :
    RegularAt P A.uPrimG :=
  regularAt_of_stage P hP (actualStartStage A P hP hne) h1 (actualStartStage_u A P hP hne)

end Package

end ZInQ.Contrib.OneProof.MsProp96
