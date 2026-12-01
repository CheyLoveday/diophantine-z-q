import ZInQKernel.Contrib.CloudB3RC53.Torsion.Nakayama
import ZInQKernel.Contrib.CloudB3RC53.Torsion.KummerDisks
import ZInQKernel.Contrib.OneProof.RC.Wiring.KmCoordBilinear
import ZInQKernel.Contrib.OneProof.RC.Central.Smith
import ZInQKernel.Contrib.OneProof.GenuineSelmerB.CentralAug
import ZInQKernel.Contrib.OneProof.GenuineSelmerB.Lift

/-!
# Lemma `ex:arith-base-zero` on a four-term model: the DVR core

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376). Put `A = Λ_(t)`
with residue field `k` and fraction field `F`. Use the actual finite free primitive complex
`C⁰ → C¹ → C² → C³` over `A`, its retained class `z` and functional `λ` (both integral). If the
central dimensions are `(0,1,1,0)` (tex 4350–4352) and the central cycle vanishes (tex 4345–4348),
then the generic Knudsen–Mumford coordinate of `[z] ⊗ [λ]` is regular at `(t)` and zero at the
centre (tex 4353–4369).

This is the four-term form of the base-zero core: the complex is not assumed to be a square
two-term model. The proof follows the text.

* Generic ranks (semicontinuity and Euler characteristic, tex 4355–4359): with central ranks
  `(r̄⁰, r̄¹, r̄²)` the generic ranks satisfy `r⁰ = r̄⁰`, `r² = r̄²`, `r¹ ∈ {r̄¹, r̄¹ + 1}`.
* Acyclic case (`r¹ = r̄¹ + 1`): the generic `H¹` vanishes, so `z` is a generic boundary and the
  coordinate is `0` (tex 4361).
* Case `(1,1)` (`r¹ = r̄¹`, no disk with `r > 0` at `d¹`, tex 4362–4364): a central cycle `z̄'`
  that is not a boundary and a central closed functional `λ̄'` that is not a coboundary lift to an
  integral cycle `z'` and an integral closed functional `λ'` (`exists_lift_of_mulVec_eq_zero`);
  the central augmented complex of `(z̄', λ̄')` is exact (`aug_isExact_of_centralRanks`), so by
  derived Nakayama (`nakayama_contraction`) the integral augmented complex of `(z', λ')` is
  contractible ("integral determinant base change", tex 4364–4367). Its contraction writes
  `z = c z' + d⁰ y` and `λ = c' λ' + μ d²` with `c, c' ∈ A`, and the coordinate is
  `c c' · (−τ)` with `τ ∈ A` the integral torsion. Reducing `z = c z' + d⁰ y` at the centre,
  `z̄ = 0` forces `c ∈ 𝔪` (tex 4367–4369).

Main results: `fourMap`, `contrMap`, `tau_mapRing`, `aug_toBased_map`,
**`fourTerm_baseZero_core`**.

Kinds: definitions and PROVED.
-/

namespace ZInQ.Contrib.OneProof.GenuineSelmerB

open Matrix ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.Wiring (kmCoord_congr kmCoord_add_boundary kmCoord_add_coboundary
  kmCoord_smul_smul kmCoord_boundary cycle_add_boundary closed_add_coboundary cycle_smul
  closed_smul)

/-! ### Coefficient change -/

section Map

variable {R S : Type*} [CommRing R] [CommRing S]
variable {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]

/-- **Coefficient change of a four-term complex** along a ring map. Definition. -/
def fourMap (φ : R →+* S) (C : FourCx R ι0 ι1 ι2 ι3) : FourCx S ι0 ι1 ι2 ι3 where
  d0 := C.d0.map φ
  d1 := C.d1.map φ
  d2 := C.d2.map φ
  d10 := by rw [← Matrix.map_mul, C.d10, Matrix.map_zero _ (map_zero φ)]
  d21 := by rw [← Matrix.map_mul, C.d21, Matrix.map_zero _ (map_zero φ)]

omit [Fintype ι0] [Fintype ι3] in
/-- A cycle maps to a cycle. PROVED. -/
theorem fourMap_cycle (φ : R →+* S) (C : FourCx R ι0 ι1 ι2 ι3) {z : ι1 → R}
    (hz : C.d1 *ᵥ z = 0) : (fourMap φ C).d1 *ᵥ (fun i => φ (z i)) = 0 := by
  funext i
  change (C.d1.map φ *ᵥ (φ ∘ z)) i = 0
  rw [← RingHom.map_mulVec, hz, Pi.zero_apply, map_zero]

omit [Fintype ι0] [Fintype ι3] in
/-- A closed functional maps to a closed functional. PROVED. -/
theorem fourMap_closed (φ : R →+* S) (C : FourCx R ι0 ι1 ι2 ι3) {lam : ι2 → R}
    (hlam : lam ᵥ* C.d1 = 0) : (fun i => φ (lam i)) ᵥ* (fourMap φ C).d1 = 0 := by
  funext j
  change ((φ ∘ lam) ᵥ* C.d1.map φ) j = 0
  rw [← RingHom.map_vecMul, hlam, Pi.zero_apply, map_zero]

variable {κe κo : Type*} [Fintype κe] [Fintype κo] [DecidableEq κe] [DecidableEq κo]

/-- **Coefficient change of a contraction.** Definition. -/
def contrMap (φ : R →+* S) {C : BasedCx R κe κo} (h : Contraction C) :
    Contraction (C.map φ) where
  hOE := h.hOE.map φ
  hEO := h.hEO.map φ
  deg_hOE i j hne := h.deg_hOE i j fun h0 => hne (by simp [h0])
  deg_hEO i j hne := h.deg_hEO i j fun h0 => hne (by simp [h0])
  htpy_E := by
    change C.dEO.map φ * h.hOE.map φ + h.hEO.map φ * C.dOE.map φ = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ), h.htpy_E,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  htpy_O := by
    change C.dOE.map φ * h.hEO.map φ + h.hOE.map φ * C.dEO.map φ = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ), h.htpy_O,
      Matrix.map_one _ (map_zero φ) (map_one φ)]

/-- **The torsion commutes with coefficient change.** PROVED. -/
theorem tau_mapRing (φ : R →+* S) (C : BasedCx R κe κo) (h : Contraction C) (σ : κe ≃ κo) :
    tau (C.map φ) (contrMap φ h) σ = φ (tau C h σ) := by
  unfold tau
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [BasedCx.map, contrMap]

omit [DecidableEq κe] [DecidableEq κo] in
/-- Coefficient change of a based complex in two steps. PROVED. -/
theorem basedMap_map {T : Type*} [CommRing T] (φ : R →+* S) (ψ : S →+* T)
    (C : BasedCx R κe κo) : (C.map φ).map ψ = C.map (ψ.comp φ) :=
  BasedCx.ext' rfl rfl (by ext i j; simp [BasedCx.map]) (by ext i j; simp [BasedCx.map])

omit [DecidableEq κe] [DecidableEq κo] in
/-- Equal ring maps give equal coefficient changes. PROVED. -/
theorem basedMap_congr {φ ψ : R →+* S} (h : ∀ x, φ x = ψ x) (C : BasedCx R κe κo) :
    C.map φ = C.map ψ :=
  BasedCx.ext' rfl rfl (by ext i j; simp [BasedCx.map, h]) (by ext i j; simp [BasedCx.map, h])

/-- **The augmented complex commutes with coefficient change.** PROVED. -/
theorem aug_toBased_map (φ : R →+* S) (C : FourCx R ι0 ι1 ι2 ι3) (z : ι1 → R) (lam : ι2 → R)
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0) :
    (C.aug z lam hz hlam).toBased.map φ =
      ((fourMap φ C).aug (fun i => φ (z i)) (fun i => φ (lam i)) (fourMap_cycle φ C hz)
        (fourMap_closed φ C hlam)).toBased := by
  refine BasedCx.ext' rfl rfl ?_ ?_
  · ext i j
    rcases i with i | (i | i) <;> rcases j with (j | j) | j <;>
      simp [BasedCx.map, FourCx.toBased, FourCx.aug, fourMap]
  · ext i j
    rcases i with (i | i) | i <;> rcases j with j | (j | j) <;>
      simp [BasedCx.map, FourCx.toBased, FourCx.aug, fourMap]

end Map

/-! ### Exactness read off a contraction -/

section Exact

variable {R : Type*} [CommRing R]
variable {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

/-- **A contraction of the augmented complex decomposes every cycle**:
`z = c z' + d⁰ y`. PROVED. -/
theorem cycle_decomp (C : FourCx R ι0 ι1 ι2 ι3) {z' : ι1 → R} {lam' : ι2 → R}
    (hz' : C.d1 *ᵥ z' = 0) (hlam' : lam' ᵥ* C.d1 = 0)
    (h : Contraction (C.aug z' lam' hz' hlam').toBased) {z : ι1 → R} (hz : C.d1 *ᵥ z = 0) :
    ∃ (c : R) (y : ι0 → R), z = c • z' + C.d0 *ᵥ y := by
  obtain ⟨x, hx⟩ := ((C.aug z' lam' hz' hlam').toBased.isExact_of_contraction h).2
    (Sum.elim z 0) (by
      funext k
      rcases k with (k | k) | k
      · simp [FourCx.toBased, FourCx.aug, mulVec, dotProduct, Fintype.sum_sum_type]
      · simp [FourCx.toBased, FourCx.aug, mulVec, dotProduct, Fintype.sum_sum_type]
      · have := congrFun hz k
        simpa [FourCx.toBased, FourCx.aug, mulVec, dotProduct, Fintype.sum_sum_type] using this)
  refine ⟨x (Sum.inl (Sum.inr ())), fun j => x (Sum.inl (Sum.inl j)), ?_⟩
  funext i
  have := congrFun hx (Sum.inl i)
  simp only [FourCx.toBased, FourCx.aug, fromBlocks_mulVec, Sum.elim_inl,
    zero_mulVec, add_zero] at this
  rw [← this]
  simp [mulVec, dotProduct, Fintype.sum_sum_type, mul_comm, add_comm]

/-- **A contraction of the augmented complex decomposes every closed functional**:
`λ = c' λ' + μ d²`. PROVED. -/
theorem closed_decomp (C : FourCx R ι0 ι1 ι2 ι3) {z' : ι1 → R} {lam' : ι2 → R}
    (hz' : C.d1 *ᵥ z' = 0) (hlam' : lam' ᵥ* C.d1 = 0)
    (h : Contraction (C.aug z' lam' hz' hlam').toBased) {lam : ι2 → R}
    (hlam : lam ᵥ* C.d1 = 0) :
    ∃ (c : R) (μ : ι3 → R), lam = c • lam' + μ ᵥ* C.d2 := by
  set B := (C.aug z' lam' hz' hlam').toBased
  set u : (ι0 ⊕ Unit) ⊕ ι2 → R := Sum.elim 0 lam
  have hu : u ᵥ* B.dEO = 0 := by
    funext k
    rcases k with k | k
    · have := congrFun hlam k
      simpa [u, B, FourCx.toBased, FourCx.aug, vecMul, dotProduct, Fintype.sum_sum_type]
        using this
    · simp [u, B, FourCx.toBased, FourCx.aug, vecMul, dotProduct, Fintype.sum_sum_type]
  set w := u ᵥ* h.hEO
  have hw : w ᵥ* B.dOE = u := by
    have e := congrArg (u ᵥ* ·) h.htpy_E
    simp only [vecMul_add, ← vecMul_vecMul, hu, zero_vecMul, zero_add, vecMul_one] at e
    exact e
  refine ⟨w (Sum.inr (Sum.inr ())), fun l => w (Sum.inr (Sum.inl l)), ?_⟩
  funext i
  have := congrFun hw (Sum.inr i)
  simp only [u, Sum.elim_inr] at this
  rw [← this]
  simp [B, FourCx.toBased, FourCx.aug, vecMul, dotProduct, Fintype.sum_sum_type, mul_comm,
    add_comm]

end Exact

/-! ### The DVR core on a four-term model -/

section Core

variable {A F k : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field F]
  [Algebra A F] [IsFractionRing A F] [Field k]

/-- **Semicontinuity of rank** for matrices with arbitrary finite index types (reindexing of the
DVR statement `rank_map_residue_le`). PROVED. -/
theorem rank_map_residue_le' (ρ : A →+* k) {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q A) : (M.map ρ).rank ≤ (M.map (algebraMap A F)).rank := by
  have e1 := Fintype.equivFin p
  have e2 := Fintype.equivFin q
  have h := ZInQ.Manuscript.RC.Central.rank_map_residue_le (F := F) ρ
    (M.submatrix e1.symm e2.symm)
  have r1 : ((M.submatrix e1.symm e2.symm).map ρ).rank = (M.map ρ).rank :=
    rank_submatrix (M.map ρ) e1.symm e2.symm
  have r2 : ((M.submatrix e1.symm e2.symm).map (algebraMap A F)).rank =
      (M.map (algebraMap A F)).rank :=
    rank_submatrix (M.map (algebraMap A F)) e1.symm e2.symm
  omega

variable {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

/-- The residue field is identified with `k` through `ρ`. Definition. -/
noncomputable def residueEquivOf (ρ : A →+* k) (hρ : ∀ x ∈ IsLocalRing.maximalIdeal A, ρ x = 0)
    (hs : Function.Surjective ρ) : IsLocalRing.ResidueField A ≃+* k :=
  RingEquiv.ofBijective (Ideal.Quotient.lift (IsLocalRing.maximalIdeal A) ρ hρ)
    ⟨RingHom.injective _, fun y => by
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨IsLocalRing.residue A x, rfl⟩⟩

theorem residueEquivOf_residue (ρ : A →+* k) (hρ : ∀ x ∈ IsLocalRing.maximalIdeal A, ρ x = 0)
    (hs : Function.Surjective ρ) (x : A) :
    residueEquivOf ρ hρ hs (IsLocalRing.residue A x) = ρ x := rfl

/-- **Derived Nakayama through `ρ`**: a based complex over `A` whose reduction along `ρ` is
contractible is contractible. PROVED. -/
theorem nakayama_contraction' (ρ : A →+* k) (hρ : ∀ x ∈ IsLocalRing.maximalIdeal A, ρ x = 0)
    (hs : Function.Surjective ρ) {κe κo : Type*} [Fintype κe] [Fintype κo] [DecidableEq κe]
    [DecidableEq κo] (B : BasedCx A κe κo) (hk : Contraction (B.map ρ)) :
    Nonempty (Contraction B) := by
  set e := residueEquivOf ρ hρ hs
  have h1 := contrMap e.symm.toRingHom hk
  rw [basedMap_map] at h1
  have heq : B.map (e.symm.toRingHom.comp ρ) = B.map (IsLocalRing.residue A) :=
    basedMap_congr (fun x => by
      change e.symm (ρ x) = IsLocalRing.residue A x
      rw [← residueEquivOf_residue ρ hρ hs x, RingEquiv.symm_apply_apply]) B
  rw [heq] at h1
  exact nakayama_contraction B h1

/-- **Lemma `ex:arith-base-zero`, the DVR core on a four-term model** (tex 4330–4376). Let `A`
be a DVR with fraction field `F` (`ι = algebraMap A F`) and a surjective residue map
`ρ : A → k` killing the maximal ideal. Let `C⁰ → C¹ → C² → C³` be a complex of finite free
`A`-modules with central dimensions `(0,1,1,0)` (`CentralRanks (C ⊗ k)`, tex 4350–4352), `z` an
integral cycle and `λ` an integral closed functional (tex 4343–4344); the central cycle `ρ(z)` is
not assumed to vanish. Then the generic coordinate of `[z] ⊗ [λ]` is `ι(a)` for some `a ∈ A`
(regular at the centre, tex 4353–4367), and its central value is `ρ(a) = φ(ρ(z))` for a
`k`-linear functional `φ` on the central degree-one term that vanishes on the central boundaries
`d⁰ w` (tex 4367–4369). With `ρ(z) = 0` (tex 4345–4348) this gives `ρ(a) = 0`; that is
`fourTerm_baseZero` below. PROVED. -/
theorem fourTerm_baseZero_core (ρ : A →+* k) (hρ : ∀ x ∈ IsLocalRing.maximalIdeal A, ρ x = 0)
    (hs : Function.Surjective ρ) (C : FourCx A ι0 ι1 ι2 ι3) (hcent : CentralRanks (fourMap ρ C))
    {z : ι1 → A} {lam : ι2 → A} (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) :
    ∃ a : A, kmCoord (fourMap (algebraMap A F) C) (fun i => algebraMap A F (z i))
        (fun i => algebraMap A F (lam i)) (fourMap_cycle _ C hz) (fourMap_closed _ C hlam) σ =
        algebraMap A F a ∧ ∃ φ : (ι1 → k) →ₗ[k] k, (∀ w, φ ((fourMap ρ C).d0 *ᵥ w) = 0) ∧
          ρ a = φ (fun i => ρ (z i)) := by
  classical
  set ι := algebraMap A F
  set CF := fourMap ι C
  set Ck := fourMap ρ C
  -- the generic ranks
  have s0 : (C.d0.map ρ).rank ≤ (C.d0.map ι).rank := rank_map_residue_le' (F := F) ρ C.d0
  have w0 : (C.d0.map ι).rank ≤ Fintype.card ι0 := rank_le_card_width _
  have w01 : (C.d0.map ι).rank + (C.d1.map ι).rank ≤ Fintype.card ι1 :=
    rank_add_rank_le_of_mul_eq_zero CF.d1 CF.d0 CF.d10
  have c0 : (C.d0.map ρ).rank = Fintype.card ι0 := hcent.h0
  have c1 : (C.d0.map ρ).rank + (C.d1.map ρ).rank + 1 = Fintype.card ι1 := hcent.h1
  have hzF0 : CF.d1 *ᵥ (fun i => ι (z i)) = 0 := fourMap_cycle ι C hz
  have hlF0 : (fun i => ι (lam i)) ᵥ* CF.d1 = 0 := fourMap_closed ι C hlam
  by_cases hcase : (C.d1.map ι).rank ≤ (C.d1.map ρ).rank
  · -- case `(1,1)`: no disk with `r > 0` at `d¹`
    obtain ⟨zb, hzb, hzb'⟩ := hcent.exists_cycle
    obtain ⟨lb, hlb, hlb'⟩ := hcent.exists_closed
    obtain ⟨z', hz', hz'r⟩ := exists_lift_of_mulVec_eq_zero (F := F) ρ hρ hs C.d1 hcase zb hzb
    obtain ⟨lam', hlam', hlam'r⟩ :=
      exists_lift_of_vecMul_eq_zero (F := F) ρ hρ hs C.d1 hcase lb hlb
    -- the central augmented complex is exact, hence contractible
    have hexk := aug_isExact_of_centralRanks hcent (fourMap_cycle ρ C hz')
      (fourMap_closed ρ C hlam') (by rw [hz'r]; exact hzb') (by rw [hlam'r]; exact hlb')
    obtain ⟨hk⟩ := exists_contraction _ (FourCx.isExact_toBased _ hexk)
    rw [← aug_toBased_map ρ C z' lam' hz' hlam'] at hk
    obtain ⟨h⟩ := nakayama_contraction' ρ hρ hs _ hk
    -- the decompositions
    obtain ⟨c, y, hzc⟩ := cycle_decomp C hz' hlam' h hz
    obtain ⟨c', μ, hlc⟩ := closed_decomp C hz' hlam' h hlam
    -- the central reduction of the decomposition, and a functional detecting `z̄'`
    have e' : (fun i => ρ (z i)) = ρ c • zb + Ck.d0 *ᵥ fun j => ρ (y j) := by
      rw [hzc, ← hz'r]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
      rw [RingHom.map_mulVec]
      rfl
    have hzbr : zb ∉ LinearMap.range Ck.d0.mulVecLin := by
      rintro ⟨w, hw⟩
      exact hzb' w hw
    obtain ⟨f, hf, hfr⟩ := Submodule.exists_le_ker_of_notMem hzbr
    -- the generic coordinate
    have hzF : (fun i => ι (z i)) = ι c • (fun i => ι (z' i)) + CF.d0 *ᵥ fun j => ι (y j) := by
      rw [hzc]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
      rw [RingHom.map_mulVec]
      rfl
    have hlF : (fun i => ι (lam i)) = ι c' • (fun i => ι (lam' i)) +
        (fun l => ι (μ l)) ᵥ* CF.d2 := by
      rw [hlc]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
      rw [RingHom.map_vecMul]
      rfl
    have hz'F : CF.d1 *ᵥ (fun i => ι (z' i)) = 0 := fourMap_cycle ι C hz'
    have hl'F : (fun i => ι (lam' i)) ᵥ* CF.d1 = 0 := fourMap_closed ι C hlam'
    have hτ : kmCoord CF (fun i => ι (z' i)) (fun i => ι (lam' i)) hz'F hl'F σ =
        -ι (tau _ h σ) := by
      unfold kmCoord
      rw [← aug_toBased_map ι C z' lam' hz' hlam', ← tau_eq_torsion _ (contrMap ι h) σ, tau_mapRing]
    have hZ := cycle_add_boundary CF (cycle_smul CF hz'F (ι c)) fun j => ι (y j)
    have hL := closed_add_coboundary CF (closed_smul CF hl'F (ι c')) fun l => ι (μ l)
    refine ⟨-(c * c' * tau _ h σ), ?_, (-(ρ c' * ρ (tau _ h σ)) / f zb) • f, fun w => ?_, ?_⟩
    · rw [kmCoord_congr CF hzF0 hZ hlF0 hL hzF hlF σ,
        kmCoord_add_boundary CF (cycle_smul CF hz'F (ι c)) hL σ,
        kmCoord_add_coboundary CF (cycle_smul CF hz'F (ι c)) (closed_smul CF hl'F (ι c')) σ,
        kmCoord_smul_smul CF hz'F hl'F σ, hτ]
      simp only [map_neg, map_mul]
      ring
    · have : Ck.d0 *ᵥ w ∈ LinearMap.ker f := hfr ⟨w, rfl⟩
      rw [LinearMap.mem_ker] at this
      simp [this]
    · have hfy : f (Ck.d0 *ᵥ fun j => ρ (y j)) = 0 := by
        have : Ck.d0 *ᵥ (fun j => ρ (y j)) ∈ LinearMap.ker f := hfr ⟨_, rfl⟩
        exact this
      rw [e', LinearMap.smul_apply, map_add, map_smul, hfy, add_zero, smul_eq_mul, smul_eq_mul]
      field_simp
      simp only [map_neg, map_mul]
      ring
  · -- acyclic case: `z` is a generic boundary
    have hrk : (C.d0.map ι).rank + (C.d1.map ι).rank = Fintype.card ι1 := by omega
    have hle : LinearMap.range CF.d0.mulVecLin ≤ LinearMap.ker CF.d1.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      change CF.d1 *ᵥ (CF.d0 *ᵥ x) = 0
      rw [mulVec_mulVec, CF.d10, zero_mulVec]
    have hk := finrank_ker_add_rank CF.d1
    have hmem := mem_of_le_of_finrank_le hle (by
      change _ ≤ (C.d0.map ι).rank
      change _ + (C.d1.map ι).rank = _ at hk
      omega) (show (fun i => ι (z i)) ∈ LinearMap.ker CF.d1.mulVecLin from hzF0)
    obtain ⟨w, hw⟩ := hmem
    change CF.d0 *ᵥ w = _ at hw
    have hb : CF.d1 *ᵥ (CF.d0 *ᵥ w) = 0 := by rw [hw]; exact hzF0
    refine ⟨0, ?_, 0, fun _ => rfl, by simp⟩
    rw [kmCoord_congr CF hzF0 hb hlF0 hlF0 hw.symm rfl σ, kmCoord_boundary CF hlF0 σ w hb,
      map_zero]

/-- **The base-zero conclusion on a four-term model** (tex 4345–4369): if moreover the central
cycle vanishes, the generic coordinate is `ι(a)` with `ρ(a) = 0`. PROVED. -/
theorem fourTerm_baseZero (ρ : A →+* k) (hρ : ∀ x ∈ IsLocalRing.maximalIdeal A, ρ x = 0)
    (hs : Function.Surjective ρ) (C : FourCx A ι0 ι1 ι2 ι3) (hcent : CentralRanks (fourMap ρ C))
    {z : ι1 → A} {lam : ι2 → A} (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0)
    (hz0 : ∀ i, ρ (z i) = 0) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) :
    ∃ a : A, kmCoord (fourMap (algebraMap A F) C) (fun i => algebraMap A F (z i))
        (fun i => algebraMap A F (lam i)) (fourMap_cycle _ C hz) (fourMap_closed _ C hlam) σ =
        algebraMap A F a ∧ ρ a = 0 := by
  obtain ⟨a, ha, φ, -, hφ⟩ := fourTerm_baseZero_core (F := F) ρ hρ hs C hcent hz hlam σ
  refine ⟨a, ha, ?_⟩
  rw [hφ, show (fun i => ρ (z i)) = 0 from funext hz0, map_zero]

end Core

end ZInQ.Contrib.OneProof.GenuineSelmerB
