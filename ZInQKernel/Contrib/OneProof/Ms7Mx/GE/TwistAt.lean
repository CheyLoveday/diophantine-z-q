import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.StageAt

/-!
# G-E, E4.3–E4.4: the χ_h-twisted stage at `(h, r)` and the χ-weighted base point

Manuscript `diophantine_zq.tex`, tex 3289–3295 (twisted sums) and 3912–3916:

> The split norm relation gives an actual finite-stage boundary `z_i(0) − L m_i j_i(b_h) = d v_i`,
> `m_i = a_{r_i} − 2χ_h(r_i)` (4.5).

The genus character `χ_h` is the sign of a square root `s ∈ H_h` of an element of `K` (for the
address character `h_x`, `√h_x ∈ H_h` is `GenusAt`). This file:

* `sqrtSign`, **`sqrtChar`** (definitions), `sqrtChar_spec`, `sqrtChar_eq_one` (PROVED): the
  character `δ ↦ ±1`, `δ s = ±s`, of any Galois group fixing `s²`;
* `chiF` on `Gal(F/K)`, `chiH` on `Gal(H_h/K)` (definitions); `chiF_lifth` (PROVED: compatible with
  the lifts), `chiF_N` (PROVED: trivial on `N = Gal(F/H_h)`);
* **E4.4.** **`basePointχ`** (definition): `P^χ = Σ_{ρ ∈ Gal(H_h/K)} χ_h(ρ) ρ y_h ∈ E(H_h)`,
  independent of `r`; `inclPt`, `inclPt_galAct`, **`twisted_hP`** (PROVED: its image in `E(F)`
  is the `χ`-weighted sum over the lifts);
* **E4.3.** **`stageWχ_eq`** (PROVED): `Σ_{δ ∈ Gal(F/K)} χ_h(δ) δ y_{hr} = (a_r − 2χ_h(σ_r)) P^χ`
  in `E(F)`, from main's `HeegnerAlgebra.B1b_twisted_split_norm` and `stage_hnorm_at`;
* `twistAct` (definition), **`twistedStageAt`** (definition): the stage as a `SplitNormStage` at
  `P^χ` with the twisted action, `a = ε a_r`, `ε = χ_h(σ_r)`; `twistedStageAt_a` (PROVED);
  `twistedStageAt_m` (PROVED): `ε (a − 2) = a_r − 2ε`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Manuscript.RC.BaseZeroAssembly
open ZInQ.Contrib.OneProof.MsHeegnerStages
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields NumberField
open WeierstrassCurve WeierstrassCurve.Affine IntermediateField

open Classical

/-! ### The sign character of a square root -/

section Char

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A `K`-automorphism sends a square root of an element of `K` to `±` itself (PROVED). -/
theorem apply_sqrt_eq_or (s : L) (a : K) (hs : s ^ 2 = algebraMap K L a) (δ : L ≃ₐ[K] L) :
    δ s = s ∨ δ s = -s := by
  have h : (δ s) ^ 2 = s ^ 2 := by rw [← map_pow, hs, AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

/-- The sign `δ s = ±s` (definition). -/
def sqrtSign (s : L) (δ : L ≃ₐ[K] L) : ℤˣ := if δ s = s then 1 else -1

theorem sqrtSign_spec (s : L) (a : K) (hs : s ^ 2 = algebraMap K L a) (δ : L ≃ₐ[K] L) :
    δ s = ((sqrtSign s δ : ℤ) : L) * s := by
  unfold sqrtSign
  split_ifs with h
  · simp [h]
  · rcases apply_sqrt_eq_or s a hs δ with h' | h'
    · exact absurd h' h
    · simp [h']

theorem units_eq_of_mul [CharZero L] (s : L) (hs0 : s ≠ 0) {u v : ℤˣ}
    (h : ((u : ℤ) : L) * s = ((v : ℤ) : L) * s) : u = v :=
  Units.ext (Int.cast_injective (mul_right_cancel₀ hs0 h))

/-- **The quadratic character of `s`** (definition): `δ ↦ ±1` with `δ s = ±s`. -/
def sqrtChar [CharZero L] (s : L) (a : K) (hs : s ^ 2 = algebraMap K L a) (hs0 : s ≠ 0) :
    (L ≃ₐ[K] L) →* ℤˣ where
  toFun := sqrtSign s
  map_one' := by simp [sqrtSign]
  map_mul' δ₁ δ₂ := by
    apply units_eq_of_mul s hs0
    rw [← sqrtSign_spec s a hs, AlgEquiv.mul_apply, sqrtSign_spec s a hs δ₂, map_mul, map_intCast,
      sqrtSign_spec s a hs δ₁]
    push_cast
    ring

theorem sqrtChar_spec [CharZero L] (s : L) (a : K) (hs : s ^ 2 = algebraMap K L a) (hs0 : s ≠ 0)
    (δ : L ≃ₐ[K] L) : δ s = ((sqrtChar s a hs hs0 δ : ℤ) : L) * s :=
  sqrtSign_spec s a hs δ

theorem sqrtChar_eq_one [CharZero L] (s : L) (a : K) (hs : s ^ 2 = algebraMap K L a)
    (hs0 : s ≠ 0) {δ : L ≃ₐ[K] L} (h : δ s = s) : sqrtChar s a hs hs0 δ = 1 := by
  change sqrtSign s δ = 1
  simp [sqrtSign, h]

end Char

/-! ### The genus character on the stage -/

section Genus

variable {K : Type} [Field K] [NumberField K]

/-- The intermediate fields have characteristic zero (PROVED; used as a local instance). -/
theorem charZero_sub (H : IntermediateField K (SeparableClosure K)) : CharZero H :=
  charZero_of_injective_algebraMap (algebraMap K H).injective

attribute [local instance] charZero_sub

variable {c r : ℕ} [NeZero c] [NeZero r] {s : ringField K c} {a : K}

theorem inclh_sq (hs : s ^ 2 = algebraMap K _ a) :
    (inclh K c r s) ^ 2 = algebraMap K (stageFieldAt K c r) a := by
  rw [← map_pow, hs, AlgHom.commutes]

theorem inclh_ne_zero (hs0 : s ≠ 0) : inclh K c r s ≠ 0 :=
  (map_ne_zero_iff _ (inclh_injective (K := K) c r)).mpr hs0

variable (r) in
/-- **`χ_h` on `Gal(F/K)`** (definition). -/
def chiF (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) :
    (stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) →* ℤˣ :=
  sqrtChar (inclh K c r s) a (inclh_sq hs) (inclh_ne_zero hs0)

/-- **`χ_h` on `Gal(H_h/K)`** (definition). -/
def chiH (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) :
    (ringField K c ≃ₐ[K] ringField K c) →* ℤˣ :=
  sqrtChar s a hs hs0

/-- **`χ_h` is compatible with the lifts** (PROVED). -/
theorem chiF_lifth (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0)
    (ρ : ringField K c ≃ₐ[K] ringField K c) :
    chiF r hs hs0 (lifth K c r ρ) = chiH hs hs0 ρ := by
  have h1 := sqrtChar_spec (inclh K c r s) a (inclh_sq hs) (inclh_ne_zero hs0) (lifth K c r ρ)
  have h2 := sqrtChar_spec s a hs hs0 ρ
  rw [lifth_spec, h2, map_mul, map_intCast] at h1
  exact (units_eq_of_mul _ (inclh_ne_zero hs0) h1).symm

/-- **`χ_h` is trivial on `N = Gal(F/H_h)`** (PROVED). -/
theorem chiF_N (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0)
    (n : stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) (hn : n ∈ baseSubgroupAt K c r) :
    chiF r hs hs0 n = 1 :=
  sqrtChar_eq_one _ _ _ _ (hn s)

end Genus

/-! ### E4.4: the χ-weighted base point -/

section Base

variable {K : Type} [Field K] [NumberField K]
variable {E : WeierstrassCurve ℚ} {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
  {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E}

attribute [local instance] charZero_sub

variable {c : ℕ} [NeZero c] {s : ringField K c} {a : K}

/-- **`P^χ = Σ_{ρ ∈ Gal(H_h/K)} χ_h(ρ) ρ y_h ∈ E(H_h)`** (definition; independent of `r`). -/
def basePointχ (hA : FullAnchor E K p ι κ D) (hcop : c.Coprime (D.N * D.DK.natAbs))
    (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) : (E.baseChange (ringField K c)).toAffine.Point :=
  ∑ ρ : ringField K c ≃ₐ[K] ringField K c,
    ((chiH hs hs0 ρ : ℤˣ) : ℤ) • galAct E ρ (anchorPt hA c hcop)

variable (E) in
/-- `E(H_h) ⊆ E(F)` (definition). -/
def inclPt (c r : ℕ) [NeZero c] [NeZero r] :
    (E.baseChange (ringField K c)).toAffine.Point →+
      (E.baseChange (stageFieldAt K c r)).toAffine.Point :=
  Point.map (W' := E.toAffine) ((inclh K c r).restrictScalars ℚ)

theorem inclPt_injective (c r : ℕ) [NeZero c] [NeZero r] :
    Function.Injective (inclPt (K := K) E c r) :=
  Point.map_injective _

/-- The inclusion intertwines `ρ` and its lift (PROVED). -/
theorem inclPt_galAct (r : ℕ) [NeZero r] (ρ : ringField K c ≃ₐ[K] ringField K c)
    (Y : (E.baseChange (ringField K c)).toAffine.Point) :
    inclPt E c r (galAct E ρ Y) = galAct E (lifth K c r ρ) (inclPt E c r Y) := by
  rw [galAct_apply, galAct_apply]
  exact map_map_eq_of_comp E _ _ _ _ (fun z => (lifth_spec c r ρ z).symm) Y

/-- **The image of `P^χ` in `E(F)` is the χ-weighted sum over the lifts** (PROVED). -/
theorem twisted_hP (hA : FullAnchor E K p ι κ D) {r : ℕ} [NeZero r] (hadm : D.Admissible c r)
    (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) :
    inclPt E c r (basePointχ hA (admissible_coprime_d hadm) hs hs0) =
      ∑ t ∈ Finset.univ.image (lifth K c r),
        ((chiF r hs hs0 t : ℤˣ) : ℤ) • galAct E t (stageYh hA c r hadm) := by
  rw [Finset.sum_image (fun ρ _ ρ' _ h => lifth_injective (K := K) c r h), basePointχ, map_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [map_zsmul, inclPt_galAct, chiF_lifth]
  rfl

end Base

/-! ### E4.3: the twisted weighted point -/

section Twisted

variable {K : Type} [Field K] [NumberField K]
variable {E : WeierstrassCurve ℚ} {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
  {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E}

attribute [local instance] charZero_sub

variable {c r : ℕ} [NeZero c] [NeZero r] {s : ringField K c} {a : K}

/-- **`stageWχ_eq`** (PROVED; tex 3912–3916): in `E(F)`,
`Σ_{δ ∈ Gal(F/K)} χ_h(δ) δ y_{hr} = (a_r − 2χ_h(σ_r)) P^χ`. -/
theorem stageWχ_eq (hN : D.NormRelations) (hA : FullAnchor E K p ι κ D)
    (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1)
    (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) :
    ∑ δ, ((chiF r hs hs0 δ : ℤˣ) : ℤ) • galAct E δ (stageYhr hA c r hadm) =
      ((E.LFunction r : ℤ) - 2 * ((chiF r hs hs0 (stageFrobAt hA hadm hspl) : ℤˣ) : ℤ)) •
        inclPt E c r (basePointχ hA (admissible_coprime_d hadm) hs hs0) := by
  let _ := stageCommGroupAt K c r
  have hnorm := stage_hnorm_at hN hA hadm hspl
  have h := @ZInQ.Manuscript.RC.HeegnerAlgebra.B1b_twisted_split_norm
    (stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) ℤ
    (E.baseChange (stageFieldAt K c r)).toAffine.Point (stageCommGroupAt K c r) _ _ _ _ _
    (galAct E) (baseSubgroupAt K c r) _ (Finset.univ.image (lifth K c r))
    (lifth_transversal (K := K) c r) (chiF r hs hs0) (chiF_N hs hs0) (stageYhr hA c r hadm)
    (stageYh hA c r hadm) (stageYh_fixed hA c r hadm) (E.LFunction r) (stageFrobAt hA hadm hspl)
    hnorm
  rw [h, twisted_hP hA hadm hs hs0, Int.units_inv_eq_self, Int.cast_id]
  congr 1
  ring

end Twisted

/-! ### The twisted stage as a `SplitNormStage` -/

section Stage

/-- **The twisted action** `δ ↦ θ(δ) · act(δ)` (definition). -/
def twistAct {Δ P : Type} [Group Δ] [AddCommGroup P] (θ : Δ →* ℤˣ)
    (act : Δ →* Module.End ℤ P) : Δ →* Module.End ℤ P where
  toFun δ := ((θ δ : ℤˣ) : ℤ) • act δ
  map_one' := by simp
  map_mul' δ₁ δ₂ := by
    rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

theorem twistAct_apply {Δ P : Type} [Group Δ] [AddCommGroup P] (θ : Δ →* ℤˣ)
    (act : Δ →* Module.End ℤ P) (δ : Δ) (y : P) :
    twistAct θ act δ y = ((θ δ : ℤˣ) : ℤ) • act δ y :=
  rfl

variable {K : Type} [Field K] [NumberField K]
variable {E : WeierstrassCurve ℚ} {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ}
  {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E}

attribute [local instance] charZero_sub

variable {c r : ℕ} [NeZero c] [NeZero r] {s : ringField K c} {a : K}

/-- `ε = χ_h(σ_r)` (definition). -/
def epsAt (hA : FullAnchor E K p ι κ D) (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1)
    (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) : ℤˣ :=
  chiF r hs hs0 (stageFrobAt hA hadm hspl)

variable (E r) in
/-- The `χ_h`-twisted Galois action on `E(F)` (definition). -/
def actχ (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) :
    (stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) →*
      Module.End ℤ (E.baseChange (stageFieldAt K c r)).toAffine.Point :=
  twistAct (chiF r hs hs0) (galAct E)

theorem actχ_apply (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0)
    (δ : stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r)
    (y : (E.baseChange (stageFieldAt K c r)).toAffine.Point) :
    actχ E r hs hs0 δ y = ((chiF r hs hs0 δ : ℤˣ) : ℤ) • galAct E δ y :=
  rfl

theorem units_mul_self (u : ℤˣ) : (u : ℤ) * u = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- The twisted norm relation (PROVED). -/
theorem twisted_hnorm (hN : D.NormRelations) (hA : FullAnchor E K p ι κ D)
    (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1)
    (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) :
    ∑ n ∈ Finset.univ.filter (· ∈ baseSubgroupAt K c r),
        actχ E r hs hs0 n
          (((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) • stageYhr hA c r hadm) =
      (((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) * E.LFunction r) • stageYh hA c r hadm -
        actχ E r hs hs0 (stageFrobAt hA hadm hspl) (stageYh hA c r hadm) -
        actχ E r hs hs0 (stageFrobAt hA hadm hspl)⁻¹
          (stageYh hA c r hadm) := by
  have hN' := stage_hnorm_at hN hA hadm hspl
  have hsum : ∑ n ∈ Finset.univ.filter (· ∈ baseSubgroupAt K c r),
      actχ E r hs hs0 n
        (((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) • stageYhr hA c r hadm) =
      ((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) •
        ∑ n ∈ Finset.univ.filter (· ∈ baseSubgroupAt K c r), galAct E n (stageYhr hA c r hadm) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_filter] at hn
    rw [actχ_apply, chiF_N hs hs0 n hn.2, Units.val_one, one_smul, map_zsmul]
  rw [hsum, hN', actχ_apply, actχ_apply, map_inv (chiF r hs hs0), Int.units_inv_eq_self]
  change _ = _ - ((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) • _ -
    ((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) • _
  rw [smul_sub, smul_sub, smul_smul]

/-- The twisted trace, in the form of the stage (PROVED). -/
theorem twisted_hW (hN : D.NormRelations) (hA : FullAnchor E K p ι κ D)
    (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1)
    (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) :
    inclPt E c r ((((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) * E.LFunction r - 2) •
        basePointχ hA (admissible_coprime_d hadm) hs hs0) =
      ∑ δ, actχ E r hs hs0 δ
        (((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) • stageYhr hA c r hadm) := by
  have hW := stageWχ_eq hN hA hadm hspl hs hs0
  have hsum : ∑ δ, actχ E r hs hs0 δ
      (((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) • stageYhr hA c r hadm) =
      ((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) •
        ∑ δ, ((chiF r hs hs0 δ : ℤˣ) : ℤ) • galAct E δ (stageYhr hA c r hadm) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [actχ_apply, map_zsmul, smul_comm]
  rw [hsum, hW, smul_smul, map_zsmul]
  congr 1
  have hε := units_mul_self (epsAt hA hadm hspl hs hs0)
  unfold epsAt at hε ⊢
  linear_combination (2 : ℤ) * hε

/-- **The χ_h-twisted stage at `(h, r)` as a `SplitNormStage` at `P^χ`** (definition): the
twisted action, `y_1 = y_h`, `y_r = ε y_{hr}`, `a = ε a_r`, `σ = σ_r`, `W = (a − 2) P^χ`. -/
def twistedStageAt (hN : D.NormRelations) (hA : FullAnchor E K p ι κ D)
    (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1)
    (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) :
    SplitNormStage (basePointχ hA (admissible_coprime_d hadm) hs hs0) :=
  letI := stageCommGroupAt K c r
  { Pt := (E.baseChange (stageFieldAt K c r)).toAffine.Point
    Δ := stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r
    act := actχ E r hs hs0
    N := baseSubgroupAt K c r
    T := Finset.univ.image (lifth K c r)
    hT := lifth_transversal (K := K) c r
    y1 := stageYh hA c r hadm
    hy1 := fun n hn => by
      rw [actχ_apply, chiF_N hs hs0 n hn, Units.val_one, one_smul]
      exact stageYh_fixed hA c r hadm n hn
    yr := ((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) • stageYhr hA c r hadm
    a := ((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) * E.LFunction r
    σ := stageFrobAt hA hadm hspl
    hnorm := twisted_hnorm hN hA hadm hspl hs hs0
    incl := inclPt E c r
    hincl := inclPt_injective (K := K) c r
    hP := twisted_hP hA hadm hs hs0
    W := (((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) * E.LFunction r - 2) •
      basePointχ hA (admissible_coprime_d hadm) hs hs0
    hW := twisted_hW hN hA hadm hspl hs hs0 }

theorem twistedStageAt_a (hN : D.NormRelations) (hA : FullAnchor E K p ι κ D)
    (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1)
    (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) :
    (twistedStageAt hN hA hadm hspl hs hs0).a =
      ((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) * E.LFunction r :=
  rfl

/-- **The multiplier**: `ε (a − 2) = a_r − 2χ_h(σ_r)` (PROVED). -/
theorem twistedStageAt_m (hN : D.NormRelations) (hA : FullAnchor E K p ι κ D)
    (hadm : D.Admissible c r) (hspl : jacobiSym D.DK r = 1)
    (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0) :
    ((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) * ((twistedStageAt hN hA hadm hspl hs hs0).a - 2) =
      E.LFunction r - 2 * ((epsAt hA hadm hspl hs hs0 : ℤˣ) : ℤ) := by
  rw [twistedStageAt_a]
  have hε := units_mul_self (epsAt hA hadm hspl hs hs0)
  linear_combination (E.LFunction r : ℤ) * hε

end Stage

end ZInQ.Contrib.OneProof.Ms7Mx.GE
