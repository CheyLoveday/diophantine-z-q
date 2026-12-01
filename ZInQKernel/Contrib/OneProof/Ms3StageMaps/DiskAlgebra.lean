import ZInQKernel.Contrib.OneProof.MsAppELengths.TwoByTwoLength

/-!
# The singular disks at the moving prime: algebra (lane T5-B)

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5334): at `t = 0`, at either place over the
good split moving prime `r`, replacing the unramified condition by the full condition adds the
singular complex

  `Q_{r,w} = [ℤ₂² --(Φ_r − r)--> ℤ₂²]` in degrees one and two,

with `Φ_r` arithmetic Frobenius on `T`, of trace `a_r` and determinant `r`, and

  `det(Φ_r − r) = r(r + 1 − a_r) = r det(1 − Φ_r)`.

"The singular complexes have zero degree-one cohomology and finite degree-two cokernels of total
length at most `2c_E`." Also tex 3925–3929: "At the moving prime the central Frobenius
determinants are nonzero; their adjugate inverses therefore belong to `A`."

This file proves the algebra behind these sentences.

* **`det_sub_scalar_fin_two`**, **`det_one_sub_fin_two`**, **`det_sub_scalar_eq_mul_det_one_sub`**
  (PROVED): for `Φ ∈ M₂(R)` of trace `a` and determinant `r`,
  `det(Φ − r) = r(r + 1 − a) = r det(1 − Φ)`.
* **`disk_contraction`** (PROVED): `adj(A)` is a contraction of the disk `[Rⁿ --A--> Rⁿ]` up to
  `det A`: `adj(A) A = det(A)·1` (degree one) and `A adj(A) = det(A)·1` (degree two).
* **`diskH1_eq_bot`** (PROVED): over a domain, if `det A ≠ 0` the degree-one cohomology
  `ker A` of the disk vanishes.
* **`length_diskH2_eq`** (PROVED): over `ℤ₂`, for a `2 × 2` matrix with `det A ≠ 0`, the
  degree-two cohomology `coker A` has `ℤ₂`-length exactly `v₂(det A)` (finite).
* **`length_two_disks_le`** (PROVED): two such disks with `v₂(det) ≤ c` have total degree-two
  length at most `2c`.
* **`frobDisk_H1_eq_bot`**, **`length_frobDisk_H2`** (PROVED): the singular disk
  `[ℤ₂² --(Φ − r)--> ℤ₂²]` for `Φ` of trace `a` and determinant `r` with `r(r + 1 − a) ≠ 0`.

The upper bound `ℓ(coker A) ≤ ℓ(ℤ₂/(det A))` is the repository's two-generator elimination
(`ZInQ.Manuscript.MsAppELengths.length_le_det`); equality follows from
`A adj(A) = det(A)·1`, multiplicativity of cokernel lengths for injective maps, and the same bound
for `adj(A)`.

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageMaps

open Matrix

section Frobenius

variable {R : Type*} [CommRing R]

/-- **`det(Φ − r) = r(r + 1 − a)`** for `Φ ∈ M₂(R)` of trace `a` and determinant `r`
(tex 5327–5331). PROVED. -/
theorem det_sub_scalar_fin_two (Φ : Matrix (Fin 2) (Fin 2) R) (a r : R) (ha : Φ.trace = a)
    (hr : Φ.det = r) : (Φ - r • (1 : Matrix (Fin 2) (Fin 2) R)).det = r * (r + 1 - a) := by
  rw [det_fin_two] at hr ⊢
  rw [trace_fin_two] at ha
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero, sub_zero]
  rw [← ha, ← hr]
  ring

/-- **`det(1 − Φ) = r + 1 − a`** for `Φ ∈ M₂(R)` of trace `a` and determinant `r`. PROVED. -/
theorem det_one_sub_fin_two (Φ : Matrix (Fin 2) (Fin 2) R) (a r : R) (ha : Φ.trace = a)
    (hr : Φ.det = r) : ((1 : Matrix (Fin 2) (Fin 2) R) - Φ).det = r + 1 - a := by
  rw [det_fin_two] at hr ⊢
  rw [trace_fin_two] at ha
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  rw [← ha, ← hr]
  ring

/-- **`det(Φ − r) = r det(1 − Φ)`** (tex 5329–5330). PROVED. -/
theorem det_sub_scalar_eq_mul_det_one_sub (Φ : Matrix (Fin 2) (Fin 2) R) (a r : R)
    (ha : Φ.trace = a) (hr : Φ.det = r) :
    (Φ - r • (1 : Matrix (Fin 2) (Fin 2) R)).det =
      r * ((1 : Matrix (Fin 2) (Fin 2) R) - Φ).det := by
  rw [det_sub_scalar_fin_two Φ a r ha hr, det_one_sub_fin_two Φ a r ha hr]

end Frobenius

section Disk

variable {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R]

/-- Degree-one cohomology of the disk `[Rⁿ --A--> Rⁿ]` (degrees one and two): `ker A`.
Definition. -/
abbrev DiskH1 (A : Matrix n n R) : Submodule R (n → R) := LinearMap.ker A.mulVecLin

/-- Degree-two cohomology of the disk `[Rⁿ --A--> Rⁿ]`: `coker A`. Definition. -/
abbrev DiskH2 (A : Matrix n n R) : Type := (n → R) ⧸ LinearMap.range A.mulVecLin

/-- **The adjugate contracts the disk up to `det A`**: with `h = adj(A)` from degree two to
degree one, `h d = det(A)·1` in degree one and `d h = det(A)·1` in degree two (tex 3925–3926).
PROVED. -/
theorem disk_contraction (A : Matrix n n R) :
    A.adjugate * A = A.det • (1 : Matrix n n R) ∧ A * A.adjugate = A.det • (1 : Matrix n n R) :=
  ⟨adjugate_mul A, mul_adjugate A⟩

/-- Over a domain, a matrix of nonzero determinant acts injectively. PROVED. -/
theorem mulVec_injective_of_det_ne_zero [IsDomain R] (A : Matrix n n R) (hA : A.det ≠ 0) :
    Function.Injective A.mulVec := by
  intro v w hvw
  have h := congrArg A.adjugate.mulVec hvw
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, adjugate_mul, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h
  exact smul_right_injective _ hA h

/-- **Zero degree-one cohomology** of a disk of nonzero determinant over a domain
(tex 5333). PROVED. -/
theorem diskH1_eq_bot [IsDomain R] (A : Matrix n n R) (hA : A.det ≠ 0) : DiskH1 A = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_zero A] at hv
  rw [Submodule.mem_bot]
  exact mulVec_injective_of_det_ne_zero A hA hv

/-- The cokernel of a scalar matrix: `range (x·1) = (x)ⁿ`. PROVED. -/
theorem range_smul_one (x : R) :
    LinearMap.range (x • (1 : Matrix n n R)).mulVecLin =
      Submodule.pi Set.univ (fun _ : n => (Ideal.span {x} : Submodule R R)) := by
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    Submodule.mem_pi, Set.mem_univ, true_implies, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨w, rfl⟩ i
    exact ⟨w i, by simp [mul_comm]⟩
  · intro h
    choose w hw using h
    exact ⟨w, funext fun i => by simp [← hw i, mul_comm]⟩

/-- `ℓ(coker (x·1)) = #n · ℓ(R/(x))`. PROVED. -/
theorem length_diskH2_smul_one (x : R) :
    Module.length R (DiskH2 (x • (1 : Matrix n n R))) =
      ENat.card n * Module.length R (R ⧸ Ideal.span {x}) := by
  rw [((Submodule.quotEquivOfEq _ _ (range_smul_one x)).trans
    (Submodule.quotientPi _)).length_eq, Module.length_pi]

omit [DecidableEq n] in
/-- **Cokernel lengths multiply**: `0 → coker B --A--> coker AB → coker A → 0` is exact when `A`
is injective, so `ℓ(coker AB) = ℓ(coker A) + ℓ(coker B)`. PROVED. -/
theorem length_diskH2_mul (A B : Matrix n n R) (hA : Function.Injective A.mulVec) :
    Module.length R (DiskH2 (A * B)) =
      Module.length R (DiskH2 A) + Module.length R (DiskH2 B) := by
  have hle : LinearMap.range B.mulVecLin ≤
      (LinearMap.range (A * B).mulVecLin).comap A.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    exact ⟨w, by simp [Matrix.mulVec_mulVec]⟩
  have hle' : LinearMap.range (A * B).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    exact ⟨B.mulVec w, by simp [Matrix.mulVec_mulVec]⟩
  let f : DiskH2 B →ₗ[R] DiskH2 (A * B) := Submodule.mapQ _ _ A.mulVecLin hle
  let g : DiskH2 (A * B) →ₗ[R] DiskH2 A := Submodule.factor hle'
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    induction y using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk (A.mulVecLin v) = 0 at hy
      rw [Submodule.Quotient.mk_eq_zero] at hy ⊢
      obtain ⟨w, hw⟩ := hy
      refine ⟨w, hA ?_⟩
      simpa [Matrix.mulVec_mulVec] using hw
  have hg : Function.Surjective g := Submodule.factor_surjective _
  have hex : Function.Exact f g := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H v =>
      constructor
      · intro hy
        change Submodule.Quotient.mk v = 0 at hy
        rw [Submodule.Quotient.mk_eq_zero] at hy
        obtain ⟨w, rfl⟩ := hy
        exact ⟨Submodule.Quotient.mk w, rfl⟩
      · rintro ⟨z, hz⟩
        rw [← hz]
        induction z using Submodule.Quotient.induction_on with
        | H w =>
          change Submodule.Quotient.mk (A.mulVecLin w) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨w, rfl⟩
  rw [Module.length_eq_add_of_exact f g hf hg hex, add_comm]

end Disk

section TwoAdic

open ZInQ.Manuscript.MsAppELengths

/-- `ℤ₂` has infinite length over itself. PROVED. -/
theorem length_padicInt_top : Module.length ℤ_[2] ℤ_[2] = ⊤ := by
  by_contra h
  have hfin := (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp h)).2
  have : IsArtinianRing ℤ_[2] := hfin
  exact IsDiscreteValuationRing.not_isField ℤ_[2] (IsArtinianRing.isField_of_isDomain ℤ_[2])

/-- `ℓ(ℤ₂/(2)) = 1`. PROVED. -/
theorem length_quot_two : Module.length ℤ_[2] (ℤ_[2] ⧸ Ideal.span {(2 : ℤ_[2])}) = 1 := by
  rw [Module.length_eq_one_iff]
  have hm : Ideal.span {(2 : ℤ_[2])} = IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; norm_num
  rw [hm]
  exact isSimpleModule_iff_isCoatom.mpr
    (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal _))

/-- `ℓ(ℤ₂/(2ᵏ)) = k`. PROVED. -/
theorem length_quot_two_pow (k : ℕ) :
    Module.length ℤ_[2] (ℤ_[2] ⧸ Ideal.span {(2 : ℤ_[2]) ^ k}) = k := by
  induction k with
  | zero =>
    rw [pow_zero, Ideal.span_singleton_one]
    simp
  | succ k ih =>
    rw [pow_succ, length_quot_mul length_padicInt_top, ih, length_quot_two]
    push_cast
    rfl

/-- **`ℓ(ℤ₂/(x)) = v₂(x)`** for `x ≠ 0`. PROVED. -/
theorem length_quot_eq_valuation (x : ℤ_[2]) (hx : x ≠ 0) :
    Module.length ℤ_[2] (ℤ_[2] ⧸ Ideal.span {x}) = x.valuation := by
  conv_lhs => rw [PadicInt.unitCoeff_spec hx]
  rw [Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff hx).isUnit]
  exact_mod_cast length_quot_two_pow x.valuation

/-- **Two-generator bound**: `ℓ(coker A) ≤ ℓ(ℤ₂/(det A))` for `A ∈ M₂(ℤ₂)`, by the repository's
elimination lemma `length_le_det`. PROVED. -/
theorem length_diskH2_le (A : Matrix (Fin 2) (Fin 2) ℤ_[2]) :
    Module.length ℤ_[2] (DiskH2 A) ≤ Module.length ℤ_[2] (ℤ_[2] ⧸ Ideal.span {A.det}) := by
  set N := LinearMap.range A.mulVecLin
  have hgen : ∀ z : DiskH2 A, ∃ c d : ℤ_[2],
      z = c • N.mkQ (Pi.single 0 1) + d • N.mkQ (Pi.single 1 1) := by
    intro z
    obtain ⟨v, rfl⟩ := N.mkQ_surjective z
    refine ⟨v 0, v 1, ?_⟩
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  have hrel : ∀ j : Fin 2, A 0 j • N.mkQ (Pi.single 0 1) + A 1 j • N.mkQ (Pi.single 1 1) =
      (0 : DiskH2 A) := by
    intro j
    rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec_single]
  have h := length_le_det length_padicInt_top ValuationRing.dvd_total (N.mkQ (Pi.single 0 1))
    (N.mkQ (Pi.single 1 1)) hgen (A 0 0) (A 1 0) (A 0 1) (A 1 1) (hrel 0) (hrel 1)
  rwa [show A 0 0 * A 1 1 - A 1 0 * A 0 1 = A.det by rw [det_fin_two]; ring] at h

/-- **The degree-two cohomology of a `2 × 2` disk over `ℤ₂` has length `v₂(det A)`**
(tex 5333–5334). PROVED. -/
theorem length_diskH2_eq (A : Matrix (Fin 2) (Fin 2) ℤ_[2]) (hA : A.det ≠ 0) :
    Module.length ℤ_[2] (DiskH2 A) = A.det.valuation := by
  have hmul := length_diskH2_mul A A.adjugate (mulVec_injective_of_det_ne_zero A hA)
  rw [mul_adjugate, length_diskH2_smul_one, length_quot_eq_valuation _ hA] at hmul
  have h1 := length_diskH2_le A
  have h2 := length_diskH2_le A.adjugate
  rw [length_quot_eq_valuation _ hA] at h1
  rw [det_adjugate, Fintype.card_fin, show 2 - 1 = 1 from rfl, pow_one,
    length_quot_eq_valuation _ hA] at h2
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hmul
  generalize Module.length ℤ_[2] (DiskH2 A) = a at *
  generalize Module.length ℤ_[2] (DiskH2 A.adjugate) = b at *
  lift a to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1
  lift b to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h2
  norm_cast at hmul h1 h2 ⊢
  omega

/-- The degree-two cohomology of a disk of nonzero determinant has finite length. PROVED. -/
theorem length_diskH2_ne_top (A : Matrix (Fin 2) (Fin 2) ℤ_[2]) (hA : A.det ≠ 0) :
    Module.length ℤ_[2] (DiskH2 A) ≠ ⊤ := by
  rw [length_diskH2_eq A hA]
  exact ENat.natCast_ne_top _

/-- **Two disks with `v₂(det) ≤ c` have total degree-two length at most `2c`** (tex 5332–5334).
PROVED. -/
theorem length_two_disks_le (A B : Matrix (Fin 2) (Fin 2) ℤ_[2]) (hA : A.det ≠ 0)
    (hB : B.det ≠ 0) (c : ℕ) (hvA : A.det.valuation ≤ c) (hvB : B.det.valuation ≤ c) :
    Module.length ℤ_[2] (DiskH2 A × DiskH2 B) ≤ 2 * c := by
  rw [Module.length_prod, length_diskH2_eq A hA, length_diskH2_eq B hB]
  norm_cast
  omega

/-- **The singular disk `[ℤ₂² --(Φ − r)--> ℤ₂²]` has zero degree-one cohomology** when
`r(r + 1 − a) ≠ 0`, for `Φ` of trace `a` and determinant `r` (tex 5318–5333). PROVED. -/
theorem frobDisk_H1_eq_bot (Φ : Matrix (Fin 2) (Fin 2) ℤ_[2]) (a r : ℤ_[2]) (ha : Φ.trace = a)
    (hr : Φ.det = r) (hne : r * (r + 1 - a) ≠ 0) :
    DiskH1 (Φ - r • (1 : Matrix (Fin 2) (Fin 2) ℤ_[2])) = ⊥ :=
  diskH1_eq_bot _ (by rw [det_sub_scalar_fin_two Φ a r ha hr]; exact hne)

/-- **The singular disk's degree-two cohomology has length `v₂(r(r + 1 − a))`** (tex 5318–5334).
PROVED. -/
theorem length_frobDisk_H2 (Φ : Matrix (Fin 2) (Fin 2) ℤ_[2]) (a r : ℤ_[2]) (ha : Φ.trace = a)
    (hr : Φ.det = r) (hne : r * (r + 1 - a) ≠ 0) :
    Module.length ℤ_[2] (DiskH2 (Φ - r • (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]))) =
      (r * (r + 1 - a)).valuation := by
  rw [length_diskH2_eq _ (by rw [det_sub_scalar_fin_two Φ a r ha hr]; exact hne),
    det_sub_scalar_fin_two Φ a r ha hr]

end TwoAdic

end ZInQ.Contrib.OneProof.Ms3StageMaps
