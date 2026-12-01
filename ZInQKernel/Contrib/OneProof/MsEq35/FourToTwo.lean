import Mathlib

/-!
# Cancelling the degree-zero and degree-three disks of a four-term finite free complex over a local ring

Consider a complex of finite free modules over a commutative local ring `R`
`R^{a0} --d0--> R^{a1} --d1--> R^{a2} --d2--> R^{a3}`
whose residual `H^0` and `H^3` vanish, i.e. `d0` is residually injective (has a residual left
inverse) and `d2` is residually surjective (has a residual right inverse). Then the complex
is homotopy equivalent to a two-term complex `R^{b1} --D--> R^{b2}` in degrees 1, 2.
We construct `D` together with explicit chain maps `ι1, π1, ι2, π2` and show that cycles and
closed functionals are transported faithfully. With Euler characteristic zero the two-term
complex is square.

## Strategy
* Residual one-sided inverses lift to genuine ones: `L * d0` is congruent to `1`, so its
  determinant is a unit.
* A left inverse `L` of `d0` splits `R^{a1} = ker L ⊕ im d0`; `ker L` is finite projective,
  hence free over the local ring, of rank `a1 - a0`. Dually for `d2`.
* `D` is the compression `π2 * d1 * ι1`; the complex identities `d1 * d0 = 0`,
  `d2 * d1 = 0` make `ι` and `π` chain maps.
-/

namespace ZInQ.Manuscript.MsEq35

open Matrix

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- residual left inverse: `L * d0 ≡ 1` modulo the maximal ideal -/
def ResLeftInv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (d0 : Matrix m n R) : Prop :=
  ∃ L : Matrix n m R, ∀ i j, (L * d0 - 1 : Matrix n n R) i j ∈ IsLocalRing.maximalIdeal R

/-- residual right inverse -/
def ResRightInv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (d2 : Matrix m n R) : Prop :=
  ∃ Rt : Matrix n m R, ∀ i j, (d2 * Rt - 1 : Matrix m m R) i j ∈ IsLocalRing.maximalIdeal R

/-- A square matrix congruent to the identity modulo the maximal ideal has unit determinant. -/
theorem isUnit_det_of_sub_one_mem {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R)
    (hM : ∀ i j, (M - 1 : Matrix n n R) i j ∈ IsLocalRing.maximalIdeal R) : IsUnit M.det := by
  have hmap : (IsLocalRing.residue R).mapMatrix M = 1 := by
    ext i j
    have h := hM i j
    rw [← IsLocalRing.residue_eq_zero_iff, Matrix.sub_apply, map_sub, sub_eq_zero] at h
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, h]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  have hdet : IsLocalRing.residue R M.det = 1 := by
    rw [RingHom.map_det, hmap, Matrix.det_one]
  by_contra h
  have hm : M.det ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)
  rw [← IsLocalRing.residue_eq_zero_iff] at hm
  rw [hm] at hdet
  exact zero_ne_one hdet

theorem exists_leftInv_of_resLeftInv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {d0 : Matrix m n R} (h : ResLeftInv d0) : ∃ L : Matrix n m R, L * d0 = 1 := by
  obtain ⟨L, hL⟩ := h
  have hu := isUnit_det_of_sub_one_mem (L * d0) hL
  refine ⟨(L * d0)⁻¹ * L, ?_⟩
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu]

theorem exists_rightInv_of_resRightInv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {d2 : Matrix m n R} (h : ResRightInv d2) : ∃ Rt : Matrix n m R, d2 * Rt = 1 := by
  obtain ⟨Rt, hR⟩ := h
  have hu := isUnit_det_of_sub_one_mem (d2 * Rt) hR
  refine ⟨Rt * (d2 * Rt)⁻¹, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu]

/-- If `B * A = 1`, the complementary idempotent `1 - A * B` factors through a free module of
rank `n - k`: `ι * π = 1 - A * B` and `π * ι = 1`. -/
theorem exists_split {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) (B : Matrix (Fin k) (Fin n) R)
    (hBA : B * A = 1) : ∃ b : ℕ, b + k = n ∧ ∃ ι : Matrix (Fin n) (Fin b) R,
      ∃ π : Matrix (Fin b) (Fin n) R, π * ι = 1 ∧ ι * π = 1 - A * B := by
  classical
  set f := Matrix.toLin' A with hf
  set g := Matrix.toLin' B with hg
  have hgf : ∀ v, g (f v) = v := by
    intro v
    simp only [f, g, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  set K := LinearMap.ker g with hK
  have hmem : ∀ x, ((LinearMap.id - f ∘ₗ g : (Fin n → R) →ₗ[R] (Fin n → R)) x) ∈ K := by
    intro x
    simp [K, hgf]
  let s : (Fin n → R) →ₗ[R] K := LinearMap.codRestrict K (LinearMap.id - f ∘ₗ g : (Fin n → R) →ₗ[R] (Fin n → R)) hmem
  have hs : ∀ x, (s x : Fin n → R) = x - f (g x) := fun x => rfl
  have hsi : s ∘ₗ K.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    have hy : g y = 0 := LinearMap.mem_ker.1 y.2
    simp [hs, hy]
  let φ : (Fin n → R) ≃ₗ[R] K × (Fin k → R) :=
    LinearEquiv.ofLinearMap (LinearMap.prod s g)
      (K.subtype ∘ₗ LinearMap.fst R K (Fin k → R) + f ∘ₗ LinearMap.snd R K (Fin k → R))
      (by
        apply LinearMap.ext
        rintro ⟨y, v⟩
        have hy : g y = 0 := LinearMap.mem_ker.1 y.2
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp [hs, hy, hgf]
        · simp [hy, hgf])
      (by
        apply LinearMap.ext
        intro x
        simp [hs])
  have : Module.Projective R K := Module.Projective.of_split K.subtype s hsi
  have : Module.Finite R K :=
    Module.Finite.of_surjective s (fun y => ⟨y, LinearMap.congr_fun hsi y⟩)
  have : Module.Free R K := Module.free_of_flat_of_isLocalRing
  have hrank : Module.finrank R K + k = n := by
    have h := φ.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  set b := Module.finrank R K
  let e : K ≃ₗ[R] (Fin b → R) := (Module.finBasis R K).equivFun
  refine ⟨b, hrank, LinearMap.toMatrix' (K.subtype ∘ₗ e.symm.toLinearMap),
    LinearMap.toMatrix' (e.toLinearMap ∘ₗ s), ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun hsi (e.symm v)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h
    simp [h]
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    simp [hs, f, g, Matrix.toLin'_apply, Matrix.mulVec_mulVec]

/-- The two-term reduction with its chain maps. -/
structure FourToTwo {a0 a1 a2 a3 : ℕ} (d0 : Matrix (Fin a1) (Fin a0) R)
    (d1 : Matrix (Fin a2) (Fin a1) R) (d2 : Matrix (Fin a3) (Fin a2) R) where
  b1 : ℕ
  b2 : ℕ
  hb1 : b1 + a0 = a1
  hb2 : b2 + a3 = a2
  D : Matrix (Fin b2) (Fin b1) R
  ι1 : Matrix (Fin a1) (Fin b1) R
  π1 : Matrix (Fin b1) (Fin a1) R
  ι2 : Matrix (Fin a2) (Fin b2) R
  π2 : Matrix (Fin b2) (Fin a2) R
  hπι1 : π1 * ι1 = 1
  hπι2 : π2 * ι2 = 1
  hcommπ : π2 * d1 = D * π1
  hcommι : d1 * ι1 = ι2 * D
  hπd0 : π1 * d0 = 0
  hd2ι : d2 * ι2 = 0
  /-- cycles killed by `π1` are boundaries (so `π1` is injective on `H^1`) -/
  hexact : ∀ z : Fin a1 → R, d1 *ᵥ z = 0 → π1 *ᵥ z = 0 → ∃ x, z = d0 *ᵥ x
  /-- closed functionals killed by `ι2` are coboundaries (dually) -/
  hexact' : ∀ l : Fin a2 → R, l ᵥ* d1 = 0 → l ᵥ* ι2 = 0 → ∃ y : Fin a3 → R, l = y ᵥ* d2

theorem nonempty_fourToTwo {a0 a1 a2 a3 : ℕ} (d0 : Matrix (Fin a1) (Fin a0) R)
    (d1 : Matrix (Fin a2) (Fin a1) R) (d2 : Matrix (Fin a3) (Fin a2) R)
    (h10 : d1 * d0 = 0) (h21 : d2 * d1 = 0) (hL : ResLeftInv d0) (hR : ResRightInv d2) :
    Nonempty (FourToTwo d0 d1 d2) := by
  obtain ⟨L, hL⟩ := exists_leftInv_of_resLeftInv hL
  obtain ⟨Rt, hRt⟩ := exists_rightInv_of_resRightInv hR
  obtain ⟨b1, hb1, ι1, π1, hπι1, hιπ1⟩ := exists_split d0 L hL
  obtain ⟨b2, hb2, ι2, π2, hπι2, hιπ2⟩ := exists_split Rt d2 hRt
  have hL' : ∀ {c : ℕ} (X : Matrix (Fin a0) (Fin c) R), L * (d0 * X) = X := by
    intro c X; rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
  have hRt' : ∀ {c : ℕ} (X : Matrix (Fin a3) (Fin c) R), d2 * (Rt * X) = X := by
    intro c X; rw [← Matrix.mul_assoc, hRt, Matrix.one_mul]
  have h10' : ∀ {c : ℕ} (X : Matrix (Fin a0) (Fin c) R), d1 * (d0 * X) = 0 := by
    intro c X; rw [← Matrix.mul_assoc, h10, Matrix.zero_mul]
  have h21' : ∀ {c : ℕ} (X : Matrix (Fin a1) (Fin c) R), d2 * (d1 * X) = 0 := by
    intro c X; rw [← Matrix.mul_assoc, h21, Matrix.zero_mul]
  have hπd0 : π1 * d0 = 0 := by
    calc π1 * d0 = π1 * (ι1 * π1) * d0 := by rw [← Matrix.mul_assoc, hπι1, Matrix.one_mul]
      _ = 0 := by
        rw [hιπ1]
        simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hL]
  have hd2ι : d2 * ι2 = 0 := by
    calc d2 * ι2 = d2 * (ι2 * π2) * ι2 := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hπι2, Matrix.mul_one]
      _ = 0 := by
        rw [hιπ2]
        simp [Matrix.mul_sub, hRt']
  refine ⟨⟨b1, b2, hb1, hb2, π2 * d1 * ι1, ι1, π1, ι2, π2, hπι1, hπι2, ?_, ?_, hπd0, hd2ι,
    ?_, ?_⟩⟩
  · rw [Matrix.mul_assoc (π2 * d1), hιπ1]
    simp [Matrix.mul_sub, Matrix.mul_assoc, h10']
  · simp only [← Matrix.mul_assoc]
    rw [hιπ2]
    simp [Matrix.sub_mul, Matrix.mul_assoc, h21']
  · intro z _ hz
    refine ⟨L *ᵥ z, ?_⟩
    have h := congrArg (fun M => M *ᵥ z) hιπ1
    simp only [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero, Matrix.sub_mulVec,
      Matrix.one_mulVec] at h
    exact (sub_eq_zero.1 h.symm)
  · intro l _ hl
    refine ⟨l ᵥ* Rt, ?_⟩
    have h := congrArg (fun M => l ᵥ* M) hιπ2
    simp only [← Matrix.vecMul_vecMul, hl, Matrix.zero_vecMul, Matrix.vecMul_sub,
      Matrix.vecMul_one] at h
    exact (sub_eq_zero.1 h.symm)

namespace FourToTwo

variable {a0 a1 a2 a3 : ℕ} {d0 : Matrix (Fin a1) (Fin a0) R}
  {d1 : Matrix (Fin a2) (Fin a1) R} {d2 : Matrix (Fin a3) (Fin a2) R}

omit [IsLocalRing R] in
/-- A cycle is transported to a cycle of the two-term complex. -/
theorem D_mulVec_π1 (X : FourToTwo d0 d1 d2) {z : Fin a1 → R} (hz : d1 *ᵥ z = 0) :
    X.D *ᵥ (X.π1 *ᵥ z) = 0 := by
  rw [Matrix.mulVec_mulVec, ← X.hcommπ, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

omit [IsLocalRing R] in
/-- A closed functional is transported to a closed functional of the two-term complex. -/
theorem vecMul_ι2_D (X : FourToTwo d0 d1 d2) {l : Fin a2 → R} (hl : l ᵥ* d1 = 0) :
    (l ᵥ* X.ι2) ᵥ* X.D = 0 := by
  rw [Matrix.vecMul_vecMul, ← X.hcommι, ← Matrix.vecMul_vecMul, hl, Matrix.zero_vecMul]

omit [IsLocalRing R] in
/-- A non-boundary cycle has nonzero image. -/
theorem π1_mulVec_ne_zero (X : FourToTwo d0 d1 d2) {z : Fin a1 → R} (hz : d1 *ᵥ z = 0)
    (hnb : ∀ x, z ≠ d0 *ᵥ x) : X.π1 *ᵥ z ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := X.hexact z hz h
  exact hnb x hx

omit [IsLocalRing R] in
/-- Euler characteristic zero makes the reduction square -/
theorem b1_eq_b2 (X : FourToTwo d0 d1 d2) (hχ : a1 + a3 = a0 + a2) : X.b1 = X.b2 := by
  have h1 := X.hb1
  have h2 := X.hb2
  omega

end FourToTwo


end ZInQ.Manuscript.MsEq35
