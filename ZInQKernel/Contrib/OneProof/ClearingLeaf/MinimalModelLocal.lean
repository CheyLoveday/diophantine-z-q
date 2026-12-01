import Mathlib

/-!
# Minimal models over the group ring `ℤ₂[[t]][(ℤ/2)^b]`

Let `Λ = ℤ₂[[t]]` and `G = (ℤ/2)^b`, written multiplicatively.

* (A) For a commutative local ring `R` with `2` in its maximal ideal and a finite commutative
  group `G` of exponent dividing `2`, the group ring `R[G]` is local, and its maximal ideal is the
  preimage of the maximal ideal of `R` under the augmentation. In particular `Λ[G]` is local, its
  maximal ideal (which is also its Jacobson radical) is the kernel of the surjection
  `Λ[G] → Λ → ℤ₂ → ℤ/2`, and an element is a unit iff its image in `ℤ/2` is `1`.
* (B) Over a commutative local ring, a homotopy equivalence between minimal bounded-below
  complexes of finite free modules (given by matrices) is an isomorphism in every degree: the
  ranks agree and the component matrices are invertible.
* (C) The specialisation of (B) to `Λ[G]`, with minimality phrased as "every entry of every
  differential maps to `0` in `ℤ/2`".
-/

namespace ZInQ.Contrib.OneProof.ClearingLeaf

open IsLocalRing

/-! ## (A) The group ring is local -/

section GroupRing

variable (R G : Type*) [CommRing R] [CommGroup G]

/-- The augmentation of the group ring: every group element is sent to `1`. -/
noncomputable def aug : MonoidAlgebra R G →ₐ[R] R := MonoidAlgebra.lift R R G 1

@[simp] lemma aug_of (g : G) : aug R G (MonoidAlgebra.of R G g) = 1 := by
  simp [aug]

variable {R G}

/-- An ideal containing every `g - 1` contains `x - ε(x)` for every `x`. -/
lemma sub_algebraMap_aug_mem (M : Ideal (MonoidAlgebra R G))
    (hM : ∀ g : G, MonoidAlgebra.of R G g - 1 ∈ M) (x : MonoidAlgebra R G) :
    x - algebraMap R _ (aug R G x) ∈ M := by
  refine MonoidAlgebra.induction_on (motive := fun x => x - algebraMap R _ (aug R G x) ∈ M) x
    ?_ ?_ ?_
  · intro g
    rw [aug_of, map_one]
    exact hM g
  · intro x y hx hy
    have := M.add_mem hx hy
    convert this using 1
    simp only [map_add]
    ring
  · intro r x hx
    have := M.mul_mem_left (algebraMap R _ r) hx
    convert this using 1
    rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, mul_sub]

variable [IsLocalRing R] [Finite G]

/-- An element of the group ring is a unit iff its augmentation is a unit. -/
theorem isUnit_iff_isUnit_aug (h2 : (2 : R) ∈ maximalIdeal R) (hG : ∀ g : G, g * g = 1)
    (x : MonoidAlgebra R G) : IsUnit x ↔ IsUnit (aug R G x) := by
  constructor
  · intro hx
    exact hx.map (aug R G)
  · intro hx
    by_contra hnu
    obtain ⟨M, hMmax, hxM⟩ := exists_max_ideal_of_mem_nonunits hnu
    have hint : (algebraMap R (MonoidAlgebra R G)).IsIntegral :=
      Algebra.IsIntegral.isIntegral
    have hcomap : M.comap (algebraMap R _) = maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hint M)
    have h2M : (2 : MonoidAlgebra R G) ∈ M := by
      have : (2 : R) ∈ M.comap (algebraMap R _) := hcomap ▸ h2
      have h' := Ideal.mem_comap.mp this
      rwa [map_ofNat] at h'
    have hg : ∀ g : G, MonoidAlgebra.of R G g - 1 ∈ M := by
      intro g
      have hsq : MonoidAlgebra.of R G g * MonoidAlgebra.of R G g = 1 := by
        rw [← map_mul, hG, map_one]
      have hprod : (MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G g + 1) ∈ M := by
        have : (MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G g + 1) = 0 := by
          linear_combination hsq
        rw [this]
        exact M.zero_mem
      rcases hMmax.isPrime.mem_or_mem hprod with h | h
      · exact h
      · have := M.sub_mem h h2M
        convert this using 1
        ring
    have hx' := sub_algebraMap_aug_mem M hg x
    have hmem : algebraMap R _ (aug R G x) ∈ M := by
      have := M.sub_mem hxM hx'
      simpa using this
    have : aug R G x ∈ maximalIdeal R := hcomap ▸ (Ideal.mem_comap.mpr hmem)
    exact (IsLocalRing.mem_maximalIdeal _).mp this hx

/-- The group ring of a finite elementary abelian `2`-group over a local ring in which `2` is not
a unit is local. -/
theorem isLocalRing_monoidAlgebra (h2 : (2 : R) ∈ maximalIdeal R) (hG : ∀ g : G, g * g = 1) :
    IsLocalRing (MonoidAlgebra R G) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  simp only [isUnit_iff_isUnit_aug h2 hG, map_sub, map_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self (aug R G x)

/-- The maximal ideal of the group ring is the preimage of the maximal ideal of the coefficients
under the augmentation. -/
theorem maximalIdeal_monoidAlgebra (h2 : (2 : R) ∈ maximalIdeal R) (hG : ∀ g : G, g * g = 1) :
    haveI := isLocalRing_monoidAlgebra h2 hG
    maximalIdeal (MonoidAlgebra R G) = (maximalIdeal R).comap (aug R G) := by
  ext x
  simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_aug h2 hG]

end GroupRing

section Concrete

/-- In `ℤ₂[[t]]`, an element lies in the maximal ideal iff its constant term vanishes mod `2`. -/
lemma mem_maximalIdeal_powerSeries_iff (z : PowerSeries ℤ_[2]) :
    z ∈ maximalIdeal (PowerSeries ℤ_[2]) ↔
      PadicInt.toZMod (PowerSeries.constantCoeff z) = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
    ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

lemma two_mem_maximalIdeal_powerSeries : (2 : PowerSeries ℤ_[2]) ∈ maximalIdeal _ := by
  rw [mem_maximalIdeal_powerSeries_iff, map_ofNat, map_ofNat]
  decide

lemma mul_self_eq_one_signGroup {b : ℕ} (g : Multiplicative (Fin b → ZMod 2)) : g * g = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  simp only [toAdd_mul, toAdd_one, Pi.add_apply, Pi.zero_apply]
  generalize (Multiplicative.toAdd g) i = a
  revert a
  decide

/-- **(A)** The group ring `ℤ₂[[t]][(ℤ/2)^b]` is a local ring. -/
instance isLocalRing_groupRing (b : ℕ) :
    IsLocalRing (MonoidAlgebra (PowerSeries ℤ_[2]) (Multiplicative (Fin b → ZMod 2))) :=
  isLocalRing_monoidAlgebra two_mem_maximalIdeal_powerSeries mul_self_eq_one_signGroup

/-- The surjection `Λ[G] → Λ → ℤ₂ → ℤ/2`: augmentation, constant coefficient, reduction mod `2`. -/
noncomputable def toZModTwo (b : ℕ) :
    MonoidAlgebra (PowerSeries ℤ_[2]) (Multiplicative (Fin b → ZMod 2)) →+* ZMod 2 :=
  (PadicInt.toZMod (p := 2)).comp
    ((PowerSeries.constantCoeff (R := ℤ_[2])).comp
      (aug (PowerSeries ℤ_[2]) (Multiplicative (Fin b → ZMod 2))).toRingHom)

lemma toZModTwo_apply (b : ℕ)
    (x : MonoidAlgebra (PowerSeries ℤ_[2]) (Multiplicative (Fin b → ZMod 2))) :
    toZModTwo b x = PadicInt.toZMod (PowerSeries.constantCoeff
      (aug (PowerSeries ℤ_[2]) (Multiplicative (Fin b → ZMod 2)) x)) := rfl

theorem toZModTwo_surjective (b : ℕ) : Function.Surjective (toZModTwo b) := by
  intro a
  fin_cases a
  · exact ⟨0, map_zero _⟩
  · exact ⟨1, map_one _⟩

/-- **(A)** The maximal ideal of `Λ[G]` is the kernel of the surjection to `ℤ/2`. -/
theorem maximalIdeal_groupRing (b : ℕ) :
    maximalIdeal (MonoidAlgebra (PowerSeries ℤ_[2]) (Multiplicative (Fin b → ZMod 2))) =
      RingHom.ker (toZModTwo b) := by
  rw [maximalIdeal_monoidAlgebra two_mem_maximalIdeal_powerSeries mul_self_eq_one_signGroup]
  ext x
  rw [Ideal.mem_comap, mem_maximalIdeal_powerSeries_iff, RingHom.mem_ker, toZModTwo_apply]

/-- **(A)** The Jacobson radical of `Λ[G]` is the kernel of the surjection to `ℤ/2`. -/
theorem jacobson_groupRing (b : ℕ) :
    Ideal.jacobson (⊥ : Ideal (MonoidAlgebra (PowerSeries ℤ_[2]) (Multiplicative (Fin b → ZMod 2))))
      = RingHom.ker (toZModTwo b) := by
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, maximalIdeal_groupRing]

/-- **(A)** An element of `Λ[G]` is a unit iff its image in `ℤ/2` is `1`. -/
theorem isUnit_iff_toZModTwo_eq_one (b : ℕ)
    (x : MonoidAlgebra (PowerSeries ℤ_[2]) (Multiplicative (Fin b → ZMod 2))) :
    IsUnit x ↔ toZModTwo b x = 1 := by
  have hmem : x ∈ maximalIdeal _ ↔ toZModTwo b x = 0 := by
    rw [maximalIdeal_groupRing, RingHom.mem_ker]
  have key : ∀ a : ZMod 2, ¬ a = 0 ↔ a = 1 := by decide
  rw [← key, ← hmem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

end Concrete

/-! ## (B) Homotopy equivalences of minimal complexes -/

section Minimal

/-- A complex of finite free modules `R^{rk 0} → R^{rk 1} → R^{rk 2} → ⋯`, the differential in
degree `n` being given by the matrix `d n` acting on column vectors. -/
structure MatComplex (R : Type*) [CommRing R] where
  /-- The rank of the free module in each degree. -/
  rk : ℕ → ℕ
  /-- The differential from degree `n` to degree `n + 1`. -/
  d : ∀ n, Matrix (Fin (rk (n + 1))) (Fin (rk n)) R
  d_comp : ∀ n, d (n + 1) * d n = 0

variable {R : Type*} [CommRing R]

namespace MatComplex

/-- A complex over a local ring is minimal if every entry of every differential lies in the
maximal ideal. -/
def IsMinimal [IsLocalRing R] (C : MatComplex R) : Prop :=
  ∀ n i j, C.d n i j ∈ maximalIdeal R

/-- A family of degreewise endomorphisms `φ` is chain homotopic to the identity:
`φ 0 = 1 + h 0 * d 0` and `φ (n+1) = 1 + h (n+1) * d (n+1) + d n * h n`. -/
def HomotopicToId (C : MatComplex R) (φ : ∀ n, Matrix (Fin (C.rk n)) (Fin (C.rk n)) R) : Prop :=
  ∃ h : ∀ n, Matrix (Fin (C.rk n)) (Fin (C.rk (n + 1))) R,
    φ 0 = 1 + h 0 * C.d 0 ∧ ∀ n, φ (n + 1) = 1 + h (n + 1) * C.d (n + 1) + C.d n * h n

end MatComplex

/-- A chain map between matrix complexes. -/
structure MatChainMap (C D : MatComplex R) where
  /-- The component in degree `n`. -/
  mat : ∀ n, Matrix (Fin (D.rk n)) (Fin (C.rk n)) R
  comm : ∀ n, mat (n + 1) * C.d n = D.d n * mat n

section Local

variable [IsLocalRing R]

lemma MatComplex.map_d_eq_zero {C : MatComplex R} (hC : C.IsMinimal) (n : ℕ) :
    (C.d n).map (residue R) = 0 := by
  ext i j
  simpa [Matrix.map_apply, residue_eq_zero_iff] using hC n i j

lemma MatComplex.HomotopicToId.map_residue {C : MatComplex R} (hC : C.IsMinimal)
    {φ : ∀ n, Matrix (Fin (C.rk n)) (Fin (C.rk n)) R} (hφ : C.HomotopicToId φ) (n : ℕ) :
    (φ n).map (residue R) = 1 := by
  obtain ⟨h, h0, hs⟩ := hφ
  cases n with
  | zero =>
    rw [h0, Matrix.map_add _ (map_add _), Matrix.map_mul, MatComplex.map_d_eq_zero hC,
      Matrix.map_one _ (map_zero _) (map_one _)]
    simp
  | succ n =>
    rw [hs, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
      MatComplex.map_d_eq_zero hC, MatComplex.map_d_eq_zero hC,
      Matrix.map_one _ (map_zero _) (map_one _)]
    simp

/-- A square matrix over a local ring whose reduction has unit determinant has unit
determinant. -/
lemma isUnit_det_of_isUnit_det_map_residue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (hM : IsUnit (M.map (residue R)).det) : IsUnit M.det := by
  have : IsUnit (residue R M.det) := by
    rw [RingHom.map_det]
    exact hM
  exact (isUnit_map_iff (residue R) _).mp this

/-- Mutually inverse rectangular matrices over a field are square. -/
lemma eq_of_mul_eq_one_of_mul_eq_one {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (hAB : A * B = 1) (hBA : B * A = 1) : m = n := by
  have h1 : m ≤ n :=
    calc m = (1 : Matrix (Fin m) (Fin m) K).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = (A * B).rank := by rw [hAB]
      _ ≤ A.rank := Matrix.rank_mul_le_left _ _
      _ ≤ n := Matrix.rank_le_width _
  have h2 : n ≤ m :=
    calc n = (1 : Matrix (Fin n) (Fin n) K).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = (B * A).rank := by rw [hBA]
      _ ≤ B.rank := Matrix.rank_mul_le_left _ _
      _ ≤ m := Matrix.rank_le_width _
  omega

/-- Rectangular matrices over a local ring that are mutually inverse modulo the maximal ideal are
square, and invertible. -/
theorem exists_eq_isUnit_of_map_residue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (hAB : (A * B).map (residue R) = 1) (hBA : (B * A).map (residue R) = 1) :
    ∃ e : n = m, IsUnit (A.submatrix id (finCongr e.symm)).det ∧
      IsUnit (A * B) ∧ IsUnit (B * A) := by
  have hAB' : IsUnit (A * B) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_det_of_isUnit_det_map_residue
    rw [hAB, Matrix.det_one]
    exact isUnit_one
  have hBA' : IsUnit (B * A) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_det_of_isUnit_det_map_residue
    rw [hBA, Matrix.det_one]
    exact isUnit_one
  have e : m = n := eq_of_mul_eq_one_of_mul_eq_one (A.map (residue R)) (B.map (residue R))
    (by rw [← Matrix.map_mul, hAB]) (by rw [← Matrix.map_mul, hBA])
  subst e
  refine ⟨rfl, ?_, hAB', hBA'⟩
  have hsub : A.submatrix id (finCongr (rfl : m = m).symm) = A := by
    ext i j
    simp
  rw [hsub]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hAB'
  exact isUnit_of_mul_isUnit_left hAB'

/-- **(B)** Over a commutative local ring, a homotopy equivalence `f : C → D`, `g : D → C`
between minimal complexes of finite free modules is an isomorphism: in every degree the ranks
agree and `f` has unit determinant (and `g ∘ f`, `f ∘ g` are invertible). -/
theorem homotopyEquiv_minimal_isIso {C D : MatComplex R} (hC : C.IsMinimal) (hD : D.IsMinimal)
    (f : MatChainMap C D) (g : MatChainMap D C)
    (hgf : C.HomotopicToId fun n => g.mat n * f.mat n)
    (hfg : D.HomotopicToId fun n => f.mat n * g.mat n) (n : ℕ) :
    ∃ e : C.rk n = D.rk n, IsUnit ((f.mat n).submatrix id (finCongr e.symm)).det ∧
      IsUnit (g.mat n * f.mat n) ∧ IsUnit (f.mat n * g.mat n) := by
  obtain ⟨e, hdet, hfg', hgf'⟩ := exists_eq_isUnit_of_map_residue (f.mat n) (g.mat n)
    (hfg.map_residue hD n) (hgf.map_residue hC n)
  exact ⟨e, hdet, hgf', hfg'⟩

end Local

end Minimal

/-! ## (C) Minimal models over the group ring -/

/-- **(C)** Over `Λ[G] = ℤ₂[[t]][(ℤ/2)^b]`, a homotopy equivalence between complexes of finite
free modules whose differentials have all entries mapping to `0` in `ℤ/2` is an isomorphism in
every degree. -/
theorem groupRing_homotopyEquiv_minimal_isIso {b : ℕ}
    {C D : MatComplex (MonoidAlgebra (PowerSeries ℤ_[2]) (Multiplicative (Fin b → ZMod 2)))}
    (hC : ∀ n i j, toZModTwo b (C.d n i j) = 0) (hD : ∀ n i j, toZModTwo b (D.d n i j) = 0)
    (f : MatChainMap C D) (g : MatChainMap D C)
    (hgf : C.HomotopicToId fun n => g.mat n * f.mat n)
    (hfg : D.HomotopicToId fun n => f.mat n * g.mat n) (n : ℕ) :
    ∃ e : C.rk n = D.rk n, IsUnit ((f.mat n).submatrix id (finCongr e.symm)).det ∧
      IsUnit (g.mat n * f.mat n) ∧ IsUnit (f.mat n * g.mat n) := by
  refine homotopyEquiv_minimal_isIso ?_ ?_ f g hgf hfg n
  · intro n i j
    rw [maximalIdeal_groupRing, RingHom.mem_ker]
    exact hC n i j
  · intro n i j
    rw [maximalIdeal_groupRing, RingHom.mem_ker]
    exact hD n i j

end ZInQ.Contrib.OneProof.ClearingLeaf
