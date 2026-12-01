import Mathlib

/-!
# Group rings of finite commutative `p`-groups over nilpotent local rings are local

Let `R` be a commutative local ring whose maximal ideal `𝔪` is nilpotent and contains `p`, and
let `P` be a finite commutative `p`-group. Then the group algebra `R[P]` is local, its maximal
ideal is the kernel of the composite `R[P] → R → R/𝔪` (augmentation followed by reduction), and
this maximal ideal is nilpotent.

The proof: the kernel `J` is contained in `𝔪 R[P] ⊔ I`, where `I` is the (finitely generated)
ideal spanned by the elements `g - 1`. Each `g - 1` has a power lying in `p R[P] ⊆ 𝔪 R[P]`, so
some power of `I` lies in `𝔪 R[P]`, which is itself nilpotent; hence `J` is nilpotent. A
commutative ring with a nil ideal whose quotient is a field is local with that ideal as its
maximal ideal.

We then specialize to `R = ZMod (p ^ i)` with `i ≠ 0`.
-/

namespace ZInQ.Contrib.MsAppEPerfect

/-- A commutative ring admitting a surjection onto a field with nil kernel is local. -/
theorem isLocalRing_of_surjective_field {A K : Type*} [CommRing A] [Field K] (f : A →+* K)
    (hf : Function.Surjective f) (hnil : ∀ x ∈ RingHom.ker f, IsNilpotent x) :
    IsLocalRing A := by
  have : Nontrivial A := ⟨⟨0, 1, fun h => by simpa using congrArg f h⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : f a = 0
  · exact Or.inr (hnil a (RingHom.mem_ker.2 ha)).isUnit_one_sub
  · left
    obtain ⟨b, hb⟩ := hf (f a)⁻¹
    have hmem : a * b - 1 ∈ RingHom.ker f := by
      rw [RingHom.mem_ker, map_sub, map_mul, hb, mul_inv_cancel₀ ha, map_one, sub_self]
    have hu : IsUnit (a * b) := by
      have := (hnil _ hmem).isUnit_add_left_of_commute isUnit_one (Commute.all _ _)
      simpa using this
    exact isUnit_of_mul_isUnit_left hu

/-- In a local ring, the kernel of a surjection onto a field is the maximal ideal. -/
theorem maximalIdeal_eq_ker_of_surjective_field {A K : Type*} [CommRing A] [IsLocalRing A]
    [Field K] (f : A →+* K) (hf : Function.Surjective f) :
    IsLocalRing.maximalIdeal A = RingHom.ker f :=
  (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective f hf)).symm

/-- `(K ⊔ I) ^ m ≤ K ⊔ I ^ m` for ideals of a commutative ring. -/
theorem sup_pow_le_sup_pow {A : Type*} [CommRing A] (K I : Ideal A) (m : ℕ) :
    (K ⊔ I) ^ m ≤ K ⊔ I ^ m := by
  induction m with
  | zero => simp only [pow_zero]; exact le_sup_right
  | succ m ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le (Ideal.mul_le_left.trans le_sup_left)
      (Ideal.mul_le_left.trans le_sup_left))
      (sup_le (Ideal.mul_le_right.trans le_sup_left) ?_)
    rw [← pow_succ]
    exact le_sup_right

section GroupRing

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [IsLocalRing R]
  (P : Type*) [CommGroup P]

/-- The composite `R[P] → R → R/𝔪`. -/
noncomputable abbrev augResidue : MonoidAlgebra R P →+* IsLocalRing.ResidueField R :=
  (IsLocalRing.residue R).comp (MonoidAlgebra.lift R R P (1 : P →* R)).toRingHom

theorem augResidue_surjective : Function.Surjective (augResidue R P) := by
  intro y
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
  refine ⟨algebraMap R (MonoidAlgebra R P) r, ?_⟩
  simp only [augResidue, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

omit [IsLocalRing R] in
/-- Every element differs from the constant given by its augmentation by an element of the
ideal spanned by the `g - 1`. -/
theorem sub_aug_mem_span (x : MonoidAlgebra R P) :
    x - algebraMap R (MonoidAlgebra R P) (MonoidAlgebra.lift R R P (1 : P →* R) x) ∈
      Ideal.span (Set.range fun g : P => MonoidAlgebra.of R P g - 1) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.lift_of, MonoidHom.one_apply, map_one]
    exact Ideal.subset_span ⟨g, rfl⟩
  | add x y hx hy =>
    rw [map_add, map_add]
    convert add_mem hx hy using 1
    abel
  | smul r x hx =>
    rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, ← mul_sub]
    exact Ideal.mul_mem_left _ _ hx

variable {R P}

theorem ker_augResidue_le :
    RingHom.ker (augResidue R P) ≤
      Ideal.map (algebraMap R (MonoidAlgebra R P)) (IsLocalRing.maximalIdeal R) ⊔
        Ideal.span (Set.range fun g : P => MonoidAlgebra.of R P g - 1) := by
  intro x hx
  have haug : MonoidAlgebra.lift R R P (1 : P →* R) x ∈ IsLocalRing.maximalIdeal R := by
    rw [RingHom.mem_ker] at hx
    exact (IsLocalRing.residue_eq_zero_iff _).1 hx
  have hdecomp : x = algebraMap R (MonoidAlgebra R P) (MonoidAlgebra.lift R R P (1 : P →* R) x) +
      (x - algebraMap R (MonoidAlgebra R P) (MonoidAlgebra.lift R R P (1 : P →* R) x)) := by
    abel
  rw [hdecomp]
  exact add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ haug))
    (Ideal.mem_sup_right (sub_aug_mem_span R P x))

theorem span_le_radical (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) (hP : IsPGroup p P) :
    Ideal.span (Set.range fun g : P => MonoidAlgebra.of R P g - 1) ≤
      (Ideal.map (algebraMap R (MonoidAlgebra R P)) (IsLocalRing.maximalIdeal R)).radical := by
  rw [Ideal.span_le]
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk⟩ := hP g
  refine ⟨p ^ k, ?_⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime)
    (MonoidAlgebra.of R P g - 1) 1 k
  rw [sub_add_cancel, ← map_pow, hk, map_one, one_pow] at hr
  have h : (MonoidAlgebra.of R P g - 1) ^ p ^ k =
      -((p : MonoidAlgebra R P) * ((MonoidAlgebra.of R P g - 1) * r)) := by
    linear_combination -hr
  rw [h]
  refine (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ ?_)
  rw [← map_natCast (algebraMap R (MonoidAlgebra R P)) p]
  exact Ideal.mem_map_of_mem _ hp

theorem ker_augResidue_isNilpotent [Finite P] (hR : IsNilpotent (IsLocalRing.maximalIdeal R))
    (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) (hP : IsPGroup p P) :
    IsNilpotent (RingHom.ker (augResidue R P)) := by
  obtain ⟨n, hn⟩ := hR
  set K := Ideal.map (algebraMap R (MonoidAlgebra R P)) (IsLocalRing.maximalIdeal R)
  set I := Ideal.span (Set.range fun g : P => MonoidAlgebra.of R P g - 1)
  have hIfg : I.FG := Submodule.fg_span (Set.finite_range _)
  obtain ⟨M, hM⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (span_le_radical p hp hP) hIfg
  have hKn : K ^ n = ⊥ := by
    rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]
  refine ⟨M * n, ?_⟩
  rw [Ideal.zero_eq_bot, ← le_bot_iff, pow_mul]
  calc (RingHom.ker (augResidue R P) ^ M) ^ n ≤ ((K ⊔ I) ^ M) ^ n :=
        Ideal.pow_right_mono (Ideal.pow_right_mono ker_augResidue_le M) n
    _ ≤ (K ⊔ I ^ M) ^ n := Ideal.pow_right_mono (sup_pow_le_sup_pow K I M) n
    _ ≤ K ^ n := Ideal.pow_right_mono (sup_le le_rfl hM) n
    _ = ⊥ := hKn

theorem mem_ker_augResidue_isNilpotent [Finite P]
    (hR : IsNilpotent (IsLocalRing.maximalIdeal R))
    (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) (hP : IsPGroup p P) :
    ∀ x ∈ RingHom.ker (augResidue R P), IsNilpotent x := by
  intro x hx
  obtain ⟨N, hN⟩ := ker_augResidue_isNilpotent p hR hp hP
  refine ⟨N, ?_⟩
  have := Ideal.pow_mem_pow hx N
  rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at this
  exact this

end GroupRing

/-- The group algebra of a finite commutative `p`-group over a local ring whose maximal ideal is
nilpotent and contains `p` is local, with nilpotent maximal ideal. -/
theorem monoidAlgebra_isLocalRing (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [IsLocalRing R]
    (hR : IsNilpotent (IsLocalRing.maximalIdeal R)) (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (P : Type*) [CommGroup P] [Finite P] (hP : IsPGroup p P) :
    IsLocalRing (MonoidAlgebra R P) :=
  isLocalRing_of_surjective_field (augResidue R P) (augResidue_surjective R P)
    (mem_ker_augResidue_isNilpotent p hR hp hP)

/-- The kernel description: the maximal ideal is the kernel of `R[P] → R → R/𝔪` (augmentation
followed by reduction). -/
theorem monoidAlgebra_maximalIdeal_eq (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [IsLocalRing R] (hR : IsNilpotent (IsLocalRing.maximalIdeal R))
    (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) (P : Type*) [CommGroup P] [Finite P]
    (hP : IsPGroup p P) :
    letI := monoidAlgebra_isLocalRing p R hR hp P hP
    IsLocalRing.maximalIdeal (MonoidAlgebra R P) =
      RingHom.ker ((IsLocalRing.residue R).comp
        (MonoidAlgebra.lift R R P (1 : P →* R)).toRingHom) := by
  have := monoidAlgebra_isLocalRing p R hR hp P hP
  exact maximalIdeal_eq_ker_of_surjective_field (augResidue R P) (augResidue_surjective R P)

theorem monoidAlgebra_maximalIdeal_isNilpotent (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [IsLocalRing R] (hR : IsNilpotent (IsLocalRing.maximalIdeal R))
    (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) (P : Type*) [CommGroup P] [Finite P]
    (hP : IsPGroup p P) :
    letI := monoidAlgebra_isLocalRing p R hR hp P hP
    IsNilpotent (IsLocalRing.maximalIdeal (MonoidAlgebra R P)) := by
  have := monoidAlgebra_isLocalRing p R hR hp P hP
  rw [monoidAlgebra_maximalIdeal_eq p R hR hp P hP]
  exact ker_augResidue_isNilpotent p hR hp hP

section ZModPrimePow

variable (p : ℕ) [Fact p.Prime] (i : ℕ)

/-- Reduction `ZMod (p ^ i) → ZMod p`. -/
noncomputable abbrev zmodReduce (hi : i ≠ 0) : ZMod (p ^ i) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hi) (ZMod p)

theorem ker_zmodReduce_le_span (hi : i ≠ 0) :
    RingHom.ker (zmodReduce p i hi) ≤ Ideal.span {((p : ℕ) : ZMod (p ^ i))} := by
  intro x hx
  have : NeZero (p ^ i) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [RingHom.mem_ker] at hx
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨c, hc⟩ := hx
  rw [hc, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

omit [Fact p.Prime] in
theorem span_p_pow_eq_bot :
    (Ideal.span {((p : ℕ) : ZMod (p ^ i))}) ^ i = ⊥ := by
  rw [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.span_singleton_eq_bot]

theorem mem_ker_zmodReduce_isNilpotent (hi : i ≠ 0) :
    ∀ x ∈ RingHom.ker (zmodReduce p i hi), IsNilpotent x := by
  intro x hx
  refine ⟨i, ?_⟩
  have := Ideal.pow_mem_pow (ker_zmodReduce_le_span p i hi hx) i
  rw [span_p_pow_eq_bot p i, Ideal.mem_bot] at this
  exact this

end ZModPrimePow

/-- `ZMod (p ^ i)` for `i ≠ 0` is local with nilpotent maximal ideal containing `p`. -/
theorem zmod_prime_pow_isLocalRing (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i ≠ 0) :
    IsLocalRing (ZMod (p ^ i)) :=
  isLocalRing_of_surjective_field (zmodReduce p i hi) (ZMod.ringHom_surjective _)
    (mem_ker_zmodReduce_isNilpotent p i hi)

theorem zmod_prime_pow_maximalIdeal_eq_ker (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i ≠ 0) :
    letI := zmod_prime_pow_isLocalRing p i hi
    IsLocalRing.maximalIdeal (ZMod (p ^ i)) = RingHom.ker (zmodReduce p i hi) := by
  have := zmod_prime_pow_isLocalRing p i hi
  exact maximalIdeal_eq_ker_of_surjective_field (zmodReduce p i hi) (ZMod.ringHom_surjective _)

theorem zmod_prime_pow_maximalIdeal_isNilpotent (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i ≠ 0) :
    letI := zmod_prime_pow_isLocalRing p i hi
    IsNilpotent (IsLocalRing.maximalIdeal (ZMod (p ^ i))) := by
  have := zmod_prime_pow_isLocalRing p i hi
  refine ⟨i, ?_⟩
  rw [Ideal.zero_eq_bot, ← le_bot_iff, ← span_p_pow_eq_bot p i]
  refine Ideal.pow_right_mono ?_ i
  rw [zmod_prime_pow_maximalIdeal_eq_ker p i hi]
  exact ker_zmodReduce_le_span p i hi

theorem zmod_prime_pow_p_mem (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i ≠ 0) :
    letI := zmod_prime_pow_isLocalRing p i hi
    ((p : ℕ) : ZMod (p ^ i)) ∈ IsLocalRing.maximalIdeal (ZMod (p ^ i)) := by
  have := zmod_prime_pow_isLocalRing p i hi
  rw [zmod_prime_pow_maximalIdeal_eq_ker p i hi, RingHom.mem_ker, map_natCast,
    ZMod.natCast_self]

/-- Specialization: `(ℤ/p^i)[P]` is local with nilpotent maximal ideal (`i ≠ 0`). -/
theorem zmodGroupRing_isLocalRing (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i ≠ 0) (P : Type*)
    [CommGroup P] [Finite P] (hP : IsPGroup p P) :
    IsLocalRing (MonoidAlgebra (ZMod (p ^ i)) P) := by
  have := zmod_prime_pow_isLocalRing p i hi
  exact monoidAlgebra_isLocalRing p (ZMod (p ^ i)) (zmod_prime_pow_maximalIdeal_isNilpotent p i hi)
    (zmod_prime_pow_p_mem p i hi) P hP

theorem zmodGroupRing_maximalIdeal_isNilpotent (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i ≠ 0)
    (P : Type*) [CommGroup P] [Finite P] (hP : IsPGroup p P) :
    letI := zmodGroupRing_isLocalRing p i hi P hP
    IsNilpotent (IsLocalRing.maximalIdeal (MonoidAlgebra (ZMod (p ^ i)) P)) := by
  have := zmod_prime_pow_isLocalRing p i hi
  exact monoidAlgebra_maximalIdeal_isNilpotent p (ZMod (p ^ i))
    (zmod_prime_pow_maximalIdeal_isNilpotent p i hi) (zmod_prime_pow_p_mem p i hi) P hP

/-- A product of two finite commutative `p`-groups is a `p`-group. -/
theorem isPGroup_prod (p : ℕ) [Fact p.Prime] (P Q : Type*) [CommGroup P] [CommGroup Q]
    (hP : IsPGroup p P) (hQ : IsPGroup p Q) : IsPGroup p (P × Q) := by
  rintro ⟨a, b⟩
  obtain ⟨m, hm⟩ := hP a
  obtain ⟨n, hn⟩ := hQ b
  refine ⟨m + n, Prod.ext ?_ ?_⟩
  · rw [Prod.pow_fst, pow_add, pow_mul, hm, one_pow, Prod.fst_one]
  · rw [Prod.pow_snd, pow_add, mul_comm (p ^ m), pow_mul, hn, one_pow, Prod.snd_one]

end ZInQ.Contrib.MsAppEPerfect
