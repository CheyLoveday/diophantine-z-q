import ZInQKernel.Contrib.OneProof.KatoK16IwasawaPowerSeries
import ZInQKernel.Contrib.OneProof.MjTorsionFreeEtale
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

/-! # `Λ ⧸ aΛ` for `2 ∤ a`: freeness, torsion-freeness, and the limit of the levels

Let `Λ = cycIwasawaRing ≅ ℤ₂⟦T⟧` (`iwasawaAlgEquiv`) and `a ∈ Λ` with `2 ∤ a`.

* `exists_compat_seq`: an inverse sequence of finite nonempty sets has a compatible sequence
  of elements (compactness, `nonempty_sections_of_finite_inverse_system`).
* `lamQ a = Λ ⧸ aΛ`, a `ℤ₂`-algebra.
* **(A1)** `lamQ_free_finite`: `Λ ⧸ aΛ` is a free `ℤ₂`-module of finite rank. Under
  `Λ ≅ ℤ₂⟦T⟧`, the image `g` of `a` is not divisible by `2`, so its reduction modulo the maximal
  ideal is nonzero, and Weierstrass preparation writes `g = f · u` with `f` distinguished (monic)
  and `u` a unit; then `ℤ₂⟦T⟧ ⧸ (g) ≅ ℤ₂[T] ⧸ (f)`, which is free of rank `deg f`.
* `lam_prime_two`: `2` is prime in `Λ` (`ℤ₂⟦T⟧ ⧸ 2 ⊆ 𝔽₂⟦T⟧` is a domain), and
  **`lamQ_smul_eq_zero`**: `Λ ⧸ aΛ` has no `ℤ₂`-torsion.
* `levQ a n = cycLevel n ⧸ a_n`, with transitions `levTrans`, and `levFam a`, their compatible
  families.
* **(A2)** `levEquiv a : Λ ⧸ aΛ ≃+ lim_n cycLevel n ⧸ a_n`, the natural map. Injectivity and
  surjectivity both use `exists_compat_seq` on the finite levels.
-/

universe u

open CategoryTheory
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.K16Shapiro ZInQ.Contrib.MjTorsionFree

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section Seq

theorem exists_compat_seq {X : ℕ → Type u} [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (t : ∀ n, X (n + 1) → X n) : ∃ s : ∀ n, X n, ∀ n, t n (s (n + 1)) = s n := by
  let F : ℕᵒᵖ ⥤ Type u := Functor.ofOpSequence (X := X) (fun n => TypeCat.ofHom (t n))
  have : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j => inferInstanceAs (Finite (X j.unop))
  have : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j => inferInstanceAs (Nonempty (X j.unop))
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun n => s (Opposite.op n), fun n => ?_⟩
  have h := hs (homOfLE (Nat.le_add_right n 1)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h
  exact h

end Seq

section Lam

attribute [local instance] Nat.fact_prime_two

/-- `Λ ⧸ aΛ`. -/
abbrev lamQ (a : cycIwasawaRing) : Type := cycIwasawaRing ⧸ Ideal.span ({a} : Set cycIwasawaRing)

theorem powerSeries_map_residue_ne_zero {g : PowerSeries ℤ_[2]}
    (hg : ¬ (2 : PowerSeries ℤ_[2]) ∣ g) : PowerSeries.map (IsLocalRing.residue ℤ_[2]) g ≠ 0 := by
  intro h0
  apply hg
  have hc : ∀ n, (2 : ℤ_[2]) ∣ PowerSeries.coeff n g := by
    intro n
    have h1 : IsLocalRing.residue ℤ_[2] (PowerSeries.coeff n g) = 0 := by
      rw [← PowerSeries.coeff_map, h0, map_zero]
    rw [IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at h1
    exact_mod_cast h1
  choose d hd using hc
  refine ⟨PowerSeries.mk d, ?_⟩
  ext n
  rw [show (2 : PowerSeries ℤ_[2]) = PowerSeries.C 2 from (map_ofNat _ 2).symm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hd n]

theorem lamQ_free_finite (a : cycIwasawaRing) (ha2 : ¬ ∃ b, a = 2 * b) :
    Module.Free ℤ_[2] (lamQ a) ∧ Module.Finite ℤ_[2] (lamQ a) := by
  have hg : ¬ (2 : PowerSeries ℤ_[2]) ∣ iwasawaAlgEquiv.symm a := by
    rintro ⟨c, hc⟩
    apply ha2
    refine ⟨iwasawaAlgEquiv c, ?_⟩
    have h := congrArg iwasawaAlgEquiv hc
    rw [AlgEquiv.apply_symm_apply, map_mul, map_ofNat] at h
    exact h
  obtain ⟨f, h, H⟩ :=
    PowerSeries.exists_isWeierstrassFactorization (powerSeries_map_residue_ne_zero hg)
  let e2 : (PowerSeries ℤ_[2] ⧸ Ideal.span {iwasawaAlgEquiv.symm a}) ≃ₐ[ℤ_[2]] lamQ a :=
    Ideal.quotientEquivAlg _ _ iwasawaAlgEquiv (by
      rw [Ideal.map_span, Set.image_singleton]
      simp)
  let e := (H.algEquivQuotient.trans e2).toLinearEquiv
  have := H.isDistinguishedAt.monic.free_quotient
  have := H.isDistinguishedAt.monic.finite_quotient
  exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e⟩

theorem powerSeries_prime_two : Prime (2 : PowerSeries ℤ_[2]) := by
  have h2 : (2 : PowerSeries ℤ_[2]) = PowerSeries.C 2 := (map_ofNat _ 2).symm
  have hres : PowerSeries.map (IsLocalRing.residue ℤ_[2]) (2 : PowerSeries ℤ_[2]) = 0 := by
    rw [h2, PowerSeries.map_C, (IsLocalRing.residue_eq_zero_iff _).mpr, map_zero]
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact_mod_cast dvd_refl (2 : ℤ_[2])
  have hdvd : ∀ f : PowerSeries ℤ_[2], (2 : PowerSeries ℤ_[2]) ∣ f →
      PowerSeries.map (IsLocalRing.residue ℤ_[2]) f = 0 := by
    rintro f ⟨c, rfl⟩
    rw [map_mul, hres, zero_mul]
  refine ⟨fun h => ?_, fun h => ?_, fun f g hfg => ?_⟩
  · have h1 := congrArg PowerSeries.constantCoeff h
    rw [h2, PowerSeries.constantCoeff_C, map_zero] at h1
    exact two_ne_zero h1
  · have h1 := h.map (PowerSeries.map (IsLocalRing.residue ℤ_[2]))
    rw [hres] at h1
    exact not_isUnit_zero h1
  · by_contra hc
    rw [not_or] at hc
    have h1 := mul_ne_zero (powerSeries_map_residue_ne_zero hc.1)
      (powerSeries_map_residue_ne_zero hc.2)
    rw [← map_mul] at h1
    exact h1 (hdvd _ hfg)

theorem lam_prime_two : Prime (2 : cycIwasawaRing) := by
  have h := (MulEquiv.prime_iff (p := (2 : PowerSeries ℤ_[2])) iwasawaEquiv).mpr powerSeries_prime_two
  rwa [map_ofNat] at h

theorem lam_dvd_of_dvd_two_pow_mul {a : cycIwasawaRing} (ha2 : ¬ ∃ b, a = 2 * b) :
    ∀ (k : ℕ) {w : cycIwasawaRing}, a ∣ 2 ^ k * w → a ∣ w
  | 0, w, h => by rwa [pow_zero, one_mul] at h
  | k + 1, w, h => by
    have : IsDomain cycIwasawaRing :=
      MulEquiv.isDomain (PowerSeries ℤ_[2]) iwasawaEquiv.symm.toMulEquiv
    apply lam_dvd_of_dvd_two_pow_mul ha2 k
    obtain ⟨v, hv⟩ := h
    have h2 : (2 : cycIwasawaRing) ∣ a * v := ⟨2 ^ k * w, by rw [← hv]; ring⟩
    rcases lam_prime_two.dvd_or_dvd h2 with ⟨b, hb⟩ | ⟨v', rfl⟩
    · exact absurd ⟨b, hb⟩ ha2
    · refine ⟨v', mul_left_cancel₀ lam_prime_two.ne_zero ?_⟩
      rw [← mul_assoc, ← pow_succ', hv]
      ring

/-- **(A1) torsion-freeness**: `Λ ⧸ aΛ` has no `ℤ₂`-torsion when `2 ∤ a`. -/
theorem lamQ_smul_eq_zero (a : cycIwasawaRing) (ha2 : ¬ ∃ b, a = 2 * b) {s : ℤ_[2]} (hs : s ≠ 0)
    {q : lamQ a} (h : s • q = 0) : q = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rw [PadicInt.unitCoeff_spec hs, map_mul, map_pow, map_natCast, mul_assoc] at h
  exact lam_dvd_of_dvd_two_pow_mul ha2 _
    (((PadicInt.unitCoeff hs).isUnit.map (algebraMap ℤ_[2] cycIwasawaRing)).dvd_mul_left.mp
      (by exact_mod_cast h))

instance cycLevel_finite (n : ℕ) : Finite (cycLevel n) :=
  Finite.of_injective (fun x : cycLevel n => x.coeff) (fun _ _ h => MonoidAlgebra.coeff_injective h)

/-- `a_n cycLevel n`. -/
abbrev levIdeal (a : cycIwasawaRing) (n : ℕ) : Ideal (cycLevel n) :=
  Ideal.span {seqRingLimProj cycTransition n a}

/-- `cycLevel n ⧸ a_n`. -/
abbrev levQ (a : cycIwasawaRing) (n : ℕ) : Type := cycLevel n ⧸ levIdeal a n

theorem levIdeal_le (a : cycIwasawaRing) (n : ℕ) :
    levIdeal a (n + 1) ≤ (levIdeal a n).comap (cycTransition n) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
    seqRingLimProj_compat]
  exact Ideal.subset_span rfl

/-- The transitions of `cycLevel n ⧸ a_n`. -/
def levTrans (a : cycIwasawaRing) (n : ℕ) : levQ a (n + 1) →+ levQ a n :=
  (Ideal.quotientMap (levIdeal a n) (cycTransition n) (levIdeal_le a n)).toAddMonoidHom

theorem levTrans_mk (a : cycIwasawaRing) (n : ℕ) (x : cycLevel (n + 1)) :
    levTrans a n (Ideal.Quotient.mk (levIdeal a (n + 1)) x) =
      Ideal.Quotient.mk (levIdeal a n) (cycTransition n x) :=
  rfl

/-- The limit `lim_n cycLevel n ⧸ a_n`, as compatible families. -/
abbrev levFam (a : cycIwasawaRing) : AddSubgroup (∀ n, levQ a n) := compatFamilies (levTrans a)

/-- `Λ ⧸ aΛ → ∏_n cycLevel n ⧸ a_n`. -/
def lamQToLev (a : cycIwasawaRing) : lamQ a →+* (∀ n, levQ a n) :=
  Ideal.Quotient.lift _
    (RingHom.pi fun n => (Ideal.Quotient.mk (levIdeal a n)).comp (seqRingLimProj cycTransition n))
    (fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      funext n
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (by rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))

theorem lamQToLev_mk (a : cycIwasawaRing) (y : cycIwasawaRing) (n : ℕ) :
    lamQToLev a (Ideal.Quotient.mk _ y) n =
      Ideal.Quotient.mk (levIdeal a n) (seqRingLimProj cycTransition n y) :=
  rfl

theorem lamQToLev_mem (a : cycIwasawaRing) (q : lamQ a) : lamQToLev a q ∈ levFam a := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  intro n
  change levTrans a n (lamQToLev a (Ideal.Quotient.mk _ y) (n + 1)) =
    lamQToLev a (Ideal.Quotient.mk _ y) n
  rw [lamQToLev_mk, lamQToLev_mk, levTrans_mk, seqRingLimProj_compat]

/-- The natural map `Λ ⧸ aΛ → lim_n cycLevel n ⧸ a_n`. -/
def levHom (a : cycIwasawaRing) : lamQ a →+ levFam a :=
  AddMonoidHom.codRestrict (lamQToLev a).toAddMonoidHom (levFam a) (lamQToLev_mem a)

theorem levHom_mk (a : cycIwasawaRing) (y : cycIwasawaRing) (n : ℕ) :
    (levHom a (Ideal.Quotient.mk _ y) : ∀ n, levQ a n) n =
      Ideal.Quotient.mk (levIdeal a n) (seqRingLimProj cycTransition n y) :=
  rfl

theorem levHom_injective (a : cycIwasawaRing) : Function.Injective (levHom a) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h : ∀ n, seqRingLimProj cycTransition n a ∣ seqRingLimProj cycTransition n y := fun n => by
    have h1 := congrFun (congrArg Subtype.val hq) n
    rw [levHom_mk] at h1
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  let X : ℕ → Type := fun n =>
    {z : cycLevel n // seqRingLimProj cycTransition n a * z = seqRingLimProj cycTransition n y}
  have : ∀ n, Nonempty (X n) := fun n => by
    obtain ⟨z, hz⟩ := h n
    exact ⟨⟨z, hz.symm⟩⟩
  have : ∀ n, Finite (X n) := fun n => Subtype.finite
  obtain ⟨s, hs⟩ := exists_compat_seq (X := X) (fun n z => ⟨cycTransition n z.1, by
    rw [← seqRingLimProj_compat cycTransition n a, ← seqRingLimProj_compat cycTransition n y,
      ← map_mul, z.2]⟩)
  let z : cycIwasawaRing := ⟨fun n => (s n).1, fun n => congrArg Subtype.val (hs n)⟩
  have hz : a * z = y := Subtype.ext (funext fun n => (s n).2)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨z, hz.symm⟩)

theorem levHom_surjective (a : cycIwasawaRing) : Function.Surjective (levHom a) := by
  intro f
  let X : ℕ → Type := fun n => {z : cycLevel n // Ideal.Quotient.mk (levIdeal a n) z = f.1 n}
  have : ∀ n, Nonempty (X n) := fun n => by
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (f.1 n)
    exact ⟨⟨z, hz⟩⟩
  have : ∀ n, Finite (X n) := fun n => Subtype.finite
  obtain ⟨s, hs⟩ := exists_compat_seq (X := X) (fun n z => ⟨cycTransition n z.1, by
    rw [← levTrans_mk, z.2]
    exact f.2 n⟩)
  exact ⟨Ideal.Quotient.mk _ ⟨fun n => (s n).1, fun n => congrArg Subtype.val (hs n)⟩,
    Subtype.ext (funext fun n => (s n).2)⟩

/-- **(A2)** `Λ ⧸ aΛ ≃ lim_n cycLevel n ⧸ a_n`. -/
def levEquiv (a : cycIwasawaRing) : lamQ a ≃+ levFam a :=
  AddEquiv.ofBijective (levHom a) ⟨levHom_injective a, levHom_surjective a⟩

theorem levEquiv_mk (a : cycIwasawaRing) (y : cycIwasawaRing) (n : ℕ) :
    (levEquiv a (Ideal.Quotient.mk _ y) : ∀ n, levQ a n) n =
      Ideal.Quotient.mk (levIdeal a n) (seqRingLimProj cycTransition n y) :=
  rfl

end Lam

end ZInQ.Contrib.K16CoeffSheaf

