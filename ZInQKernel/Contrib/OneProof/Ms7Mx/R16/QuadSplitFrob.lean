import ZInQKernel.Contrib.OneProof.Ms7Mx.R16.MovingTraceDet
import ZInQKernel.Contrib.TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Frobenius elements at the places of a quadratic field

General facts on the places of a number field `K` above a rational prime `r`, used for the moving
primes of the moving-character Proposition (tex 3500–3515, 3686–3691):

* `natCard_quotient_eq_of_frob`: if a Frobenius element `g ∈ G_ℚ` at a prime `P` of `ℤ̄` above `r`
  fixes `K`, then the place `q = P ∩ 𝒪_K` has residue cardinality `r`;
* `galQ_fixes_of_generator`: `g` fixes `K` as soon as it fixes the image of a generator;
* `conjPlace_eq_of_ne`: in a quadratic field, the non-trivial conjugation carries one place
  above `r` to any other place above `r`;
* `conjStable_intPlaces`: a set of places cut out by rational integers is stable under every ring
  automorphism, so it carries an actual conjugation.

Kinds: PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQKernel.OneProof.R16.QuadSplit

open NumberField IsDedekindDomain Polynomial
open ZInQ.Manuscript.RC.PrintsArith (GalQ Qbar)
open ZInQ.Contrib.RC53Assist.FrobeniusMatch (integersEquiv)
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K]

/-- The image in `ℤ̄` of an integer of `K`, read in `Q̄`. -/
theorem coe_integersEquiv_algebraMap (e : AlgebraicClosure K ≃ₐ[ℚ] Qbar) (x : 𝓞 K) :
    ((integersEquiv e (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) x) :
      ZInQ.Contrib.ChebFD.C10.Zbar) : Qbar) = e (algebraMap K (AlgebraicClosure K) (x : K)) := by
  change ((NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
    (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) x) : 𝓞 Qbar) : Qbar) = _
  rw [NumberField.RingOfIntegers.mapRingEquiv_apply]
  rfl

/-- **Residue degree one at a place fixed by a Frobenius element.** If `g ∈ G_ℚ` is a Frobenius
element at a prime `P` of `ℤ̄` above the prime `r` and fixes `K`, then `q = P ∩ 𝒪_K` has residue
cardinality `r`. -/
theorem natCard_quotient_eq_of_frob (e : AlgebraicClosure K ≃ₐ[ℚ] Qbar) (g : GalQ) (r : ℕ)
    (hr : r.Prime) (P : Ideal ZInQ.Contrib.ChebFD.C10.Zbar) [P.IsPrime]
    (hPr : Ideal.under ℤ P = Ideal.span {(r : ℤ)})
    (hfrob : ∀ x y : ZInQ.Contrib.ChebFD.C10.Zbar, (y : Qbar) = g x - (x : Qbar) ^ r → y ∈ P)
    (hgK : ∀ x : K, g (e (algebraMap K (AlgebraicClosure K) x)) =
      e (algebraMap K (AlgebraicClosure K) x))
    (q : HeightOneSpectrum (𝓞 K))
    (hPq : Ideal.under (𝓞 K) (Ideal.comap (integersEquiv e) P) = q.asIdeal) :
    Nat.card (𝓞 K ⧸ q.asIdeal) = r := by
  have hkey : ∀ x : 𝓞 K, x ^ r - x ∈ q.asIdeal := by
    intro x
    set X : ZInQ.Contrib.ChebFD.C10.Zbar :=
      integersEquiv e (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) x)
    have hX : ((X : Qbar)) = e (algebraMap K (AlgebraicClosure K) (x : K)) :=
      coe_integersEquiv_algebraMap e x
    have hmem : X - X ^ r ∈ P := hfrob X (X - X ^ r) (by
      push_cast
      rw [hX, hgK])
    rw [← hPq]
    change integersEquiv e (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) (x ^ r - x)) ∈ P
    rw [map_sub, map_pow, map_sub, map_pow]
    have : -(X - X ^ r) ∈ P := P.neg_mem hmem
    simpa [X, neg_sub] using this
  have hrq : ((r : ℤ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hPq]
    change integersEquiv e (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) ((r : ℤ) : 𝓞 K)) ∈ P
    have h1 : (algebraMap ℤ ZInQ.Contrib.ChebFD.C10.Zbar (r : ℤ)) ∈ P := by
      have : (r : ℤ) ∈ Ideal.under ℤ P := by rw [hPr]; exact Ideal.mem_span_singleton_self _
      exact this
    simpa using h1
  have : q.asIdeal.IsMaximal := q.isMaximal
  let : Field (𝓞 K ⧸ q.asIdeal) := Ideal.Quotient.field _
  have : Finite (𝓞 K ⧸ q.asIdeal) := ZInQ.Contrib.CloudB3RC53.GenusOdd.finite_quotient q
  let : Fintype (𝓞 K ⧸ q.asIdeal) := Fintype.ofFinite _
  have hr1 : 1 < r := hr.one_lt
  have hroot : ∀ a : 𝓞 K ⧸ q.asIdeal, a ^ r = a := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hkey x
  have hle : Fintype.card (𝓞 K ⧸ q.asIdeal) ≤ r := by
    have hne : (X ^ r - X : (𝓞 K ⧸ q.asIdeal)[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hr1
    have hsub : (Finset.univ : Finset (𝓞 K ⧸ q.asIdeal)).val ⊆
        (X ^ r - X : (𝓞 K ⧸ q.asIdeal)[X]).roots := by
      intro a _
      rw [mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, hroot, sub_self]
    have := card_le_degree_of_subset_roots hsub
    rwa [FiniteField.X_pow_card_sub_X_natDegree_eq _ hr1] at this
  have hchar : CharP (𝓞 K ⧸ q.asIdeal) r := by
    have hz : ((r : ℕ) : 𝓞 K ⧸ q.asIdeal) = 0 := by
      have : ((r : ℤ) : 𝓞 K ⧸ q.asIdeal) = 0 := by
        rw [← map_intCast (Ideal.Quotient.mk q.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
        exact hrq
      exact_mod_cast this
    have := Fact.mk hr
    exact (CharP.charP_iff_prime_eq_zero hr).mpr hz
  have hge : r ≤ Fintype.card (𝓞 K ⧸ q.asIdeal) := by
    have := Fact.mk hr
    have hinj : Function.Injective (ZMod.castHom (dvd_refl r) (𝓞 K ⧸ q.asIdeal)) :=
      (ZMod.castHom (dvd_refl r) (𝓞 K ⧸ q.asIdeal)).injective
    have := Fintype.card_le_of_injective _ hinj
    rwa [ZMod.card] at this
  rw [Nat.card_eq_fintype_card]
  omega

/-- **`g` fixes `K` if it fixes a generator.** -/
theorem galQ_fixes_of_generator (e : AlgebraicClosure K ≃ₐ[ℚ] Qbar) (g : GalQ) (ρ₀ : K)
    (hgen : Algebra.adjoin ℚ {ρ₀} = ⊤)
    (hρ : g (e (algebraMap K (AlgebraicClosure K) ρ₀)) = e (algebraMap K (AlgebraicClosure K) ρ₀)) :
    ∀ x : K, g (e (algebraMap K (AlgebraicClosure K) x)) =
      e (algebraMap K (AlgebraicClosure K) x) := by
  let ρ : K →+* Qbar :=
    (e : AlgebraicClosure K →+* Qbar).comp (algebraMap K (AlgebraicClosure K))
  intro x
  have hx : x ∈ Algebra.adjoin ℚ {ρ₀} := hgen ▸ Algebra.mem_top
  change g (ρ x) = ρ x
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff.mp hy]
    exact hρ
  | algebraMap a => rw [eq_ratCast (algebraMap ℚ K) a, map_ratCast, map_ratCast]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | mul y z _ _ hy hz => rw [map_mul, map_mul, hy, hz]

/-- A ring automorphism of `K`, as a `ℚ`-algebra automorphism. -/
def toAlgEquivQ (κ : K ≃+* K) : K ≃ₐ[ℚ] K :=
  AlgEquiv.ofRingEquiv (f := κ) (fun c => by rw [eq_ratCast (algebraMap ℚ K) c, map_ratCast])

omit [NumberField K] in
/-- A place above the rational prime `r` lies over `rℤ`. -/
theorem liesOver_span_of_mem (r : ℕ) (hr : r.Prime) (q : HeightOneSpectrum (𝓞 K))
    (hq : ((r : ℤ) : 𝓞 K) ∈ q.asIdeal) : q.asIdeal.LiesOver (Ideal.span {(r : ℤ)}) := by
  constructor
  have hmax : (Ideal.span {(r : ℤ)}).IsMaximal :=
    (Ideal.span_singleton_prime (by exact_mod_cast hr.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hr) |>.isMaximal (by
        rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hr.ne_zero)
  have hle : Ideal.span {(r : ℤ)} ≤ q.asIdeal.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change algebraMap ℤ (𝓞 K) (r : ℤ) ∈ q.asIdeal
    simpa using hq
  have hne : q.asIdeal.under ℤ ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one]
    intro h1
    exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using h1))
  exact (hmax.eq_of_le hne hle)

/-- In a group of order two, two non-trivial elements are equal. -/
theorem eq_of_ne_one_of_card_two {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 2)
    {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) : a = b := by
  classical
  by_contra hab
  have : Fintype G := Fintype.ofFinite G
  have h3 : ({1, a, b} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => ha h.symm, fun h => hb h.symm⟩
  have := Finset.card_le_univ ({1, a, b} : Finset G)
  rw [h3, ← Nat.card_eq_fintype_card, hG] at this
  omega

/-- The Galois group of a quadratic field has order two. -/
theorem natCard_gal_eq_two (hK : Module.finrank ℚ K = 2) : Nat.card Gal(K/ℚ) = 2 := by
  have : IsGalois ℚ K := ZInQ.Contrib.CloudB3RC53.RankCounts.Genus.isGalois_of_finrank_two hK
  rw [← hK]
  exact IsGalois.card_aut_eq_finrank ℚ K

/-- Transitivity of the Galois group on the places above a prime. -/
theorem exists_gal_smul_eq (hK : Module.finrank ℚ K = 2) (r : ℕ) (hr : r.Prime)
    (q q' : HeightOneSpectrum (𝓞 K))
    (hq : ((r : ℤ) : 𝓞 K) ∈ q.asIdeal) (hq' : ((r : ℤ) : 𝓞 K) ∈ q'.asIdeal) :
    ∃ σ : Gal(K/ℚ), σ • q'.asIdeal = q.asIdeal := by
  have : IsGalois ℚ K := ZInQ.Contrib.CloudB3RC53.RankCounts.Genus.isGalois_of_finrank_two hK
  have h1 := liesOver_span_of_mem r hr q hq
  have h2 := liesOver_span_of_mem r hr q' hq'
  have hmq : q.asIdeal ∈ (Ideal.span {(r : ℤ)}).primesOver (𝓞 K) := ⟨q.isPrime, h1⟩
  have hmq' : q'.asIdeal ∈ (Ideal.span {(r : ℤ)}).primesOver (𝓞 K) := ⟨q'.isPrime, h2⟩
  have htr := Ideal.isPretransitive_of_isGaloisGroup (A := ℤ) (B := 𝓞 K)
    (Ideal.span {(r : ℤ)}) Gal(K/ℚ)
  obtain ⟨σ, hσ⟩ := @MulAction.IsPretransitive.exists_smul_eq _ _ _ htr
    ⟨q'.asIdeal, hmq'⟩ ⟨q.asIdeal, hmq⟩
  exact ⟨σ, congrArg Subtype.val hσ⟩

/-- The action of `toAlgEquivQ κ` on the integers is `mapRingEquiv κ`. -/
theorem toRingHom_toAlgEquivQ (κ : K ≃+* K) :
    (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) (toAlgEquivQ κ)) =
      ((NumberField.RingOfIntegers.mapRingEquiv κ : 𝓞 K ≃+* 𝓞 K) : 𝓞 K →+* 𝓞 K) := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change ((toAlgEquivQ κ • x : 𝓞 K) : K) =
    (((NumberField.RingOfIntegers.mapRingEquiv κ) x : 𝓞 K) : K)
  rw [NumberField.RingOfIntegers.mapRingEquiv_apply]
  exact algebraMap_smul_eq_apply (toAlgEquivQ κ) x

/-- `toAlgEquivQ κ ≠ 1` when `κ ≠ id`. -/
theorem toAlgEquivQ_ne_one (κ : K ≃+* K) (hκ : κ ≠ RingEquiv.refl K) : toAlgEquivQ κ ≠ 1 := by
  intro h
  apply hκ
  ext x
  exact congrArg (fun f : K ≃ₐ[ℚ] K => f x) h

/-- **The conjugation of a quadratic field moves the places above a prime.** If `κ ≠ id` and
`q ≠ q'` are places above the prime `r`, then `κ(q') = q`. -/
theorem conjPlace_eq_of_ne (hK : Module.finrank ℚ K = 2) (κ : K ≃+* K)
    (hκ : κ ≠ RingEquiv.refl K) (r : ℕ) (hr : r.Prime) (q q' : HeightOneSpectrum (𝓞 K))
    (hq : ((r : ℤ) : 𝓞 K) ∈ q.asIdeal) (hq' : ((r : ℤ) : 𝓞 K) ∈ q'.asIdeal) (hne : q ≠ q') :
    ZInQ.Manuscript.RC.CoefModules.conjPlace κ q' = q := by
  obtain ⟨σ, hσI⟩ := exists_gal_smul_eq hK r hr q q' hq hq'
  have hσ1 : σ ≠ 1 := by
    rintro rfl
    apply hne
    rw [one_smul] at hσI
    exact HeightOneSpectrum.ext hσI.symm
  have hσκ : σ = toAlgEquivQ κ :=
    eq_of_ne_one_of_card_two (natCard_gal_eq_two hK) hσ1 (toAlgEquivQ_ne_one κ hκ)
  apply HeightOneSpectrum.ext
  change Ideal.map ((NumberField.RingOfIntegers.mapRingEquiv κ : 𝓞 K ≃+* 𝓞 K) : 𝓞 K →+* 𝓞 K)
    q'.asIdeal = q.asIdeal
  rw [← toRingHom_toAlgEquivQ, ← hσκ, ← Ideal.pointwise_smul_def, hσI]

omit [NumberField K] in
/-- **Sets of places cut out by rational integers are stable under ring automorphisms.** -/
theorem intPlaces_stable (n : ℤ) (φ : K ≃+* K) (v w : HeightOneSpectrum (𝓞 K))
    (hw : w.asIdeal = Ideal.map (↑(NumberField.RingOfIntegers.mapRingEquiv φ)) v.asIdeal) :
    ((n : 𝓞 K) ∈ v.asIdeal ↔ (n : 𝓞 K) ∈ w.asIdeal) := by
  have hn : (NumberField.RingOfIntegers.mapRingEquiv φ) (n : 𝓞 K) = (n : 𝓞 K) := map_intCast _ _
  rw [hw]
  constructor
  · intro h
    rw [← hn]
    exact Ideal.mem_map_of_mem _ h
  · intro h
    obtain ⟨x, hx, hxn⟩ := (Ideal.mem_map_of_equiv _ _).mp h
    have : x = (n : 𝓞 K) :=
      (NumberField.RingOfIntegers.mapRingEquiv φ).injective (hxn.trans hn.symm)
    rwa [this] at hx

end ZInQKernel.OneProof.R16.QuadSplit
