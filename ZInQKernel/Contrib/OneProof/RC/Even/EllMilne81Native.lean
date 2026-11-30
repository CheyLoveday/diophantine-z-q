import ZInQKernel.Contrib.OneProof.RC.Even.EllMilne81All
import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateModule
import ZInQKernel.Contrib.OneProof.Ms7TS.Rational
import ZInQKernel.Contrib.Chebotarev.FrobeniusDenseOfExists

/-!
# Milne EC2 Prop. 8.1, proved: the `2`-power torsion fields are unramified outside `S`

Let `E/ℚ` be an elliptic curve with an integral model `W`, let `S` be a finite set of primes with
`2 ∈ S` and `v_p(Δ_E) = 0` for every prime `p ∉ S`. Then for every `n` the field
`L = ℚ(E[2ⁿ])` (inside `AlgebraicClosure ℚ`) is unramified at every prime `𝔓` of `𝓞_L` over a
prime `p ∉ S`.

The proof is global. `L/ℚ` is Galois, so the ramification index of `𝔓` is the order of its
inertia group (Mathlib). Let `σ` be in the inertia group. The localisation of `𝓞_L` at `𝔓` is a
valuation subring `O` of `L`; `σ` preserves `O` and acts trivially on its residue field. Since
`p` is odd and `Δ_E` is a `p`-unit, `E` is a good model at `O`, and reduction modulo the maximal
ideal of `O` is injective on `E(L)[2ⁿ]` and commutes with `σ`. Hence `σ` fixes every `2ⁿ`-torsion
point, hence every generator of `L`, so `σ = 1`.

* `milneEC2Prop81All_proved` (PROVED): `MilneEC2Prop81All`.
-/

noncomputable section

open NumberField WeierstrassCurve WeierstrassCurve.Affine

namespace ZInQ.Manuscript.RC.Even.Milne81Native

/-! ## The place of a nonzero prime of a number field -/

section Place

variable (K : Type) [Field K] [NumberField K] (P : Ideal (𝓞 K)) [hP : P.IsPrime]

/-- Membership in the localisation `(𝓞_K)_P`. -/
def PlaceMem (x : K) : Prop := ∃ a s : 𝓞 K, s ∉ P ∧ x * (s : K) = a

omit [NumberField K] in
theorem one_notMem_prime : (1 : 𝓞 K) ∉ P := (Ideal.ne_top_iff_one P).1 hP.ne_top

/-- **`(𝓞_K)_P` as a valuation subring of `K`** (for `P ≠ ⊥`). -/
def placeSubring (hP0 : P ≠ ⊥) : ValuationSubring K where
  carrier := {x | PlaceMem K P x}
  mul_mem' := by
    rintro x y ⟨a, s, hs, ha⟩ ⟨b, t, ht, hb⟩
    refine ⟨a * b, s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    linear_combination (y * (t : K)) * ha + (a : K) * hb
  one_mem' := ⟨1, 1, one_notMem_prime K P, by simp⟩
  add_mem' := by
    rintro x y ⟨a, s, hs, ha⟩ ⟨b, t, ht, hb⟩
    refine ⟨a * t + b * s, s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    linear_combination (t : K) * ha + (s : K) * hb
  zero_mem' := ⟨0, 1, one_notMem_prime K P, by simp⟩
  neg_mem' := by
    rintro x ⟨a, s, hs, ha⟩
    refine ⟨-a, s, hs, ?_⟩
    push_cast
    linear_combination -ha
  mem_or_inv_mem' := by
    intro x
    by_cases hx0 : x = 0
    · left
      exact ⟨0, 1, one_notMem_prime K P, by simp [hx0]⟩
    obtain ⟨r, s, hs, h | h⟩ := ZInQ.Contrib.ChebFD.HSyn.exists_frac_or_inv K P hP0 x hx0
    · exact Or.inl ⟨r, s, hs, h⟩
    · exact Or.inr ⟨r, s, hs, h⟩

variable {K P}

theorem mem_placeSubring {hP0 : P ≠ ⊥} {x : K} : x ∈ placeSubring K P hP0 ↔ PlaceMem K P x :=
  Iff.rfl

/-- An element of `P` has valuation `< 1` at the place of `P`. -/
theorem val_lt_one_of_mem {hP0 : P ≠ ⊥} {a : 𝓞 K} (ha : a ∈ P) :
    (placeSubring K P hP0).valuation (a : K) < 1 := by
  by_cases ha0 : (a : K) = 0
  · rw [ha0, map_zero]
    exact zero_lt_one
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  right
  rintro ⟨b, s, hs, hb⟩
  apply hs
  have : s = a * b := by
    apply RingOfIntegers.coe_injective
    change (s : K) = (a : K) * (b : K)
    rw [← hb, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  rw [this]
  exact P.mul_mem_right _ ha

end Place

/-! ## Inertia elements preserve the place and act trivially on its residue field -/

section Inertia

variable {K : Type} [Field K] [NumberField K] {P : Ideal (𝓞 K)} [hP : P.IsPrime] (hP0 : P ≠ ⊥)
  {σ : K ≃ₐ[ℚ] K} (hσ : σ ∈ Ideal.inertia (K ≃ₐ[ℚ] K) P)
include hσ

omit hP in
theorem inertia_smul_mem_iff (z : 𝓞 K) : σ • z ∈ P ↔ z ∈ P := by
  have hc : σ • z - z ∈ P := Ideal.mem_inertia.1 hσ z
  constructor
  · intro hz
    have := P.sub_mem hz hc
    rwa [sub_sub_cancel] at this
  · intro hz
    have := P.add_mem hc hz
    rwa [sub_add_cancel] at this

theorem map_mem_placeSubring {x : K} (hx : x ∈ placeSubring K P hP0) :
    σ x ∈ placeSubring K P hP0 := by
  obtain ⟨a, s, hs, ha⟩ := hx
  refine ⟨σ • a, σ • s, fun h => hs ((inertia_smul_mem_iff hσ s).1 h), ?_⟩
  change σ x * σ (s : K) = σ (a : K)
  rw [← map_mul, ha]

/-- **`σ` preserves the place.** -/
theorem mem_placeSubring_iff_map (x : K) :
    x ∈ placeSubring K P hP0 ↔ σ x ∈ placeSubring K P hP0 := by
  refine ⟨map_mem_placeSubring hP0 hσ, fun hx => ?_⟩
  have hσ' : σ⁻¹ ∈ Ideal.inertia (K ≃ₐ[ℚ] K) P := inv_mem hσ
  have := map_mem_placeSubring hP0 hσ' hx
  rwa [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply] at this

/-- **`σ` acts trivially on the residue field**: `v(σ x - x) < 1` on the place. -/
theorem val_map_sub_lt_one {x : K} (hx : x ∈ placeSubring K P hP0) :
    (placeSubring K P hP0).valuation (σ x - x) < 1 := by
  obtain ⟨a, s, hs, ha⟩ := hx
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  by_cases hd : σ x - x = 0
  · exact Or.inl hd
  right
  rintro ⟨a', s', hs', hd'⟩
  have hca : σ • a - a ∈ P := Ideal.mem_inertia.1 hσ a
  have hcs : σ • s - s ∈ P := Ideal.mem_inertia.1 hσ s
  let n : 𝓞 K := σ • a * s - a * σ • s
  have hn : n ∈ P := by
    have : n = (σ • a - a) * s - a * (σ • s - s) := by ring
    rw [this]
    exact P.sub_mem (P.mul_mem_right _ hca) (P.mul_mem_left _ hcs)
  have e1 : σ x * σ (s : K) = σ (a : K) := by rw [← map_mul, ha]
  have e3 : (σ x - x) * (σ (s : K) * (s : K)) = (n : K) := by
    simp only [n]
    push_cast
    change _ = σ (a : K) * (s : K) - (a : K) * σ (s : K)
    linear_combination (s : K) * e1 - σ (s : K) * ha
  have e4 : (s' : K) = (σ x - x) * (a' : K) := by
    rw [← hd', ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  have e5 : s' * (σ • s * s) = a' * n := by
    apply RingOfIntegers.coe_injective
    change (s' : K) * (σ (s : K) * (s : K)) = (a' : K) * (n : K)
    rw [e4, ← e3]
    ring
  have hmem : s' * (σ • s * s) ∈ P := e5 ▸ P.mul_mem_left _ hn
  rcases hP.mem_or_mem hmem with h1 | h1
  · exact hs' h1
  rcases hP.mem_or_mem h1 with h2 | h2
  · exact hs ((inertia_smul_mem_iff hσ s).1 h2)
  · exact hs h2

end Inertia

/-! ## Torsion points are fixed by automorphisms acting trivially on the residue field -/

section Torsion

open ZInQ.Contrib.OneProof.Ms7TS ZInQ.Contrib.OneProof.Ms7HK

variable {K : Type*} [Field K] [dK : DecidableEq K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
  {O : ValuationSubring K}
  {r : ℕ} [Fact r.Prime] (hO : O.valuation (r : K) < 1) {E : WeierstrassCurve ℚ} (hr2 : r ≠ 2)
  (hE : GoodRat E r) (σ : K →ₐ[ℚ] K) (hσO : ∀ x, x ∈ O ↔ σ x ∈ O)
  (hσres : ∀ x ∈ O, O.valuation (σ x - x) < 1)
include hO hr2 hE hσO hσres

/-- **A `2ⁿ`-torsion point is fixed by `σ`**: reduction at `O` is injective on `E(K)[2ⁿ]` and
commutes with `σ`, which induces the identity on the residue field. -/
theorem map_eq_self_of_torsion {n : ℕ} (P : (E.toAffine.baseChange K).Point)
    (hP : ((2 ^ n : ℕ) : ℤ) • P = 0) : Point.map (W' := E.toAffine) σ P = P := by
  obtain rfl : dK = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have hρ := isReduction_redHom hO hr2 hE
  have hτ : ∀ o : O, redHom hO ⟨σ o, (hσO o).mp o.2⟩ = (AlgHom.id (ZMod r) _) (redHom hO o) := by
    intro o
    rw [AlgHom.id_apply, ← sub_eq_zero, ← map_sub, redHom_eq_zero_iff]
    exact hσres o o.2
  have hmap := red_map hρ σ hσO (AlgHom.id (ZMod r) _) hτ P
  have hPm : ((2 ^ n : ℕ) : ℤ) • Point.map (W' := E.toAffine) σ P = 0 := by
    rw [← map_zsmul, hP, map_zero]
  have hinj := redTors_injective hρ n
  have := @hinj ⟨_, hPm⟩ ⟨P, hP⟩ (by
    apply Subtype.ext
    rw [coe_redTors, coe_redTors]
    change red hρ (Point.map (W' := E.toAffine) σ P) = red hρ P
    rw [hmap]
    exact Point.map_id _)
  exact congrArg Subtype.val this

variable {K' : Type*} [Field K'] [Algebra ℚ K'] [DecidableEq K'] (f : K →ₐ[ℚ] K')

/-- The same, for a point whose image in a larger field is `2ⁿ`-torsion. -/
theorem map_eq_self_of_map_torsion {n : ℕ} (P : (E.toAffine.baseChange K).Point)
    (hP : ((2 ^ n : ℕ) : ℤ) • Point.map (W' := E.toAffine) f P = 0) :
    Point.map (W' := E.toAffine) σ P = P := by
  refine map_eq_self_of_torsion hO hr2 hE σ hσO hσres (n := n) P ?_
  apply Point.map_injective f
  rw [map_zsmul, hP, map_zero]

end Torsion

/-! ## The torsion fields -/

section TorsionField

open ZInQ.Contrib.OneProof.Ms7TS

variable {E : WeierstrassCurve ℚ} {n : ℕ}

/-- **An automorphism fixing the coordinates of every `2ⁿ`-torsion point is the identity.** -/
theorem eq_one_of_fix_coords (σ : ellTorsionField E (AlgebraicClosure ℚ) n ≃ₐ[ℚ]
      ellTorsionField E (AlgebraicClosure ℚ) n)
    (hfix : ∀ (Q : ellTorsion E (AlgebraicClosure ℚ) n) (z : AlgebraicClosure ℚ)
      (hz : z ∈ ellPointCoords E (AlgebraicClosure ℚ) (Q : ellPoints E (AlgebraicClosure ℚ))),
        σ ⟨z, mem_ellTorsionField E (AlgebraicClosure ℚ) Q hz⟩ =
          ⟨z, mem_ellTorsionField E (AlgebraicClosure ℚ) Q hz⟩) :
    σ = 1 := by
  ext ⟨z, hz⟩
  change ((σ ⟨z, hz⟩ : ellTorsionField E (AlgebraicClosure ℚ) n) : AlgebraicClosure ℚ) = z
  have key : ∀ (x : AlgebraicClosure ℚ) (hx : x ∈ ellTorsionField E (AlgebraicClosure ℚ) n),
      σ ⟨x, hx⟩ = ⟨x, hx⟩ := by
    intro x hx
    refine IntermediateField.adjoin_induction ℚ
      (motive := fun x hx => σ ⟨x, hx⟩ = ⟨x, hx⟩) ?_ ?_ ?_ ?_ ?_ hx
    · intro x hx
      obtain ⟨Q, hQ⟩ := Set.mem_iUnion.1 hx
      exact hfix Q x hQ
    · intro q
      exact σ.commutes q
    · intro x y hx hy ex ey
      have : (⟨x + y, IntermediateField.add_mem _ hx hy⟩ :
          ellTorsionField E (AlgebraicClosure ℚ) n) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, ex, ey]
    · intro x hx ex
      have : (⟨x⁻¹, IntermediateField.inv_mem _ hx⟩ :
          ellTorsionField E (AlgebraicClosure ℚ) n) = (⟨x, hx⟩)⁻¹ := rfl
      rw [this, map_inv₀, ex]
    · intro x y hx hy ex ey
      have : (⟨x * y, IntermediateField.mul_mem _ hx hy⟩ :
          ellTorsionField E (AlgebraicClosure ℚ) n) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, map_mul, ex, ey]
  rw [key z hz]

/-- **`σ` fixes the coordinates of every `2ⁿ`-torsion point** when it preserves a place `O` over an
odd prime `r` of good reduction and acts trivially on its residue field. -/
theorem fix_coords {O : ValuationSubring (ellTorsionField E (AlgebraicClosure ℚ) n)} {r : ℕ}
    [Fact r.Prime] (hO : O.valuation (r : ellTorsionField E (AlgebraicClosure ℚ) n) < 1)
    (hr2 : r ≠ 2) (hE : GoodRat E r)
    (σ : ellTorsionField E (AlgebraicClosure ℚ) n ≃ₐ[ℚ] ellTorsionField E (AlgebraicClosure ℚ) n)
    (hσO : ∀ x, x ∈ O ↔ σ x ∈ O) (hσres : ∀ x ∈ O, O.valuation (σ x - x) < 1)
    (Q : ellTorsion E (AlgebraicClosure ℚ) n) (z : AlgebraicClosure ℚ)
    (hz : z ∈ ellPointCoords E (AlgebraicClosure ℚ) (Q : ellPoints E (AlgebraicClosure ℚ))) :
    σ ⟨z, mem_ellTorsionField E (AlgebraicClosure ℚ) Q hz⟩ =
      ⟨z, mem_ellTorsionField E (AlgebraicClosure ℚ) Q hz⟩ := by
  obtain ⟨Q, hQ⟩ := Q
  rcases Q with _ | ⟨x, y, h⟩
  · exact absurd hz (Set.notMem_empty z)
  have hx : x ∈ ellTorsionField E (AlgebraicClosure ℚ) n :=
    mem_ellTorsionField E (AlgebraicClosure ℚ) ⟨_, hQ⟩ (z := x) (Set.mem_insert x _)
  have hy : y ∈ ellTorsionField E (AlgebraicClosure ℚ) n :=
    mem_ellTorsionField E (AlgebraicClosure ℚ) ⟨_, hQ⟩ (z := y) (Set.mem_insert_of_mem x rfl)
  let f := (ellTorsionField E (AlgebraicClosure ℚ) n).val
  have hL : (E.toAffine.baseChange (ellTorsionField E (AlgebraicClosure ℚ) n)).Nonsingular
      ⟨x, hx⟩ ⟨y, hy⟩ :=
    (baseChange_nonsingular E.toAffine (f := f) Subtype.val_injective _ _).1 h
  have hQ' : ((2 ^ n : ℕ) : ℤ) • (Point.some x y h : ellPoints E (AlgebraicClosure ℚ)) = 0 := by
    have := (Submodule.mem_torsionBy_iff _ _).1 hQ
    exact_mod_cast this
  have hfixP := map_eq_self_of_map_torsion hO hr2 hE σ.toAlgHom hσO hσres f (n := n)
    (Point.some _ _ hL) (by rw [Point.map_some]; exact hQ')
  rw [Point.map_some] at hfixP
  obtain ⟨h1, h2⟩ := Point.some.inj hfixP
  rcases hz with rfl | hz
  · exact h1
  · rw [Set.mem_singleton_iff] at hz
    subst hz
    exact h2

end TorsionField

/-! ## Milne EC2 Prop. 8.1 -/

open ZInQ.Contrib.OneProof.Ms7TS in
/-- An integral model with `v_p(Δ) = 0` gives good reduction at `p` in the sense of `GoodRat`. -/
theorem goodRat_of_integral {E : WeierstrassCurve ℚ} [E.IsElliptic] {W : WeierstrassCurve ℤ}
    (hW : W.map (Int.castRingHom ℚ) = E) {p : ℕ} (hp : p.Prime) (hΔ : padicValRat p E.Δ = 0) :
    GoodRat E p := by
  have hΔ0 : E.Δ ≠ 0 := (WeierstrassCurve.isUnit_Δ E).ne_zero
  subst hW
  have hd : ∀ m : ℤ, ¬p ∣ ((Int.castRingHom ℚ) m).den := fun m h => by
    rw [eq_intCast, Rat.den_intCast] at h
    exact hp.not_dvd_one h
  exact ⟨hd _, hd _, hd _, hd _, hd _, hΔ0, hΔ⟩

/-- **Milne, *Elliptic Curves*, 2nd ed., Prop. 8.1, for the `2`-power torsion fields** (PROVED).
For `E/ℚ` with an integral model, `2 ∈ S` and `v_p(Δ_E) = 0` for every prime `p ∉ S`, every field
`ℚ(E[2ⁿ])` is unramified at every prime over a prime `p ∉ S`. -/
theorem milneEC2Prop81All_proved : MilneEC2Prop81All := by
  intro E _ S W hW h2 hΔ n p hp hpS P hP hPo
  have : NumberField (ellTorsionField E (AlgebraicClosure ℚ) n) := ⟨⟩
  have : Normal ℚ (ellTorsionField E (AlgebraicClosure ℚ) n) :=
    normal_ellTorsionField E (AlgebraicClosure ℚ) n
  have : IsGalois ℚ (ellTorsionField E (AlgebraicClosure ℚ) n) := ⟨⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := fun h => hpS (h ▸ h2)
  have hspan : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.mp hp)
  have hpP : ((p : ℤ) : 𝓞 (ellTorsionField E (AlgebraicClosure ℚ) n)) ∈ P := by
    have h1 : (p : ℤ) ∈ P.under ℤ := by
      rw [← Ideal.over_def P (Ideal.span {(p : ℤ)})]
      exact Ideal.mem_span_singleton_self _
    exact h1
  have hP0 : P ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mem_bot] at hpP
    exact (by exact_mod_cast hp.ne_zero :
      ((p : ℤ) : 𝓞 (ellTorsionField E (AlgebraicClosure ℚ) n)) ≠ 0) hpP
  have hE := goodRat_of_integral hW hp (hΔ p hp hpS)
  have hI : Ideal.inertia (ellTorsionField E (AlgebraicClosure ℚ) n ≃ₐ[ℚ]
      ellTorsionField E (AlgebraicClosure ℚ) n) P = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    have hO : (placeSubring _ P hP0).valuation
        (p : ellTorsionField E (AlgebraicClosure ℚ) n) < 1 := by
      have := val_lt_one_of_mem (hP0 := hP0) hpP
      exact_mod_cast this
    exact eq_one_of_fix_coords σ
      (fix_coords hO hp2 hE σ (mem_placeSubring_iff_map hP0 hσ)
        (fun x hx => val_map_sub_lt_one hP0 hσ hx))
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn
    (G := ellTorsionField E (AlgebraicClosure ℚ) n ≃ₐ[ℚ] ellTorsionField E (AlgebraicClosure ℚ) n)
    (Ideal.span {(p : ℤ)}) P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P
    (ellTorsionField E (AlgebraicClosure ℚ) n ≃ₐ[ℚ] ellTorsionField E (AlgebraicClosure ℚ) n),
    hI, Subgroup.card_bot] at hcard
  exact hcard.symm

end ZInQ.Manuscript.RC.Even.Milne81Native
