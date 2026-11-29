import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces
import ZInQKernel.Contrib.Chebotarev.Exists
import ZInQKernel.HDecomp.Textbook.BrauerNesbitt
import ZInQKernel.HDecomp.C10.C10

/-!
# hRank V1, Phase 1, package P-BN: conjugacy from traces (lane L4)

`traceConjOfIrreducible_holds : TraceConjOfIrreducible` (statement in `Interfaces.lean`): two
continuous `ρ₁, ρ₂ : G_ℚ → GL₂(ℚ̄_ℓ)` with entries in a subfield `F` of `ℚ̄_ℓ`, unramified outside
a finite set `S` of primes, with equal traces at every arithmetic Frobenius (`PkgI4.IsArithFrob`
at a place `v` of `ℚ̄` above `p`) for `p ∉ S`, `ρ₁` irreducible over `F`, are conjugate by an
`h ∈ GL₂(ℚ̄_ℓ)` with `h` and `h⁻¹` having entries in `F`.

Route.

* **Part A (places).** For a prime `𝔓` of `ℤ̄` (the integral closure of `ℤ` in `ℚ̄`) containing
  a nonzero integer, `locVal` is the valuation subring `(ℤ̄)_𝔓` of `ℚ̄`. It is a valuation ring
  because every `x ∈ ℚ̄` lies in the number field `E = ℚ(x)`, where `(𝓞_E)_{𝔓 ∩ 𝓞_E}` is a
  discrete valuation ring (a Dedekind domain localized at a nonzero prime: Atiyah–Macdonald,
  Thm. 9.3), hence a valuation ring of `E`. The bridge `exists_place_of_isFrobAt` turns a
  Frobenius at `𝔓` in the sense of `GlueC10.IsFrobAt` (`g x ≡ x^p mod 𝔓` on `ℤ̄`) into
  `PkgI4.LiesOver (locVal 𝔓) p` and `PkgI4.IsArithFrob g (locVal 𝔓) p`.
* **Part B (density).** The tree proves that Frobenius elements at primes outside `S` are dense
  in `G_ℚ` (`GlueC10.frobDense`, from Chebotarev `ZInQ.Contrib.chebotarevExists_c10` and the
  proved lift `GlueC10.frobLift`; cf. Serre, *Abelian ℓ-adic representations*, I-8, UNVERIFIED
  locator). The traces of `ρ₁, ρ₂` are continuous, so by `GlueC10.eq_of_eq_on_frob` and Part A
  they agree on all of `G_ℚ` (`trace_eq_of_frob`).
* **Part C (algebra over `F`).** Both representations descend to `GL₂(F)` (`descend`). `ρ₁` has
  no invariant `F`-line, hence is semisimple (`hsyn_of_irr`). `ρ₂` has no invariant `F`-line
  either (`irr_of_trace_eq`): an invariant line of `ρ₂` is a simple `F[G_ℚ]`-submodule, which
  embeds in the semisimple `ρ₁` because the traces agree (`TSkolemKW.exists_injective_of_trace_eq`,
  the key step of Brauer–Nesbitt in characteristic 0), and its image is a `ρ₁`-invariant line.
  Brauer–Nesbitt over `F` (`TSkolemKW.hsynBrauerNesbitt`; Curtis–Reiner (27.13), Lang,
  *Algebra*, XVII Cor. 3.8, UNVERIFIED locators) then gives `P ∈ GL₂(F)` with
  `ρ₂ = P ρ₁ P⁻¹`, and `h` is the image of `P` in `GL₂(ℚ̄_ℓ)`.

No Frobenius-lift hypothesis is needed: the lift is `GlueC10.frobLift`, proved in the tree.
-/

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankV1

open PkgI4 NumberField

namespace TraceConj

/-! ## Part A. The place `(ℤ̄)_𝔓` of `ℚ̄` and the Frobenius bridge -/

/-- **Fractions in a number field (valuation property of `(𝓞_E)_Q`).** For a number field `E`, a
prime `Q` of `𝓞_E` with `Q ≠ ⊥`, and `y ∈ E`: `y` or `y⁻¹` is a fraction `a / s` with
`a, s ∈ 𝓞_E` and `s ∉ Q`. Proof: `(𝓞_E)_Q` is a discrete valuation ring (Atiyah–Macdonald,
Thm. 9.3; Mathlib's `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`), hence a
valuation ring (`ValuationRing.iff_local_bezout_domain`); compare the numerator and the
denominator of `y` there. -/
theorem exists_frac_or_inv (E : Type) [Field E] [NumberField E] (Q : Ideal (𝓞 E)) [Q.IsPrime]
    (hQ : Q ≠ ⊥) (y : E) :
    (∃ a s : 𝓞 E, s ∉ Q ∧ y * algebraMap (𝓞 E) E s = algebraMap (𝓞 E) E a) ∨
      (∃ a s : 𝓞 E, s ∉ Q ∧ y⁻¹ * algebraMap (𝓞 E) E s = algebraMap (𝓞 E) E a) := by
  have hdvr : IsDiscreteValuationRing (Localization.AtPrime Q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 E) hQ _
  have hval : ValuationRing (Localization.AtPrime Q) :=
    ValuationRing.iff_local_bezout_domain.mpr ⟨inferInstance, inferInstance⟩
  have hinj : Function.Injective (algebraMap (𝓞 E) (Localization.AtPrime Q)) :=
    IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) y
  have hd0 : algebraMap (𝓞 E) E d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr (nonZeroDivisors.ne_zero hd)
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap (𝓞 E) (Localization.AtPrime Q) n)
    (algebraMap (𝓞 E) (Localization.AtPrime Q) d)
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl c
  have key : ∀ u v : 𝓞 E, algebraMap (𝓞 E) (Localization.AtPrime Q) u *
      IsLocalization.mk' (Localization.AtPrime Q) a s =
        algebraMap (𝓞 E) (Localization.AtPrime Q) v → u * a = v * s := by
    intro u v h
    apply hinj
    rw [map_mul, map_mul, ← h, mul_assoc, IsLocalization.mk'_spec]
  have hs : (s : 𝓞 E) ∉ Q := s.2
  have hs0 : algebraMap (𝓞 E) E s ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr ?_
    rintro h0
    exact hs (h0 ▸ Q.zero_mem)
  rcases hc with hc | hc
  · have e := key n d hc
    have e' : algebraMap (𝓞 E) E n * algebraMap (𝓞 E) E a =
        algebraMap (𝓞 E) E d * algebraMap (𝓞 E) E s := by
      rw [← map_mul, ← map_mul, e]
    have hn0 : algebraMap (𝓞 E) E n ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at e'
      exact mul_ne_zero hd0 hs0 e'.symm
    right
    refine ⟨a, s, hs, ?_⟩
    rw [inv_div, div_mul_eq_mul_div, div_eq_iff hn0, ← e']
    ring
  · have e := key d n hc
    have e' : algebraMap (𝓞 E) E d * algebraMap (𝓞 E) E a =
        algebraMap (𝓞 E) E n * algebraMap (𝓞 E) E s := by
      rw [← map_mul, ← map_mul, e]
    left
    refine ⟨a, s, hs, ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff hd0, ← e']
    ring

variable (P : Ideal GlueC10.Zbar)

/-- The localization `(ℤ̄)_𝔓` inside `ℚ̄`, for an ideal `P = 𝔓` of `ℤ̄`: the `x ∈ ℚ̄` with
`x · s ∈ ℤ̄` for some `s ∈ ℤ̄ ∖ 𝔓`. -/
def locSet : Set Qbar :=
  {x | ∃ a s : GlueC10.Zbar, s ∉ P ∧ x * (s : Qbar) = (a : Qbar)}

/-- **`(ℤ̄)_𝔓` is a valuation ring.** For a prime `P = 𝔓` of `ℤ̄` containing the nonzero integer
`p` (hypotheses `hp : p ≠ 0`, `hpP : p ∈ 𝔓`), every `x ∈ ℚ̄` satisfies `x ∈ (ℤ̄)_𝔓` or
`x⁻¹ ∈ (ℤ̄)_𝔓`: apply `exists_frac_or_inv` in `E = ℚ(x)` at the nonzero prime `𝔓 ∩ 𝓞_E`
(nonzero as it contains `p`), and push the fraction into `ℚ̄` with `GlueC10.toZbar`. -/
theorem locSet_mem_or_inv_mem [P.IsPrime] (p : ℕ) (hp : p ≠ 0)
    (hpP : (p : GlueC10.Zbar) ∈ P) (x : Qbar) : x ∈ locSet P ∨ x⁻¹ ∈ locSet P := by
  set E : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ {x}
  have hE : FiniteDimensional ℚ E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField E := ⟨⟩
  set Q : Ideal (𝓞 E) := P.comap (GlueC10.toZbar E)
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQ0 : Q ≠ ⊥ := by
    intro h0
    have hpQ : (p : 𝓞 E) ∈ Q := by
      change GlueC10.toZbar E (p : 𝓞 E) ∈ P
      rw [map_natCast]
      exact hpP
    rw [h0, Ideal.mem_bot] at hpQ
    have : (p : E) = 0 := by
      have := congrArg (algebraMap (𝓞 E) E) hpQ
      rwa [map_natCast, map_zero] at this
    exact hp (by exact_mod_cast this)
  have hxE : x ∈ E := IntermediateField.mem_adjoin_simple_self ℚ x
  have hco : ∀ z : 𝓞 E, ((GlueC10.toZbar E z : GlueC10.Zbar) : Qbar) =
      ((algebraMap (𝓞 E) E z : E) : Qbar) := fun z => GlueC10.toZbar_coe E z
  rcases exists_frac_or_inv E Q hQ0 ⟨x, hxE⟩ with ⟨a, s, hs, h⟩ | ⟨a, s, hs, h⟩
  · left
    refine ⟨GlueC10.toZbar E a, GlueC10.toZbar E s, hs, ?_⟩
    rw [hco, hco]
    have := congrArg (fun z : E => (z : Qbar)) h
    simpa using this
  · right
    refine ⟨GlueC10.toZbar E a, GlueC10.toZbar E s, hs, ?_⟩
    rw [hco, hco]
    have := congrArg (fun z : E => (z : Qbar)) h
    simpa using this

/-- **The place `(ℤ̄)_𝔓`.** For a prime `P = 𝔓` of `ℤ̄` containing the nonzero integer `p`
(`hp : p ≠ 0`, `hpP : p ∈ 𝔓`), the valuation subring of `ℚ̄` with carrier `locSet P`. -/
def locVal [hP : P.IsPrime] (p : ℕ) (hp : p ≠ 0) (hpP : (p : GlueC10.Zbar) ∈ P) :
    ValuationSubring Qbar where
  carrier := locSet P
  mul_mem' := by
    rintro x y ⟨a, s, hs, hx⟩ ⟨b, t, ht, hy⟩
    refine ⟨a * b, s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    linear_combination (y * (t : Qbar)) * hx + (a : Qbar) * hy
  one_mem' := ⟨1, 1, (Ideal.ne_top_iff_one P).mp hP.ne_top, by simp⟩
  add_mem' := by
    rintro x y ⟨a, s, hs, hx⟩ ⟨b, t, ht, hy⟩
    refine ⟨a * t + b * s, s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    linear_combination (t : Qbar) * hx + (s : Qbar) * hy
  zero_mem' := ⟨0, 1, (Ideal.ne_top_iff_one P).mp hP.ne_top, by simp⟩
  neg_mem' := by
    rintro x ⟨a, s, hs, hx⟩
    refine ⟨-a, s, hs, ?_⟩
    push_cast
    linear_combination (-1 : Qbar) * hx
  mem_or_inv_mem' := locSet_mem_or_inv_mem P p hp hpP

variable [hP : P.IsPrime] (p : ℕ) (hp : p ≠ 0) (hpP : (p : GlueC10.Zbar) ∈ P)

/-- Membership in `locVal P p hp hpP` is membership in `locSet P` (for a prime `P` of `ℤ̄`
containing `p ≠ 0`). -/
theorem mem_locVal_iff (x : Qbar) : x ∈ locVal P p hp hpP ↔ x ∈ locSet P := Iff.rfl

/-- **Nonunits of `(ℤ̄)_𝔓`.** For a prime `P = 𝔓` of `ℤ̄` containing `p ≠ 0` (`hp`, `hpP`), if
`x · t = b` with `b ∈ 𝔓` (`hb`) and `t ∈ ℤ̄ ∖ 𝔓` (`ht`, `h`), then `x` is a nonunit of
`locVal P p hp hpP` (if `x · y = 1` with `y · w ∈ ℤ̄`, `w ∉ 𝔓`, then `t · w = b · (y w) ∈ 𝔓`). -/
theorem mem_nonunits_locVal (x : Qbar) (b t : GlueC10.Zbar) (hb : b ∈ P) (ht : t ∉ P)
    (h : x * (t : Qbar) = (b : Qbar)) : x ∈ (locVal P p hp hpP).nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
  refine ⟨⟨b, t, ht, h⟩, ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hunit
  obtain ⟨y, hy⟩ := hunit.exists_right_inv
  obtain ⟨c, w, hw, hc⟩ : (y : Qbar) ∈ locSet P := y.2
  have hxy : x * (y : Qbar) = 1 := congrArg Subtype.val hy
  have htw : t * w = b * c := by
    apply Subtype.ext
    push_cast
    rw [← h, ← hc]
    linear_combination (-((t : Qbar) * (w : Qbar))) * hxy
  have hbc : t * w ∈ P := htw ▸ P.mul_mem_right c hb
  exact (hP.mem_or_mem hbc).elim ht hw

/-- **`(ℤ̄)_𝔓` lies over `p`.** For a prime `P = 𝔓` of `ℤ̄` containing `p ≠ 0` (`hp`, `hpP`),
`PkgI4.LiesOver (locVal P p hp hpP) p`: `p · 1 = p ∈ 𝔓` and `1 ∉ 𝔓`. -/
theorem liesOver_locVal : LiesOver (locVal P p hp hpP) p := by
  refine mem_nonunits_locVal P p hp hpP (p : Qbar) (p : GlueC10.Zbar) 1 hpP
    ((Ideal.ne_top_iff_one P).mp hP.ne_top) ?_
  simp

open scoped Pointwise in
/-- **Frobenius at `𝔓` is an arithmetic Frobenius at `(ℤ̄)_𝔓`.** For a prime `P = 𝔓` of `ℤ̄`
containing `p ≠ 0` (`hp`, `hpP`) and `h ∈ G_ℚ` with `h x - x^p ∈ 𝔓` for every `x ∈ ℤ̄` (`hcong`,
the congruence of `GlueC10.IsFrobAt`): `PkgI4.IsArithFrob h (locVal P p hp hpP) p`.
`h` and `h⁻¹` preserve `ℤ̄` and `𝔓` (`h z ∈ 𝔓 ↔ z ∈ 𝔓` by the congruence and primality), so
`h • (ℤ̄)_𝔓 = (ℤ̄)_𝔓` (`h` is in the decomposition group); for `x = a / s`,
`(h x - x^p) · h(s) s^p = (h a - a^p) s^p - a^p (h s - s^p) ∈ 𝔓` with `h(s) s^p ∉ 𝔓`. -/
theorem isArithFrob_locVal (h : GQ)
    (hcong : ∀ x y : GlueC10.Zbar, (y : Qbar) = h (x : Qbar) - (x : Qbar) ^ p → y ∈ P) :
    IsArithFrob h (locVal P p hp hpP) p := by
  have hint : ∀ (g : GQ) (z : GlueC10.Zbar), IsIntegral ℤ (g (z : Qbar)) := fun g z =>
    (z.2 : IsIntegral ℤ (z : Qbar)).map ((g : Qbar →ₐ[ℚ] Qbar).restrictScalars ℤ)
  let hZ : GQ → GlueC10.Zbar → GlueC10.Zbar := fun g z => ⟨g (z : Qbar), hint g z⟩
  have hZc : ∀ g z, ((hZ g z : GlueC10.Zbar) : Qbar) = g (z : Qbar) := fun _ _ => rfl
  have hdiff : ∀ z : GlueC10.Zbar, hZ h z - z ^ p ∈ P := fun z =>
    hcong z _ (by push_cast; rfl)
  have hfwd : ∀ z : GlueC10.Zbar, z ∈ P → hZ h z ∈ P := fun z hz => by
    have := P.add_mem (hdiff z) (P.pow_mem_of_mem hz p (Nat.pos_of_ne_zero hp))
    rwa [sub_add_cancel] at this
  have hback : ∀ z : GlueC10.Zbar, hZ h z ∈ P → z ∈ P := fun z hz => by
    have := P.sub_mem hz (hdiff z)
    rw [sub_sub_cancel] at this
    exact hP.mem_of_pow_mem p this
  have hstab : ∀ g : GQ, (∀ z : GlueC10.Zbar, hZ g z ∈ P → z ∈ P) →
      ∀ x ∈ locSet P, g x ∈ locSet P := by
    rintro g hg x ⟨a, s, hs, hx⟩
    refine ⟨hZ g a, hZ g s, fun h' => hs (hg s h'), ?_⟩
    rw [hZc, hZc, ← map_mul, hx]
  have hinvback : ∀ z : GlueC10.Zbar, hZ h⁻¹ z ∈ P → z ∈ P := fun z hz => by
    have := hfwd _ hz
    have e : hZ h (hZ h⁻¹ z) = z := Subtype.ext (by
      rw [hZc, hZc]
      exact AlgEquiv.apply_symm_apply h (z : Qbar))
    rwa [e] at this
  refine ⟨?_, ?_⟩
  · rw [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff]
    ext x
    rw [ValuationSubring.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hstab h hback s hs
    · intro hx
      refine ⟨h⁻¹ x, hstab h⁻¹ hinvback x hx, ?_⟩
      exact AlgEquiv.apply_symm_apply h x
  · rintro x ⟨a, s, hs, hx⟩
    refine mem_nonunits_locVal P p hp hpP _ ((hZ h a - a ^ p) * s ^ p - a ^ p * (hZ h s - s ^ p))
      (hZ h s * s ^ p) (P.sub_mem (P.mul_mem_right _ (hdiff a)) (P.mul_mem_left _ (hdiff s)))
      (fun h' => (hP.mem_or_mem h').elim (fun h'' => hs (hback s h''))
        (fun h'' => hs (hP.mem_of_pow_mem p h''))) ?_
    have e1 : h x * h (s : Qbar) = h (a : Qbar) := by rw [← map_mul, hx]
    have e2 : x ^ p * (s : Qbar) ^ p = (a : Qbar) ^ p := by rw [← mul_pow, hx]
    push_cast
    rw [hZc, hZc]
    linear_combination (s : Qbar) ^ p * e1 - h (s : Qbar) * e2

/-- **The Frobenius bridge.** For `g ∈ G_ℚ` and a prime `p` (`hp`) with `GlueC10.IsFrobAt g p`
(`hg`: some prime `𝔓` of `ℤ̄` over `p` with `g x ≡ x^p mod 𝔓` on `ℤ̄`), there is a place `v` of
`ℚ̄` with `PkgI4.LiesOver v p` and `PkgI4.IsArithFrob g v p`, namely `v = (ℤ̄)_𝔓`
(`locVal`, `liesOver_locVal`, `isArithFrob_locVal`). -/
theorem exists_place_of_isFrobAt (g : GQ) (p : ℕ) (hp : p.Prime) (hg : GlueC10.IsFrobAt g p) :
    ∃ v : ValuationSubring Qbar, LiesOver v p ∧ IsArithFrob g v p := by
  obtain ⟨P, hP, hPp, hcong⟩ := hg
  have hpP : (p : GlueC10.Zbar) ∈ P := by
    have h1 : ((p : ℤ) : ℤ) ∈ P.under ℤ := by
      rw [hPp]
      exact Ideal.mem_span_singleton_self _
    have h2 : algebraMap ℤ GlueC10.Zbar (p : ℤ) ∈ P := h1
    simpa using h2
  exact ⟨locVal P p hp.ne_zero hpP, liesOver_locVal P p hp.ne_zero hpP,
    isArithFrob_locVal P p hp.ne_zero hpP g hcong⟩

/-- **Non-vacuity of the Frobenius hypothesis.** For every prime `p` (`hp`) there are a place `v`
of `ℚ̄` and `σ ∈ G_ℚ` with `PkgI4.LiesOver v p` and `PkgI4.IsArithFrob σ v p`: a prime `𝔓` of
`ℤ̄` over `p` exists (going up, `Ideal.exists_ideal_over_prime_of_isIntegral`), it has a
Frobenius in `G_ℚ` (`GlueC10.frobExistsAt_of_finite GlueC10.frobExistsFinite`), and
`exists_place_of_isFrobAt` applies. So the trace hypothesis of `TraceConjOfIrreducible` is not
vacuous at any prime. -/
theorem exists_isArithFrob (p : ℕ) (hp : p.Prime) :
    ∃ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p ∧ IsArithFrob σ v p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpr : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨P, -, hP, hPp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {(p : ℤ)})
    (⊥ : Ideal GlueC10.Zbar) (by
      intro x hx
      have h0 : algebraMap ℤ GlueC10.Zbar x = 0 := hx
      have h1 : ((algebraMap ℤ GlueC10.Zbar x : GlueC10.Zbar) : Qbar) = 0 := by
        rw [h0]
        rfl
      have hx0 : x = 0 := by
        simpa using h1
      rw [hx0]
      exact Ideal.zero_mem _)
  have hPu : P.under ℤ = Ideal.span {(p : ℤ)} := hPp
  obtain ⟨h, hh⟩ := GlueC10.frobExistsAt_of_finite GlueC10.frobExistsFinite p P hPu
  obtain ⟨v, hv, hf⟩ := exists_place_of_isFrobAt h p hp ⟨P, hP, hPu, hh⟩
  exact ⟨v, h, hv, hf⟩

/-! ## Part B. Equal traces on `G_ℚ` -/

/-- **Equal traces everywhere.** For `ρ₁, ρ₂ : GaloisRep ℓ 2` and a finite set `S` such that
(`h`) for every prime `p ∉ S`, every place `v` of `ℚ̄` above `p` and every arithmetic Frobenius
`σ` at `v`, `tr ρ₁(σ) = tr ρ₂(σ)`: then `tr ρ₁(σ) = tr ρ₂(σ)` for every `σ ∈ G_ℚ`. The traces
are continuous (`GaloisRep.continuous_toHom`), Frobenius elements outside `S` are dense
(`GlueC10.frobDense` with `ZInQ.Contrib.chebotarevExists_c10`), and each of them is an
arithmetic Frobenius at a place (`exists_place_of_isFrobAt`); conclude with
`GlueC10.eq_of_eq_on_frob`. -/
theorem trace_eq_of_frob {ℓ : ℕ} [Fact ℓ.Prime] (ρ₁ ρ₂ : GaloisRep ℓ 2) (S : Finset ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∉ S → ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p →
      IsArithFrob σ v p → (ρ₁.mat σ).trace = (ρ₂.mat σ).trace) (σ : GQ) :
    (ρ₁.mat σ).trace = (ρ₂.mat σ).trace := by
  have hc : ∀ ρ : GaloisRep ℓ 2, Continuous fun σ : GQ => (ρ.mat σ).trace := fun ρ =>
    (Units.continuous_val.comp ρ.continuous_toHom).matrix_trace
  have := GlueC10.eq_of_eq_on_frob S (GlueC10.frobDense ZInQ.Contrib.chebotarevExists_c10 S)
    (fun σ => (ρ₁.mat σ).trace) (fun σ => (ρ₂.mat σ).trace) (hc ρ₁) (hc ρ₂)
    (fun g p hp hpS hg => by
      obtain ⟨v, hv, hf⟩ := exists_place_of_isFrobAt g p hp hg
      exact h p hp hpS v g hv hf)
  exact congrFun this σ

/-! ## Part C. Descent to `GL₂(F)` and Brauer–Nesbitt over `F` -/

section Descent

variable {ℓ : ℕ} [Fact ℓ.Prime] (F : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))

/-- `GL₂(F) → GL₂(ℚ̄_ℓ)`, entrywise, for a subfield `F` of `ℚ̄_ℓ`. -/
abbrev glF : GL (Fin 2) F →* GL (Fin 2) (PadicAlgCl ℓ) :=
  Matrix.GeneralLinearGroup.map (algebraMap F (PadicAlgCl ℓ))

/-- The entries of `glF F g` are those of `g ∈ GL₂(F)`, read in `ℚ̄_ℓ`. -/
theorem glF_apply (g : GL (Fin 2) F) (i j : Fin 2) :
    (glF F g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i j =
      ((g : Matrix (Fin 2) (Fin 2) F) i j : PadicAlgCl ℓ) :=
  Matrix.GeneralLinearGroup.map_apply _ i j g

/-- `glF F` is injective (for a subfield `F` of `ℚ̄_ℓ`). -/
theorem glF_injective : Function.Injective (glF F) := by
  intro g g' h
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have := congrArg
    (fun u : GL (Fin 2) (PadicAlgCl ℓ) => (u : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i j) h
  simp only [glF_apply] at this
  exact Subtype.ext this

/-- For `ρ : GaloisRep ℓ 2` with entries in `F` (`hρ`), every `ρ(σ)` is the image of an element
of `GL₂(F)` (its inverse is `ρ(σ⁻¹)`, again with entries in `F`). -/
theorem mem_range_glF (ρ : GaloisRep ℓ 2) (hρ : EntriesIn F ρ) (σ : GQ) :
    ρ.toHom σ ∈ (glF F).range := by
  let M : GQ → Matrix (Fin 2) (Fin 2) F := fun τ i j => ⟨ρ.mat τ i j, hρ τ i j⟩
  have hM : ∀ τ, (M τ).map (algebraMap F (PadicAlgCl ℓ)) = ρ.mat τ := fun τ => by
    ext i j
    rfl
  have hinj := Matrix.map_injective (m := Fin 2) (n := Fin 2)
    (algebraMap F (PadicAlgCl ℓ)).injective
  have hmul : ∀ τ τ', M τ * M τ' = M (τ * τ') := by
    intro τ τ'
    apply hinj
    simp only [Matrix.map_mul, hM]
    simp only [GaloisRep.mat, map_mul, Units.val_mul]
  have hone : M 1 = 1 := by
    apply hinj
    simp only [hM, Matrix.map_one _ (map_zero _) (map_one _)]
    simp only [GaloisRep.mat, map_one, Units.val_one]
  refine ⟨⟨M σ, M σ⁻¹, by rw [hmul, mul_inv_cancel, hone], by rw [hmul, inv_mul_cancel, hone]⟩,
    ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [glF_apply]
  rfl

/-- **The descent.** `ρ : GaloisRep ℓ 2` with entries in `F` (`hρ`), as a homomorphism
`G_ℚ → GL₂(F)`. -/
def descend (ρ : GaloisRep ℓ 2) (hρ : EntriesIn F ρ) : GQ →* GL (Fin 2) F :=
  (MonoidHom.ofInjective (glF_injective F)).symm.toMonoidHom.comp
    (ρ.toHom.codRestrict (glF F).range (mem_range_glF F ρ hρ))

/-- `glF F ∘ descend F ρ hρ = ρ` (for `ρ` with entries in `F`, `hρ`). -/
theorem glF_descend (ρ : GaloisRep ℓ 2) (hρ : EntriesIn F ρ) (σ : GQ) :
    glF F (descend F ρ hρ σ) = ρ.toHom σ := by
  rw [← MonoidHom.ofInjective_apply (glF_injective F)]
  simp [descend]

/-- The entries of `descend F ρ hρ σ`, read in `ℚ̄_ℓ`, are those of `ρ(σ)` (for `ρ` with entries
in `F`, `hρ`). -/
theorem descend_apply (ρ : GaloisRep ℓ 2) (hρ : EntriesIn F ρ) (σ : GQ) (i j : Fin 2) :
    (((descend F ρ hρ σ : Matrix (Fin 2) (Fin 2) F) i j : F) : PadicAlgCl ℓ) = ρ.mat σ i j := by
  rw [← glF_apply, glF_descend]
  rfl

/-- `descend F ρ hρ σ`, mapped to `ℚ̄_ℓ`, is `ρ(σ)` (for `ρ` with entries in `F`, `hρ`). -/
theorem map_descend (ρ : GaloisRep ℓ 2) (hρ : EntriesIn F ρ) (σ : GQ) :
    (descend F ρ hρ σ : Matrix (Fin 2) (Fin 2) F).map (algebraMap F (PadicAlgCl ℓ)) =
      ρ.mat σ := by
  ext i j
  exact descend_apply F ρ hρ σ i j

/-- The trace of `descend F ρ hρ σ`, read in `ℚ̄_ℓ`, is `tr ρ(σ)` (for `ρ` with entries in `F`,
`hρ`). -/
theorem trace_descend (ρ : GaloisRep ℓ 2) (hρ : EntriesIn F ρ) (σ : GQ) :
    (((descend F ρ hρ σ : Matrix (Fin 2) (Fin 2) F).trace : F) : PadicAlgCl ℓ) =
      (ρ.mat σ).trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, IntermediateField.coe_add, descend_apply,
    descend_apply]

/-- **Irreducibility over `F`, descended.** For `ρ` with entries in `F` (`hρ`) and irreducible
over `F` (`hirr : IrreducibleOver F ρ`), and `w ∈ F²` with `w ≠ 0` (`hw`), some `σ ∈ G_ℚ` has
`descend F ρ hρ σ · w ∉ F · w`. -/
theorem irr_descend (ρ : GaloisRep ℓ 2) (hρ : EntriesIn F ρ) (hirr : IrreducibleOver F ρ)
    (w : Fin 2 → F) (hw : w ≠ 0) :
    ∃ σ : GQ, ∀ c : F, (descend F ρ hρ σ : Matrix (Fin 2) (Fin 2) F).mulVec w ≠ c • w := by
  obtain ⟨σ, hσ⟩ := hirr (fun i => (w i : PadicAlgCl ℓ)) (by
      intro h0
      apply hw
      funext i
      exact Subtype.ext (by simpa using congrFun h0 i))
    (fun i => (w i).2)
  refine ⟨σ, fun c hc => hσ (c : PadicAlgCl ℓ) ?_⟩
  funext i
  have h1 := congrArg (fun v : Fin 2 → F => ((v i : F) : PadicAlgCl ℓ)) hc
  have h2 := RingHom.map_mulVec (algebraMap F (PadicAlgCl ℓ))
    (descend F ρ hρ σ : Matrix (Fin 2) (Fin 2) F) w i
  rw [map_descend] at h2
  simp only [Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul] at h1
  change ((ρ.mat σ).mulVec (⇑(algebraMap F (PadicAlgCl ℓ)) ∘ w)) i =
    (c : PadicAlgCl ℓ) * (w i : PadicAlgCl ℓ)
  rw [← h2]
  exact h1

end Descent

section Algebra

variable {G : Type} [Group G] {E : Type} [Field E]

/-- **Invariant subspaces of an irreducible `τ`.** For `τ : G → GL₂(E)` without invariant lines
(`hirr`: for every `w ≠ 0` some `τ(g) w ∉ E · w`), every `τ`-invariant subspace `W` of `E²`
(`hW`) is `⊥` or `⊤`: otherwise `W` is a line `E · v` and `τ(g) v ∈ W` for all `g`. -/
theorem eq_bot_or_eq_top_of_irr (τ : G →* GL (Fin 2) E)
    (hirr : ∀ w : Fin 2 → E, w ≠ 0 →
      ∃ g, ∀ c : E, (τ g : Matrix (Fin 2) (Fin 2) E).mulVec w ≠ c • w)
    (W : Submodule E (Fin 2 → E))
    (hW : ∀ g, W.map (Matrix.toLin' (τ g : Matrix (Fin 2) (Fin 2) E)) ≤ W) : W = ⊥ ∨ W = ⊤ := by
  by_contra hne
  push Not at hne
  obtain ⟨hbot, htop⟩ := hne
  have hlt : Module.finrank E W < 2 := by
    have := Submodule.finrank_lt htop
    rwa [Module.finrank_fin_fun] at this
  have hpos : Module.finrank E W ≠ 0 := fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp (by omega : Module.finrank E W = 1)
  obtain ⟨g, hg⟩ := hirr v (fun h0 => hv0 (Subtype.ext h0))
  obtain ⟨c, hc⟩ := hv ⟨(τ g : Matrix (Fin 2) (Fin 2) E).mulVec v,
    hW g ⟨v, v.2, Matrix.toLin'_apply _ _⟩⟩
  exact hg c (congrArg Subtype.val hc).symm

/-- **Irreducible ⇒ semisimple** (the hypothesis form of `TSkolemKW.HSynBrauerNesbitt`). For `τ`
without invariant lines (`hirr`), every invariant subspace of `E²` has an invariant complement
(it is `⊥` or `⊤` by `eq_bot_or_eq_top_of_irr`). -/
theorem hsyn_of_irr (τ : G →* GL (Fin 2) E)
    (hirr : ∀ w : Fin 2 → E, w ≠ 0 →
      ∃ g, ∀ c : E, (τ g : Matrix (Fin 2) (Fin 2) E).mulVec w ≠ c • w) :
    ∀ W : Submodule E (Fin 2 → E),
      (∀ g, W.map (Matrix.toLin' (τ g : Matrix (Fin 2) (Fin 2) E)) ≤ W) →
        ∃ W', IsCompl W W' ∧ ∀ g, W'.map (Matrix.toLin' (τ g : Matrix (Fin 2) (Fin 2) E)) ≤ W' := by
  intro W hW
  rcases eq_bot_or_eq_top_of_irr τ hirr W hW with rfl | rfl
  · exact ⟨⊤, isCompl_bot_top, fun _ => le_top⟩
  · exact ⟨⊥, isCompl_top_bot, fun _ => by rw [Submodule.map_bot]⟩

/-- **Equal traces transfer irreducibility** (characteristic 0, dimension 2). For
`τ₁, τ₂ : G → GL₂(E)`, `E` of characteristic 0, with `τ₁` without invariant lines (`hirr`) and
`tr τ₁(g) = tr τ₂(g)` for all `g` (`htr`), and `w ∈ E²`, `w ≠ 0` (`hw`): some `τ₂(g) w ∉ E · w`.
If `E · w` were `τ₂`-invariant, it would be a simple `E[G]`-submodule of `τ₂`; since `τ₁` is
semisimple (`hsyn_of_irr`) with the same traces on `E[G]`, it embeds in `τ₁`
(`TSkolemKW.exists_injective_of_trace_eq`; Curtis–Reiner (27.13), UNVERIFIED locator), and the
image of `w` spans a `τ₁`-invariant line. -/
theorem irr_of_trace_eq [CharZero E] (τ₁ τ₂ : G →* GL (Fin 2) E)
    (hirr : ∀ w : Fin 2 → E, w ≠ 0 →
      ∃ g, ∀ c : E, (τ₁ g : Matrix (Fin 2) (Fin 2) E).mulVec w ≠ c • w)
    (htr : ∀ g, (τ₁ g : Matrix (Fin 2) (Fin 2) E).trace = (τ₂ g : Matrix (Fin 2) (Fin 2) E).trace)
    (w : Fin 2 → E) (hw : w ≠ 0) :
    ∃ g, ∀ c : E, (τ₂ g : Matrix (Fin 2) (Fin 2) E).mulVec w ≠ c • w := by
  by_contra hcon
  push Not at hcon
  choose χ hχ using hcon
  have hss : IsSemisimpleModule (MonoidAlgebra E G) (TSkolemKW.repOfGL τ₁).asModule :=
    TSkolemKW.isSemisimpleModule_repOfGL τ₁ (hsyn_of_irr τ₁ hirr)
  have e1 : ∀ (τ : G →* GL (Fin 2) E) (g : G),
      LinearMap.trace E (TSkolemKW.repOfGL τ).asModule
        (TSkolemKW.act (TSkolemKW.repOfGL τ).asModule (MonoidAlgebra.of E G g)) =
        (τ g : Matrix (Fin 2) (Fin 2) E).trace := by
    intro τ g
    rw [← Matrix.trace_toLin'_eq, ← TSkolemKW.repOfGL_apply,
      ← LinearMap.trace_conj' _ (TSkolemKW.repOfGL τ).asModuleEquiv]
    congr 1
    ext x
    simp [LinearEquiv.conj_apply]
    rfl
  have htrR : ∀ r : MonoidAlgebra E G,
      LinearMap.trace E (TSkolemKW.repOfGL τ₂).asModule
          (TSkolemKW.act (TSkolemKW.repOfGL τ₂).asModule r) =
        LinearMap.trace E (TSkolemKW.repOfGL τ₁).asModule
          (TSkolemKW.act (TSkolemKW.repOfGL τ₁).asModule r) := by
    intro r
    induction r using MonoidAlgebra.induction_on with
    | of g => rw [e1, e1, htr g]
    | add f g hf hg =>
      rw [show TSkolemKW.act (k := E) (TSkolemKW.repOfGL τ₂).asModule (f + g) =
          TSkolemKW.act (TSkolemKW.repOfGL τ₂).asModule f +
            TSkolemKW.act (TSkolemKW.repOfGL τ₂).asModule g from
          LinearMap.ext fun x => add_smul f g x,
        show TSkolemKW.act (k := E) (TSkolemKW.repOfGL τ₁).asModule (f + g) =
          TSkolemKW.act (TSkolemKW.repOfGL τ₁).asModule f +
            TSkolemKW.act (TSkolemKW.repOfGL τ₁).asModule g from
          LinearMap.ext fun x => add_smul f g x, map_add, map_add, hf, hg]
    | smul c f hf =>
      rw [show TSkolemKW.act (k := E) (TSkolemKW.repOfGL τ₂).asModule (c • f) =
          c • TSkolemKW.act (TSkolemKW.repOfGL τ₂).asModule f from
          LinearMap.ext fun x => smul_assoc c f x,
        show TSkolemKW.act (k := E) (TSkolemKW.repOfGL τ₁).asModule (c • f) =
          c • TSkolemKW.act (TSkolemKW.repOfGL τ₁).asModule f from
          LinearMap.ext fun x => smul_assoc c f x, map_smul, map_smul, hf]
  set m₀ : (TSkolemKW.repOfGL τ₂).asModule := (TSkolemKW.repOfGL τ₂).asModuleEquiv.symm w
    with hm₀def
  have hm₀ : m₀ ≠ 0 := (LinearEquiv.map_ne_zero_iff _).mpr hw
  have hact : ∀ g, MonoidAlgebra.of E G g • m₀ = χ g • m₀ := by
    intro g
    rw [hm₀def, ← Representation.asModuleEquiv_symm_map_rho, TSkolemKW.repOfGL_apply,
      Matrix.toLin'_apply, hχ g, map_smul]
  have hr : ∀ r : MonoidAlgebra E G, ∃ c : E, r • m₀ = c • m₀ := by
    intro r
    induction r using MonoidAlgebra.induction_on with
    | of g => exact ⟨χ g, hact g⟩
    | add f g hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      exact ⟨a + b, by rw [add_smul, ha, hb, add_smul]⟩
    | smul c f hf =>
      obtain ⟨a, ha⟩ := hf
      exact ⟨c * a, by rw [smul_assoc, ha, smul_smul]⟩
  set S : Submodule (MonoidAlgebra E G) (TSkolemKW.repOfGL τ₂).asModule :=
    Submodule.span _ {m₀} with hSdef
  have hS : ∀ x ∈ S, ∃ c : E, x = c • m₀ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, by rw [Set.mem_singleton_iff.mp hx, one_smul]⟩
    | zero => exact ⟨0, (zero_smul _ _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (add_smul _ _ _).symm⟩
    | smul r x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, hb⟩ := hr r
      exact ⟨a * b, by rw [smul_comm, hb, smul_smul]⟩
  have hm₀S : m₀ ∈ S := Submodule.subset_span (Set.mem_singleton m₀)
  have hSatom : IsAtom S := by
    refine ⟨fun h0 => hm₀ ((Submodule.mem_bot _).mp (h0 ▸ hm₀S)), fun T hT => ?_⟩
    by_contra hT0
    obtain ⟨t, htT, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT0
    obtain ⟨c, rfl⟩ := hS t (hT.le htT)
    have hc : c ≠ 0 := by
      rintro rfl
      exact ht0 (zero_smul _ _)
    have hmT : m₀ ∈ T := by
      have := T.smul_of_tower_mem c⁻¹ htT
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    exact hT.ne (le_antisymm hT.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmT)))
  have hsimple : IsSimpleModule (MonoidAlgebra E G) S := isSimpleModule_iff_isAtom.mpr hSatom
  obtain ⟨j, hj⟩ := TSkolemKW.exists_injective_of_trace_eq htrR S
  set u : (TSkolemKW.repOfGL τ₁).asModule := j ⟨m₀, hm₀S⟩ with hudef
  have hu0 : u ≠ 0 := by
    intro h0
    apply hm₀
    have := hj (h0.trans (map_zero j).symm)
    exact congrArg Subtype.val this
  have hju : ∀ g, MonoidAlgebra.of E G g • u = χ g • u := by
    intro g
    have hS' : (MonoidAlgebra.of E G g • (⟨m₀, hm₀S⟩ : S)) = χ g • (⟨m₀, hm₀S⟩ : S) :=
      Subtype.ext (hact g)
    rw [hudef, ← map_smul j (MonoidAlgebra.of E G g), hS', LinearMap.map_smul_of_tower]
  obtain ⟨g, hg⟩ := hirr ((TSkolemKW.repOfGL τ₁).asModuleEquiv u)
    ((LinearEquiv.map_ne_zero_iff _).mpr hu0)
  apply hg (χ g)
  have h1 := congrArg (TSkolemKW.repOfGL τ₁).asModuleEquiv (hju g)
  rwa [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of,
    TSkolemKW.repOfGL_apply, Matrix.toLin'_apply, map_smul] at h1

end Algebra

end TraceConj

/-! ## The package statement -/

/-- **P-BN, proved** (`TraceConjOfIrreducible`, `Interfaces.lean`). For a prime `ℓ`, a subfield
`F` of `ℚ̄_ℓ`, `ρ₁, ρ₂ : GaloisRep ℓ 2` and a finite set `S` of naturals, with hypotheses: the
entries of `ρ₁` and of `ρ₂` lie in `F` (`EntriesIn`); `ρ₁` is irreducible over `F`
(`IrreducibleOver`); for every prime `p ∉ S`, `ρ₁` and `ρ₂` are unramified at `p` and
`tr ρ₁(σ) = tr ρ₂(σ)` at every arithmetic Frobenius `σ` at every place `v` of `ℚ̄` above `p`.
Conclusion: some `h ∈ GL₂(ℚ̄_ℓ)` with `h` and `h⁻¹` having entries in `F` satisfies
`ρ₂(σ) = h ρ₁(σ) h⁻¹` for all `σ ∈ G_ℚ`.
Proof: the traces agree on `G_ℚ` (`TraceConj.trace_eq_of_frob`: Chebotarev density in the tree,
continuity); over `F`, `ρ₂` is irreducible too (`TraceConj.irr_of_trace_eq`), and Brauer–Nesbitt
(`TSkolemKW.hsynBrauerNesbitt`; Curtis–Reiner (27.13), Lang, *Algebra*, XVII Cor. 3.8,
UNVERIFIED locators) gives `P ∈ GL₂(F)` with `ρ₂ = P ρ₁ P⁻¹`; take `h = TraceConj.glF F P`.
The unramifiedness clauses are not needed. -/
theorem traceConjOfIrreducible_holds : TraceConjOfIrreducible := by
  intro ℓ _ F ρ₁ ρ₂ S h₁ h₂ hirr hS
  have htrK : ∀ σ, (ρ₁.mat σ).trace = (ρ₂.mat σ).trace :=
    TraceConj.trace_eq_of_frob ρ₁ ρ₂ S (fun p hp hpS v σ hv hf => (hS p hp hpS).2.2 v σ hv hf)
  have htrF : ∀ σ, (TraceConj.descend F ρ₁ h₁ σ : Matrix (Fin 2) (Fin 2) F).trace =
      (TraceConj.descend F ρ₂ h₂ σ : Matrix (Fin 2) (Fin 2) F).trace := fun σ =>
    Subtype.ext (by rw [TraceConj.trace_descend, TraceConj.trace_descend, htrK])
  have hirr₁ := TraceConj.irr_descend F ρ₁ h₁ hirr
  have hirr₂ := TraceConj.irr_of_trace_eq _ _ hirr₁ htrF
  obtain ⟨P, hP⟩ := TSkolemKW.hsynBrauerNesbitt GQ F 2 (TraceConj.descend F ρ₁ h₁)
    (TraceConj.descend F ρ₂ h₂) (TraceConj.hsyn_of_irr _ hirr₁) (TraceConj.hsyn_of_irr _ hirr₂)
    htrF
  refine ⟨TraceConj.glF F P, fun i j => ⟨?_, ?_⟩, fun σ => ?_⟩
  · rw [TraceConj.glF_apply]
    exact ((P : Matrix (Fin 2) (Fin 2) F) i j).2
  · rw [← map_inv, TraceConj.glF_apply]
    exact (((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j).2
  · rw [← TraceConj.glF_descend F ρ₂ h₂, ← TraceConj.glF_descend F ρ₁ h₁, hP σ, map_mul,
      map_mul, map_inv]

end ZInQ.Manuscript.PoleS12.HRankV1
