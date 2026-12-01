import ZInQKernel.Contrib.OneProof.MsAppELengths.LimitPresentation

/-!
# The inactive half of `GoodPlaceLeafSplit` ((K16) at a good inactive prime)

Manuscript App. E, (K2), paragraph 8 (tex 7258–7276): "At a good inactive prime, `W_q = Vχ(−1)`,
so `D_q = E_q(χ)` with exactly the convention of (K9)", and the cone
`[W_q ⊗ A --(1 − σ_q⁻¹ Fr)--> W_q ⊗ A]` contributes degree-two length `v_𝔭(D_q)`.

## Conventions (checked against the definitions)

* The coefficient module at level `(n, i)`, `n = k + 2`, is `M_{k,i} = ℤ[Γ_n] ⊗ E[2^i]`, an
  element `g` acting by `χ_x(g⁻¹)[κ_n g]⁻¹ ⊗ g` (`primAction_apply`).
* `E_q(χ_x) = eulerLambdaAt E fam hN x q` is, at level `(k, i)`, the image under
  `[s] ↦ χ_x(s)[s̄]` of `eulerFactor (katoP E q) q⁻¹ σ = Σ_j P_j q^{-j} [σ^{-j}]`,
  `P = 1 − a_q X + q X²`, `σ = q mod d 2^n`; that is
  `E_q = 1 − a_q q⁻¹ u + q⁻¹ u²` with `u = χ_x(q)[q̄]⁻¹` (`frobLambdaAt`, `χ_x(q)² = 1`).
* An arithmetic Frobenius `Fr_q` at `q ∤ 2 h(x)` acts on `ℤ[Γ_n](χ_x κ⁻¹)` by
  `χ_x(Fr_q⁻¹)[κ_n Fr_q]⁻¹ = χ_x(q)[q̄]⁻¹ = u` (as `κ_n(Fr_q) = q mod 2^n`).
* At good reduction, with `A` the matrix of `Fr_q` on a `ℤ₂`-basis of `T₂E`
  (`tr A = a_q`, `det A = q`), `Fr_q` acts on `M(−1)` by `q⁻¹ u A`, and
  `det(1 − q⁻¹ u A) = 1 − q⁻¹ u tr A + q⁻² u² det A = E_q(χ_x)` (`frobRel_det`). This is the
  manuscript's `D_q = det(1 − σ_q⁻¹ Fr | Vχ(−1)) = E_q(χ)`: there is no convention mismatch
  between the Lean `eulerLambdaAt` and the Frobenius determinant of the local module.

## Structure

* `frobRel`: the entries `δ_{jl} − q⁻¹ u A_{jl}` of `1 − q⁻¹ u A`, and `frobRel_det`:
  their determinant is `eulerLambdaAt E fam hN x q` when `tr A = a_q`, `det A = q`.
* Leaves (finite level, on the genuine local modules `H²(G_{ℚ_v}, M_{k,i})`):
  - `FrobCharPoly E q A` (PRINT): `tr A = a_q`, `det A = q`;
  - `FrobCoinvPresentation E fam hN x v q A`: `H²(G_{ℚ_v}, M_{k,i})` is generated over
    `(ℤ/2^i)[Γ_n]` by two classes, compatible in `(k, i)`, with the relations given by the
    columns of `1 − q⁻¹ u A` (the Frobenius coinvariants of `M_{k,i}(−1)`);
  - `InactiveLocalLeaf`: both, for one `A`, at every good inactive place.
* `goodPlaceLeafSplit_inactive`: the first conjunct of `GoodPlaceLeafSplit`, from
  `InactiveLocalLeaf` and the good-reduction hypothesis `GoodReductionAt` at the inactive places.

## A hypothesis absent from `GoodPlaceLeafSplit`

`GoodPlaceLeafSplit E fam hN x` relates neither `E` to `N` nor `E` to the family support; the
manuscript's "good inactive prime" presupposes that `E` has good reduction at `q`. The bound is
derived here under `GoodReductionAt E v` at the inactive places (`hred`), the hypothesis under
which the printed inputs hold.
-/

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

open NumberField IsDedekindDomain
open ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
  ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Manuscript.RC.Even
open ZInQ.Manuscript.RC.Uniform (Lambda)

attribute [local instance] levTop continuousSMul_lev

/-! ### The Euler factor as a polynomial value -/

/-- `eulerFactor P ℓ⁻¹ σ = P([σ⁻¹] ℓ⁻¹)`. -/
theorem eulerFactor_eq_aeval {O G : Type} [CommRing O] [CommGroup G] (P : Polynomial O) (l : O)
    (σ : G) : eulerFactor P l σ = Polynomial.aeval (MonoidAlgebra.single σ⁻¹ l) P := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, eulerFactor]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MonoidAlgebra.single_pow, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply, MonoidAlgebra.single_mul_single, one_mul]

theorem lamLevel_symm (c : CGR) (k i : ℕ) :
    lamLevel k i (lamCGREquiv.symm c) = (c : ∀ k i, GRing k i) k i := by
  rw [← lamCGR_apply, ← lamCGREquiv_apply, RingEquiv.apply_symm_apply]

theorem lamLevel_C' (k i : ℕ) (a : ℤ_[2]) : lamLevel k i (PowerSeries.C a) = coefLevel k i a :=
  nilEval_C _ _ _ a

section Euler

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- The Frobenius scalar `u = χ_x(q)[q̄]⁻¹` at every finite level: the image of `[σ_q⁻¹]` under
`[s] ↦ χ_x(s)[s̄]`. -/
def frobCGRAt (q : ℕ) : CGR :=
  ⟨fun k i => primWeightZ fam hN x k i
      (MonoidAlgebra.single (frobUnit (primLevel fam x (k + 2)) q)⁻¹ 1),
    fun k i =>
    ⟨RingHom.congr_fun (precRed_primWeightZ fam hN x k i) _, by
      rw [← RingHom.comp_apply, levRed_primWeightZ, RingHom.comp_apply]
      congr 1
      change MonoidAlgebra.mapDomainRingHom ℤ_[2] _ _ = _
      rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, map_inv,
        unitsMap_frobUnit _ q (coprime_primLevel_succ fam x k q)]⟩⟩

/-- The Frobenius scalar `u = χ_x(q)[q̄]⁻¹ ∈ Λ`. -/
def frobLambdaAt (q : ℕ) : Lambda := lamCGREquiv.symm (frobCGRAt fam hN x q)

/-- The entries of `1 − q⁻¹ u A`: relation `l` of the presentation reads
`Σ_j frobRel q A j l · σ_j = 0` (the coinvariants of `Fr_q = q⁻¹ u A` on the free module with
basis `σ₀, σ₁`, `Fr_q σ_l = Σ_j q⁻¹ u A_{jl} σ_j`). -/
def frobRel (q : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ_[2]) (j l : Fin 2) : Lambda :=
  (if j = l then 1 else 0) - PowerSeries.C (invNat ℤ_[2] q * A j l) * frobLambdaAt fam hN x q

theorem lamLevel_eulerLambdaAt (q k i : ℕ) :
    lamLevel k i (eulerLambdaAt E fam hN x q) = primWeightZ fam hN x k i
      (eulerFactor (katoP E q) (invNat ℤ_[2] q) (frobUnit (primLevel fam x (k + 2)) q)) := by
  rw [eulerLambdaAt, lamLevel_symm]
  rfl

theorem primWeightZ_algebraMap (k i : ℕ) (c : ℤ_[2]) :
    primWeightZ fam hN x k i (algebraMap ℤ_[2] _ c) = coefLevel k i c := by
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply, primWeightZ_single, map_one, mul_one]

/-- **`det(1 − q⁻¹ u A) = E_q(χ_x)`** when `tr A = a_q` and `det A = q`. -/
theorem frobRel_det (q : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (htr : A.trace = ((E.LFunction q : ℤ) : ℤ_[2])) (hdet : A.det = (q : ℤ_[2])) :
    frobRel fam hN x q A 0 0 * frobRel fam hN x q A 1 1 -
        frobRel fam hN x q A 1 0 * frobRel fam hN x q A 0 1 =
      eulerLambdaAt E fam hN x q := by
  set ι := invNat ℤ_[2] q
  set u := frobLambdaAt fam hN x q
  have hΛ : frobRel fam hN x q A 0 0 * frobRel fam hN x q A 1 1 -
        frobRel fam hN x q A 1 0 * frobRel fam hN x q A 0 1 =
      1 - PowerSeries.C (ι * A.trace) * u + PowerSeries.C (ι ^ 2 * A.det) * u ^ 2 := by
    simp only [frobRel, Matrix.trace_fin_two, Matrix.det_fin_two, ite_true,
      Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, one_ne_zero, ite_false,
      map_mul, map_add, map_sub, map_pow]
    ring
  rw [hΛ, htr, hdet]
  apply lamCGR_injective
  apply Subtype.ext
  funext k i
  rw [lamCGR_apply, lamCGR_apply, lamLevel_eulerLambdaAt, eulerFactor_eq_aeval]
  have hu : lamLevel k i u = primWeightHom fam hN x k i (frobUnit (primLevel fam x (k + 2)) q)⁻¹ := by
    change lamLevel k i (lamCGREquiv.symm (frobCGRAt fam hN x q)) = _
    rw [lamLevel_symm]
    change primWeightZ fam hN x k i (MonoidAlgebra.single _ 1) = _
    rw [primWeightZ_single, map_one, one_mul]
  have hy : primWeightZ fam hN x k i
      (MonoidAlgebra.single (frobUnit (primLevel fam x (k + 2)) q)⁻¹ (invNat ℤ_[2] q)) =
      coefLevel k i ι * primWeightHom fam hN x k i (frobUnit (primLevel fam x (k + 2)) q)⁻¹ :=
    primWeightZ_single _ _ _ _ _ _ _
  simp only [katoP, map_sub, map_add, map_one, map_mul, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, primWeightZ_algebraMap, hy, lamLevel_C', hu]
  ring

end Euler

/-! ### The leaves -/

section Leaves

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- The constituent tower restricted to the decomposition group at `v`: its limit in degree `q`
is `IwHLoc E fam hN x v q`. -/
abbrev inactiveLocTower (v : HeightOneSpectrum (𝓞 ℚ)) : IwTower (Gloc ℚ v) :=
  (primTower E fam hN x).restrict (locMap ℚ (familyPlaces fam) v)

/-- `E` has good reduction at the place `v`. -/
def GoodReductionAt (v : HeightOneSpectrum (𝓞 ℚ)) : Prop :=
  (E.baseChange (v.adicCompletion ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)

/-- **PRINT — UNREAD. The characteristic polynomial of Frobenius on `T₂E`**: `A ∈ M₂(ℤ₂)` has
trace `a_q` (the `q`-th coefficient of the `L`-function of `E`) and determinant `q`.
Sources (for `A` the matrix of an arithmetic Frobenius at a prime `q ∤ 2` of good reduction on a
`ℤ₂`-basis of `T₂E`): Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed. (2009), Ch. VII,
Prop. 7.1 (Néron–Ogg–Shafarevich: `T₂E` is unramified at `q`), Ch. VII, Prop. 3.1(b) (reduction
is injective on prime-to-`q` torsion), Ch. V, Thm. 2.3.1 (the Frobenius endomorphism of the
reduction satisfies `det(1 − φ T | T_ℓ Ẽ) = 1 − a_q T + q T²`), Ch. III, Prop. 8.6 (`det`
and `tr` of the `ℓ`-adic representation of an endomorphism). -/
def FrobCharPoly (q : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ_[2]) : Prop :=
  A.trace = ((E.LFunction q : ℤ) : ℤ_[2]) ∧ A.det = (q : ℤ_[2])

/-- **Leaf: the local `H²` at a good inactive place is the module of Frobenius coinvariants of
`M_{k,i}(−1)`**, presented by two compatible generators and the relations given by the columns of
`1 − q⁻¹ u A`, at every level `(k, i)`, on the genuine groups `H²(G_{ℚ_v}, M_{k,i})`.

For `A` the Frobenius matrix of `FrobCharPoly`: `M_{k,i} = ℤ[Γ_n](χ_x κ⁻¹) ⊗ E[2^i]` is
unramified at `q` (`κ` and `χ_x` are unramified at `q ∤ 2 h(x)`; `E[2^i]` by good reduction,
Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Ch. VII, Prop. 7.1, UNREAD), and so is
`μ_{2^i}`, on which `Fr_q` acts by `q`. By local duality (Milne, *Arithmetic Duality Theorems*,
2nd ed. (2006), Ch. I, Cor. 2.3, p. 28, READ; recorded as `MilneADTI23` / `LocalDualityData`)
`H²(G_{ℚ_q}, M) ≅ H⁰(G_{ℚ_q}, Hom(M, μ_{2^i}))^∨`; the `G_{ℚ_q}`-invariants of an unramified
finite module are its `Fr_q`-invariants, `G/I ≅ Ẑ` being topologically generated by the
Frobenius (Milne, loc. cit., Ch. I, Example 1.6(b), p. 19, READ). Hence
`H²(G_{ℚ_q}, M) ≅ M(−1)_{Fr_q}` (Frobenius coinvariants), naturally in `M`. Finally `M(−1)` is
free of rank two over `(ℤ/2^i)[Γ_n]` on the images of a `ℤ₂`-basis of `T₂E(−1)`, compatibly in
`(n, i)`, with `Fr_q` acting by `q⁻¹ u A` (`u = χ_x(q)[q̄]⁻¹`, `frobLambdaAt`). -/
def FrobCoinvPresentation (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℤ_[2]) : Prop :=
  Nonempty (TwoGenRel (inactiveLocTower E fam hN x v) 2 (frobRel fam hN x q A 0 0)
    (frobRel fam hN x q A 1 0) (frobRel fam hN x q A 0 1) (frobRel fam hN x q A 1 1))

/-- **The leaf for the inactive half of (K16)**: at every odd place `v` of `S` over an inactive
support prime `q` at which `E` has good reduction, one matrix `A` satisfies `FrobCharPoly` and
`FrobCoinvPresentation`. -/
def InactiveLocalLeaf : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ), v ∈ famPlaceSet fam → ¬ OverTwo v →
    q ∈ (supportProduct fam).primeFactors → (q : 𝓞 ℚ) ∈ v.asIdeal →
    q ∈ unusedPrimes fam.support (fam.h x) → GoodReductionAt E v →
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ_[2], FrobCharPoly E q A ∧ FrobCoinvPresentation E fam hN x v q A

/-- **The inactive half of `GoodPlaceLeafSplit`** ((K16) at a good inactive prime,
tex 7258–7276): `ℓ_𝔭(H²_{Iw,v}) ≤ v_𝔭(E_q(χ_x))` at every height-one prime `𝔭 ∌ 2`, from
`InactiveLocalLeaf` and good reduction at the inactive places. This is exactly the first
conjunct of `GoodPlaceLeafSplit E fam hN x`, under the additional hypothesis `hred`. -/
theorem goodPlaceLeafSplit_inactive (hleaf : InactiveLocalLeaf E fam hN x)
    (hred : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ), v ∈ famPlaceSet fam → ¬ OverTwo v →
      q ∈ (supportProduct fam).primeFactors → (q : 𝓞 ℚ) ∈ v.asIdeal →
      q ∈ unusedPrimes fam.support (fam.h x) → GoodReductionAt E v) :
    ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ), v ∈ famPlaceSet fam → ¬ OverTwo v →
      q ∈ (supportProduct fam).primeFactors → (q : 𝓞 ℚ) ∈ v.asIdeal →
      q ∈ unusedPrimes fam.support (fam.h x) →
      ∀ (𝔭 : Ideal Lambda) [𝔭.IsPrime], 𝔭.height = 1 → (2 : Lambda) ∉ 𝔭 →
        lenAt 𝔭 (IwHLoc E fam hN x v 2) ≤ ordAt 𝔭 (eulerLambdaAt E fam hN x q) := by
  intro v q hv h2v hq hqv hu 𝔭 _ hht h2
  obtain ⟨A, ⟨htr, hdet⟩, ⟨P⟩⟩ := hleaf v q hv h2v hq hqv hu (hred v q hv h2v hq hqv hu)
  have := P.lenAt_lim_le 𝔭 hht h2
  rwa [frobRel_det E fam hN x q A htr hdet] at this

/-- The same bound from the per-place data directly. -/
theorem lenAt_iwHLoc_le_of_presentation (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℤ_[2]) (hA : FrobCharPoly E q A)
    (hP : FrobCoinvPresentation E fam hN x v q A) (𝔭 : Ideal Lambda) [𝔭.IsPrime]
    (hht : 𝔭.height = 1) (h2 : (2 : Lambda) ∉ 𝔭) :
    lenAt 𝔭 (IwHLoc E fam hN x v 2) ≤ ordAt 𝔭 (eulerLambdaAt E fam hN x q) := by
  obtain ⟨P⟩ := hP
  have := P.lenAt_lim_le 𝔭 hht h2
  rwa [frobRel_det E fam hN x q A hA.1 hA.2] at this

end Leaves

/-! ### Inactive support primes do not divide `2N` -/

section Coprime

variable {N : ℕ} (fam : BinaryFamily N)

/-- A nonzero integer which is a square in `ℚ_p` has even `p`-adic valuation. -/
theorem even_padicValInt_of_isSquare {p : ℕ} [Fact p.Prime] {m : ℤ} (hm : m ≠ 0)
    (hsq : IsSquare ((m : ℚ_[p]))) : Even (padicValInt p m) := by
  obtain ⟨r, hr⟩ := hsq
  have hm' : ((m : ℚ_[p])) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hm' hr
  have hv := congrArg Padic.valuation hr
  rw [Padic.valuation_intCast, Padic.valuation_mul hr0 hr0] at hv
  have : Even ((padicValInt p m : ℕ) : ℤ) := ⟨_, hv⟩
  exact Int.even_coe_nat _ |>.mp this

/-- The `p`-adic valuation of a squarefree integer is at most one. -/
theorem padicValInt_le_one_of_squarefree {p : ℕ} [hp : Fact p.Prime] {m : ℤ}
    (hm : Squarefree m) : padicValInt p m ≤ 1 := by
  have h := Squarefree.natFactorization_le_one p (Int.squarefree_natAbs.mpr hm)
  rw [Nat.factorization_def _ hp.out] at h
  exact h

theorem dvd_iff_padicValInt_pos {p : ℕ} [Fact p.Prime] {m : ℤ} (hm : m ≠ 0) :
    (p : ℤ) ∣ m ↔ 1 ≤ padicValInt p m := by
  have := padicValInt_dvd_iff (p := p) 1 m
  rw [pow_one] at this
  rw [this]
  exact ⟨fun h => h.resolve_left hm, Or.inr⟩

/-- **A support prime dividing `2N` divides every `h(x)`** (the local square condition at the
primes of `2N`): such a prime is active at every constituent. -/
theorem dvd_h_of_mem_support_of_dvd {q : ℕ} (hq : q.Prime) (hqN : q ∣ 2 * N)
    (hqs : q ∈ fam.support) (x : Fin fam.b → ZMod 2) : (q : ℤ) ∣ fam.h x := by
  have : Fact q.Prime := ⟨hq⟩
  have hne : ∀ y, fam.h y ≠ 0 := fun y h0 => by
    have := fam.odd y
    rw [h0] at this
    obtain ⟨t, ht⟩ := this
    omega
  obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.mp hqs
  have hqy : (q : ℤ) ∣ fam.h y := by
    have := (Nat.mem_primeFactors.mp hy).2.1
    exact Int.natCast_dvd.mpr this
  have ev : ∀ z, Even (padicValInt q (fam.h z) + padicValInt q (fam.h 0)) := fun z => by
    rw [← padicValInt.mul (hne z) (hne 0)]
    exact even_padicValInt_of_isSquare (mul_ne_zero (hne z) (hne 0))
      (fam.local_sq z ⟨q, hq⟩ hqN)
  have hy1 := (dvd_iff_padicValInt_pos (hne y)).mp hqy
  have hyle := padicValInt_le_one_of_squarefree (p := q) (fam.sqfree y)
  have h0le := padicValInt_le_one_of_squarefree (p := q) (fam.sqfree 0)
  have hxle := padicValInt_le_one_of_squarefree (p := q) (fam.sqfree x)
  have e1 := ev y
  have e2 := ev x
  rw [dvd_iff_padicValInt_pos (hne x)]
  rcases Nat.even_or_odd (padicValInt q (fam.h 0)) with h0 | h0 <;>
  rcases Nat.even_or_odd (padicValInt q (fam.h x)) with hx | hx
  · exfalso
    have : padicValInt q (fam.h y) = 1 := by omega
    rw [this] at e1
    have h00 : padicValInt q (fam.h 0) = 0 := by
      obtain ⟨t, ht⟩ := h0; omega
    rw [h00] at e1
    exact (Nat.not_even_one) e1
  · obtain ⟨t, ht⟩ := hx; omega
  · obtain ⟨t, ht⟩ := h0
    obtain ⟨s, hs⟩ := e2
    omega
  · obtain ⟨t, ht⟩ := hx; omega

/-- **An inactive support prime does not divide `2N`.** -/
theorem not_dvd_two_mul_of_mem_unused {q : ℕ} (hq : q.Prime) (x : Fin fam.b → ZMod 2)
    (hu : q ∈ unusedPrimes fam.support (fam.h x)) : ¬ q ∣ 2 * N := by
  intro hqN
  rw [unusedPrimes, Finset.mem_filter] at hu
  exact hu.2 (dvd_h_of_mem_support_of_dvd fam hq hqN hu.1 x)

end Coprime

section Leaves'

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **The inactive half of `GoodPlaceLeafSplit`, with good reduction away from `2N`**: the first
conjunct of `GoodPlaceLeafSplit E fam hN x`, from `InactiveLocalLeaf` and good reduction of `E`
at every place not over a prime of `2N` (inactive support primes do not divide `2N`,
`not_dvd_two_mul_of_mem_unused`). -/
theorem goodPlaceLeafSplit_inactive_of_goodAway (hleaf : InactiveLocalLeaf E fam hN x)
    (hred : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ), q.Prime → (q : 𝓞 ℚ) ∈ v.asIdeal →
      ¬ q ∣ 2 * N → GoodReductionAt E v) :
    ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ), v ∈ famPlaceSet fam → ¬ OverTwo v →
      q ∈ (supportProduct fam).primeFactors → (q : 𝓞 ℚ) ∈ v.asIdeal →
      q ∈ unusedPrimes fam.support (fam.h x) →
      ∀ (𝔭 : Ideal Lambda) [𝔭.IsPrime], 𝔭.height = 1 → (2 : Lambda) ∉ 𝔭 →
        lenAt 𝔭 (IwHLoc E fam hN x v 2) ≤ ordAt 𝔭 (eulerLambdaAt E fam hN x q) :=
  goodPlaceLeafSplit_inactive E fam hN x hleaf fun v q _ _ hq hqv hu =>
    hred v q (Nat.prime_of_mem_primeFactors hq) hqv
      (not_dvd_two_mul_of_mem_unused fam (Nat.prime_of_mem_primeFactors hq) x hu)

/-- `GoodPlaceLeafSplit` from the inactive leaf, good reduction away from `2N`, and its second
(active) conjunct: the theorem above is exactly the first conjunct. -/
theorem goodPlaceLeafSplit_of_inactiveLocalLeaf (hleaf : InactiveLocalLeaf E fam hN x)
    (hred : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ), q.Prime → (q : 𝓞 ℚ) ∈ v.asIdeal →
      ¬ q ∣ 2 * N → GoodReductionAt E v)
    (hact : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ), v ∈ famPlaceSet fam → ¬ OverTwo v →
      q ∈ (supportProduct fam).primeFactors → (q : 𝓞 ℚ) ∈ v.asIdeal →
      q ∉ unusedPrimes fam.support (fam.h x) →
      ∃ m : ℕ, ∀ z : IwHLoc E fam hN x v 2, (2 : Lambda) ^ m • z = 0) :
    GoodPlaceLeafSplit E fam hN x :=
  ⟨goodPlaceLeafSplit_inactive_of_goodAway E fam hN x hleaf hred, hact⟩

end Leaves'

end ZInQ.Manuscript.MsAppELengths
