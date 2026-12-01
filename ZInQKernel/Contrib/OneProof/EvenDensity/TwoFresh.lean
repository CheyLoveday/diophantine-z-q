import ZInQKernel.Contrib.OneProof.EvenDensity.Core
import ZInQKernel.Contrib.OneProof.EvenDensity.Theta

/-!
# The even density models: the two orbit identities from the Hecke laws

Manuscript `diophantine_zq.tex`, App F (tex 9712–9717, 9741–9745): "It follows that
`t(g)t(h)F_U = 0` after reduction". At a pair of Frobenius elements at two distinct good primes
`q, r` outside `U` and the index, the good Hecke formulas move the coefficient at `n` to the
coefficient of `F_U = θ H_U` at `rqn`, which is even because `rqn` has two fresh primes; the
Frobenius pairs are dense in `G_ℚ × G_ℚ` (the density theorem proved in the tree), and the
coefficient is a continuous function of the pair on the finite module.

* `HeckeAtFrobenius`: the good Hecke formula for the scalar trace at every Frobenius element of
  a good prime outside `U`, on `F_U` and on its trace translates (Carayol, Théorème A: the trace
  of Frobenius is `a_q` on every constituent, which is unramified at `q`; the coefficient formula
  of `T_q` in weight two);
* `PreCore.two_fresh_of_hecke`: the field `two_fresh` from these formulas, the closedness of the
  sets where a coefficient vanishes modulo `𝔪` (continuity on the finite module, tex 9663–9668),
  and the evenness of the theta coefficients at two fresh primes (PROVED);
* `PreCore.det_orbit_of_hecke`: the field `det_orbit` from the Hecke laws, the determinant at
  Frobenius elements up to unary corrections (`DetAtFrobenius`) and closedness (PROVED);
* `PreCore.formwiseHecke_of_hecke`: the good Hecke formula of `O12.FourierData` (PROVED).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity

open AddressGenuine TraceLimits O12
open ZInQ.Manuscript.RC.Symbols ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}
variable {T : TypeData L ε} {B : ℕ} {chiType : GalQ →* Multiplicative L}

/-- Pairs of Frobenius elements at two distinct good primes outside a finite set are dense
(PROVED from `dense_frobeniusTests`). -/
theorem dense_frobeniusPairs (T : TypeData L ε) (avoid : Finset ℕ) :
    Dense {x : GalQ × GalQ | ∃ q r, T.Good q ∧ T.Good r ∧ q ∉ avoid ∧ r ∉ avoid ∧
      q ≠ r ∧ IsFrobAt x.1 q ∧ IsFrobAt x.2 r} := by
  refine dense_iff_inter_open.mpr ?_
  rintro W hW ⟨⟨g, h⟩, hgh⟩
  obtain ⟨V₁, V₂, hV₁, hV₂, hg, hh, hVW⟩ := isOpen_prod_iff.mp hW g h hgh
  obtain ⟨x, ⟨q, hq, hqa, hx⟩, hxV⟩ :=
    (dense_frobeniusTests T avoid).exists_mem_open hV₁ ⟨g, hg⟩
  obtain ⟨y, ⟨r, hr, hra, hy⟩, hyV⟩ :=
    (dense_frobeniusTests T (insert q avoid)).exists_mem_open hV₂ ⟨h, hh⟩
  exact ⟨(x, y), hVW ⟨hxV, hyV⟩, q, r, hq, hr, hqa,
    fun e => hra (Finset.mem_insert_of_mem e),
    fun e => hra (e ▸ Finset.mem_insert_self q avoid), hx, hy⟩

namespace PreCore

variable (P : PreCore T B chiType)

/-- `t(g)` on the integral module of the core. -/
abbrev tL (g : GalQ) : P.Λ →ₗ[P.O] P.Λ := latT P.ρ P.Λ P.stable_t g

/-- `d(g)` on the integral module of the core. -/
abbrev dL (g : GalQ) : P.Λ →ₗ[P.O] P.Λ := latD P.ρ P.Λ P.stable_d g

/-- The scalar trace and determinant operators commute (PROVED). -/
theorem dL_tL_sub (u v : GalQ) (x : P.Λ) :
    P.dL u (P.tL v x) - P.tL v x = P.tL v (P.dL u x - x) := by
  apply Subtype.ext
  funext i
  simp only [tL, dL, latT_coe, latD_coe, Submodule.coe_sub, map_sub, tV, dV, Pi.sub_apply,
    scalarOp_apply]
  ring

/-- **The good Hecke formula at every Frobenius element** (Carayol, Théorème A, for the trace of
Frobenius on the constituents of `F_U`, all unramified at the good primes outside `U`; the
coefficient formula of `T_q` in weight two): for `U` within the budget, a good prime `q ∉ U`, any
Frobenius element `σ` at `q`, and `v` the form `F_U`, one of its trace translates or one of its
determinant translates, the coefficients of `t(σ)v` are `v[qn] + q (d v)[n/q]` for some vector
`d v` of the module. -/
def HeckeAtFrobenius (coeff : ℕ → P.Λ →ₗ[P.O] P.O) : Prop :=
  ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B → ∀ q : ℕ, T.Good q → q ∉ U →
    ∀ σ : GalQ, IsFrobAt σ q → ∀ v ∈ insert (P.F U) (Set.range (fun y => P.tL y (P.F U)) ∪
      Set.range (fun y => P.dL y (P.F U))),
      ∃ dv : P.Λ, ∀ n, coeff n (P.tL σ v) =
        coeff (q * n) v + if q ∣ n then (q : P.O) * coeff (n / q) dv else 0

/-- **The two-fresh identity from the Hecke laws** (PROVED; tex 9712–9717, 9741–9745). Inputs:
Fourier coordinates `coeff` covering every coordinate of the expansion (`hindex`, `hexp`), the
forms `F_U = θ H_U` (`hforms`) for divided forms `H_U` whose theta coefficients at two fresh primes
are even (`hdouble`), the Hecke laws at Frobenius elements (`hecke`) and the closedness of the
vanishing sets of the coefficients modulo `𝔪` (`hclosed`). -/
theorem two_fresh_of_hecke (coeff : ℕ → P.Λ →ₗ[P.O] P.O) (index : PosIndex → P.C)
    (hindex : ∀ c, ∃ n, index n = c) (hexp : ∀ (v : P.Λ) (n : PosIndex),
      P.expand v (index n) = coeff n v)
    (Hf : Finset ℕ → ℕ → P.O)
    (hforms : ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B →
      ∀ n, n ≠ 0 → coeff n (P.F U) = ThetaCoeff.timesTheta (Hf U) n)
    (hdouble : ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B →
      ∀ {n q r : ℕ}, n ≠ 0 → q.Prime → r.Prime → q ≠ r → ¬ q ∣ n → ¬ r ∣ n → q ∉ U → r ∉ U →
        (2 : P.O) ∣ ThetaCoeff.timesTheta (Hf U) (r * (q * n)))
    (hecke : P.HeckeAtFrobenius coeff)
    (hclosed : ∀ (U : Finset ℕ) (n : ℕ),
      IsClosed {x : GalQ × GalQ | coeff n (P.tL x.1 (P.tL x.2 (P.F U))) ∈ P.m}) :
    ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B → ∀ g h,
      redExpOf P.m P.expand (latT P.ρ P.Λ P.stable_t g (latT P.ρ P.Λ P.stable_t h (P.F U))) =
        0 := by
  intro U hU hB g h
  funext c
  obtain ⟨⟨n, hn⟩, rfl⟩ := hindex c
  rw [redExpOf_apply, hexp, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
  change coeff n (P.tL g (P.tL h (P.F U))) ∈ P.m
  let avoid := U ∪ n.primeFactors
  refine (dense_frobeniusPairs T avoid).induction
    (P := fun x => coeff n (P.tL x.1 (P.tL x.2 (P.F U))) ∈ P.m) ?_ (hclosed U n) (g, h)
  rintro ⟨x, y⟩ ⟨q, r, hq, hr, hqa, hra, hne, hx, hy⟩
  have hqU : q ∉ U := fun e => hqa (Finset.mem_union_left _ e)
  have hrU : r ∉ U := fun e => hra (Finset.mem_union_left _ e)
  have hn' {p : ℕ} (hp : p.Prime) (hpa : p ∉ avoid) : ¬ p ∣ n := fun e =>
    hpa (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, e, hn⟩))
  have hrn : ¬ r ∣ q * n := fun hd =>
    (hr.1.dvd_mul.mp hd).elim
      (fun hrq => hne ((Nat.prime_dvd_prime_iff_eq hr.1 hq.1).mp hrq).symm)
      (hn' hr.1 hra)
  obtain ⟨d₁, h₁⟩ := hecke U hU hB q hq hqU x hx (P.tL y (P.F U))
    (Set.mem_insert_of_mem _ (Or.inl ⟨y, rfl⟩))
  obtain ⟨d₂, h₂⟩ := hecke U hU hB r hr hrU y hy (P.F U) (Set.mem_insert _ _)
  change coeff n (P.tL x (P.tL y (P.F U))) ∈ P.m
  rw [h₁ n, ite_eq_right (hn' hq.1 hqa), add_zero, h₂ (q * n), ite_eq_right hrn, add_zero,
    hforms U hU hB _ (mul_ne_zero hr.1.ne_zero (mul_ne_zero hq.1.ne_zero hn))]
  obtain ⟨e, he⟩ := hdouble U hU hB hn hq.1 hr.1 hne (hn' hq.1 hqa) (hn' hr.1 hra) hqU hrU
  rw [he]
  exact P.m.mul_mem_right e P.two_mem

/-- **The determinant at Frobenius elements, up to unary corrections** (tex 9655–9662,
9719–9727; PRINT: Carayol, Théorème A, `det ρ(Frob_r) = r χ(r)` on every constituent of `F_U`,
`Leaves.CarayolThmADeterminant`; ELLIOT: the correction of `r⟨r⟩F_U − F_U` by the unary series):
for `U` within the budget there are finitely many positive subscripts `j` and series supported
modulo `𝔪` on the shells `j k²`, such that for every Frobenius element `σ` at a good prime
`r ∉ U` the coefficients of `d(σ)F_U − F_U` are, modulo `𝔪`, a combination of these series. -/
def DetAtFrobenius (coeff : ℕ → P.Λ →ₗ[P.O] P.O) : Prop :=
  ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B →
    ∃ (subscripts : Finset ℕ) (unary : ℕ → ℕ → P.O), (∀ j ∈ subscripts, j ≠ 0) ∧
      (∀ j ∈ subscripts, ∀ n, (∀ k : ℕ, n ≠ j * k ^ 2) → unary j n ∈ P.m) ∧
      ∀ r : ℕ, T.Good r → r ∉ U → ∀ σ : GalQ, IsFrobAt σ r → ∃ a : ℕ → P.O, ∀ n,
        coeff n (P.dL σ (P.F U) - P.F U) - ∑ j ∈ subscripts, a j * unary j n ∈ P.m

/-- **The determinant identity on the trace orbit from the Hecke laws** (PROVED; tex
9712–9729, as `TraceLimits.detOrbit_coefficient` but one tested set at a time: only the
constituents of `F_U` are used, and they are unramified at the good primes outside `U`). Inputs:
Fourier coordinates covering the expansion, the Hecke laws and the determinant at Frobenius
elements, and the closedness of the two vanishing sets (continuity on the finite module). -/
theorem det_orbit_of_hecke (coeff : ℕ → P.Λ →ₗ[P.O] P.O) (index : PosIndex → P.C)
    (hindex : ∀ c, ∃ n, index n = c) (hexp : ∀ (v : P.Λ) (n : PosIndex),
      P.expand v (index n) = coeff n v)
    (hecke : P.HeckeAtFrobenius coeff) (hdet : P.DetAtFrobenius coeff)
    (hclosedD : ∀ (U : Finset ℕ) (n : ℕ) (v : GalQ),
      IsClosed {u : GalQ | coeff n (P.tL v (P.dL u (P.F U) - P.F U)) ∈ P.m})
    (hclosedT : ∀ (U : Finset ℕ) (n : ℕ) (g : GalQ),
      IsClosed {v : GalQ | coeff n (P.tL v (P.dL g (P.F U) - P.F U)) ∈ P.m}) :
    ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B → ∀ u v,
      redExpOf P.m P.expand (latD P.ρ P.Λ P.stable_d u (latT P.ρ P.Λ P.stable_t v (P.F U))) =
        redExpOf P.m P.expand (latT P.ρ P.Λ P.stable_t v (P.F U)) := by
  classical
  intro U hU hB u v
  rw [← sub_eq_zero, ← map_sub]
  funext c
  obtain ⟨⟨n, hn⟩, rfl⟩ := hindex c
  rw [redExpOf_apply, hexp, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
  change coeff n (P.dL u (P.tL v (P.F U)) - P.tL v (P.F U)) ∈ P.m
  rw [P.dL_tL_sub]
  obtain ⟨subs, unary, hpos, hunary, hcorr⟩ := hdet U hU hB
  refine (dense_frobeniusTests T U).induction
    (P := fun u => coeff n (P.tL v (P.dL u (P.F U) - P.F U)) ∈ P.m) ?_ (hclosedD U n v) u
  rintro g ⟨r, hr, hrU, hfr⟩
  let A := U ∪ n.primeFactors ∪ subs.biUnion Nat.primeFactors
  refine (dense_frobeniusTests T A).induction
    (P := fun v => coeff n (P.tL v (P.dL g (P.F U) - P.F U)) ∈ P.m) ?_ (hclosedT U n g) v
  rintro h ⟨q, hq, hqA, hfq⟩
  have hqU : q ∉ U := fun e => hqA (Finset.mem_union_left _ (Finset.mem_union_left _ e))
  have hqn : ¬ q ∣ n := fun e => hqA
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq.1, e, hn⟩)))
  have hqj (j : ℕ) (hj : j ∈ subs) : ¬ q ∣ j := fun e => hqA
    (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨j, hj, Nat.mem_primeFactors.2 ⟨hq.1, e, hpos j hj⟩⟩))
  obtain ⟨d₁, h₁⟩ := hecke U hU hB q hq hqU h hfq (P.dL g (P.F U))
    (Set.mem_insert_of_mem _ (Or.inr ⟨g, rfl⟩))
  obtain ⟨d₂, h₂⟩ := hecke U hU hB q hq hqU h hfq (P.F U) (Set.mem_insert _ _)
  change coeff n (P.tL h (P.dL g (P.F U) - P.F U)) ∈ P.m
  rw [map_sub, map_sub, h₁ n, h₂ n, ite_eq_right hqn, ite_eq_right hqn, add_zero, add_zero,
    ← map_sub]
  obtain ⟨a, ha⟩ := hcorr r hr hrU g hfr
  have hsum : (∑ j ∈ subs, a j * unary j (q * n)) ∈ P.m :=
    P.m.sum_mem fun j hj => P.m.mul_mem_left _
      (hunary j hj _ (fresh_mul_ne_unary hq.1 hqn (hqj j hj)))
  exact (P.m.sub_mem_iff_left hsum).1 (ha (q * n))

/-- **The good Hecke formula of the Fourier data** (PROVED from the Hecke laws at the chosen
Frobenius elements `frob q`). -/
theorem formwiseHecke_of_hecke (coeff : ℕ → P.Λ →ₗ[P.O] P.O)
    (hecke : P.HeckeAtFrobenius coeff) :
    ∀ (U : Finset ℕ) (q : ℕ), (∀ s ∈ U, T.Good s) → T.Good q → q ∉ U →
      U.card + 1 ≤ B → ∃ diamondF : P.Λ, ∀ n,
        coeff n (P.tL (P.frob q) (P.F U)) =
          coeff (q * n) (P.F U) + if q ∣ n then (q : P.O) * coeff (n / q) diamondF else 0 :=
  fun U q hU hq hqU hB =>
    hecke U hU hB q hq hqU (P.frob q) (P.frob_spec q hq) (P.F U) (Set.mem_insert _ _)

end PreCore

end ZInQ.Manuscript.RC.EvenDensity
