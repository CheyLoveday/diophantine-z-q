import ZInQKernel.Contrib.CloudB3E2Norm.GenusQuad

/-!
# G-E, E4.1: the square root of `h_x` lies in the ring class field of conductor `h_x`

Manuscript `diophantine_zq.tex`, tex 2683–2684 (`h_x = ∏_{q ∈ Q} (q*)^{λ_q(x)}`) and 2847–2855
(`θ = χ_h Ψ`): the quadratic character `χ_{h_x}` of `K(√h_x)/K` factors through `Gal(H_f/K)` for
every conductor `f` divisible by the active primes of the address `x`, in particular for
`f = ∏_{λ_q(x) = 1} q`.

This file only applies results already on main (genus theory, `sqrt_prod_mem_ringClassField`,
and the product formula `family_h_eq_prod` for `h_x`); it adds no new input.

* **`sqrt_hx_mem_ringClassField`** (PROVED): for `K` imaginary quadratic, an admissible family
  (odd prime graph primes) and `f` divisible by the active primes of `x`, every square root of
  `h_x` in `K̄` lies in `H_f`.
* `activeConductor F x` (definition): `∏_{q ∈ Q, λ_q(x) = 1} q`; `activeConductor_ne_zero`,
  `dvd_activeConductor` (PROVED).
* **`sqrt_hx_mem_ringClassField_active`** (PROVED): the case `f = activeConductor F x`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open NumberField
open TauCeti.ClassFieldTheory
open ZInQ.Contrib.CloudB3RC53.CST (conductorOrder)
open ZInQ.Contrib.CloudB3E2.NormCochain (sqrt_prod_mem_ringClassField family_h_eq_prod
  toAlgClosure)

variable {K : Type} [Field K] [NumberField K]

/-- **A square root of `h_x` lies in `H_f`** for `f` divisible by the active primes of `x`
(PROVED from genus theory on main, `sqrt_prod_mem_ringClassField`, and `family_h_eq_prod`). -/
theorem sqrt_hx_mem_ringClassField (hK2 : Module.finrank ℚ K = 2) (hTC : IsTotallyComplex K)
    (F : ZInQ.Manuscript.RC.Family) (x : ZInQ.Manuscript.RC.Addr F.b)
    (hQ : ∀ q ∈ F.Q, q.Prime ∧ q ≠ 2) (f : ℕ) [NeZero f]
    (hf : ∀ q ∈ F.Q, F.lam q x = 1 → q ∣ f) {s : AlgebraicClosure K}
    (hs : s ^ 2 = algebraMap K _ ((F.h x : ℤ) : K)) :
    s ∈ toAlgClosure (ringClassField (conductorOrder K f)) := by
  classical
  have hodd : ∀ q ∈ F.Q, q % 2 = 1 := fun q hq =>
    Nat.odd_iff.mp ((hQ q hq).1.odd_of_ne_two (hQ q hq).2)
  refine sqrt_prod_mem_ringClassField hK2 hTC (F.Q.filter fun q => F.lam q x = 1)
    (fun q hq => hQ q (Finset.mem_of_mem_filter q hq)) f
    (fun q hq => hf q (Finset.mem_of_mem_filter q hq) (Finset.mem_filter.1 hq).2) ?_
  rw [hs, family_h_eq_prod F x hodd]

open Classical in
/-- **The active conductor of an address**: `∏_{q ∈ Q, λ_q(x) = 1} q`. Kind: definition. -/
def activeConductor (F : ZInQ.Manuscript.RC.Family) (x : ZInQ.Manuscript.RC.Addr F.b) : ℕ :=
  ∏ q ∈ F.Q.filter (fun q => F.lam q x = 1), q

open Classical in
/-- The active conductor is nonzero for a family of primes (PROVED). -/
theorem activeConductor_ne_zero (F : ZInQ.Manuscript.RC.Family) (x : ZInQ.Manuscript.RC.Addr F.b)
    (hQ : ∀ q ∈ F.Q, q.Prime ∧ q ≠ 2) : activeConductor F x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q hq => (hQ q (Finset.mem_of_mem_filter q hq)).1.ne_zero

open Classical in
/-- Every active prime divides the active conductor (PROVED). -/
theorem dvd_activeConductor (F : ZInQ.Manuscript.RC.Family) (x : ZInQ.Manuscript.RC.Addr F.b)
    {q : ℕ} (hq : q ∈ F.Q) (hl : F.lam q x = 1) : q ∣ activeConductor F x :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hq, hl⟩)

/-- **A square root of `h_x` lies in `H_{h}`, `h` the active conductor of `x`** (PROVED). -/
theorem sqrt_hx_mem_ringClassField_active (hK2 : Module.finrank ℚ K = 2)
    (hTC : IsTotallyComplex K) (F : ZInQ.Manuscript.RC.Family) (x : ZInQ.Manuscript.RC.Addr F.b)
    (hQ : ∀ q ∈ F.Q, q.Prime ∧ q ≠ 2) {s : AlgebraicClosure K}
    (hs : s ^ 2 = algebraMap K _ ((F.h x : ℤ) : K)) :
    haveI : NeZero (activeConductor F x) := ⟨activeConductor_ne_zero F x hQ⟩
    s ∈ toAlgClosure (ringClassField (conductorOrder K (activeConductor F x))) := by
  have : NeZero (activeConductor F x) := ⟨activeConductor_ne_zero F x hQ⟩
  exact sqrt_hx_mem_ringClassField hK2 hTC F x hQ _ (fun q hq hl => dvd_activeConductor F x hq hl)
    hs

end ZInQ.Contrib.OneProof.Ms7Mx.GE
