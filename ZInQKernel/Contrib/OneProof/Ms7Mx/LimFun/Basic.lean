import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Model

/-!
# A closed functional on a retained limit model, integral after a power of two

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` (tex 3705–3714: one
generic closed degree-two functional on the retained inner-limit diagrams, with an integral
representative after multiplication by `2^a` for a fixed old-support exponent `a`; tex 3723–3724:
these assertions concern the inner limit and its localizations, not the finite Artin rings) and
its proof (tex 3837–3870: `λ_z = PD(−, j⁻¹c(z))` is an integral closed cochain on the retained
bounded free models over `S`; tex 3925–3950: its specialization goes through `Λ_(t)`).

One interface for the functionals that the text puts on the retained LIMIT models (the start
functional of `C_∅` at an address with no unused prime, and the functional of the base datum):

* `LimClosedFunctional S O X` (data): for a retained limit model `X` (a four-term complex of
  finite free `Λ`-modules), a `Λ`-algebra `S` (a localization of the limit ring, where `j⁻¹`
  exists) and a subring `O` of `S` (its integral elements): an exponent `a`, a functional `λ` on
  the degree-two term over `S`, closed on the model (`λ ∘ d¹ = 0` over `S`), with `2^a λ` valued
  in `O`. Nothing is asserted at the finite coefficient stages: the text has no closed stagewise
  functional there (tex 3723–3724);
* `LimClosedFunctional.intRep` (definition): the integral representative `2^a λ`, valued in `O`;
* `LimClosedFunctional.map` (definition): the same functional after a map of `Λ`-algebras
  carrying `O` into `O'` (another localization of the same generic functional, tex 3750–3752);
  `LimClosedFunctional.map_lam`, `map_a` (PROVED, `rfl`);
* `LimClosedFunctional.zero` (definition): the zero functional. The interface by itself is
  satisfiable by zero; the faithful functional is fixed by the tie of each consumer (the start
  pin ties `λ` to `PD(−, j⁻¹c(z))`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.LimFun

open Matrix
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)

/-- **A closed functional on a retained limit model, integral after a power of two**
(tex 3705–3714, 3837–3870): over a `Λ`-algebra `S` with a subring `O` of integral elements, an
exponent `a`, the functional `λ` on the degree-two term of the limit model `X` over `S`, closed on
the model, with `2^a λ` valued in `O`. Definition (data). -/
structure LimClosedFunctional (S : Type) [CommRing S] [Algebra Lambda S] (O : Subring S)
    {ι0 ι1 ι2 ι3 : Type} [Fintype ι1] [Fintype ι2] (X : FourCx Lambda ι0 ι1 ι2 ι3) where
  /-- the old-support exponent (`a = 0` allowed) -/
  a : ℕ
  /-- the functional on the degree-two term, over `S` -/
  lam : ι2 → S
  /-- it is closed on the limit model: `λ ∘ d¹ = 0` -/
  closed : lam ᵥ* X.d1.map (algebraMap Lambda S) = 0
  /-- `2^a λ` is integral -/
  integral : ∀ b, (2 : S) ^ a * lam b ∈ O

namespace LimClosedFunctional

variable {S : Type} [CommRing S] [Algebra Lambda S] {O : Subring S}
  {ι0 ι1 ι2 ι3 : Type} [Fintype ι1] [Fintype ι2] {X : FourCx Lambda ι0 ι1 ι2 ι3}

/-- **The integral representative** `2^a λ`, valued in `O`. Definition. -/
def intRep (L : LimClosedFunctional S O X) (b : ι2) : O :=
  ⟨(2 : S) ^ L.a * L.lam b, L.integral b⟩

/-- The integral representative is `2^a λ`. PROVED (`rfl`). -/
theorem intRep_coe (L : LimClosedFunctional S O X) (b : ι2) :
    ((L.intRep b : O) : S) = (2 : S) ^ L.a * L.lam b :=
  rfl

/-- **The same functional at another localization** (tex 3750–3752): base change along a map of
`Λ`-algebras `f : S → S'` carrying `O` into `O'`. Definition. -/
def map {S' : Type} [CommRing S'] [Algebra Lambda S'] {O' : Subring S'} (f : S →ₐ[Lambda] S')
    (hf : ∀ y ∈ O, f y ∈ O') (L : LimClosedFunctional S O X) : LimClosedFunctional S' O' X where
  a := L.a
  lam := fun b => f (L.lam b)
  closed := by
    funext j
    have h := congrFun L.closed j
    simp only [vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at h ⊢
    have e : ∀ i, f (L.lam i) * algebraMap Lambda S' (X.d1 i j) =
        f (L.lam i * algebraMap Lambda S (X.d1 i j)) := fun i => by
      rw [map_mul, AlgHom.commutes]
    simp only [e, ← map_sum, h, map_zero]
  integral := fun b => by
    have h := hf _ (L.integral b)
    rwa [map_mul, map_pow, map_ofNat] at h

/-- The base change keeps the exponent. PROVED (`rfl`). -/
theorem map_a {S' : Type} [CommRing S'] [Algebra Lambda S'] {O' : Subring S'}
    (f : S →ₐ[Lambda] S') (hf : ∀ y ∈ O, f y ∈ O') (L : LimClosedFunctional S O X) :
    (L.map f hf).a = L.a :=
  rfl

/-- The base change maps the functional. PROVED (`rfl`). -/
theorem map_lam {S' : Type} [CommRing S'] [Algebra Lambda S'] {O' : Subring S'}
    (f : S →ₐ[Lambda] S') (hf : ∀ y ∈ O, f y ∈ O') (L : LimClosedFunctional S O X) (b : ι2) :
    (L.map f hf).lam b = f (L.lam b) :=
  rfl

/-- **The zero functional** (non-vacuity of the interface only). Definition. -/
def zero : LimClosedFunctional S O X where
  a := 0
  lam := 0
  closed := zero_vecMul _
  integral := fun _ => by
    simp only [pow_zero, Pi.zero_apply, mul_zero]
    exact O.zero_mem

end LimClosedFunctional

end ZInQ.Contrib.OneProof.Ms7Mx.LimFun
