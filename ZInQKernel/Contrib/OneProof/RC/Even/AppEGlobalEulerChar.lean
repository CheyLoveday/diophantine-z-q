import ZInQKernel.Contrib.OneProof.GaloisConcreteGS

/-! # The global Euler characteristic formula over `ℚ` (cited statement)

Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.7.4), p. 505, for the base
field `ℚ`: let `S` be a finite set of primes containing `2` (together with the real place), `G_S`
the Galois group of the maximal extension of `ℚ` unramified outside `S ∪ {∞}`, and `A` a finite
discrete `G_S`-module of `2`-power order. Then
`#H⁰(G_S, A) · #H²(G_S, A) / #H¹(G_S, A) = #H⁰(G_ℝ, A) / |#A|_∞`, i.e.
`#H⁰(G_S, A) · #H²(G_S, A) · #A = #H¹(G_S, A) · #H⁰(G_ℝ, A)`.

Here `H^q(G_S, A) = Ext^q(ℤ, A)` in discrete `G_S`-modules, and `G_ℝ` is the decomposition group of
the real place (`HrealS S`), acting on `A` by restriction. This file only states the theorem as a
proposition; it is consumed as a hypothesis.
-/

open CategoryTheory Abelian ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent

namespace ZInQ.Contrib.GaloisPT

/-- **The global Euler characteristic formula over `ℚ`** (NSW (8.7.4), `2`-primary coefficients),
in cardinality form. -/
def GlobalEulerCharQ (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, p.Prime) → 2 ∈ S → ∀ [HasExt.{0} (DiscMod ↥(HrealS S))] (A : DiscMod (GS S)),
    IsFinTwo A →
      Nat.card (Ext (trivialZDisc (GS S)) A 0) * Nat.card (Ext (trivialZDisc (GS S)) A 2) *
          Nat.card A.obj.V =
        Nat.card (Ext (trivialZDisc (GS S)) A 1) *
          Nat.card (Ext (trivialZDisc ↥(HrealS S))
            ((pullbackDisc (subgroupIncl (HrealS S))).obj A) 0)

end ZInQ.Contrib.GaloisPT
