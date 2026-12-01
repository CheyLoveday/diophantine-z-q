import ZInQKernel.Contrib.OneProof.RC.KSplitSeed.Density
import ZInQKernel.Contrib.OneProof.RC.TraceLimits.Model

/-!
# The even density models: the constituent model from finite fields

Manuscript `diophantine_zq.tex`, App F (tex 9638–9668, 9745–9750, 9919–9921). For each tested
set `U` within the budget, the reduced trace orbit of the forms `F_{U'}`, `U' ⊆ U`, and the
characters are cut out by a finite extension `E_U ⊆ ℚ̄` unramified at every good prime outside `U`
(the forms have level supported on the fixed support and on `U`, tex 9524–9548; the finiteness of
the reduced module and the continuity of the trace action, tex 9663–9668). This is the input
`hfields` of `evenDensityModels_of_constituent_fields`.

Given these fields, the three remaining interface fields of `GaloisConstituentModel` are
consequences:

* `finiteIndex`: an open subgroup has finite index (PROVED, `finiteIndex_of_fixingSubgroup_le`);
* `chebotarev`: Chebotarev in `G_ℚ/N_U` from the density theorem proved in the tree (PROVED,
  `exists_frob_eq_conj_mul`);
* `kummer` (tex 9745–9750): `N_U` is open and unramified outside the type support and `U`, so
  every quadratic character trivial on it has radicand supported there; the type character
  detects the radicals of the type support (PROVED, `supportedQuadratic_of_inertia`,
  `kummer_of_support`, `oddRadicalRamification`).

So a constituent model is determined by `ConstituentCore` (the data, the lattice stability, the
two ELLIOT orbit identities and the finite fields; `PreCore` without the two orbit identities)
and the radical detection of the type character (`ConstituentCore.toModel`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity

open AddressGenuine TraceLimits
open ZInQ.Manuscript.RC.Symbols ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}

/-- **The constituent data with finite fields** (tex 9638–9668, 9705–9797): the fields of
`GaloisConstituentModel` except `det_orbit`, `two_fresh`, `kummer`, `finiteIndex` and
`chebotarev`, together
with the finite fields with inertia bounds (`fields`). Kinds: `ρ` PRINT stated as data (Carayol,
Théorème A, existence of the constituent representations); `stable_t`, `stable_d` GLUE;
`fields` GLUE (finiteness of the reduced module, tex 9663–9668)
and PRINT (unramifiedness of the constituents outside their level, Carayol, Théorème A;
the type and radical fields, tex 9524–9548); the other fields are the data of the construction. -/
structure PreCore (T : TypeData L ε) (B : ℕ) (chiType : GalQ →* Multiplicative L) where
  I : Type
  K : Type
  [instK : Field K]
  O : Type
  [instO : CommRing O]
  [instAlg : Algebra O K]
  m : Ideal O
  two_mem : (2 : O) ∈ m
  ρ : I → GalQ →* GL (Fin 2) K
  Λ : Submodule O (I → K)
  stable_t : ∀ g, ∀ v ∈ Λ, tV ρ g v ∈ Λ
  stable_d : ∀ g, ∀ v ∈ Λ, dV ρ g v ∈ Λ
  C : Type
  coefK : (I → K) →ₗ[K] (C → K)
  expand : Λ →ₗ[O] (C → O)
  expand_spec : ∀ (v : Λ) (n : C), algebraMap O K (expand v n) = coefK v n
  F : Finset ℕ → Λ
  read : Finset ℕ → (C → O ⧸ m) →+ ZMod 2
  frob : ℕ → GalQ
  frob_spec : ∀ q, T.Good q → IsFrobAt (frob q) q
  /-- the finite field `E_U` of the tested set `U`, unramified at the good primes outside `U` -/
  fields : ∀ U : Finset ℕ, (∀ q ∈ U, T.Good q) → U.card + 1 ≤ B →
    ∃ E : IntermediateField ℚ Qbar, FiniteDimensional ℚ E ∧
      E.fixingSubgroup ≤ consN chiType (redTrace m expand ρ stable_t F) U ∧
      ∀ q : ℕ, T.Good q → q ∉ U → ∀ Q : Ideal Zbar, Q.IsMaximal →
        ((q : ℤ) : Zbar) ∈ Q → Q.inertia GalQ ≤ E.fixingSubgroup

attribute [instance] PreCore.instK PreCore.instO PreCore.instAlg

/-- **The constituent data with finite fields and the two orbit identities** (ELLIOT, tex
9712–9745; they can be derived by `PreCore.det_orbit_of_hecke` and
`PreCore.two_fresh_of_hecke`). -/
structure ConstituentCore (T : TypeData L ε) (B : ℕ) (chiType : GalQ →* Multiplicative L)
    extends PreCore T B chiType where
  det_orbit : ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B → ∀ u v,
    redExpOf m expand (latD ρ Λ stable_d u (latT ρ Λ stable_t v (F U))) =
      redExpOf m expand (latT ρ Λ stable_t v (F U))
  two_fresh : ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B → ∀ g h,
    redExpOf m expand (latT ρ Λ stable_t g (latT ρ Λ stable_t h (F U))) = 0

namespace ConstituentCore

variable {T : TypeData L ε} {B : ℕ} {chiType : GalQ →* Multiplicative L}
  (X : ConstituentCore T B chiType)

/-- The subgroup `N_U` of the core. -/
abbrev N (U : Finset ℕ) : Subgroup GalQ :=
  consN chiType (redTrace X.m X.expand X.ρ X.stable_t X.F) U

/-- A prime outside the type support is good (PROVED). -/
theorem good_of_not_mem {q : ℕ} (hq : q.Prime) (hqS : q ∉ T.m.primeFactors) : T.Good q :=
  ⟨hq, (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd =>
    hqS (Nat.mem_primeFactors.mpr ⟨hq, hd, T.m_pos.ne'⟩)⟩

theorem two_mem_support : 2 ∈ T.m.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, T.two_dvd, T.m_pos.ne'⟩

/-- **`N_U` is open within the budget** (PROVED from the field `E_U`). -/
theorem N_isOpen (U : Finset ℕ) (hU : ∀ q ∈ U, T.Good q) (hB : U.card + 1 ≤ B) :
    IsOpen (X.N U : Set GalQ) := by
  obtain ⟨E, hE, hEN, -⟩ := X.fields U hU hB
  exact (subgroup_isOpen_iff _).mpr ⟨E, hE, hEN⟩

/-- **`N_U` is unramified outside the type support and `U`** (PROVED from the field `E_U`). -/
theorem N_unramified (U : Finset ℕ) (hU : ∀ q ∈ U, T.Good q) (hB : U.card + 1 ≤ B) :
    UnramifiedOutside (X.N U) (T.m.primeFactors ∪ U) := by
  obtain ⟨E, -, hEN, hI⟩ := X.fields U hU hB
  intro q hq hqSU Q hQ hqQ
  have hqS : q ∉ T.m.primeFactors := fun h => hqSU (Finset.mem_union_left _ h)
  have hqU : q ∉ U := fun h => hqSU (Finset.mem_union_right _ h)
  exact (hI q (good_of_not_mem hq hqS) hqU Q hQ hqQ).trans hEN

/-- **Kummer theory for the several radicals** (tex 9745–9750; PROVED from the fields and the
radical detection of the type character). -/
theorem kummer (hrad : TypeDetectsRadicals chiType T.m.primeFactors) :
    ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B → ∀ g, chiType g = 1 →
      (∀ s ∈ U, bitChar s g = 1) → g ∈ Subgroup.closure (sqSet GalQ) ⊔ X.N U := by
  intro U hU hB g hg hbit
  have hclass := supportedQuadratic_of_inertia (X.N U) (T.m.primeFactors ∪ U)
    (X.N_isOpen U hU hB) (Finset.mem_union_left _ two_mem_support)
    (X.N_unramified U hU hB) oddRadicalRamification
  exact kummer_of_support hrad hclass g hg hbit

/-- **`G_ℚ/N_U` is finite** within the budget (PROVED). -/
theorem finiteIndex (U : Finset ℕ) (hU : ∀ s ∈ U, T.Good s) (hB : U.card + 1 ≤ B) :
    (X.N U).FiniteIndex := by
  obtain ⟨E, hE, hEN, -⟩ := X.fields U hU hB
  exact finiteIndex_of_fixingSubgroup_le _ E hEN

/-- **Chebotarev in `G_ℚ/N_U`** within the budget (PROVED from the density theorem proved in
the tree, `exists_frob_eq_conj_mul`). -/
theorem chebotarev : ∀ (U : Finset ℕ), (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B →
    ∀ (g : GalQ) (avoid : Finset ℕ), ∃ q h, ∃ n ∈ X.N U,
      T.Good q ∧ q ∉ avoid ∧ X.frob q = h * g * h⁻¹ * n := by
  intro U hU hB g avoid
  obtain ⟨E, hE, hEN, hI⟩ := X.fields U hU hB
  obtain ⟨q, h, n, hn, hq, hqa, -, -, hf⟩ := exists_frob_eq_conj_mul T X.frob_spec (X.N U) U ∅
    E hEN (fun q hq hqU _ Q hQ hqQ => (hI q hq hqU Q hQ hqQ).trans hEN) g avoid
  exact ⟨q, h, n, hn, hq, hqa, hf⟩

/-- **The constituent model of the core** (PROVED, definition): `kummer`, `finiteIndex` and
`chebotarev` are the consequences above. -/
def toModel (R : Finset ℕ → ZMod 2) (ap : ℕ → ℤ)
    (hrad : TypeDetectsRadicals chiType T.m.primeFactors) :
    GaloisConstituentModel T R ap B chiType where
  I := X.I
  K := X.K
  O := X.O
  m := X.m
  two_mem := X.two_mem
  ρ := X.ρ
  Λ := X.Λ
  stable_t := X.stable_t
  stable_d := X.stable_d
  C := X.C
  coefK := X.coefK
  expand := X.expand
  expand_spec := X.expand_spec
  F := X.F
  read := X.read
  frob := X.frob
  frob_spec := X.frob_spec
  det_orbit := X.det_orbit
  two_fresh := X.two_fresh
  kummer := X.kummer hrad
  finiteIndex := X.finiteIndex
  chebotarev := X.chebotarev

variable (R : Finset ℕ → ZMod 2) (ap : ℕ → ℤ) (hrad : TypeDetectsRadicals chiType T.m.primeFactors)

theorem toModel_N (U : Finset ℕ) : (X.toModel R ap hrad).N U = X.N U := rfl

/-- **The finite fields of the model** (PROVED: the core's field, `toModel_N`), in the form of
`evenDensityModels_of_constituent_fields`. -/
theorem toModel_fields : ∀ U : Finset ℕ, (∀ q ∈ U, T.Good q) → U.card + 1 ≤ B →
    ∃ E : IntermediateField ℚ Qbar, FiniteDimensional ℚ E ∧
      E.fixingSubgroup ≤ (X.toModel R ap hrad).N U ∧
      ∀ q : ℕ, T.Good q → q ∉ U → ∀ Q : Ideal Zbar, Q.IsMaximal →
        ((q : ℤ) : Zbar) ∈ Q → Q.inertia GalQ ≤ E.fixingSubgroup :=
  X.fields

end ConstituentCore

end ZInQ.Manuscript.RC.EvenDensity
