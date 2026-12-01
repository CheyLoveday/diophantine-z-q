import ZInQKernel.Contrib.OneProof.AppEK1.KatoH1
import ZInQKernel.Contrib.OneProof.AppEK1.FamilyK10
import ZInQKernel.Contrib.OneProof.RC.Even.Smoothing

/-!
# The retained Kato classes as a print on genuine cohomology (App. E, steps 5–6)

This file states `KatoRetainedPrint E N`, the printed input of step (K1) of Appendix E
(manuscript tex 6846–7106, paragraphs 1–2 and 4–5), on the genuine integral groups `KatoH1` inside
the continuous cohomology `H¹_cont(G_{ℚ(ζ_m),S}, E(ℚ_S)[2^i])`, where `G_{ℚ(ζ_m),S}` is the kernel
of the cyclotomic character `cycS : G_{ℚ,S} → (ℤ/m)ˣ`.

**Locator.** K. Kato, *`p`-adic Hodge theory and values of zeta functions of modular forms*,
Astérisque 295 (2004), 117–290: the classes `_{c,d}z_m(f,1,1,ξ,S_m)` of (8.1.3), p. 180; the
integral groups of 8.2, pp. 180–181; the trace of 8.9, p. 185, and the projection of 8.11; the norm
relation Prop. 8.12, p. 186 (pp. 180–186 in all). **Page reading: UNREAD.** The statement below
follows the manuscript's citation of these pages; it has not been compared with the printed text.

## The shape of the print

* The constants are fixed first: `cE` (the exponent with `2^cE · T ⊆ ι(L_f(1))` for the fixed
  lattice map `ι : L_f(1) → T`, manuscript paragraph 1) belongs to the structure, so it is chosen
  before any family, support or level. The lattice map `ι` itself is represented by its image: the
  classes are given directly with coefficients in the elliptic torsion `E(ℚ_S)[2^i]`. The symbol
  combination `ξ` (paragraph 1) and the newform are likewise fixed with the structure.
* The classes `z S c d m hS Som i` are quantified over the support `S` of the Galois group, the
  smoothing integers `(c, d)`, the level `m`, the omitted (Euler-factor) support `Som` and the
  precision `i`. In particular the smoothing integers are **not** fixed: the manuscript's (K5)
  takes `c = d_s` depending on the family.
* The properties are asserted for admissible data (`KatoAdmissible`): `c, d > 1`, `cd` prime to `6`,
  `c ≡ d ≡ 1 (mod N)`, `prime(2mN) ⊆ Som`, `Som` disjoint from `prime(cd)` (Kato (8.1.2): the
  primes of `cd` are not added to the inverted support), and `S` containing the places over `2N`.
* `mem`: the classes lie in `KatoH1` (zero restriction to every inertia group at places above odd
  primes: the integral `j_*` condition, paragraph 3).
* `reduce`: compatibility with `E[2^{i+1}] → E[2^i]` (the classes come from one inverse system).
* `norm`: the norm relation of Prop. 8.12 for `m ∣ m'` and `Som ⊆ Som'`, the Euler factors over
  the newly added support `Som' \ Som`, acting through the genuine deck action (`padicGroupAct`).

Not part of this print: compatibility of the classes for different supports `S` (inflation along
`G_{ℚ,S'} → G_{ℚ,S}`); the (K1) construction of this development uses one support per family,
`S = prime(2NF)`, so it does not need it. Reciprocity (the dual-exponential anchor of (K3)) and the
Iwasawa-theoretic Theorem 13.4 are later prints on the same classes.

## Vacuity and non-vacuity

* **Vacuity.** The zero system satisfies every field (`KatoRetainedPrint.zero`): steps 5–6 alone
  are consistent but carry no information about the classes. Nothing downstream may rely on this
  bundle alone for a nonvanishing or size statement: the anchor must come from a reciprocity print
  stated on these same classes.
* **Non-vacuity of the content.** The fields are stated on genuine objects: the continuous
  cohomology of the genuine Galois group `G_{ℚ,S}` with the genuine torsion module of `E`, the
  genuine inertia groups (`KatoH1`), the genuine deck action of `Gal(ℚ(ζ_m)/ℚ)` (`deckH1Quot`)
  and genuine corestriction (`nestedCorH1`). A witness therefore constrains actual cohomology
  classes; in particular the (K1) class defined from a witness is a genuine element of the inverse
  limit of finite-level cohomology groups.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith

attribute [local instance] levTop continuousSMul_lev

/-- The places of `ℚ` over the primes of `m` lie in `S`. -/
abbrev PlacesOver (S : Set (HeightOneSpectrum (𝓞 ℚ))) (m : ℕ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (m : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S

section Level

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} {m : ℕ} [NeZero m]

/-- The cyclotomic subgroup `G_{ℚ(ζ_m),S} = ker(cycS_m) ≤ G_{ℚ,S}`. -/
abbrev cycSub (hS : PlacesOver S m) : Subgroup (GKS ℚ S) :=
  (cycS (hasRootsOfUnity_of_primes hS)).ker

theorem isOpen_cycSub (hS : PlacesOver S m) : IsOpen ((cycSub hS : Subgroup (GKS ℚ S)) : Set (GKS ℚ S)) :=
  IsOpenKer.isOpen_ker (α := cycS (hasRootsOfUnity_of_primes hS))

/-- The deck action of `s ∈ (ℤ/m)ˣ = Gal(ℚ(ζ_m)/ℚ)` on `H¹_cont(G_{ℚ(ζ_m),S}, E[2^i])`, through
`G_{ℚ,S}/G_{ℚ(ζ_m),S} ≅ (ℤ/m)ˣ`; it does not depend on a lift (`deckH1Quot`). -/
def unitDeck (hS : PlacesOver S m) (E : WeierstrassCurve ℚ) (i : ℕ) (s : (ZMod m)ˣ) :
    subgroupH1 (cycSub hS) (Lev ℚ S E i) ⟶ subgroupH1 (cycSub hS) (Lev ℚ S E i) :=
  deckH1Quot (cycSub hS)
    ((galQuotEquiv (hasRootsOfUnity_of_primes hS) (cycS_surjective hS _)).symm s)

/-- The representative `1 + ((a - 1) mod 2^i) ∈ [1, 2^i]` of `a ∈ ℤ₂` modulo `2^i`. Every
representative gives the same action on a group killed by `2^i`; this one sends `1` to `1`. -/
def padicRep (i : ℕ) (a : ℤ_[2]) : ℕ := (PadicInt.toZModPow i (a - 1)).val + 1

theorem padicRep_one (i : ℕ) : padicRep i 1 = 1 := by
  simp [padicRep]

/-- **The action of `ℤ₂[(ℤ/m)ˣ]` on `H¹_cont(G_{ℚ(ζ_m),S}, E[2^i])`**: `Σ a_s [s]` acts by
`Σ ā_s · deck(s)`, where `ā_s ∈ ℕ` represents `a_s` modulo `2^i` (`padicRep`; the group is killed
by `2^i`). This is the action under which Kato's norm relation is stated. -/
def padicGroupAct (hS : PlacesOver S m) (E : WeierstrassCurve ℚ) (i : ℕ)
    (r : MonoidAlgebra ℤ_[2] (ZMod m)ˣ) (z : subgroupH1 (cycSub hS) (Lev ℚ S E i)) :
    subgroupH1 (cycSub hS) (Lev ℚ S E i) :=
  r.coeff.sum fun s a => padicRep i a • (unitDeck hS E i s).hom z

@[simp]
theorem padicGroupAct_zero (hS : PlacesOver S m) (E : WeierstrassCurve ℚ) (i : ℕ)
    (r : MonoidAlgebra ℤ_[2] (ZMod m)ˣ) : padicGroupAct hS E i r 0 = 0 := by
  simp [padicGroupAct]

theorem unitDeck_one (hS : PlacesOver S m) (E : WeierstrassCurve ℚ) (i : ℕ) :
    unitDeck hS E i 1 = 𝟙 _ := by
  rw [unitDeck, map_one, deckH1Quot_one]

/-- The unit of `ℤ₂[(ℤ/m)ˣ]` acts as the identity. -/
theorem padicGroupAct_one (hS : PlacesOver S m) (E : WeierstrassCurve ℚ) (i : ℕ)
    (z : subgroupH1 (cycSub hS) (Lev ℚ S E i)) : padicGroupAct hS E i 1 z = z := by
  rw [padicGroupAct, MonoidAlgebra.one_def]
  change (Finsupp.single (1 : (ZMod m)ˣ) (1 : ℤ_[2])).sum _ = z
  rw [Finsupp.sum, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, padicRep_one, unitDeck_one, one_smul]
  rfl

end Level

/-- The product of Kato's Euler factors `P_q(q⁻¹ σ_q⁻¹)` over the primes of `Som' \ Som`, in
`ℤ₂[(ℤ/m)ˣ]` (`P_q = 1 - a_q t + q t²`, `σ_q` the arithmetic Frobenius). -/
def katoEulerProduct (E : WeierstrassCurve ℚ) (m : ℕ) (Som Som' : Finset ℕ) :
    MonoidAlgebra ℤ_[2] (ZMod m)ˣ :=
  ∏ q ∈ Som' \ Som, eulerFactor (katoP E q) (invNat ℤ_[2] q) (frobUnit m q)

/-- **Admissible data for Kato's retained classes** (Kato (8.1.2)–(8.1.3), as cited; UNREAD):
smoothing integers `c, d > 1` with `cd` prime to `6` and `c ≡ d ≡ 1 (mod N)`; an omitted support
`Som` of primes containing `prime(2mN)` and disjoint from `prime(cd)`; a Galois support `S`
containing the places over `2N`. -/
def KatoAdmissible (N : ℕ) (S : Set (HeightOneSpectrum (𝓞 ℚ))) (c d m : ℕ) (Som : Finset ℕ) :
    Prop :=
  1 < c ∧ 1 < d ∧ Nat.Coprime (c * d) 6 ∧ c ≡ 1 [MOD N] ∧ d ≡ 1 [MOD N] ∧
    (∀ p ∈ Som, p.Prime) ∧ (2 * m * N).primeFactors ⊆ Som ∧ Disjoint Som (c * d).primeFactors ∧
    PlacesOver S (2 * N)

/-- **Kato's retained classes and their norm relation, on genuine cohomology** (PRINT; App. E
steps 5–6; Kato, Astérisque 295, (8.1.3) p. 180, 8.2 pp. 180–181, 8.9 p. 185, 8.11 and Prop. 8.12
p. 186; page reading UNREAD). See the module docstring for the shape, and for the vacuity of the
bundle on its own (`KatoRetainedPrint.zero`). -/
structure KatoRetainedPrint (E : WeierstrassCurve ℚ) (N : ℕ) where
  /-- The exponent with `2^cE T ⊆ ι(L_f(1))`, fixed before every family. -/
  cE : ℕ
  /-- The classes `ι_* (_{c,d}z_m(f,1,1,ξ,Som))` at precision `2^i`, over `G_{ℚ(ζ_m),S}`; the
  arguments are `S, c, d, m, hS, Som, i` in this order. -/
  z : ∀ (S : Set (HeightOneSpectrum (𝓞 ℚ))), ℕ → ℕ → ∀ (m : ℕ) [NeZero m] (hS : PlacesOver S m),
    Finset ℕ → ∀ i : ℕ, subgroupH1 (cycSub hS) (Lev ℚ S E i)
  /-- The integral `j_*` condition: the classes lie in `KatoH1`. -/
  mem : ∀ (S : Set (HeightOneSpectrum (𝓞 ℚ))) (c d m : ℕ) [NeZero m] (hS : PlacesOver S m)
    (Som : Finset ℕ) (i : ℕ), KatoAdmissible N S c d m Som →
    z S c d m hS Som i ∈ KatoH1Lev E (cycSub hS) i
  /-- Compatibility with the reduction `E[2^{i+1}] → E[2^i]`. -/
  reduce : ∀ (S : Set (HeightOneSpectrum (𝓞 ℚ))) (c d m : ℕ) [NeZero m] (hS : PlacesOver S m)
    (Som : Finset ℕ) (i : ℕ), KatoAdmissible N S c d m Som →
    (reduceH1 (cycSub hS) i).hom (z S c d m hS Som (i + 1)) = z S c d m hS Som i
  /-- **Prop. 8.12**: for `m ∣ m'` and `Som ⊆ Som'`, the corestriction from `ℚ(ζ_{m'})` to
  `ℚ(ζ_m)` sends the class at `(m', Som')` to the Euler factors over `Som' \ Som` times the class
  at `(m, Som)`, for the same smoothing integers. -/
  norm : ∀ (S : Set (HeightOneSpectrum (𝓞 ℚ))) (c d m m' : ℕ) [NeZero m] [NeZero m']
    (hS : PlacesOver S m) (hS' : PlacesOver S m') (hm : m ∣ m') (Som Som' : Finset ℕ),
    Som ⊆ Som' → KatoAdmissible N S c d m Som → KatoAdmissible N S c d m' Som' →
    ∀ (i : ℕ) (R : RightTransversal ((cycSub hS').subgroupOf (cycSub hS))),
      (nestedCorH1 (ker_cycS_le hm _ _) (isOpen_cycSub hS') R).hom (z S c d m' hS' Som' i) =
        padicGroupAct hS E i (katoEulerProduct E m Som Som') (z S c d m hS Som i)

namespace KatoRetainedPrint

/-- **Vacuity of steps 5–6 alone**: the zero system is a `KatoRetainedPrint` (with any `cE`).
So no nonvanishing, size or anchoring statement may be derived from this bundle alone. -/
def zero (E : WeierstrassCurve ℚ) (N cE : ℕ) : KatoRetainedPrint E N where
  cE := cE
  z _ _ _ _ _ _ _ _ := 0
  mem _ _ _ _ _ _ _ _ _ := Submodule.zero_mem _
  reduce _ _ _ _ _ _ _ _ _ := map_zero _
  norm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    rw [map_zero, padicGroupAct_zero]

end KatoRetainedPrint

/-! ### The retained choice (K5) is admissible -/

section Retained

open ZInQ.Manuscript.RC.Even

/-- The odd part of `N`. -/
abbrev oddPartN (N : ℕ) : ℕ := N / 2 ^ N.factorization 2

theorem oddPartN_spec (N : ℕ) : 2 ^ N.factorization 2 * oddPartN N = N :=
  Nat.ordProj_mul_ordCompl_eq_self N 2

theorem oddPartN_pos {N : ℕ} (hN : N ≠ 0) : 0 < oddPartN N :=
  Nat.pos_of_ne_zero fun h => hN (by rw [← oddPartN_spec N, h, mul_zero])

/-- **The retained smoothing integer (K5)** `c = d_s = 1 + 2^e · 3 N_odd F`. -/
abbrev retainedSmoothing (e N F : ℕ) : ℕ := smoothing e (oddPartN N) F

/-- A prime dividing the retained smoothing integer does not divide `6NF` (for `e ≥ max(1, v₂N)`). -/
theorem coprime_retainedSmoothing {e N F : ℕ} (he : 1 ≤ e)
    : Nat.Coprime (retainedSmoothing e N F) (6 * N * F) := by
  have h := smoothing_coprime (e := e) (v := N.factorization 2) (Nodd := oddPartN N) (F := F) he
  rwa [oddPartN_spec N] at h

end Retained

end ZInQ.Manuscript.AppEK1
