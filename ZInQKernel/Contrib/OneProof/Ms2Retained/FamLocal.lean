import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FamilyStageChar
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate16Model

/-!
# The family coefficient ring `A_s[G]` is local with nilpotent maximal ideal

Manuscript `diophantine_zq.tex`: tex 2728–2729 ("For a fixed binary group `G`, use `A_i[G]` and
the universal quadratic character") and Lemma `ex:limits-inner-limit` (tex 4391–4451: finite free
models over a local coefficient ring with nilpotent maximal ideal need finite residual cohomology).

`FamRing s b = A_s[G]` is the group ring of the elementary abelian `2`-group `G = SignGroup b` over
the stage ring `A_s = StageRing s`, a local ring with nilpotent maximal ideal in which
`2^s = 0`. The kernel `J` of `A_s[G] → A_s → k` (augmentation, then residue) consists of nilpotent
elements: `x − ε(x)` is a sum of terms `a (g − 1)` with `(g − 1)² = −2 (g − 1)`, and `ε(x) ∈ 𝔪`.
Hence every element outside `J` is a unit, `A_s[G]` is local with maximal ideal `J`, and `J` is
nilpotent (it is finitely generated: `A_s[G]` is finite).

* `stageRing_two_pow` (PROVED): `2^s = 0` in `StageRing s`;
* `famAug`, `famRes` (definitions): the augmentation and the residue map `A_s[G] → k`;
* **`famRing_isLocalRing`** (PROVED, an instance at `s ≠ 0`): `IsLocalRing (FamRing s b)`;
* **`famRing_maximalIdeal_eq`** (PROVED): its maximal ideal is `ker famRes`;
* **`famRing_isNilpotent_maximalIdeal`** (PROVED): it is nilpotent.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Retained

open IsLocalRing
open ZInQ.Manuscript.RC.Wiring (StageRing stageRing_isNilpotent_maximalIdeal)
open ZInQ.Manuscript.RC.Determinant (SignGroup)
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing)

/-- **`2^s = 0` in the stage ring** `A_s = Λ / (2^s, X^s)`. Kind: PROVED. -/
theorem stageRing_two_pow (s : ℕ) : (2 : StageRing s) ^ s = 0 := by
  have h : (2 : ZInQ.Manuscript.RC.Limits.Lambda) ^ s ∈ ZInQ.Manuscript.RC.Limits.stageIdeal s :=
    Ideal.subset_span (Set.mem_insert _ _)
  have h2 := Ideal.Quotient.eq_zero_iff_mem.2 h
  rw [map_pow, map_ofNat] at h2
  exact h2

/-- Every sign is an involution. Kind: PROVED. -/
theorem signGroup_mul_self (b : ℕ) (g : SignGroup b) : g * g = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul, toAdd_one]
  funext i
  exact CharTwo.add_self_eq_zero (Multiplicative.toAdd g i)

/-- `2^s = 0` in `A_s[G]`. Kind: PROVED. -/
theorem famRing_two_pow (s b : ℕ) : (2 : FamRing s b) ^ s = 0 := by
  have h := congrArg (algebraMap (StageRing s) (FamRing s b)) (stageRing_two_pow s)
  rwa [map_pow, map_ofNat, map_zero] at h

/-- `(g − 1)^{n+1} = (−2)^n (g − 1)` in `A_s[G]`. Kind: PROVED. -/
theorem of_sub_one_pow (s b : ℕ) (g : SignGroup b) (n : ℕ) :
    (MonoidAlgebra.of (StageRing s) (SignGroup b) g - 1) ^ (n + 1) =
      (-2) ^ n * (MonoidAlgebra.of (StageRing s) (SignGroup b) g - 1) := by
  set w := MonoidAlgebra.of (StageRing s) (SignGroup b) g with hw
  have hww : w * w = 1 := by
    rw [hw, ← map_mul, signGroup_mul_self, map_one]
  induction n with
  | zero => rw [zero_add, pow_one, pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, mul_assoc, mul_assoc]
    congr 1
    linear_combination hww

/-- `g − 1` is nilpotent in `A_s[G]`. Kind: PROVED. -/
theorem isNilpotent_of_sub_one (s b : ℕ) (g : SignGroup b) :
    IsNilpotent (MonoidAlgebra.of (StageRing s) (SignGroup b) g - 1 : FamRing s b) :=
  ⟨s + 1, by rw [of_sub_one_pow, neg_pow, famRing_two_pow, mul_zero, zero_mul]⟩

/-- **The augmentation** `A_s[G] → A_s`, `g ↦ 1`. Kind: definition. -/
def famAug (s b : ℕ) : FamRing s b →ₐ[StageRing s] StageRing s :=
  MonoidAlgebra.lift (StageRing s) (StageRing s) (SignGroup b) 1

theorem famAug_single (s b : ℕ) (g : SignGroup b) (a : StageRing s) :
    famAug s b (MonoidAlgebra.single g a) = a := by
  rw [famAug, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]

/-- `x − ε(x)` is nilpotent for every `x ∈ A_s[G]`. Kind: PROVED. -/
theorem isNilpotent_sub_aug (s b : ℕ) (x : FamRing s b) :
    IsNilpotent (x - algebraMap (StageRing s) (FamRing s b) (famAug s b x)) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, sub_zero]; exact IsNilpotent.zero
  | add x y hx hy =>
    have e : x + y - algebraMap (StageRing s) (FamRing s b) (famAug s b (x + y)) =
        (x - algebraMap (StageRing s) (FamRing s b) (famAug s b x)) +
          (y - algebraMap (StageRing s) (FamRing s b) (famAug s b y)) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact (Commute.all (_ : FamRing s b) _).isNilpotent_add hx hy
  | single g a =>
    rw [famAug_single]
    have e : (MonoidAlgebra.single g a : FamRing s b) - algebraMap (StageRing s) (FamRing s b) a =
        algebraMap (StageRing s) (FamRing s b) a *
          (MonoidAlgebra.of (StageRing s) (SignGroup b) g - 1) := by
      rw [MonoidAlgebra.single_eq_algebraMap_mul_of]; ring
    rw [e]
    exact (Commute.all (_ : FamRing s b) _).isNilpotent_mul_left (isNilpotent_of_sub_one s b g)

variable (s b : ℕ) [NeZero s]

/-- **The residue map** `A_s[G] → k`, augmentation followed by the residue map of `A_s`.
Kind: definition. -/
def famRes : FamRing s b →+* ResidueField (StageRing s) :=
  (residue (StageRing s)).comp (famAug s b).toRingHom

theorem famRes_surjective : Function.Surjective (famRes s b) := by
  intro y
  obtain ⟨a, rfl⟩ := residue_surjective y
  refine ⟨algebraMap (StageRing s) (FamRing s b) a, ?_⟩
  change residue (StageRing s) (famAug s b (algebraMap (StageRing s) (FamRing s b) a)) = _
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- Every element of `ker famRes` is nilpotent. Kind: PROVED. -/
theorem isNilpotent_of_famRes_eq_zero {x : FamRing s b} (hx : famRes s b x = 0) :
    IsNilpotent x := by
  have hm : famAug s b x ∈ maximalIdeal (StageRing s) := (residue_eq_zero_iff _).1 hx
  obtain ⟨n, hn⟩ := stageRing_isNilpotent_maximalIdeal s
  have ha : IsNilpotent (famAug s b x) := by
    refine ⟨n, ?_⟩
    have h := Ideal.pow_mem_pow hm n
    rw [hn] at h
    exact (Submodule.mem_bot _).1 h
  have e : x = (x - algebraMap (StageRing s) (FamRing s b) (famAug s b x)) +
      algebraMap (StageRing s) (FamRing s b) (famAug s b x) := by ring
  rw [e]
  exact (Commute.all (_ : FamRing s b) _).isNilpotent_add (isNilpotent_sub_aug s b x) (ha.map _)

/-- **`A_s[G]` is a local ring** (tex 2728–2729): an element with nonzero residue is a unit
modulo the nilpotent kernel, an element with zero residue is nilpotent. Kind: PROVED. -/
theorem famRing_isLocalRing' : IsLocalRing (FamRing s b) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : famRes s b a = 0
  · exact Or.inr (isNilpotent_of_famRes_eq_zero s b ha).isUnit_one_sub
  · left
    obtain ⟨y, hy⟩ := famRes_surjective s b (famRes s b a)⁻¹
    have h0 : famRes s b (1 - a * y) = 0 := by
      rw [map_sub, map_one, map_mul, hy, mul_inv_cancel₀ ha, sub_self]
    have hu := (isNilpotent_of_famRes_eq_zero s b h0).isUnit_one_sub
    rw [sub_sub_cancel] at hu
    exact isUnit_of_mul_isUnit_left hu

/-- **`IsLocalRing (FamRing s b)`** at the positive stages. Kind: PROVED (an instance). -/
instance famRing_isLocalRing : IsLocalRing (FamRing s b) := famRing_isLocalRing' s b

/-- **The maximal ideal of `A_s[G]` is the kernel of the residue map.** Kind: PROVED. -/
theorem famRing_maximalIdeal_eq : maximalIdeal (FamRing s b) = RingHom.ker (famRes s b) :=
  (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ (famRes_surjective s b))).symm

/-- **The maximal ideal of `A_s[G]` is nilpotent** (tex 4391–4399). Kind: PROVED. -/
theorem famRing_isNilpotent_maximalIdeal : IsNilpotent (maximalIdeal (FamRing s b)) := by
  have hfg : (maximalIdeal (FamRing s b)).FG :=
    (isNoetherian_of_finite (FamRing s b) (FamRing s b)).noetherian _
  refine (Ideal.FG.isNilpotent_iff_le_nilradical hfg).2 fun x hx => ?_
  rw [famRing_maximalIdeal_eq, RingHom.mem_ker] at hx
  exact mem_nilradical.2 (isNilpotent_of_famRes_eq_zero s b hx)

end ZInQ.Contrib.OneProof.Ms2Retained
