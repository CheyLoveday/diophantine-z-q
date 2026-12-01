import ZInQKernel.Contrib.OneProof.RC.AddressGenuine.Chebotarev
import ZInQKernel.Contrib.G9.I4Layer
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Bridge A, part 1: valuation-subring Frobenius and inertia from maximal ideals of `ℤ̄`

The printed leaf `EvenDensity.Leaves.CarayolThmADeterminant` phrases Frobenius elements and
inertia groups through valuation subrings `v` of `ℚ̄` (`LiesOver v p`, `IsArithFrob σ v p`,
`v.inertiaSubgroup ℚ`), while the constituent model phrases them through maximal ideals `Q` of
`ℤ̄` (`IsFrobAt σ q`, `Q.inertia GalQ`). For a maximal ideal `Q` of `ℤ̄` above a prime `q` we build
the valuation subring `ℤ̄_Q = {a / s : a, s ∈ ℤ̄, s ∉ Q}` of `ℚ̄` and prove (all PROVED):

* `locRing_mem_or_inv_mem`: `ℤ̄_Q` is a valuation ring. Each element of `ℚ̄` lies in a number
  field `F`; the localization of `𝓞 F` at the prime `Q ∩ 𝓞 F` is a discrete valuation ring
  (Mathlib's `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`);
* `liesOver_valQ`: `ℤ̄_Q` lies over `q`;
* `isArithFrob_valQ`: an arithmetic Frobenius at `Q` is an arithmetic Frobenius at `ℤ̄_Q`;
* `mem_inertiaSubgroup_valQ`: the inertia group of `Q` lies in the inertia group of `ℤ̄_Q`;
* `exists_isArithFrob_of_isFrobAt`: every `σ` with `IsFrobAt σ q` is an arithmetic Frobenius at
  some valuation subring lying over `q`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA

open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith NumberField
open scoped Pointwise

/-! ## The number-field step: localizations at primes of rings of integers are valuation rings -/

theorem numberField_mem_or_inv_mem (F : Type) [Field F] [NumberField F] (P : Ideal (𝓞 F))
    [P.IsPrime] (hP : P ≠ ⊥) (y : F) :
    (∃ a s : 𝓞 F, s ∉ P ∧ y * s = a) ∨ (∃ a s : 𝓞 F, s ∉ P ∧ y⁻¹ * s = a) := by
  have hM : P.primeCompl ≤ nonZeroDivisors (𝓞 F) := by
    intro s hs; exact mem_nonZeroDivisors_of_ne_zero (fun h => hs (h ▸ P.zero_mem))
  let A := Localization.subalgebra.ofField F P.primeCompl hM
  have : IsLocalization.AtPrime A P :=
    Localization.subalgebra.isLocalization_ofField F P.primeCompl hM
  have : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F) hP A
  have key : ∀ z : F, IsLocalization.IsInteger A z → ∃ a s : 𝓞 F, s ∉ P ∧ z * s = a := by
    rintro z ⟨b, rfl⟩
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl b
    refine ⟨x, s, s.2, ?_⟩
    have h := IsLocalization.mk'_spec A x s
    have h2 := congrArg (algebraMap A F) h
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h2
    exact h2
  rcases ValuationRing.isInteger_or_isInteger A y with h | h
  · exact Or.inl (key _ h)
  · exact Or.inr (key _ h)

/-! ## The valuation subring `ℤ̄_Q` -/

variable (Q : Ideal Zbar) [hQ : Q.IsPrime]

/-- The elements `y` of `ℚ̄` with `y s ∈ ℤ̄` for some `s ∈ ℤ̄ ∖ Q`: the localization `ℤ̄_Q`. -/
def locSet : Set Qbar := {y | ∃ a s : Zbar, s ∉ Q ∧ y * (s : Qbar) = a}

/-- `ℤ̄_Q` as a subring of `ℚ̄`. -/
def locSubring : Subring Qbar where
  carrier := locSet Q
  mul_mem' := by
    rintro y z ⟨a, s, hs, ha⟩ ⟨b, t, ht, hb⟩
    refine ⟨a * b, s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← ha, ← hb]; ring
  one_mem' := ⟨1, 1, fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h), by simp⟩
  add_mem' := by
    rintro y z ⟨a, s, hs, ha⟩ ⟨b, t, ht, hb⟩
    refine ⟨a * t + b * s, s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← ha, ← hb]; ring
  zero_mem' := ⟨0, 1, fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h), by simp⟩
  neg_mem' := by
    rintro y ⟨a, s, hs, ha⟩
    exact ⟨-a, s, hs, by push_cast; rw [← ha]; ring⟩

/-- The ring of integers of a subfield of `ℚ̄` maps into `ℤ̄`. -/
def intMap (F : IntermediateField ℚ Qbar) : 𝓞 F →+* Zbar :=
  ((algebraMap F Qbar).comp (algebraMap (𝓞 F) F)).codRestrict
    (integralClosure ℤ Qbar).toSubring (fun x => by
      change IsIntegral ℤ (algebraMap F Qbar (x : F))
      exact (RingOfIntegers.isIntegral_coe x).algebraMap)

theorem coe_intMap (F : IntermediateField ℚ Qbar) (x : 𝓞 F) :
    ((intMap F x : Zbar) : Qbar) = ((x : F) : Qbar) := rfl

/-- **`ℤ̄_Q` is a valuation ring** (PROVED): every element of `ℚ̄` or its inverse lies in it, as
soon as `Q` contains a nonzero integer. -/
theorem locRing_mem_or_inv_mem {q : ℕ} (hq : q ≠ 0) (hqQ : ((q : ℤ) : Zbar) ∈ Q) (y : Qbar) :
    y ∈ locSet Q ∨ y⁻¹ ∈ locSet Q := by
  let F : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ {y}
  have hy : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hy
  have : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := this }
  let P : Ideal (𝓞 F) := Q.comap (intMap F)
  have : P.IsPrime := Ideal.comap_isPrime (intMap F) Q
  have hP : P ≠ ⊥ := by
    intro h
    have hmem : ((q : ℤ) : 𝓞 F) ∈ P := by
      change intMap F ((q : ℤ) : 𝓞 F) ∈ Q
      rw [map_intCast]; exact hqQ
    rw [h, Ideal.mem_bot] at hmem
    have : ((q : ℤ) : F) = 0 := by
      have := congrArg (fun z : 𝓞 F => (z : F)) hmem
      simpa using this
    exact hq (by exact_mod_cast this)
  let y' : F := ⟨y, IntermediateField.mem_adjoin_simple_self ℚ y⟩
  rcases numberField_mem_or_inv_mem F P hP y' with ⟨a, s, hs, h⟩ | ⟨a, s, hs, h⟩
  · refine Or.inl ⟨intMap F a, intMap F s, hs, ?_⟩
    rw [coe_intMap, coe_intMap, ← h]; rfl
  · refine Or.inr ⟨intMap F a, intMap F s, hs, ?_⟩
    rw [coe_intMap, coe_intMap, ← h]; push_cast; rfl

variable {q : ℕ}

/-- **The valuation subring `ℤ̄_Q`** of `ℚ̄` at a maximal ideal `Q` of `ℤ̄` above a prime `q`. -/
def valQ (hq : q.Prime) (hqQ : ((q : ℤ) : Zbar) ∈ Q) : ValuationSubring Qbar :=
  ValuationSubring.ofSubring (locSubring Q) (locRing_mem_or_inv_mem Q hq.ne_zero hqQ)

variable (hq : q.Prime) (hqQ : ((q : ℤ) : Zbar) ∈ Q)

theorem mem_valQ {y : Qbar} : y ∈ valQ Q hq hqQ ↔ y ∈ locSet Q := Iff.rfl

theorem coe_mem_valQ (z : Zbar) : (z : Qbar) ∈ valQ Q hq hqQ :=
  ⟨z, 1, fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h), by simp⟩

/-- The valuation of an element of `ℤ̄ ∖ Q` is one. -/
theorem valuation_eq_one_of_not_mem {s : Zbar} (hs : s ∉ Q) :
    (valQ Q hq hqQ).valuation (s : Qbar) = 1 := by
  have hs0 : (s : Qbar) ≠ 0 := by
    intro h
    exact hs (by rw [show s = 0 from Subtype.ext h]; exact Q.zero_mem)
  have h1 : (valQ Q hq hqQ).valuation (s : Qbar) ≤ 1 :=
    ((valQ Q hq hqQ).valuation_le_one_iff _).2 (coe_mem_valQ Q hq hqQ s)
  have h2 : (valQ Q hq hqQ).valuation (s : Qbar)⁻¹ ≤ 1 :=
    ((valQ Q hq hqQ).valuation_le_one_iff _).2
      ⟨1, s, hs, by rw [inv_mul_cancel₀ hs0]; simp⟩
  rw [map_inv₀] at h2
  have h3 : 1 ≤ (valQ Q hq hqQ).valuation (s : Qbar) := by
    have hne : (valQ Q hq hqQ).valuation (s : Qbar) ≠ 0 := by simpa using hs0
    exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h2
  exact le_antisymm h1 h3

/-- **Nonunits of `ℤ̄_Q` from `Q`** (PROVED): if `y s = a` with `s ∉ Q` and `a ∈ Q`, then `y` is a
nonunit of `ℤ̄_Q`. -/
theorem mem_nonunits_of {y : Qbar} {a s : Zbar} (hs : s ∉ Q) (ha : a ∈ Q)
    (h : y * (s : Qbar) = a) : y ∈ (valQ Q hq hqQ).nonunits := by
  rw [ValuationSubring.mem_nonunits_iff]
  have hy : (valQ Q hq hqQ).valuation y = (valQ Q hq hqQ).valuation (a : Qbar) := by
    rw [← h, map_mul, valuation_eq_one_of_not_mem Q hq hqQ hs, mul_one]
  rw [hy]
  by_contra hlt
  have h1 : (valQ Q hq hqQ).valuation (a : Qbar) = 1 :=
    le_antisymm (((valQ Q hq hqQ).valuation_le_one_iff _).2 (coe_mem_valQ Q hq hqQ a))
      (not_lt.1 hlt)
  have ha0 : (a : Qbar) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
  have hinv : (a : Qbar)⁻¹ ∈ valQ Q hq hqQ := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]
  obtain ⟨b, t, ht, hb⟩ := hinv
  apply ht
  have : t = b * a := by
    apply Subtype.ext
    push_cast
    rw [← hb, mul_comm _ (t : Qbar), mul_assoc, inv_mul_cancel₀ ha0, mul_one]
  rw [this]
  exact Q.mul_mem_left b ha

/-- **`ℤ̄_Q` lies over `q`** (PROVED). -/
theorem liesOver_valQ : ZInQ.Contrib.G9.PkgI4.LiesOver (valQ Q hq hqQ) q := by
  have := mem_nonunits_of Q hq hqQ (y := (q : Qbar)) (a := ((q : ℤ) : Zbar)) (s := 1)
    (fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h)) hqQ (by simp)
  exact this

/-! ## Galois elements preserving `ℤ̄ ∖ Q` -/

/-- A Galois element sending `ℤ̄ ∖ Q` into itself, as does its inverse, stabilizes `ℤ̄_Q`. -/
theorem mem_decomposition_of {σ : GalQ} (h1 : ∀ s : Zbar, s ∉ Q → σ • s ∉ Q)
    (h2 : ∀ s : Zbar, s ∉ Q → σ⁻¹ • s ∉ Q) :
    σ ∈ ValuationSubring.decompositionSubgroup ℚ (valQ Q hq hqQ) := by
  have key : ∀ τ : GalQ, (∀ s : Zbar, s ∉ Q → τ • s ∉ Q) →
      ∀ y ∈ valQ Q hq hqQ, τ • y ∈ valQ Q hq hqQ := by
    rintro τ hτ y ⟨a, s, hs, ha⟩
    refine ⟨τ • a, τ • s, hτ s hs, ?_⟩
    change τ y * τ (s : Qbar) = τ (a : Qbar)
    rw [← map_mul, ha]
  change σ • valQ Q hq hqQ = valQ Q hq hqQ
  ext y
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  constructor
  · intro hy
    have := key σ h1 _ hy
    rwa [smul_inv_smul] at this
  · exact key σ⁻¹ h2 y

/-! ## Frobenius elements -/

/-- **An arithmetic Frobenius at `Q` is an arithmetic Frobenius at `ℤ̄_Q`** (PROVED). -/
theorem isArithFrob_valQ {σ : GalQ} (hF : ∀ x : Zbar, σ • x - x ^ q ∈ Q) :
    ZInQ.Contrib.G9.PkgI4.IsArithFrob σ (valQ Q hq hqQ) q := by
  have hQσ : ∀ x : Zbar, x ∈ Q → σ • x ∈ Q := by
    intro x hx
    have := Q.add_mem (hF x) (Q.pow_mem_of_mem hx q hq.pos)
    rwa [sub_add_cancel] at this
  have h1 : ∀ s : Zbar, s ∉ Q → σ • s ∉ Q := by
    intro s hs h
    have := Q.sub_mem h (hF s)
    rw [sub_sub_cancel] at this
    exact hs (hQ.mem_of_pow_mem q this)
  have h2 : ∀ s : Zbar, s ∉ Q → σ⁻¹ • s ∉ Q := by
    intro s hs h
    have := hQσ _ h
    rw [smul_inv_smul] at this
    exact hs this
  refine ⟨mem_decomposition_of Q hq hqQ h1 h2, ?_⟩
  rintro y ⟨a, s, hs, ha⟩
  refine mem_nonunits_of Q hq hqQ (a := (σ • a) * s ^ q - a ^ q * (σ • s))
    (s := (σ • s) * s ^ q) (fun h => (hQ.mem_or_mem h).elim (h1 s hs)
      (fun h' => hs (hQ.mem_of_pow_mem q h'))) ?_ ?_
  · have : (σ • a) * s ^ q - a ^ q * (σ • s) =
        (σ • a - a ^ q) * s ^ q - a ^ q * (σ • s - s ^ q) := by ring
    rw [this]
    exact Q.sub_mem (Q.mul_mem_right _ (hF a)) (Q.mul_mem_left _ (hF s))
  · have hσa : ((σ • a : Zbar) : Qbar) = σ (a : Qbar) := rfl
    have hσs : ((σ • s : Zbar) : Qbar) = σ (s : Qbar) := rfl
    push_cast
    rw [hσa, hσs, ← ha, map_mul]
    ring

/-- **Every Frobenius element of the model is an arithmetic Frobenius at a valuation subring
lying over `q`** (PROVED). -/
theorem exists_isArithFrob_of_isFrobAt {σ : GalQ} (hq : q.Prime) (hσ : IsFrobAt σ q) :
    ∃ v : ValuationSubring Qbar, ZInQ.Contrib.G9.PkgI4.LiesOver v q ∧
      ZInQ.Contrib.G9.PkgI4.IsArithFrob σ v q := by
  obtain ⟨Q, hQm, hqQ, hF⟩ := hσ
  have : Q.IsPrime := hQm.isPrime
  refine ⟨valQ Q hq hqQ, liesOver_valQ Q hq hqQ, isArithFrob_valQ Q hq hqQ fun x => ?_⟩
  have hx := hF x
  rw [card_quot_under_of_isMaximal hQm hq hqQ] at hx
  exact hx

/-! ## Inertia -/

/-- **The inertia group of `Q` stabilizes `ℤ̄_Q`** (PROVED). -/
theorem mem_decomposition_of_mem_inertia {σ : GalQ} (hσ : σ ∈ Q.inertia GalQ) :
    σ ∈ ValuationSubring.decompositionSubgroup ℚ (valQ Q hq hqQ) := by
  have hI : ∀ τ ∈ Q.inertia GalQ, ∀ s : Zbar, s ∉ Q → τ • s ∉ Q := by
    intro τ hτ s hs h
    have := Q.sub_mem h (Ideal.mem_inertia.1 hτ s)
    rw [sub_sub_cancel] at this
    exact hs this
  exact mem_decomposition_of Q hq hqQ (hI σ hσ) (hI σ⁻¹ (inv_mem hσ))

/-- **The inertia group of `Q` lies in the inertia group of `ℤ̄_Q`** (PROVED): an element of
`Q.inertia GalQ` acts trivially on the residue field of `ℤ̄_Q`. -/
theorem mem_inertiaSubgroup_valQ {σ : GalQ} (hσ : σ ∈ Q.inertia GalQ) :
    (⟨σ, mem_decomposition_of_mem_inertia Q hq hqQ hσ⟩ :
      ValuationSubring.decompositionSubgroup ℚ (valQ Q hq hqQ)) ∈
      (valQ Q hq hqQ).inertiaSubgroup ℚ := by
  set D := ValuationSubring.decompositionSubgroup ℚ (valQ Q hq hqQ)
  set g : D := ⟨σ, mem_decomposition_of_mem_inertia Q hq hqQ hσ⟩
  have hI : ∀ x : Zbar, σ • x - x ∈ Q := Ideal.mem_inertia.1 hσ
  have hs1 : ∀ s : Zbar, s ∉ Q → σ • s ∉ Q := by
    intro s hs h
    have := Q.sub_mem h (hI s)
    rw [sub_sub_cancel] at this
    exact hs this
  change MulSemiringAction.toRingAut D (IsLocalRing.ResidueField (valQ Q hq hqQ)) g = 1
  ext r
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
  change g • IsLocalRing.residue (valQ Q hq hqQ) y = IsLocalRing.residue (valQ Q hq hqQ) y
  rw [← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hgy : ((g • y : valQ Q hq hqQ) : Qbar) = σ (y : Qbar) := rfl
  push_cast
  rw [hgy, ← ValuationSubring.mem_nonunits_iff]
  obtain ⟨a, s, hs, ha⟩ := y.2
  refine mem_nonunits_of Q hq hqQ (a := (σ • a) * s - a * (σ • s)) (s := (σ • s) * s)
    (fun h => (hQ.mem_or_mem h).elim (hs1 s hs) hs) ?_ ?_
  · have : (σ • a) * s - a * (σ • s) = (σ • a - a) * s - a * (σ • s - s) := by ring
    rw [this]
    exact Q.sub_mem (Q.mul_mem_right _ (hI a)) (Q.mul_mem_left _ (hI s))
  · have hσa : ((σ • a : Zbar) : Qbar) = σ (a : Qbar) := rfl
    have hσs : ((σ • s : Zbar) : Qbar) = σ (s : Qbar) := rfl
    push_cast
    rw [hσa, hσs, ← ha, map_mul]
    ring

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
