import ZInQKernel.Contrib.OneProof.RC.Even.LamHalfLocalization

/-!
# Theorem 5.3, Lane RC11-even: the two commutative-algebra statements of `CharEvalHeightOne`

`CharEvalHeightOne.lean` states two facts about `A = Λ[1/2]`: `HeightOneDVR` (the
localizations of `A` at height-one primes are DVRs) and `KrullIntersection` (an element of every
height-one localization lies in `A`). This file proves `HeightOneDVR` outright and reduces
`KrullIntersection` to one general statement. The inputs are:

* `LambdaNormal`: `Λ = ℤ₂[[t]]` is integrally closed. This is PROVED (`lambdaNormal`) by Mathlib's
  instances: power series over a principal ideal domain form a unique factorization domain, and a
  unique factorization domain is integrally closed;
* `KrullNoetherianNormal`, for `KrullIntersection` only: a Noetherian normal domain is the
  intersection of its localizations at height-one primes, stated for every Noetherian normal
  domain. Stacks Project Lemma 10.157.6 (tag 031T) reads: "Let R be a Noetherian normal domain
  with fraction field K. Then … (2) R = ⋂_{height(𝔭) = 1} R_𝔭 …". Neukirch–Schmidt–Wingberg,
  *Cohomology of Number Fields*, 2nd ed., Ch. V §1, p. 268, states the same for commutative,
  noetherian and integrally closed domains, with a reference to Bourbaki, *Commutative Algebra*,
  Ch. VII §1 no. 6 Th. 4.

Proved here:

* `isNoetherianRing_lamHalf`: `A` is Noetherian, as a localization of `Λ`;
* `isIntegrallyClosed_lamHalf`: `A` is normal if `Λ` is;
* `heightOneDVR_of_normal`, `heightOneDVR`: `HeightOneDVR`, with no remaining input. `A_𝔭` is a
  one-dimensional Noetherian local normal domain, so it is a DVR by `IsDiscreteValuationRing.TFAE`;
* `tIdeal`, `tIdeal_height`: the prime `(t)` of `A` has height one;
* `krullIntersection_of_normal`, `krullIntersection_of_noetherianNormal`: `KrullIntersection` from
  `KrullNoetherianNormal` alone.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open PowerSeries IsLocalRing

attribute [local instance] Nat.fact_prime_two lamHalfAlgebra

theorem two_ne_zero_lam : (2 : PowerSeries ℤ_[2]) ≠ 0 := by
  intro h
  have h' := congrArg (PowerSeries.constantCoeff (R := ℤ_[2])) h
  rw [map_ofNat, map_zero] at h'
  exact two_ne_zero h'

/-- `A` is Noetherian (PROVED). -/
theorem isNoetherianRing_lamHalf : IsNoetherianRing lamHalf :=
  haveI := lamHalf_isLocalization
  IsLocalization.isNoetherianRing (Submonoid.powers (2 : PowerSeries ℤ_[2])) lamHalf
    inferInstance

/-- **`Λ = ℤ₂[[t]]` is integrally closed.** -/
def LambdaNormal : Prop := IsIntegrallyClosed (PowerSeries ℤ_[2])

/-- **`Λ = ℤ₂[[t]]` is integrally closed** (PROVED in Mathlib: `ℤ₂[[t]]` is a unique factorization
domain, power series over a principal ideal domain, and a unique factorization domain is integrally
closed). -/
theorem lambdaNormal : LambdaNormal :=
  show IsIntegrallyClosed (PowerSeries ℤ_[2]) from inferInstance

/-- `A` is integrally closed if `Λ` is (PROVED; `A` is a localization of `Λ`). -/
theorem isIntegrallyClosed_lamHalf (h : LambdaNormal) : IsIntegrallyClosed lamHalf := by
  have : IsIntegrallyClosed (PowerSeries ℤ_[2]) := h
  have := lamHalf_isLocalization
  exact isIntegrallyClosed_of_isLocalization (R := PowerSeries ℤ_[2]) lamHalf
    (Submonoid.powers (2 : PowerSeries ℤ_[2]))
    (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero_lam)

/-- **`HeightOneDVR` from the normality of `Λ`** (PROVED). -/
theorem heightOneDVR_of_normal (h : LambdaNormal) : HeightOneDVR := by
  intro 𝔭 _ h1
  have := isNoetherianRing_lamHalf
  have := isIntegrallyClosed_lamHalf h
  have : IsNoetherianRing (Localization.AtPrime 𝔭) :=
    IsLocalization.isNoetherianRing 𝔭.primeCompl (Localization.AtPrime 𝔭) inferInstance
  have : IsIntegrallyClosed (Localization.AtPrime 𝔭) :=
    isIntegrallyClosed_of_isLocalization (R := lamHalf) (Localization.AtPrime 𝔭) 𝔭.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors 𝔭)
  have hdim : ringKrullDim (Localization.AtPrime 𝔭) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭 (Localization.AtPrime 𝔭), h1]
    rfl
  have hmax : (maximalIdeal (Localization.AtPrime 𝔭)).height = 1 := by
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := Localization.AtPrime 𝔭)
    rw [hdim] at this
    exact_mod_cast this
  have hmax0 : maximalIdeal (Localization.AtPrime 𝔭) ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hmax
  have : (maximalIdeal (Localization.AtPrime 𝔭)).FiniteHeight :=
    ⟨Or.inr (by rw [hmax]; exact ENat.one_ne_top)⟩
  have key : ∀ P : Ideal (Localization.AtPrime 𝔭), P ≠ ⊥ → P.IsPrime →
      P = maximalIdeal (Localization.AtPrime 𝔭) := by
    intro P hP hPp
    by_contra hne
    have hlt : P < maximalIdeal (Localization.AtPrime 𝔭) :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hPp.ne_top) hne
    have hh := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
    rw [hmax] at hh
    exact hP (Ideal.height_eq_zero_iff_eq_bot.mp (Order.lt_one_iff.mp hh))
  have hnf : ¬ IsField (Localization.AtPrime 𝔭) := fun hf =>
    hmax0 (IsLocalRing.isField_iff_maximalIdeal_eq.mp hf)
  have hT := (IsDiscreteValuationRing.TFAE (Localization.AtPrime 𝔭) hnf).out 1 4
  exact hT.mpr ⟨inferInstance, ⟨maximalIdeal _, ⟨hmax0, inferInstance⟩,
    fun P hP => key P hP.1 hP.2⟩⟩

/-! ## The height-one prime `(t)` of `A` -/

/-- `(t) ⊆ A`: the kernel of the constant coefficient. -/
def tIdeal : Ideal lamHalf :=
  RingHom.ker ((PowerSeries.constantCoeff (R := ℚ_[2])).comp lamHalf.subtype)

scoped instance tIdeal_isPrime : tIdeal.IsPrime := RingHom.ker_isPrime _

theorem inLamHalf_X : InLamHalf (X : PowerSeries ℚ_[2]) :=
  ⟨0, fun n => by
    rw [pow_zero, one_mul, coeff_X]
    split_ifs <;> simp⟩

/-- `t ∈ A`. -/
def tLam : lamHalf := ⟨X, inLamHalf_X⟩

theorem tLam_mem : tLam ∈ tIdeal := by
  simp [tIdeal, tLam, RingHom.mem_ker]

/-- A shift of a member of `A` is a member of `A`. -/
theorem inLamHalf_of_coeff_shift {f g : PowerSeries ℚ_[2]} (hf : InLamHalf f) (k : ℕ)
    (hg : ∀ n, coeff n g = coeff (n + k) f) : InLamHalf g := by
  obtain ⟨e, he⟩ := hf
  exact ⟨e, fun n => by rw [hg n]; exact he _⟩

theorem tIdeal_le_of_tLam_mem {q : Ideal lamHalf} (h : tLam ∈ q) : tIdeal ≤ q := by
  intro g hg
  have hg0 : PowerSeries.constantCoeff (g : PowerSeries ℚ_[2]) = 0 := hg
  obtain ⟨g', hg'⟩ := PowerSeries.X_dvd_iff.mpr hg0
  have hg'm : InLamHalf g' := inLamHalf_of_coeff_shift g.2 1 (fun n => by
    rw [hg', PowerSeries.coeff_succ_X_mul])
  have : g = tLam * ⟨g', hg'm⟩ := Subtype.ext hg'
  rw [this]
  exact q.mul_mem_right _ h

/-- **`(t)` has height one** (PROVED). -/
theorem tIdeal_height : tIdeal.height = 1 := by
  have hne : tIdeal ≠ ⊥ := by
    intro h
    have : tLam ∈ (⊥ : Ideal lamHalf) := h ▸ tLam_mem
    have h0 : (X : PowerSeries ℚ_[2]) = 0 := congrArg Subtype.val ((Submodule.mem_bot _).mp this)
    exact PowerSeries.X_ne_zero h0
  refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr
    (fun h0 => hne (Ideal.height_eq_zero_iff_eq_bot.mp h0)))
  refine Ideal.height_le_iff.mpr (fun q hq hlt => ?_)
  have htq : tLam ∉ q := fun h => (not_le_of_gt hlt) (tIdeal_le_of_tLam_mem h)
  suffices hq0 : q = ⊥ by
    rw [hq0, Ideal.height_bot]
    exact zero_lt_one
  by_contra hq0
  obtain ⟨f, hfq, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
  have hf0' : (f : PowerSeries ℚ_[2]) ≠ 0 := fun h => hf0 (Subtype.ext h)
  set k := (f : PowerSeries ℚ_[2]).order.toNat
  have hgm : InLamHalf (divXPowOrder (f : PowerSeries ℚ_[2])) :=
    inLamHalf_of_coeff_shift f.2 k (fun n => coeff_divXPowOrder)
  set g : lamHalf := ⟨divXPowOrder (f : PowerSeries ℚ_[2]), hgm⟩
  have hfg : f = tLam ^ k * g := by
    apply Subtype.ext
    change (f : PowerSeries ℚ_[2]) = X ^ k * divXPowOrder (f : PowerSeries ℚ_[2])
    exact X_pow_order_mul_divXPowOrder.symm
  rw [hfg] at hfq
  rcases hq.mem_or_mem hfq with h | h
  · exact htq (hq.mem_of_pow_mem k h)
  · have hgt : g ∈ tIdeal := hlt.le h
    have : PowerSeries.constantCoeff (divXPowOrder (f : PowerSeries ℚ_[2])) = 0 := hgt
    exact hf0' (constantCoeff_divXPowOrder_eq_zero_iff.mp this)

/-! ## `KrullIntersection` from the printed statement -/

/-- **A Noetherian normal domain is the intersection of its height-one localizations** (literature
input). Stacks Project Lemma 10.157.6 (tag 031T) reads: "Let R be a Noetherian normal domain with
fraction field K. Then … (2) R = ⋂_{height(𝔭) = 1} R_𝔭 …". The same statement is in
Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. V §1, p. 268, citing
Bourbaki, *Commutative Algebra*, Ch. VII §1 no. 6 Th. 4. An element `x ∈ K` lies in `R_𝔭` when
`x s = a` for some `a ∈ R` and `s ∈ R ∖ 𝔭`. -/
def KrullNoetherianNormal : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (x : FractionRing R),
    (∀ (𝔭 : Ideal R) [𝔭.IsPrime], 𝔭.height = 1 →
      ∃ a s : R, s ∉ 𝔭 ∧ x * algebraMap R (FractionRing R) s = algebraMap R (FractionRing R) a) →
    ∃ r : R, algebraMap R (FractionRing R) r = x

/-- **`KrullIntersection` from `KrullNoetherianNormal` and the normality of `Λ`** (PROVED). -/
theorem krullIntersection_of_normal (hS : KrullNoetherianNormal) (h : LambdaNormal) :
    KrullIntersection := by
  intro u hu
  have := isNoetherianRing_lamHalf
  have := isIntegrallyClosed_lamHalf h
  obtain ⟨s₀, hs₀, ha₀⟩ := hu tIdeal tIdeal_height
  have hs₀0 : s₀ ≠ 0 := fun h0 => hs₀ (h0 ▸ tIdeal.zero_mem)
  set a₀ : lamHalf := ⟨(s₀ : PowerSeries ℚ_[2]) * u, ha₀⟩
  have hs₀nz : s₀ ∈ nonZeroDivisors lamHalf := mem_nonZeroDivisors_of_ne_zero hs₀0
  set x : FractionRing lamHalf := IsLocalization.mk' (FractionRing lamHalf) a₀ ⟨s₀, hs₀nz⟩
  have hx : x * algebraMap lamHalf (FractionRing lamHalf) s₀ =
      algebraMap lamHalf (FractionRing lamHalf) a₀ := IsLocalization.mk'_spec _ _ _
  have hs₀K : algebraMap lamHalf (FractionRing lamHalf) s₀ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs₀nz
  obtain ⟨r, hr⟩ := hS lamHalf x (fun 𝔭 _ h1 => by
    obtain ⟨s, hs, ha⟩ := hu 𝔭 h1
    refine ⟨⟨(s : PowerSeries ℚ_[2]) * u, ha⟩, s, hs, ?_⟩
    have hcomm : a₀ * s = s₀ * (⟨(s : PowerSeries ℚ_[2]) * u, ha⟩ : lamHalf) := by
      apply Subtype.ext
      change (s₀ : PowerSeries ℚ_[2]) * u * s = s₀ * (s * u)
      ring
    apply mul_right_cancel₀ hs₀K
    calc x * algebraMap lamHalf (FractionRing lamHalf) s *
          algebraMap lamHalf (FractionRing lamHalf) s₀
        = (x * algebraMap lamHalf (FractionRing lamHalf) s₀) *
            algebraMap lamHalf (FractionRing lamHalf) s := by ring
      _ = algebraMap lamHalf (FractionRing lamHalf) (a₀ * s) := by rw [hx, map_mul]
      _ = algebraMap lamHalf (FractionRing lamHalf) (s₀ * ⟨(s : PowerSeries ℚ_[2]) * u, ha⟩) := by
          rw [hcomm]
      _ = algebraMap lamHalf (FractionRing lamHalf) ⟨(s : PowerSeries ℚ_[2]) * u, ha⟩ *
            algebraMap lamHalf (FractionRing lamHalf) s₀ := by rw [map_mul, mul_comm])
  have hrs : r * s₀ = a₀ := by
    apply IsFractionRing.injective lamHalf (FractionRing lamHalf)
    rw [map_mul, hr, hx]
  have hps : (s₀ : PowerSeries ℚ_[2]) * (r : PowerSeries ℚ_[2]) = (s₀ : PowerSeries ℚ_[2]) * u := by
    have := congrArg Subtype.val hrs
    change (r : PowerSeries ℚ_[2]) * s₀ = s₀ * u at this
    rw [mul_comm] at this
    exact this
  have hs₀ps : (s₀ : PowerSeries ℚ_[2]) ≠ 0 := fun h0 => hs₀0 (Subtype.ext h0)
  rw [← mul_left_cancel₀ hs₀ps hps]
  exact r.2

/-- **`HeightOneDVR`** (PROVED). -/
theorem heightOneDVR : HeightOneDVR := heightOneDVR_of_normal lambdaNormal

/-- **`KrullIntersection` from the general statement for Noetherian normal domains** (PROVED). -/
theorem krullIntersection_of_noetherianNormal (hS : KrullNoetherianNormal) : KrullIntersection :=
  krullIntersection_of_normal hS lambdaNormal

end ZInQ.Manuscript.RC.Even
