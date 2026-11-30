import ZInQKernel.Contrib.OneProof.KatoK16IwasawaPowerSeries
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLambdaRing
import ZInQKernel.Contrib.OneProof.RC.Even.CycProjection

/-!
# Kato's Iwasawa algebra `ℤ₂[Δ]⟦T⟧` as the limit of the full cyclotomic group rings

Let `G_n = (ℤ/2^{n+2})^× = Gal(ℚ(ζ_{2^{n+2}})/ℚ)` (`FullGroup n`) and `F_n = ℤ/2ⁿ[G_n]`
(`fullLevel n`), with the transitions `F_{n+1} → F_n` reducing the coefficients and the group
(`fullTransition n`, in the pattern of `cycTransition n`). The limit `fullIwasawaRing` is the ring
of compatible sequences `seqRingLim fullTransition`.

Main results.
* `fullGroupEquiv : Δ × Γ_n ≃* G_n`, `(d, a) ↦ (-1)^d 5^a`.
* `katoFullEquiv : KatoLam ≃+* fullIwasawaRing`, with `δ ↦ ([-1])_n` (`katoFullEquiv_C_deltaGen`)
  and `1 + T ↦ ([5])_n` (`katoFullEquiv_one_add_X`); it is `ℤ_[2]`-linear (`katoFullAlgEquiv`).
* `fullProj : fullIwasawaRing →+* cycIwasawaRing`, levelwise induced by the projection
  `cycProjHom n : G_n → G_n/{±1} ≅ ⟨5⟩ ≅ Γ_n`.
* `katoFull_agreement`: `fullProj ∘ katoFullEquiv = iwasawaEquiv ∘ katoAug`: the full tower
  isomorphism is compatible, through the augmentation `δ ↦ 1`, with the real-tower Iwasawa
  isomorphism `iwasawaEquiv`.

Method.
* `5^{2ⁿ} = 1` in `ℤ/2^{n+2}` (`five_pow_two_pow`), so `a ↦ 5^a` is a homomorphism
  `fullFiveHom n : Γ_n → G_n`. It is a section of `cycProjHom n` (`cycProj_unique`); every
  `u ∈ G_n` is `±5^{cycProj u}` (`cycProj_spec`), and `5^a ≠ -5^b` (`five_pow_ne_neg_five_pow`).
  With `ι_n : ℤ/2ⁿ[Γ_n] → F_n` the induced ring map, every `x ∈ F_n` is uniquely
  `ι_n y + [-1] ι_n z` (`fullSplit_surjective`, `fullSplit_eq_zero`).
* Level maps. `t_n = ι_n([γ_n] - 1) = [5] - 1` is nilpotent (`iwasawaT_pow_eq_zero`), so the
  evaluation `iwasawaEvalNil` at `t_n`, with coefficients `ℤ₂[Δ] → F_n`, `δ ↦ [-1]`, is a ring map
  `fullLevelMap n : ℤ₂[Δ]⟦T⟧ → F_n`, compatible with the transitions. On `ℤ₂⟦T⟧ ⊆ ℤ₂[Δ]⟦T⟧` it is
  `ι_n ∘ iwasawaLevelMap n`.
* Bijectivity. Every `f ∈ ℤ₂[Δ]⟦T⟧` is `a + δ b` with `a, b ∈ ℤ₂⟦T⟧`, and `f` maps to
  `(ι_n(φ_n a) + [-1] ι_n(φ_n b))_n`. The unique decomposition in each `F_n` reduces injectivity
  and surjectivity to those of `iwasawaEquiv`.
* Agreement. Levelwise, `cycProjHom n` sends `-1 ↦ 1` and `5 ↦ γ_n`, so both sides are
  evaluations at `[γ_n] - 1` with the same coefficient map `ℤ₂[Δ] → ℤ/2ⁿ[Γ_n]`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open IwasawaLimit K16Shapiro PowerSeries

/-! ## The groups `G_n = (ℤ/2^{n+2})^×` -/

/-- `G_n = (ℤ/2^{n+2})^× = Gal(ℚ(ζ_{2^{n+2}})/ℚ)`. -/
abbrev FullGroup (n : ℕ) : Type := (ZMod (2 ^ (n + 2)))ˣ

theorem full_dvd (n : ℕ) : 2 ^ (n + 2) ∣ 2 ^ (n + 1 + 2) := pow_dvd_pow 2 (by omega)

/-- The reduction `G_{n+1} →* G_n`. -/
def fullGroupReduction (n : ℕ) : FullGroup (n + 1) →* FullGroup n :=
  Units.map (ZMod.castHom (full_dvd n) (ZMod (2 ^ (n + 2)))).toMonoidHom

theorem coe_fullGroupReduction (n : ℕ) (u : FullGroup (n + 1)) :
    ((fullGroupReduction n u : FullGroup n) : ZMod (2 ^ (n + 2))) =
      ZMod.castHom (full_dvd n) (ZMod (2 ^ (n + 2))) (u : ZMod (2 ^ (n + 1 + 2))) :=
  rfl

/-- The unit `5 ∈ G_n`. -/
def fullFive (n : ℕ) : FullGroup n :=
  ZMod.unitOfCoprime 5 (Nat.Coprime.pow_right _ (by norm_num))

theorem coe_fullFive (n : ℕ) : ((fullFive n : FullGroup n) : ZMod (2 ^ (n + 2))) = 5 := by
  rw [fullFive, ZMod.coe_unitOfCoprime]
  norm_num

theorem fullFive_pow_two_pow (n : ℕ) : fullFive n ^ (2 ^ n) = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, coe_fullFive, Units.val_one]
  exact five_pow_two_pow n

/-- `Γ_n → G_n`, `a ↦ 5^a`. -/
def fullFiveHom (n : ℕ) : CycGroup n →* FullGroup n where
  toFun a := fullFive n ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul]
    rw [ZMod.val_add, ← pow_eq_pow_mod _ (fullFive_pow_two_pow n), pow_add]

theorem fullFiveHom_apply (n : ℕ) (a : CycGroup n) :
    fullFiveHom n a = fullFive n ^ (Multiplicative.toAdd a).val :=
  rfl

theorem coe_fullFiveHom (n : ℕ) (a : CycGroup n) :
    ((fullFiveHom n a : FullGroup n) : ZMod (2 ^ (n + 2))) = 5 ^ (Multiplicative.toAdd a).val := by
  rw [fullFiveHom_apply, Units.val_pow_eq_pow_val, coe_fullFive]

/-- `cycProj (5^a) = a`: `fullFiveHom` is a section of the projection. -/
theorem cycProjHom_fullFiveHom (n : ℕ) (a : CycGroup n) : cycProjHom n (fullFiveHom n a) = a := by
  rw [cycProjHom_apply]
  symm
  apply cycProj_unique (ε := 1) (Or.inl rfl)
  rw [Int.cast_one, one_mul, coe_fullFiveHom]

theorem fullFiveHom_injective (n : ℕ) : Function.Injective (fullFiveHom n) :=
  Function.LeftInverse.injective (cycProjHom_fullFiveHom n)

theorem fullFiveHom_cycGenerator (n : ℕ) : fullFiveHom n (cycGenerator n) = fullFive n := by
  rw [fullFiveHom_apply, cycGenerator, toAdd_ofAdd, ZMod.val_one_eq_one_mod,
    ← pow_eq_pow_mod _ (fullFive_pow_two_pow n), pow_one]

theorem cycProjHom_fullFive (n : ℕ) : cycProjHom n (fullFive n) = cycGenerator n := by
  rw [← fullFiveHom_cycGenerator, cycProjHom_fullFiveHom]

/-- `5^a ≠ -5^b` in `G_n`. -/
theorem fullFiveHom_ne_neg (n : ℕ) (a b : CycGroup n) : fullFiveHom n a ≠ -fullFiveHom n b := by
  intro h
  have h' := congrArg (fun v : FullGroup n => (v : ZMod (2 ^ (n + 2)))) h
  simp only [Units.val_neg, coe_fullFiveHom] at h'
  exact five_pow_ne_neg_five_pow n _ _ h'

/-- Every `u ∈ G_n` is `5^{cycProj u}` or `-5^{cycProj u}`. -/
theorem fullGroup_cases (n : ℕ) (u : FullGroup n) :
    u = fullFiveHom n (cycProjHom n u) ∨ u = -fullFiveHom n (cycProjHom n u) := by
  obtain ⟨ε, hε, h⟩ := cycProj_spec n u
  have hv : ((fullFiveHom n (cycProjHom n u) : FullGroup n) : ZMod (2 ^ (n + 2))) =
      (ε : ZMod (2 ^ (n + 2))) * u := by
    rw [coe_fullFiveHom, cycProjHom_apply, h]
  rcases hε with rfl | rfl
  · left
    apply Units.ext
    rw [hv, Int.cast_one, one_mul]
  · right
    apply Units.ext
    rw [Units.val_neg, hv, Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg]

/-- `cycProj (-1) = 1`. -/
theorem cycProjHom_neg_one (n : ℕ) : cycProjHom n (-1) = 1 := by
  rw [cycProjHom_apply]
  symm
  apply cycProj_unique (ε := -1) (Or.inr rfl)
  simp

/-- `Δ → G_n`, `δ ↦ -1`. -/
def fullDeltaHom (n : ℕ) : KatoDelta →* FullGroup n where
  toFun d := (-1) ^ (Multiplicative.toAdd d).val
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul]
    rw [ZMod.val_add, ← pow_eq_pow_mod _ (neg_one_sq : (-1 : FullGroup n) ^ 2 = 1), pow_add]

theorem fullDeltaHom_apply (n : ℕ) (d : KatoDelta) :
    fullDeltaHom n d = (-1) ^ (Multiplicative.toAdd d).val :=
  rfl

theorem fullDeltaHom_deltaGen (n : ℕ) : fullDeltaHom n deltaGen = -1 := by
  rw [fullDeltaHom_apply, show (Multiplicative.toAdd deltaGen).val = 1 from rfl, pow_one]

theorem cycProjHom_fullDeltaHom (n : ℕ) (d : KatoDelta) : cycProjHom n (fullDeltaHom n d) = 1 := by
  rw [fullDeltaHom_apply, map_pow, cycProjHom_neg_one, one_pow]

theorem fullDelta_cases (g : KatoDelta) : g = 1 ∨ g = deltaGen := by
  rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (Multiplicative.toAdd g) with h | h
  · exact Or.inl (Multiplicative.toAdd.injective (h.trans toAdd_one.symm))
  · exact Or.inr (Multiplicative.toAdd.injective h)

theorem fullOne_ne_neg_one (n : ℕ) : (1 : FullGroup n) ≠ -1 := by
  have h := fullFiveHom_ne_neg n 1 1
  rwa [map_one] at h

/-- `Δ × Γ_n → G_n`, `(d, a) ↦ (-1)^d 5^a`. -/
def fullGroupHom (n : ℕ) : KatoDelta × CycGroup n →* FullGroup n :=
  (fullDeltaHom n).coprod (fullFiveHom n)

theorem fullGroupHom_apply (n : ℕ) (d : KatoDelta) (a : CycGroup n) :
    fullGroupHom n (d, a) = fullDeltaHom n d * fullFiveHom n a :=
  rfl

theorem fullGroupHom_injective (n : ℕ) : Function.Injective (fullGroupHom n) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨d, a⟩ h
  rw [fullGroupHom_apply] at h
  have ha : a = 1 := by
    have h' := congrArg (cycProjHom n) h
    rwa [map_mul, cycProjHom_fullDeltaHom, cycProjHom_fullFiveHom, one_mul, map_one] at h'
  subst ha
  rw [map_one, mul_one] at h
  rcases fullDelta_cases d with rfl | rfl
  · rfl
  · rw [fullDeltaHom_deltaGen] at h
    exact absurd h.symm (fullOne_ne_neg_one n)

theorem fullGroupHom_surjective (n : ℕ) : Function.Surjective (fullGroupHom n) := by
  intro u
  rcases fullGroup_cases n u with hu | hu
  · refine ⟨(1, cycProjHom n u), ?_⟩
    rw [fullGroupHom_apply, map_one, one_mul, ← hu]
  · refine ⟨(deltaGen, cycProjHom n u), ?_⟩
    rw [fullGroupHom_apply, fullDeltaHom_deltaGen, neg_one_mul, ← hu]

/-- **`G_n ≅ Δ × Γ_n`**: `(ℤ/2^{n+2})^× = {±1} × ⟨5⟩`. -/
def fullGroupEquiv (n : ℕ) : KatoDelta × CycGroup n ≃* FullGroup n :=
  MulEquiv.ofBijective (fullGroupHom n) ⟨fullGroupHom_injective n, fullGroupHom_surjective n⟩

theorem fullGroupEquiv_apply (n : ℕ) (d : KatoDelta) (a : CycGroup n) :
    fullGroupEquiv n (d, a) = fullDeltaHom n d * fullFiveHom n a :=
  rfl

theorem cycProjHom_fullGroupEquiv (n : ℕ) (d : KatoDelta) (a : CycGroup n) :
    cycProjHom n (fullGroupEquiv n (d, a)) = a := by
  rw [fullGroupEquiv_apply, map_mul, cycProjHom_fullDeltaHom, cycProjHom_fullFiveHom, one_mul]

/-! ## Compatibility of the group maps with the reductions -/

theorem fullGroupReduction_neg_one (n : ℕ) : fullGroupReduction n (-1) = -1 := by
  apply Units.ext
  rw [coe_fullGroupReduction, Units.val_neg, Units.val_one, Units.val_neg, Units.val_one, map_neg,
    map_one]

theorem fullGroupReduction_fullDeltaHom (n : ℕ) (d : KatoDelta) :
    fullGroupReduction n (fullDeltaHom (n + 1) d) = fullDeltaHom n d := by
  rw [fullDeltaHom_apply, fullDeltaHom_apply, map_pow, fullGroupReduction_neg_one]

theorem fullGroupReduction_fullFive (n : ℕ) : fullGroupReduction n (fullFive (n + 1)) = fullFive n := by
  apply Units.ext
  rw [coe_fullGroupReduction, coe_fullFive, coe_fullFive, map_ofNat]

theorem toAdd_cycGroupReduction (n : ℕ) (a : CycGroup (n + 1)) :
    Multiplicative.toAdd (cycGroupReduction n a) = cycCoeffReduction n (Multiplicative.toAdd a) :=
  rfl

theorem val_cycCoeffReduction (n : ℕ) (x : ZMod (2 ^ (n + 1))) :
    (cycCoeffReduction n x).val = x.val % 2 ^ n := by
  rw [cycCoeffReduction, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

theorem fullGroupReduction_fullFiveHom (n : ℕ) (a : CycGroup (n + 1)) :
    fullGroupReduction n (fullFiveHom (n + 1) a) = fullFiveHom n (cycGroupReduction n a) := by
  apply Units.ext
  rw [coe_fullGroupReduction, coe_fullFiveHom, coe_fullFiveHom, map_pow, map_ofNat,
    toAdd_cycGroupReduction, val_cycCoeffReduction, five_pow_mod]

/-- **The projection commutes with the reductions**: `cycProj (u mod 2^{n+2})` is
`cycProj u mod 2ⁿ`. -/
theorem cycGroupReduction_cycProjHom (n : ℕ) (u : FullGroup (n + 1)) :
    cycGroupReduction n (cycProjHom (n + 1) u) = cycProjHom n (fullGroupReduction n u) := by
  obtain ⟨ε, hε, h⟩ := cycProj_spec (n + 1) u
  have h' := congrArg (ZMod.castHom (full_dvd n) (ZMod (2 ^ (n + 2)))) h
  rw [map_pow, map_mul, map_intCast, map_ofNat] at h'
  rw [cycProjHom_apply, cycProjHom_apply]
  apply cycProj_unique hε
  rw [toAdd_cycGroupReduction, val_cycCoeffReduction, five_pow_mod, h', coe_fullGroupReduction]

/-! ## The levels `F_n = ℤ/2ⁿ[G_n]` and the limit -/

/-- The level `n` ring `ℤ/2ⁿ[G_n]`. -/
abbrev fullLevel (n : ℕ) : Type := MonoidAlgebra (ZMod (2 ^ n)) (FullGroup n)

/-- The transition `ℤ/2ⁿ⁺¹[G_{n+1}] →+* ℤ/2ⁿ[G_n]`: reduce the coefficients, then the group. -/
def fullTransition (n : ℕ) : fullLevel (n + 1) →+* fullLevel n :=
  (MonoidAlgebra.mapDomainRingHom (ZMod (2 ^ n)) (fullGroupReduction n)).comp
    (MonoidAlgebra.mapRingHom (FullGroup (n + 1)) (cycCoeffReduction n))

/-- **The full Iwasawa ring** `lim_n ℤ/2ⁿ[(ℤ/2^{n+2})^×]`. -/
abbrev fullIwasawaRing : Type := seqRingLim fullTransition

theorem fullTransition_single (n : ℕ) (u : FullGroup (n + 1)) (r : ZMod (2 ^ (n + 1))) :
    fullTransition n (MonoidAlgebra.single u r) =
      MonoidAlgebra.single (fullGroupReduction n u) (cycCoeffReduction n r) := by
  rw [fullTransition, RingHom.comp_apply, MonoidAlgebra.mapRingHom_single,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

theorem fullTransition_of (n : ℕ) (u : FullGroup (n + 1)) :
    fullTransition n (MonoidAlgebra.of (ZMod (2 ^ (n + 1))) (FullGroup (n + 1)) u) =
      MonoidAlgebra.of (ZMod (2 ^ n)) (FullGroup n) (fullGroupReduction n u) := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, fullTransition_single, map_one]

/-- The compatible family `([-1])_n`, the image of `δ`. -/
def fullSign : fullIwasawaRing :=
  ⟨fun n => MonoidAlgebra.of (ZMod (2 ^ n)) (FullGroup n) (-1), fun n => by
    simp only [fullTransition_of, fullGroupReduction_neg_one]⟩

/-- The compatible family `([5])_n`, the image of `1 + T`. -/
def fullFiveLim : fullIwasawaRing :=
  ⟨fun n => MonoidAlgebra.of (ZMod (2 ^ n)) (FullGroup n) (fullFive n), fun n => by
    simp only [fullTransition_of, fullGroupReduction_fullFive]⟩

theorem fullSign_apply (n : ℕ) :
    ((fullSign : fullIwasawaRing) : ∀ n, fullLevel n) n =
      MonoidAlgebra.of (ZMod (2 ^ n)) (FullGroup n) (-1) :=
  rfl

theorem fullFiveLim_apply (n : ℕ) :
    ((fullFiveLim : fullIwasawaRing) : ∀ n, fullLevel n) n =
      MonoidAlgebra.of (ZMod (2 ^ n)) (FullGroup n) (fullFive n) :=
  rfl

/-! ## The embedding `ι_n : ℤ/2ⁿ[Γ_n] → F_n` and the projection `F_n → ℤ/2ⁿ[Γ_n]` -/

/-- `ι_n : ℤ/2ⁿ[Γ_n] →+* ℤ/2ⁿ[G_n]`, induced by `a ↦ 5^a`. -/
def fullIncl (n : ℕ) : cycLevel n →+* fullLevel n :=
  MonoidAlgebra.mapDomainRingHom (ZMod (2 ^ n)) (fullFiveHom n)

theorem fullIncl_single (n : ℕ) (a : CycGroup n) (r : ZMod (2 ^ n)) :
    fullIncl n (MonoidAlgebra.single a r) = MonoidAlgebra.single (fullFiveHom n a) r := by
  rw [fullIncl, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

/-- The levelwise projection `ℤ/2ⁿ[G_n] →+* ℤ/2ⁿ[Γ_n]`, induced by `cycProjHom n`. -/
def fullProjLevel (n : ℕ) : fullLevel n →+* cycLevel n :=
  MonoidAlgebra.mapDomainRingHom (ZMod (2 ^ n)) (cycProjHom n)

theorem fullProjLevel_single (n : ℕ) (u : FullGroup n) (r : ZMod (2 ^ n)) :
    fullProjLevel n (MonoidAlgebra.single u r) = MonoidAlgebra.single (cycProjHom n u) r := by
  rw [fullProjLevel, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

theorem fullProjLevel_comp_fullIncl (n : ℕ) :
    (fullProjLevel n).comp (fullIncl n) = RingHom.id (cycLevel n) := by
  rw [fullProjLevel, fullIncl, ← MonoidAlgebra.mapDomainRingHom_comp]
  have h : (cycProjHom n).comp (fullFiveHom n) = MonoidHom.id (CycGroup n) :=
    MonoidHom.ext (cycProjHom_fullFiveHom n)
  rw [h, MonoidAlgebra.mapDomainRingHom_id]

theorem fullTransition_comp_fullIncl (n : ℕ) :
    (fullTransition n).comp (fullIncl (n + 1)) = (fullIncl n).comp (cycTransition n) := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, fullIncl_single, fullTransition_single, cycTransition,
      MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, map_one]
  · intro a
    simp only [RingHom.comp_apply, fullIncl_single, fullTransition_single, cycTransition,
      MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, map_one, fullGroupReduction_fullFiveHom]

theorem cycTransition_comp_fullProjLevel (n : ℕ) :
    (cycTransition n).comp (fullProjLevel (n + 1)) = (fullProjLevel n).comp (fullTransition n) := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, fullProjLevel_single, fullTransition_single, cycTransition,
      MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, map_one]
  · intro u
    simp only [RingHom.comp_apply, fullProjLevel_single, fullTransition_single, cycTransition,
      MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, map_one, cycGroupReduction_cycProjHom]

/-- **The projection** `lim_n ℤ/2ⁿ[G_n] →+* lim_n ℤ/2ⁿ[Γ_n]`. -/
def fullProj : fullIwasawaRing →+* cycIwasawaRing :=
  (RingHom.pi fun n => (fullProjLevel n).comp (seqRingLimProj fullTransition n)).codRestrict
    (seqRingLim cycTransition) fun x n => by
      show cycTransition n (fullProjLevel (n + 1) ((x : ∀ n, fullLevel n) (n + 1))) =
        fullProjLevel n ((x : ∀ n, fullLevel n) n)
      rw [← RingHom.comp_apply, cycTransition_comp_fullProjLevel, RingHom.comp_apply, x.2 n]

theorem fullProj_apply_coe (x : fullIwasawaRing) (n : ℕ) :
    ((fullProj x : cycIwasawaRing) : ∀ n, cycLevel n) n =
      fullProjLevel n ((x : ∀ n, fullLevel n) n) :=
  rfl

/-! ## The unique decomposition `F_n = ι_n(ℤ/2ⁿ[Γ_n]) ⊕ [-1] ι_n(ℤ/2ⁿ[Γ_n])` -/

theorem fullIncl_coeff_five (n : ℕ) (y : cycLevel n) (a : CycGroup n) :
    (fullIncl n y).coeff (fullFiveHom n a) = y.coeff a := by
  rw [fullIncl, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_apply_of_injective (fullFiveHom_injective n)]

theorem fullIncl_coeff_neg_five (n : ℕ) (y : cycLevel n) (a : CycGroup n) :
    (fullIncl n y).coeff (-fullFiveHom n a) = 0 := by
  rw [fullIncl, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_of_notMem_range]
  rintro ⟨b, hb⟩
  exact fullFiveHom_ne_neg n b a hb

theorem coeff_single_neg_one_mul (n : ℕ) (w : fullLevel n) (u : FullGroup n) :
    (MonoidAlgebra.single (-1 : FullGroup n) (1 : ZMod (2 ^ n)) * w).coeff u = w.coeff (-u) := by
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul,
    inv_eq_of_mul_eq_one_right (a := (-1 : FullGroup n)) (b := -1) (by rw [neg_one_mul, neg_neg]),
    neg_one_mul]

/-- **Uniqueness of the decomposition.** -/
theorem fullSplit_eq_zero {n : ℕ} {y z : cycLevel n}
    (h : fullIncl n y + MonoidAlgebra.single (-1) 1 * fullIncl n z = 0) : y = 0 ∧ z = 0 := by
  have hc : ∀ u : FullGroup n, (fullIncl n y).coeff u + (fullIncl n z).coeff (-u) = 0 := by
    intro u
    have := congrArg (fun w : fullLevel n => w.coeff u) h
    simpa only [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_single_neg_one_mul,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply] using this
  constructor
  · ext a
    have := hc (fullFiveHom n a)
    rwa [fullIncl_coeff_five, fullIncl_coeff_neg_five, add_zero] at this
  · ext a
    have := hc (-fullFiveHom n a)
    rwa [fullIncl_coeff_neg_five, neg_neg, fullIncl_coeff_five, zero_add] at this

/-- **Existence of the decomposition.** -/
theorem fullSplit_surjective (n : ℕ) (x : fullLevel n) :
    ∃ y z : cycLevel n, fullIncl n y + MonoidAlgebra.single (-1) 1 * fullIncl n z = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by rw [map_zero, mul_zero, add_zero]⟩
  | add x x' hx hx' =>
    obtain ⟨y, z, rfl⟩ := hx
    obtain ⟨y', z', rfl⟩ := hx'
    exact ⟨y + y', z + z', by rw [map_add, map_add, mul_add]; abel⟩
  | single u r =>
    rcases fullGroup_cases n u with hu | hu
    · refine ⟨MonoidAlgebra.single (cycProjHom n u) r, 0, ?_⟩
      rw [map_zero, mul_zero, add_zero, fullIncl_single, ← hu]
    · refine ⟨0, MonoidAlgebra.single (cycProjHom n u) r, ?_⟩
      rw [map_zero, zero_add, fullIncl_single, MonoidAlgebra.single_mul_single, one_mul,
        neg_one_mul, ← hu]

theorem fullTransition_single_neg_one (n : ℕ) :
    fullTransition n (MonoidAlgebra.single (-1) 1) = MonoidAlgebra.single (-1) 1 := by
  rw [fullTransition_single, fullGroupReduction_neg_one, map_one]

theorem fullTransition_split (n : ℕ) (y z : cycLevel (n + 1)) :
    fullTransition n (fullIncl (n + 1) y + MonoidAlgebra.single (-1) 1 * fullIncl (n + 1) z) =
      fullIncl n (cycTransition n y) + MonoidAlgebra.single (-1) 1 * fullIncl n (cycTransition n z) := by
  rw [map_add, map_mul, fullTransition_single_neg_one, ← RingHom.comp_apply (fullTransition n),
    ← RingHom.comp_apply (fullTransition n), fullTransition_comp_fullIncl, RingHom.comp_apply,
    RingHom.comp_apply]

/-! ## Evaluation at a nilpotent element: functoriality -/

section EvalNil

variable {R R' S S' : Type*} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']

theorem fullEvalNil_hom (c : R →+* S) {t : S} {N : ℕ} (ht : t ^ N = 0) (ψ : S →+* S')
    (f : PowerSeries R) :
    ψ (iwasawaEvalNil c t N ht f) =
      iwasawaEvalNil (ψ.comp c) (ψ t) N (by rw [← map_pow, ht, map_zero]) f := by
  rw [iwasawaEvalNil_apply, iwasawaEvalNil_apply, iwasawaTruncEval, iwasawaTruncEval,
    Polynomial.hom_eval₂]

theorem fullEvalNil_map (g : R' →+* R) (c : R →+* S) {t : S} {N : ℕ} (ht : t ^ N = 0)
    (f : PowerSeries R') :
    iwasawaEvalNil c t N ht (PowerSeries.map g f) = iwasawaEvalNil (c.comp g) t N ht f := by
  rw [iwasawaEvalNil_apply, iwasawaEvalNil_apply, iwasawaTruncEval, iwasawaTruncEval,
    PowerSeries.trunc_map, Polynomial.eval₂_map]

theorem fullEvalNil_congr {c c' : R →+* S} {t t' : S} {N N' : ℕ} (ht : t ^ N = 0)
    (ht' : t' ^ N' = 0) (hc : c = c') (htt : t = t') (f : PowerSeries R) :
    iwasawaEvalNil c t N ht f = iwasawaEvalNil c' t' N' ht' f := by
  subst hc htt
  rw [iwasawaEvalNil_eq c ht (Nat.le_add_right N N') f,
    iwasawaEvalNil_eq c ht' (Nat.le_add_left N' N) f]

end EvalNil

/-! ## The level maps `ℤ₂[Δ]⟦T⟧ → F_n` -/

/-- The coefficient map `ℤ₂[Δ] →+* ℤ/2ⁿ[G_n]`: reduce mod `2ⁿ`, and `δ ↦ [-1]`. -/
def fullCoeffMap (n : ℕ) : KatoGroupRing →+* fullLevel n :=
  (MonoidAlgebra.mapDomainRingHom (ZMod (2 ^ n)) (fullDeltaHom n)).comp
    (MonoidAlgebra.mapRingHom KatoDelta (PadicInt.toZModPow n))

theorem fullCoeffMap_single (n : ℕ) (d : KatoDelta) (r : ℤ_[2]) :
    fullCoeffMap n (MonoidAlgebra.single d r) =
      MonoidAlgebra.single (fullDeltaHom n d) (PadicInt.toZModPow n r) := by
  rw [fullCoeffMap, RingHom.comp_apply, MonoidAlgebra.mapRingHom_single,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

theorem fullCoeffMap_deltaGen (n : ℕ) :
    fullCoeffMap n (MonoidAlgebra.single deltaGen 1) = MonoidAlgebra.single (-1) 1 := by
  rw [fullCoeffMap_single, fullDeltaHom_deltaGen, map_one]

theorem algebraMap_katoGroupRing (r : ℤ_[2]) :
    algebraMap ℤ_[2] KatoGroupRing r = MonoidAlgebra.single 1 r := by
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]

theorem fullCoeffMap_comp_algebraMap (n : ℕ) :
    (fullCoeffMap n).comp (algebraMap ℤ_[2] KatoGroupRing) = (fullIncl n).comp (iwasawaCoeffMap n) := by
  ext r
  rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_katoGroupRing, fullCoeffMap_single,
    iwasawaCoeffMap_apply, fullIncl_single, map_one, map_one]

theorem fullTransition_comp_fullCoeffMap (n : ℕ) :
    (fullTransition n).comp (fullCoeffMap (n + 1)) = fullCoeffMap n := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, fullCoeffMap_single, fullCoeffMap_single, fullTransition_single,
      map_one, map_one, map_one, cycCoeffReduction, ZMod.castHom_apply,
      PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n)]
  · intro d
    rw [RingHom.comp_apply, fullCoeffMap_single, fullCoeffMap_single, fullTransition_single,
      map_one, map_one, map_one, fullGroupReduction_fullDeltaHom]

theorem fullProjLevel_comp_fullCoeffMap (n : ℕ) :
    (fullProjLevel n).comp (fullCoeffMap n) = (iwasawaCoeffMap n).comp deltaAug.toRingHom := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, fullCoeffMap_single, fullProjLevel_single,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, deltaAug_single, iwasawaCoeffMap_apply, map_one,
      map_one]
  · intro d
    rw [RingHom.comp_apply, RingHom.comp_apply, fullCoeffMap_single, fullProjLevel_single,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, deltaAug_single, map_one, map_one,
      cycProjHom_fullDeltaHom, ← MonoidAlgebra.one_def]

/-- `t_n = ι_n([γ_n] - 1) = [5] - 1 ∈ ℤ/2ⁿ[G_n]`. -/
def fullT (n : ℕ) : fullLevel n := fullIncl n (iwasawaT n)

theorem fullT_pow_eq_zero (n : ℕ) : fullT n ^ (n * 2 ^ n) = 0 := by
  rw [fullT, ← map_pow, iwasawaT_pow_eq_zero, map_zero]

theorem one_add_fullT (n : ℕ) :
    1 + fullT n = MonoidAlgebra.of (ZMod (2 ^ n)) (FullGroup n) (fullFive n) := by
  rw [fullT, ← map_one (fullIncl n), ← map_add, one_add_iwasawaT, MonoidAlgebra.of_apply,
    MonoidAlgebra.of_apply, fullIncl_single, fullFiveHom_cycGenerator]

theorem fullTransition_fullT (n : ℕ) : fullTransition n (fullT (n + 1)) = fullT n := by
  rw [fullT, fullT, ← RingHom.comp_apply, fullTransition_comp_fullIncl, RingHom.comp_apply,
    cycTransition_iwasawaT]

theorem fullProjLevel_fullT (n : ℕ) : fullProjLevel n (fullT n) = iwasawaT n := by
  rw [fullT, ← RingHom.comp_apply, fullProjLevel_comp_fullIncl, RingHom.id_apply]

/-- **Level map.** `ℤ₂[Δ]⟦T⟧ →+* ℤ/2ⁿ[G_n]`, `T ↦ [5] - 1`, `δ ↦ [-1]`, coefficients mod `2ⁿ`. -/
def fullLevelMap (n : ℕ) : KatoLam →+* fullLevel n :=
  iwasawaEvalNil (fullCoeffMap n) (fullT n) (n * 2 ^ n) (fullT_pow_eq_zero n)

theorem fullLevelMap_C (n : ℕ) (x : KatoGroupRing) : fullLevelMap n (C x) = fullCoeffMap n x :=
  iwasawaEvalNil_C _ _ x

theorem fullLevelMap_X (n : ℕ) : fullLevelMap n X = fullT n :=
  iwasawaEvalNil_X _ _

theorem fullLevelMap_C_deltaGen (n : ℕ) :
    fullLevelMap n (C (MonoidAlgebra.single deltaGen 1)) = MonoidAlgebra.single (-1) 1 := by
  rw [fullLevelMap_C, fullCoeffMap_deltaGen]

theorem fullLevelMap_one_add_X (n : ℕ) :
    fullLevelMap n (1 + X) = MonoidAlgebra.of (ZMod (2 ^ n)) (FullGroup n) (fullFive n) := by
  rw [map_add, map_one, fullLevelMap_X, one_add_fullT]

/-- On `ℤ₂⟦T⟧ ⊆ ℤ₂[Δ]⟦T⟧`, the level map is `ι_n ∘ iwasawaLevelMap n`. -/
theorem fullLevelMap_katoIncl (n : ℕ) (a : PowerSeries ℤ_[2]) :
    fullLevelMap n (katoIncl a) = fullIncl n (iwasawaLevelMap n a) := by
  rw [fullLevelMap, katoIncl, fullEvalNil_map, iwasawaLevelMap, fullEvalNil_hom]
  exact fullEvalNil_congr _ _ (fullCoeffMap_comp_algebraMap n) rfl a

/-- The level maps are compatible with the transitions. -/
theorem fullTransition_fullLevelMap (n : ℕ) (f : KatoLam) :
    fullTransition n (fullLevelMap (n + 1) f) = fullLevelMap n f := by
  rw [fullLevelMap, fullEvalNil_hom]
  exact fullEvalNil_congr _ _ (fullTransition_comp_fullCoeffMap n) (fullTransition_fullT n) f

/-- Levelwise agreement: `cycProjHom n` turns the level map into `iwasawaLevelMap n ∘ katoAug`. -/
theorem fullProjLevel_fullLevelMap (n : ℕ) (f : KatoLam) :
    fullProjLevel n (fullLevelMap n f) = iwasawaLevelMap n (katoAug f) := by
  rw [fullLevelMap, fullEvalNil_hom, katoAug, iwasawaLevelMap, fullEvalNil_map]
  exact fullEvalNil_congr _ _ (fullProjLevel_comp_fullCoeffMap n) (fullProjLevel_fullT n) f

/-! ## The isomorphism -/

/-- `ℤ₂[Δ]⟦T⟧ → lim_n ℤ/2ⁿ[G_n]`. -/
def katoFullHom : KatoLam →+* fullIwasawaRing :=
  (RingHom.pi fun n => fullLevelMap n).codRestrict (seqRingLim fullTransition)
    fun f n => fullTransition_fullLevelMap n f

theorem katoFullHom_apply_coe (f : KatoLam) (n : ℕ) :
    ((katoFullHom f : fullIwasawaRing) : ∀ n, fullLevel n) n = fullLevelMap n f :=
  rfl

/-- `ℤ₂[Δ] = ℤ₂ ⊕ ℤ₂ δ`. -/
theorem katoGroupRing_decomp (x : KatoGroupRing) :
    x = MonoidAlgebra.single 1 (x.coeff 1) + MonoidAlgebra.single deltaGen (x.coeff deltaGen) := by
  have hδ : deltaGen ≠ 1 := by decide
  ext g
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single]
  rcases fullDelta_cases g with rfl | rfl
  · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hδ.symm, add_zero]
  · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hδ, zero_add]

/-- `ℤ₂[Δ]⟦T⟧ = ℤ₂⟦T⟧ + δ ℤ₂⟦T⟧`. -/
theorem katoLam_decomp (f : KatoLam) :
    ∃ a b : PowerSeries ℤ_[2], f = katoIncl a + C (MonoidAlgebra.single deltaGen 1) * katoIncl b := by
  refine ⟨PowerSeries.mk fun k => (coeff k f).coeff 1,
    PowerSeries.mk fun k => (coeff k f).coeff deltaGen, ?_⟩
  refine PowerSeries.ext fun k => ?_
  rw [map_add, coeff_C_mul, katoIncl, coeff_map, coeff_map, coeff_mk, coeff_mk,
    algebraMap_katoGroupRing, algebraMap_katoGroupRing, MonoidAlgebra.single_mul_single, mul_one,
    one_mul]
  exact katoGroupRing_decomp _

theorem fullLevelMap_decomp (n : ℕ) (a b : PowerSeries ℤ_[2]) :
    fullLevelMap n (katoIncl a + C (MonoidAlgebra.single deltaGen 1) * katoIncl b) =
      fullIncl n (iwasawaLevelMap n a) +
        MonoidAlgebra.single (-1) 1 * fullIncl n (iwasawaLevelMap n b) := by
  rw [map_add, map_mul, fullLevelMap_katoIncl, fullLevelMap_katoIncl, fullLevelMap_C_deltaGen]

theorem katoFullHom_injective : Function.Injective katoFullHom := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨a, b, rfl⟩ := katoLam_decomp f
  have hlev : ∀ n, iwasawaLevelMap n a = 0 ∧ iwasawaLevelMap n b = 0 := by
    intro n
    apply fullSplit_eq_zero
    rw [← fullLevelMap_decomp, ← katoFullHom_apply_coe, hf]
    rfl
  have ha : iwasawaEquiv a = 0 := Subtype.ext (funext fun n => (hlev n).1)
  have hb : iwasawaEquiv b = 0 := Subtype.ext (funext fun n => (hlev n).2)
  rw [(map_eq_zero_iff iwasawaEquiv iwasawaEquiv.injective).mp ha,
    (map_eq_zero_iff iwasawaEquiv iwasawaEquiv.injective).mp hb, map_zero, mul_zero, add_zero]

theorem katoFullHom_surjective : Function.Surjective katoFullHom := by
  intro x
  choose y z hyz using fun n => fullSplit_surjective n ((x : ∀ n, fullLevel n) n)
  have hcompat : ∀ n, cycTransition n (y (n + 1)) = y n ∧ cycTransition n (z (n + 1)) = z n := by
    intro n
    have h1 : fullTransition n ((x : ∀ n, fullLevel n) (n + 1)) = (x : ∀ n, fullLevel n) n :=
      x.2 n
    rw [← hyz (n + 1), ← hyz n, fullTransition_split] at h1
    have h2 : fullIncl n (cycTransition n (y (n + 1)) - y n) +
        MonoidAlgebra.single (-1) 1 * fullIncl n (cycTransition n (z (n + 1)) - z n) = 0 := by
      rw [map_sub, map_sub, mul_sub]
      linear_combination h1
    obtain ⟨hy, hz⟩ := fullSplit_eq_zero h2
    exact ⟨sub_eq_zero.mp hy, sub_eq_zero.mp hz⟩
  let Y : cycIwasawaRing := ⟨y, fun n => (hcompat n).1⟩
  let Z : cycIwasawaRing := ⟨z, fun n => (hcompat n).2⟩
  refine ⟨katoIncl (iwasawaEquiv.symm Y) +
    C (MonoidAlgebra.single deltaGen 1) * katoIncl (iwasawaEquiv.symm Z), ?_⟩
  apply Subtype.ext
  funext n
  rw [katoFullHom_apply_coe, fullLevelMap_decomp, ← iwasawaEquiv_apply_coe,
    ← iwasawaEquiv_apply_coe, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  exact hyz n

/-- **Kato's Iwasawa algebra is the limit of the full cyclotomic group rings**:
`ℤ₂[Δ]⟦T⟧ ≃+* lim_n ℤ/2ⁿ[(ℤ/2^{n+2})^×]`. -/
def katoFullEquiv : KatoLam ≃+* fullIwasawaRing :=
  RingEquiv.ofBijective katoFullHom ⟨katoFullHom_injective, katoFullHom_surjective⟩

theorem katoFullEquiv_apply_coe (f : KatoLam) (n : ℕ) :
    ((katoFullEquiv f : fullIwasawaRing) : ∀ n, fullLevel n) n = fullLevelMap n f :=
  rfl

/-- `δ ↦ ([-1])_n`. -/
theorem katoFullEquiv_C_deltaGen :
    katoFullEquiv (C (MonoidAlgebra.single deltaGen 1)) = fullSign :=
  Subtype.ext (funext fun n => (fullLevelMap_C_deltaGen n).trans (MonoidAlgebra.of_apply _ _ _).symm)

/-- `1 + T ↦ ([5])_n`. -/
theorem katoFullEquiv_one_add_X : katoFullEquiv (1 + X) = fullFiveLim :=
  Subtype.ext (funext fun n => fullLevelMap_one_add_X n)

/-! ## Agreement with the real-tower Iwasawa isomorphism -/

/-- **Agreement**: `fullProj ∘ katoFullEquiv = iwasawaEquiv ∘ katoAug`. -/
theorem katoFull_agreement :
    fullProj.comp katoFullEquiv.toRingHom = iwasawaEquiv.toRingHom.comp katoAug :=
  RingHom.ext fun f => Subtype.ext (funext fun n => fullProjLevel_fullLevelMap n f)

theorem fullProj_katoFullEquiv (f : KatoLam) :
    fullProj (katoFullEquiv f) = iwasawaEquiv (katoAug f) :=
  RingHom.congr_fun katoFull_agreement f

theorem fullProj_fullSign : fullProj fullSign = 1 := by
  rw [← katoFullEquiv_C_deltaGen, fullProj_katoFullEquiv, katoAug, map_C]
  change iwasawaEquiv (C (deltaAug (MonoidAlgebra.single deltaGen 1))) = 1
  rw [deltaAug_single, map_one, map_one]

theorem fullProj_fullFiveLim : fullProj fullFiveLim = cycGamma := by
  rw [← katoFullEquiv_one_add_X, fullProj_katoFullEquiv, map_add, map_one, katoAug, map_X,
    iwasawaEquiv_one_add_X]

/-! ## The `ℤ_[2]`-algebra structure -/

/-- `ℤ_[2] →+* ℤ/2ⁿ[G_n]`, `a ↦ (a mod 2ⁿ) [1]`. -/
def fullScalar (n : ℕ) : ℤ_[2] →+* fullLevel n :=
  (fullCoeffMap n).comp (algebraMap ℤ_[2] KatoGroupRing)

theorem fullScalar_apply (n : ℕ) (a : ℤ_[2]) :
    fullScalar n a = MonoidAlgebra.single 1 (PadicInt.toZModPow n a) := by
  rw [fullScalar, RingHom.comp_apply, algebraMap_katoGroupRing, fullCoeffMap_single, map_one]

/-- `ℤ_[2] →+* lim_n ℤ/2ⁿ[G_n]`. -/
def fullAlgebraMap : ℤ_[2] →+* fullIwasawaRing :=
  (RingHom.pi fun n => fullScalar n).codRestrict (seqRingLim fullTransition) fun a n => by
    show fullTransition n (fullScalar (n + 1) a) = fullScalar n a
    rw [fullScalar, fullScalar, ← RingHom.comp_apply, ← RingHom.comp_assoc,
      fullTransition_comp_fullCoeffMap]

/-- The `ℤ_[2]`-algebra structure on `lim_n ℤ/2ⁿ[G_n]` through `PadicInt.toZModPow`. -/
instance instAlgebraPadicIntFullIwasawaRing : Algebra ℤ_[2] fullIwasawaRing :=
  fullAlgebraMap.toAlgebra

theorem algebraMap_fullIwasawaRing_apply_coe (a : ℤ_[2]) (n : ℕ) :
    ((algebraMap ℤ_[2] fullIwasawaRing a : fullIwasawaRing) : ∀ n, fullLevel n) n =
      MonoidAlgebra.single 1 (PadicInt.toZModPow n a) :=
  fullScalar_apply n a

/-- **The isomorphism as a `ℤ_[2]`-algebra isomorphism.** -/
def katoFullAlgEquiv : KatoLam ≃ₐ[ℤ_[2]] fullIwasawaRing :=
  AlgEquiv.ofRingEquiv (f := katoFullEquiv) fun a => by
    apply Subtype.ext
    funext n
    show fullLevelMap n (algebraMap ℤ_[2] KatoLam a) = fullScalar n a
    rw [PowerSeries.algebraMap_apply, fullLevelMap_C]
    rfl

theorem katoFullAlgEquiv_toRingEquiv :
    (katoFullAlgEquiv : KatoLam ≃+* fullIwasawaRing) = katoFullEquiv :=
  rfl

end ZInQ.Manuscript.RC.Even
