import ZInQKernel.Contrib.OneProof.RC.Even.AppEConeBadLink

/-!
# Appendix E: the bad series of the elliptic cone

PROVED:
* `constantCoeff_mul_ne_zero`, `coneBF`, `fe0_ne_zero`, `abs_valuation_eq_BF`,
  `abs_valuation_le_BF` — the constant coefficient and the BF integer;
* `finite_residue`, `card_residue_prime`, `card_residue_ne_two`, `finite_primes_mem` — places over
  a prime;
* `ellDet_eq_of_isSquare`, `badPairs`, `badPairs_finite` — the realized pairs of a prime and a
  global determinant at old bad places form a finite set;
* `coneFbad`, `ellCone_bad_bound_of` — the bad series is the product of the realized
  determinants, and it satisfies both cone conjuncts once every realized determinant has nonzero
  constant coefficient.

Local instances only.
-/

namespace ZInQ.Manuscript.RC.Even.ConeBad

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.IwasawaLimit
  ZInQ.Manuscript.RC.Even.Assembled

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace
  katoK16ConcGenAcgW katoK16ConcGenModW

attribute [local instance] katoK16Ell_isElliptic K16ConeData.acgW K16ConeData.modW K16ConeData.finι
  Nat.fact_prime_two katoK16EllM_neZero instDecidableEqOddPrimeType

/-! ## Constant coefficients and the BF pin -/

/-- A product of two power series with nonzero constant coefficients has nonzero constant
coefficient (PROVED). -/
theorem constantCoeff_mul_ne_zero {F G : PowerSeries ℤ_[2]}
    (hF : PowerSeries.constantCoeff F ≠ 0) (hG : PowerSeries.constantCoeff G ≠ 0) :
    PowerSeries.constantCoeff (F * G) ≠ 0 := by
  rw [map_mul]
  exact mul_ne_zero hF hG

/-- The BF integer: the absolute `2`-adic valuation of the constant coefficient of `F₂ * Fbad`. -/
noncomputable def coneBF (F₂ Fbad : PowerSeries ℤ_[2]) : ℤ :=
  |((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]).valuation|

/-- `FE0` is nonzero when the constant coefficient is (PROVED). -/
theorem fe0_ne_zero {F₂ Fbad : PowerSeries ℤ_[2]} {FE0 : ℚ_[2]}
    (hFE0 : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = FE0)
    (hc : PowerSeries.constantCoeff (F₂ * Fbad) ≠ 0) : FE0 ≠ 0 := by
  rw [← hFE0, Ne, PadicInt.coe_eq_zero]
  exact hc

/-- The valuation of `FE0` is pinned by the BF integer (PROVED). -/
theorem abs_valuation_eq_BF {F₂ Fbad : PowerSeries ℤ_[2]} {FE0 : ℚ_[2]}
    (hFE0 : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = FE0) :
    |FE0.valuation| = coneBF F₂ Fbad := by
  rw [← hFE0]
  rfl

/-- The bound consumed by the assembly (PROVED). -/
theorem abs_valuation_le_BF {F₂ Fbad : PowerSeries ℤ_[2]} {FE0 : ℚ_[2]}
    (hFE0 : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = FE0) :
    |FE0.valuation| ≤ coneBF F₂ Fbad :=
  (abs_valuation_eq_BF hFE0).le

/-! ## Places over a prime -/

/-- The residue field at an odd place is finite (PROVED). -/
theorem finite_residue {M : ℕ} [NeZero M] (v : ↑(oddClosedSupport ℚ M)) :
    Finite (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) := by
  have hne : (v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal ≠ ⊥ := by
    intro hbot
    have hM := v.2.1
    rw [hbot, Ideal.mem_bot] at hM
    exact NeZero.ne M (by exact_mod_cast hM)
  have := Ideal.finiteQuotientOfFreeOfNeBot _ hne
  exact Finite.of_equiv _ (katoOddPlaceQuotientEquiv ℚ v).toEquiv

/-- The residue field at an odd place has prime cardinality (PROVED). -/
theorem card_residue_prime {M : ℕ} [NeZero M] (v : ↑(oddClosedSupport ℚ M)) :
    (Nat.card (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v))).Prime := by
  have := finite_residue v
  apply natCard_prime_of_intCast_surjective
  intro y
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((katoOddPlaceQuotientEquiv ℚ v).symm y)
  set z : ℤ := Rat.ringOfIntegersEquiv a with hzdef
  have hz : ((z : ℤ) : NumberField.RingOfIntegers ℚ) = a := by
    rw [← eq_intCast (Rat.ringOfIntegersEquiv.symm : ℤ →+* NumberField.RingOfIntegers ℚ) z]
    exact Rat.ringOfIntegersEquiv.symm_apply_apply a
  refine ⟨z, ?_⟩
  have hy : (katoOddPlaceQuotientEquiv ℚ v)
      (Ideal.Quotient.mk _ ((z : ℤ) : NumberField.RingOfIntegers ℚ)) = y := by
    rw [hz, ha, RingEquiv.apply_symm_apply]
  rw [← hy, map_intCast, map_intCast]
  rfl

/-- The residue field at an odd place does not have two elements (PROVED). -/
theorem card_residue_ne_two {M : ℕ} [NeZero M] (v : ↑(oddClosedSupport ℚ M)) :
    Nat.card (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) ≠ 2 := by
  intro h
  have hmem := katoK16PlaceQ_mem v
  rw [h] at hmem
  exact v.2.2 (by exact_mod_cast hmem)

/-- Finitely many primes contain a fixed nonzero integer (PROVED). -/
theorem finite_primes_mem {n : ℕ} (hn : n ≠ 0) :
    {P : PrimeSpectrum (NumberField.RingOfIntegers ℚ) |
      ((n : ℕ) : NumberField.RingOfIntegers ℚ) ∈ P.asIdeal}.Finite := by
  have hI : Ideal.span {((n : ℕ) : NumberField.RingOfIntegers ℚ)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn
  refine ((Ideal.finite_factors hI).image
    (fun w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
      (⟨w.asIdeal, w.isPrime⟩ : PrimeSpectrum (NumberField.RingOfIntegers ℚ)))).subset ?_
  intro P hP
  have hP' : ((n : ℕ) : NumberField.RingOfIntegers ℚ) ∈ P.asIdeal := hP
  have hne : P.asIdeal ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hP'
    exact hn (by exact_mod_cast hP')
  refine ⟨⟨P.asIdeal, P.isPrime, hne⟩, ?_, rfl⟩
  show P.asIdeal ∣ Ideal.span {((n : ℕ) : NumberField.RingOfIntegers ℚ)}
  rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
  exact hP'

/-! ## The realized bad pairs -/

/-- The cardinality of the residue field at a prime of `ℤ`, read through `𝓞 ℚ`. -/
noncomputable def cardP (P : PrimeSpectrum (NumberField.RingOfIntegers ℚ)) : ℕ :=
  Nat.card (IsLocalRing.ResidueField (Localization.AtPrime P.asIdeal))

/-- The residue cardinality at a place only depends on the underlying prime (PROVED). -/
theorem card_eq_cardP {M : ℕ} (v : ↑(oddClosedSupport ℚ M)) :
    Nat.card (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) =
      cardP (v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)) :=
  rfl

/-- A twist parameter of a family is nonzero (PROVED). -/
theorem fam_h_ne_zero {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) : fam.h x ≠ 0 := by
  intro h0
  have hodd := fam.odd x
  rw [h0] at hodd
  simp at hodd

-- reason: unifying the generic cone with the elliptic cone unfolds the level construction
set_option maxHeartbeats 300000 in
/-- Two members of level-`N` families whose twist parameters differ by a `p`-adic square have the
same global determinant at a common place over `p` (PROVED). -/
theorem ellDet_eq_of_isSquare (ℓ : ℕ) [NeZero ℓ] {N : ℕ} (fam fam' : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) (x' : Fin fam'.b → ZMod 2)
    (q : ↑(oddClosedSupport ℚ (ellFamilyM ℓ fam)))
    (q' : ↑(oddClosedSupport ℚ (ellFamilyM ℓ fam')))
    (hqq : (q : PrimeSpectrum (NumberField.RingOfIntegers ℚ)) = q') (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2)
    (hpq : ((p : ℕ) : NumberField.RingOfIntegers ℚ) ∈
      (q : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal)
    (hsq : IsSquare ((fam.h x : ℚ_[p]) * fam'.h x')) :
    ellDet ℓ fam x q = ellDet ℓ fam' x' q' := by
  have hρ := ellρT_eq_of_isSquare ℓ fam fam' x x' q p hp2 hpq hsq
  apply (k16RSide (⊥ : Ideal ↥lamHalf)).hR
  change cycToLocalization ⊥ (ellDet ℓ fam x q) = cycToLocalization ⊥ (ellDet ℓ fam' x' q')
  rw [← ellDet_spec ℓ fam x ⊥ q, ← ellDet_spec ℓ fam' x' ⊥ q']
  exact (gen_det_eq_of_ρT_eq (M := ellFamilyM ℓ fam) (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
    (i1 := fun v => katoK16ConcΩField v) (i2 := fun v => katoGapAΩAlgebra ℚ v)
    (i3 := fun v => katoK16ConcΩResAlgebra v) (i5 := fun v => katoK16ConcΩ'Field v)
    (i6 := fun v => katoK16ConcΩ'FracStrictAlgebra v) (i7 := fun v => katoGapAΩ'FracAlgebra ℚ v)
    (i9 := fun v => katoGapAΩ'StrictAlgebra ℚ v)
    (Ecurve ℓ) (familyChar Qb fam x) (familyChar Qb fam' x') (isOpen_ker_quadChar _ _ _)
    (isOpen_ker_quadChar _ _ _) (Localization.AtPrime (⊥ : Ideal ↥lamHalf))
    (k16RSide ⊥).isDomain (k16RSide ⊥).hR (k16RSide ⊥).h2 q hρ).trans
    (ellCone_det_level ℓ (familyChar Qb fam' x') (isOpen_ker_quadChar _ _ _) (ellFamilyM ℓ fam)
      (ellFamilyM ℓ fam') ⊥ q q' hqq)

/-- The pairs (prime, global determinant) realized at old bad places by level-`N` families. -/
def badPairs (ℓ : ℕ) [NeZero ℓ] (N : ℕ) :
    Set (PrimeSpectrum (NumberField.RingOfIntegers ℚ) × cycIwasawaRing) :=
  {pd | ∃ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (q : ↑(oddClosedSupport ℚ (ellFamilyM ℓ fam))),
    katoK16EllType ℓ fam x q = OddPrimeType.oldBad ∧
      (q : PrimeSpectrum (NumberField.RingOfIntegers ℚ)) = pd.1 ∧ ellDet ℓ fam x q = pd.2}

/-- An old bad place lies over a prime dividing `6ℓ` (PROVED). -/
theorem mem_of_oldBad (ℓ : ℕ) [NeZero ℓ] {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (q : ↑(oddClosedSupport ℚ (ellFamilyM ℓ fam)))
    (h : katoK16EllType ℓ fam x q = OddPrimeType.oldBad) :
    ((6 * ℓ : ℕ) : NumberField.RingOfIntegers ℚ) ∈
      (q : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal := by
  have hgood := (ellPlaceType_oldBad_iff ℓ fam x _).mp h
  unfold ellPlaceGood at hgood
  obtain ⟨c, hc⟩ := not_not.mp hgood
  rw [hc, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (katoK16PlaceQ_mem q)

/-- The realized bad pairs form a finite set (PROVED). -/
theorem badPairs_finite (ℓ : ℕ) [NeZero ℓ] (N : ℕ) : (badPairs ℓ N).Finite := by
  classical
  set B : Set (PrimeSpectrum (NumberField.RingOfIntegers ℚ)) :=
    {P | ((6 * ℓ : ℕ) : NumberField.RingOfIntegers ℚ) ∈ P.asIdeal} with hB
  have hBfin : B.Finite := finite_primes_mem (by have := NeZero.ne ℓ; omega)
  have hfib : ∀ P ∈ B, {d | (P, d) ∈ badPairs ℓ N}.Finite := by
    intro P _
    by_cases hne : {d | (P, d) ∈ badPairs ℓ N}.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty
    obtain ⟨d₀, fam₀, x₀, q₀, -, hq₀, -⟩ := hne
    have hpP : (cardP P).Prime := by
      have h := card_residue_prime q₀
      rwa [card_eq_cardP, hq₀] at h
    have : Fact (cardP P).Prime := ⟨hpP⟩
    set p := cardP P with hp
    let R : LocQuad.LocQuadType p → Prop := fun c =>
      ∃ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
        (q : ↑(oddClosedSupport ℚ (ellFamilyM ℓ fam))),
        katoK16EllType ℓ fam x q = OddPrimeType.oldBad ∧
          (q : PrimeSpectrum (NumberField.RingOfIntegers ℚ)) = P ∧
          LocQuad.locQuadType p (fam.h x) (fam_h_ne_zero fam x) = c
    let φ : LocQuad.LocQuadType p → cycIwasawaRing := fun c =>
      if h : R c then ellDet ℓ h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
      else 0
    have := LocQuad.finite_locQuadType p
    refine (Set.finite_range φ).subset ?_
    rintro d ⟨fam, x, q, hbad, hq, hd⟩
    dsimp only at hq hd
    refine ⟨LocQuad.locQuadType p (fam.h x) (fam_h_ne_zero fam x), ?_⟩
    have hR : R (LocQuad.locQuadType p (fam.h x) (fam_h_ne_zero fam x)) := ⟨fam, x, q, hbad, hq, rfl⟩
    simp only [φ]
    split_ifs
    obtain ⟨_, hq', hc'⟩ := hR.choose_spec.choose_spec.choose_spec
    rw [← hd]
    symm
    refine ellDet_eq_of_isSquare ℓ fam _ x _ q _ (hq.trans hq'.symm) p ?_ ?_ ?_
    · have h := card_residue_ne_two q
      rwa [card_eq_cardP, hq] at h
    · have h := katoK16PlaceQ_mem q
      rw [card_eq_cardP, show cardP (q : PrimeSpectrum (NumberField.RingOfIntegers ℚ)) = p by
        rw [hq]] at h
      exact h
    · exact (LocQuad.locQuadType_eq_iff p _ _).mp hc'.symm
  refine ((hBfin.biUnion fun P hP => (Set.finite_singleton P).prod (hfib P hP))).subset ?_
  rintro ⟨P, d⟩ hPd
  obtain ⟨fam, x, q, hbad, hq, hd⟩ := hPd
  refine Set.mem_biUnion (x := P) ?_ ⟨Set.mem_singleton P, ⟨fam, x, q, hbad, hq, hd⟩⟩
  have h := mem_of_oldBad ℓ fam x q hbad
  rw [hq] at h
  exact h

/-! ## The bad series and the cone bound -/

/-- The bad series: the product, over the realized bad pairs, of the matching power series. -/
noncomputable def coneFbad (ℓ : ℕ) [NeZero ℓ] (N : ℕ) : PowerSeries ℤ_[2] :=
  ∏ pd ∈ (badPairs_finite ℓ N).toFinset, ZInQ.Manuscript.RC.K16Shapiro.iwasawaEquiv.symm pd.2

/-- The embedding of power series into `Λ[1/2]` is the ring map `lamToLamHalf` (PROVED). -/
theorem lamOf_eq_lamToLamHalf (F : PowerSeries ℤ_[2]) : lamOf F = lamToLamHalf F :=
  rfl

/-- The image of the bad series in a localisation is the product of the realized determinants
(PROVED). -/
theorem algebraMap_lamOf_coneFbad (ℓ : ℕ) [NeZero ℓ] (N : ℕ) (𝔭 : Ideal ↥lamHalf) [𝔭.IsPrime] :
    algebraMap ↥lamHalf (Localization.AtPrime 𝔭) (lamOf (coneFbad ℓ N)) =
      ∏ pd ∈ (badPairs_finite ℓ N).toFinset, cycToLocalization 𝔭 pd.2 := by
  rw [lamOf_eq_lamToLamHalf, coneFbad, map_prod, map_prod]
  rfl

/-- Every realized determinant is nonzero in every localisation (PROVED). -/
theorem badPairs_ne_zero (ℓ : ℕ) [NeZero ℓ] (N : ℕ) (𝔭 : Ideal ↥lamHalf) [𝔭.IsPrime]
    {pd : PrimeSpectrum (NumberField.RingOfIntegers ℚ) × cycIwasawaRing}
    (h : pd ∈ badPairs ℓ N) : cycToLocalization 𝔭 pd.2 ≠ 0 := by
  obtain ⟨fam, x, q, -, -, hd⟩ := h
  rw [← hd]
  exact ellDet_ne_zero ℓ fam x 𝔭 q

/-- **The cone clause from the constant-coefficient input** (PROVED). Given that every realized
bad determinant has nonzero constant coefficient, the bad series satisfies both cone conjuncts. -/
theorem ellCone_bad_bound_of (ℓ : ℕ) [NeZero ℓ] (N : ℕ)
    (hb : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
      (q : ↑(oddClosedSupport ℚ (ellFamilyM ℓ fam))),
      katoK16EllType ℓ fam x q = OddPrimeType.oldBad →
        PowerSeries.constantCoeff
          (ZInQ.Manuscript.RC.K16Shapiro.iwasawaEquiv.symm (ellDet ℓ fam x q)) ≠ 0) :
    ∃ Fbad : PowerSeries ℤ_[2], PowerSeries.constantCoeff Fbad ≠ 0 ∧
      ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
        (𝔭 : Ideal ↥ZInQ.Manuscript.RC.Even.lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
        (algebraMap _ (Localization.AtPrime 𝔭)) (ZInQ.Manuscript.RC.Even.Assembled.lamOf Fbad) ≠ 0 ∧
        ∑ q ∈ @Finset.filter (ZInQ.Manuscript.RC.Even.Assembled.ellCone ℓ fam x 𝔭).ι
            (fun q => ZInQ.Manuscript.RC.KatoSupport.katoK16EllType ℓ fam x q =
              ZInQ.Manuscript.RC.Even.OddPrimeType.oldBad)
            (fun q => ZInQ.Manuscript.RC.Even.instDecidableEqOddPrimeType
              (ZInQ.Manuscript.RC.KatoSupport.katoK16EllType ℓ fam x q)
              ZInQ.Manuscript.RC.Even.OddPrimeType.oldBad) Finset.univ,
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span
              {LinearMap.det ((ZInQ.Manuscript.RC.Even.Assembled.ellCone ℓ fam x 𝔭).φ q)}) ≤
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span
              {(algebraMap _ (Localization.AtPrime 𝔭))
                (ZInQ.Manuscript.RC.Even.Assembled.lamOf Fbad)}) := by
  refine ⟨coneFbad ℓ N, ?_, fun fam x 𝔭 _ _ => ?_⟩
  · rw [coneFbad, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun pd hpd => ?_
    obtain ⟨fam, x, q, hbad, -, hd⟩ := (Set.Finite.mem_toFinset _).mp hpd
    rw [← hd]
    exact hb fam x q hbad
  · have := ConeLam.atPrime_isDomain 𝔭
    have hne : ∀ pd ∈ (badPairs_finite ℓ N).toFinset, cycToLocalization 𝔭 pd.2 ≠ 0 :=
      fun pd hpd => badPairs_ne_zero ℓ N 𝔭 ((Set.Finite.mem_toFinset _).mp hpd)
    rw [algebraMap_lamOf_coneFbad]
    refine ⟨Finset.prod_ne_zero_iff.mpr hne, ?_⟩
    rw [ConeLam.length_quot_span_prod 𝔭 _ _ hne]
    have hdet : ∀ q : (ellCone ℓ fam x 𝔭).ι,
        LinearMap.det ((ellCone ℓ fam x 𝔭).φ q) = cycToLocalization 𝔭 (ellDet ℓ fam x q) :=
      ellDet_spec ℓ fam x 𝔭
    let f : (ellCone ℓ fam x 𝔭).ι → PrimeSpectrum (NumberField.RingOfIntegers ℚ) × cycIwasawaRing :=
      fun q => (((show ↑(oddClosedSupport ℚ (ellFamilyM ℓ fam)) from q) :
        PrimeSpectrum (NumberField.RingOfIntegers ℚ)), ellDet ℓ fam x q)
    let g : PrimeSpectrum (NumberField.RingOfIntegers ℚ) × cycIwasawaRing → ℕ∞ := fun pd =>
      Module.length (Localization.AtPrime 𝔭)
        (Localization.AtPrime 𝔭 ⧸ Ideal.span {cycToLocalization 𝔭 pd.2})
    have hsum : ∀ q : (ellCone ℓ fam x 𝔭).ι,
        Module.length (Localization.AtPrime 𝔭)
          (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det ((ellCone ℓ fam x 𝔭).φ q)}) =
          g (f q) := by
      intro q
      show _ = Module.length (Localization.AtPrime 𝔭)
        (Localization.AtPrime 𝔭 ⧸ Ideal.span {cycToLocalization 𝔭 (ellDet ℓ fam x q)})
      rw [hdet q]
    rw [Finset.sum_congr rfl fun q _ => hsum q]
    let _ : DecidableEq (PrimeSpectrum (NumberField.RingOfIntegers ℚ) × cycIwasawaRing) :=
      Classical.decEq _
    refine le_trans (le_of_eq (Finset.sum_image (f := g) (g := f) ?_).symm)
      (Finset.sum_le_sum_of_subset ?_)
    · intro a _ b _ h
      exact Subtype.ext (congrArg Prod.fst h)
    · intro pd hpd
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hpd
      rw [Set.Finite.mem_toFinset]
      have hq' := (@Finset.mem_filter (ellCone ℓ fam x 𝔭).ι
        (fun q => katoK16EllType ℓ fam x q = OddPrimeType.oldBad)
        (fun q => instDecidableEqOddPrimeType (katoK16EllType ℓ fam x q) OddPrimeType.oldBad)
        Finset.univ q).mp hq
      exact ⟨fam, x, q, hq'.2, rfl, rfl⟩

end ZInQ.Manuscript.RC.Even.ConeBad
