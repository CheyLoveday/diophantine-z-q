import ZInQKernel.Contrib.OneProof.AppEK1.FamilyQuotients

/-!
# (K10) at the family level, unconditionally; the comparison without `μ` and `nested`

* `cyclotomicShapiroTensorH1S`, `cyclotomicK10MapS`: the isomorphism
  `H¹(ker cycS_m, E[2^i]) ≅ H¹(G_{ℚ,S}, ℤ[(ℤ/m)ˣ] ⊗ E[2^i])` and the coefficient map `Φ` on
  genuine `H¹`, with the surjectivity hypothesis of `cyclotomicShapiroTensorH1'` and
  `cyclotomicK10Map` discharged (`cycS_surjective`) and the roots of unity supplied
  (`hasRootsOfUnity_of_primes`): the only input is that the primes of `m` lie in `S`.
* For a binary family `fam` (support `S = prime(2NF)`, `F = supportProduct fam`, `N ≠ 0`):
  - `familyRoots`, `familyNested`: the two arguments `μ` and `nested` of `KatoFiniteComparison`
    are theorems, so `KatoFiniteComparisonS` has neither (`katoFiniteComparison_iff`: it is the
    same proposition for every choice of `μ`, `nested`);
  - `famChar x = χ_{h(x)}` on `G_{ℚ,S}`, `famPsi : G_{ℚ,S} → G = {±1}^{𝔽₂^b}`,
    `famPsi σ x = χ_x(σ) χ₀(σ)`, so `χ_x = χ₀ · (ev_x ∘ ψ)` (`famChar_eq`);
  - every `χ_x` and `ψ` are trivial on `ker(cycS_{F2^n})` for `n ≥ 2` (the conductor of `χ_h`
    divides `4|h|`), so they factor through `A_{F,n}` (`famPsiBar`, `famChi0Bar`);
  - `familyCoefMapS = Φ_n : ℤ[A_{F,n}] → ℤ[Γ_n × G]`, `[s] ↦ χ₀(s)[s̄][ψ(s)]`, and
    `familyK10MapS`: `Φ_n` on genuine `H¹(G_{ℚ(ζ_{F2^n}),S}, E[2^i])` with target action
    `g ↦ χ₀(g)[(κ_n g, ψ g)]⁻¹` (`familyK10MapS_action`).

Coefficients are the finite torsion modules `E[2^i]`; no rational coefficients occur.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.PrintsArith

attribute [local instance] levTop continuousSMul_lev

/-! ### The hypotheses of the cyclotomic (K10) maps, discharged -/

section Discharge

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} {m : ℕ} [NeZero m]
  (hS : ∀ v : HeightOneSpectrum (𝓞 ℚ), (m : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S)

/-- **(K10) for the cyclotomic subgroup with `Δ = (ℤ/m)ˣ`, unconditionally** (primes of `m` in
`S`): `H¹_cont(ker cycS, E[2^i]) ≅ H¹_cont(G_{ℚ,S}, ℤ[(ℤ/m)ˣ] ⊗ E[2^i])`. -/
def cyclotomicShapiroTensorH1S (E : WeierstrassCurve ℚ) (i : ℕ) :
    subgroupH1 (cycS (hasRootsOfUnity_of_primes hS)).ker (Lev ℚ S E i) ≅
      contCohomology ℤ (GKS ℚ S)
        (DeckTensor (cycS (hasRootsOfUnity_of_primes hS)) (Lev ℚ S E i)) 1 :=
  cyclotomicShapiroTensorH1' (hasRootsOfUnity_of_primes hS)
    (cycS_surjective hS (hasRootsOfUnity_of_primes hS)) E i

/-- **Φ on genuine `H¹` at the cyclotomic level, unconditionally** (primes of `m` in `S`). -/
def cyclotomicK10MapS (E : WeierstrassCurve ℚ) (i : ℕ) {B : Type} [CommRing B]
    (f : MonoidAlgebra ℤ (ZMod m)ˣ →+* B) :
    subgroupH1 (cycS (hasRootsOfUnity_of_primes hS)).ker (Lev ℚ S E i) ⟶
      contCohomology ℤ (GKS ℚ S)
        (CoefMod B (mapAction f (inverseDeck (R := ℤ) (cycS (hasRootsOfUnity_of_primes hS))))
          (Lev ℚ S E i)) 1 :=
  cyclotomicK10Map (hasRootsOfUnity_of_primes hS)
    (cycS_surjective hS (hasRootsOfUnity_of_primes hS)) E i f

theorem cyclotomicK10MapS_eq (E : WeierstrassCurve ℚ) (i : ℕ) {B : Type} [CommRing B]
    (f : MonoidAlgebra ℤ (ZMod m)ˣ →+* B) :
    cyclotomicK10MapS hS E i f =
      (cyclotomicShapiroTensorH1S hS E i).hom ≫
        tensorCoeffH1 (T := Lev ℚ S E i) f
          (inverseDeck (R := ℤ) (cycS (hasRootsOfUnity_of_primes hS))) :=
  cyclotomicK10Map_eq _ _ E i f

/-- The same maps for any witness `μ` of the roots of unity (it is a proposition). -/
theorem cyclotomicK10Map_eq_S (μ : HasRootsOfUnity ℚ S m) (E : WeierstrassCurve ℚ) (i : ℕ)
    {B : Type} [CommRing B] (f : MonoidAlgebra ℤ (ZMod m)ˣ →+* B) :
    cyclotomicK10Map μ (cycS_surjective hS μ) E i f = cyclotomicK10MapS hS E i f :=
  rfl

end Discharge

/-! ### Places of a binary family -/

section Places

/-- A finite place containing an integer `m` contains a prime factor of `m`. -/
theorem exists_prime_mem_of_natCast_mem {m : ℕ} {v : HeightOneSpectrum (𝓞 ℚ)}
    (hm : (m : 𝓞 ℚ) ∈ v.asIdeal) : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p : 𝓞 ℚ) ∈ v.asIdeal := by
  obtain ⟨p, hp, hpq⟩ :=
    exists_natPrime_span_eq (v.asIdeal.under ℤ) (Ideal.IsIntegral.under_ne_bot ℤ v.ne_bot)
  have hmq : (m : ℤ) ∈ v.asIdeal.under ℤ := by
    rw [Ideal.under, Ideal.mem_comap]; simpa using hm
  have hpmem : (p : ℤ) ∈ v.asIdeal.under ℤ := by rw [hpq]; exact Ideal.subset_span rfl
  refine ⟨p, hp, ?_, ?_⟩
  · rw [hpq, Ideal.mem_span_singleton] at hmq
    exact Int.natCast_dvd_natCast.mp hmq
  · rw [Ideal.under, Ideal.mem_comap] at hpmem; simpa using hpmem

variable {N : ℕ} (fam : BinaryFamily N)

/-- An integer whose primes divide `2N·F` lies only in places of `familyPlaces fam`. -/
theorem mem_familyPlaces_of_primes (hN : N ≠ 0) {m : ℕ}
    (hm : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ 2 * N * supportProduct fam) :
    ∀ v : HeightOneSpectrum (𝓞 ℚ), (m : 𝓞 ℚ) ∈ v.asIdeal → v ∈ familyPlaces fam := by
  intro v hv
  obtain ⟨p, hp, hpm, hpv⟩ := exists_prime_mem_of_natCast_mem hv
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hm p hp hpm, ?_⟩, hpv⟩
  exact mul_ne_zero (mul_ne_zero two_ne_zero hN) (supportProduct_ne_zero fam)

/-- The primes of `d·2^n`, `d ∣ F`, divide `2N·F`. -/
theorem primes_dvd_of_familyIndex {d n p : ℕ} (hd : d ∣ supportProduct fam) (hp : p.Prime)
    (hpm : p ∣ d * 2 ^ n) : p ∣ 2 * N * supportProduct fam := by
  rcases (Nat.Prime.dvd_mul hp).mp hpm with h | h
  · exact dvd_mul_of_dvd_right (h.trans hd) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h) _) _

/-- Every family index `m = d·2^n` has its primes in `familyPlaces fam`. -/
theorem familyIndex_places (hN : N ≠ 0) (m : FamilyIndex fam) :
    ∀ v : HeightOneSpectrum (𝓞 ℚ), ((m : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → v ∈ familyPlaces fam := by
  obtain ⟨d, n, hd, -, hm⟩ := m.2.2
  refine mem_familyPlaces_of_primes fam hN fun p hp hpm => ?_
  rw [hm] at hpm
  exact primes_dvd_of_familyIndex fam hd hp hpm

/-- **The roots of unity of every family index lie in `ℚ_S`**, `S = familyPlaces fam`. -/
theorem familyRoots (hN : N ≠ 0) :
    ∀ m : FamilyIndex fam, HasRootsOfUnity ℚ (familyPlaces fam) (m : ℕ) :=
  fun m => hasRootsOfUnity_of_primes (familyIndex_places fam hN m)

/-- **The cyclotomic kernels of the family are nested.** -/
theorem familyNested (μ : ∀ m : FamilyIndex fam, HasRootsOfUnity ℚ (familyPlaces fam) (m : ℕ)) :
    ∀ (m m' : FamilyIndex fam), (m : ℕ) ∣ (m' : ℕ) →
      cyclotomicKernel (μ m') ≤ cyclotomicKernel (μ m) :=
  fun m m' h => ker_cycS_le h (μ m) (μ m')

/-- The cyclotomic characters of the family are surjective. -/
theorem familyCycS_surjective (hN : N ≠ 0)
    (μ : ∀ m : FamilyIndex fam, HasRootsOfUnity ℚ (familyPlaces fam) (m : ℕ))
    (m : FamilyIndex fam) : Function.Surjective (cycS (μ m)) :=
  cycS_surjective (familyIndex_places fam hN m) (μ m)

end Places

/-! ### `KatoFiniteComparison` without `μ` and `nested` -/

section Kato

variable {E : WeierstrassCurve ℚ} {Sig Sbad : Finset ℕ} (K : KatoZetaInterface E Sig Sbad)
  {N : ℕ} (fam : BinaryFamily N)

/-- **The comparison of `KatoFiniteComparison` with its roots-of-unity and nesting arguments
supplied by theorems** (`familyRoots`, `familyNested`). -/
def KatoFiniteComparisonS (hN : N ≠ 0) : Prop :=
  KatoFiniteComparison K fam (familyRoots fam hN) (familyNested fam (familyRoots fam hN))

/-- `KatoFiniteComparison` does not depend on its arguments `μ` and `nested`: they are proofs of
propositions, and `KatoFiniteComparisonS` is the same proposition. -/
theorem katoFiniteComparison_iff (hN : N ≠ 0)
    (μ : ∀ m : FamilyIndex fam, HasRootsOfUnity ℚ (familyPlaces fam) (m : ℕ))
    (nested : ∀ (m m' : FamilyIndex fam), (m : ℕ) ∣ (m' : ℕ) →
      cyclotomicKernel (μ m') ≤ cyclotomicKernel (μ m)) :
    KatoFiniteComparison K fam μ nested ↔ KatoFiniteComparisonS K fam hN :=
  Iff.rfl

/-- The anchored consequence of the comparison, without `μ` and `nested`. -/
theorem exists_nonzero_image_of_anchored_weightedSumS (hN : N ≠ 0) (hcomp : KatoFiniteComparisonS K fam hN)
    (m : FamilyIndex fam) (hm : KatoXi 2 Sig m)
    (χ : DirichletCharacter ℂ (m : ℕ)) (signs : (ZMod (m : ℕ))ˣ → ℤ)
    (hχ : ∀ g, (signs g : ℂ) = χ (g : ZMod (m : ℕ))) (hL : K.Lcont χ 1 ≠ 0) :
    ∃ i, hcomp.choose m i
      (∑ g : (ZMod (m : ℕ))ˣ, signs g • (MonoidAlgebra.of ℤ_[2] _ g • K.es.z m)) ≠ 0 :=
  exists_nonzero_image_of_anchored_weightedSum K fam _ _ hcomp m hm χ signs hχ hL

end Kato

/-! ### The characters of a binary family on `G_{ℚ,S}` -/

section FamilyCharacters

variable {N : ℕ} (fam : BinaryFamily N)

theorem famH_ne_zero (x : Fin fam.b → ZMod 2) : fam.h x ≠ 0 := by
  intro h0
  have := fam.odd x
  rw [h0] at this
  simp at this

/-- The primes of `4|h(x)|` lie in `familyPlaces fam`. -/
theorem famConductor_places (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) :
    ∀ v : HeightOneSpectrum (𝓞 ℚ), ((4 * (fam.h x).natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal →
      v ∈ familyPlaces fam := by
  refine mem_familyPlaces_of_primes fam hN fun p hp hpm => ?_
  rcases (Nat.Prime.dvd_mul hp).mp hpm with h | h
  · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
  · exact dvd_mul_of_dvd_right (h.trans (oddConductor_dvd_supportProduct fam x)) _

/-- **The quadratic character `χ_x = χ_{h(x)}` of the family on `G_{ℚ,S}`.** -/
def famChar (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) : GKS ℚ (familyPlaces fam) →* ℤˣ :=
  quadCharS (famH_ne_zero fam x) (famConductor_places fam hN x)

/-- The binary group `G`, written as `{±1}`-valued functions on the characters `x`. -/
abbrev FamG : Type := (Fin fam.b → ZMod 2) → ℤˣ

/-- **`ψ : G_{ℚ,S} → G`**, `ψ(σ)(x) = χ_x(σ) χ₀(σ)`. -/
def famPsi (hN : N ≠ 0) : GKS ℚ (familyPlaces fam) →* FamG fam where
  toFun σ x := famChar fam hN x σ * famChar fam hN 0 σ
  map_one' := by funext x; simp
  map_mul' σ τ := by
    funext x
    simp only [map_mul, Pi.mul_apply]
    exact mul_mul_mul_comm _ _ _ _

/-- **`χ_x = χ₀ · (ev_x ∘ ψ)`** (tex 6853). -/
theorem famChar_eq (hN : N ≠ 0) (x : Fin fam.b → ZMod 2) (σ : GKS ℚ (familyPlaces fam)) :
    famChar fam hN x σ = famChar fam hN 0 σ * famPsi fam hN σ x := by
  change _ = famChar fam hN 0 σ * (famChar fam hN x σ * famChar fam hN 0 σ)
  rw [mul_comm (famChar fam hN x σ), ← mul_assoc, Int.units_mul_self, one_mul]

theorem famG_mul_self (g : FamG fam) : g * g = 1 := by
  funext x; exact Int.units_mul_self _

/-- The level `F·2^n` of `A_{F,n}`, `F = supportProduct fam`. -/
abbrev famLevel (n : ℕ) : ℕ := supportProduct fam * 2 ^ n

instance famLevel_neZero (n : ℕ) : NeZero (famLevel fam n) :=
  ⟨mul_ne_zero (supportProduct_ne_zero fam) (pow_ne_zero n two_ne_zero)⟩

instance supportProduct_neZero : NeZero (supportProduct fam) := ⟨supportProduct_ne_zero fam⟩

theorem famLevel_places (hN : N ≠ 0) (n : ℕ) :
    ∀ v : HeightOneSpectrum (𝓞 ℚ), ((famLevel fam n : ℕ) : 𝓞 ℚ) ∈ v.asIdeal →
      v ∈ familyPlaces fam :=
  mem_familyPlaces_of_primes fam hN fun _ hp hpm =>
    primes_dvd_of_familyIndex fam dvd_rfl hp hpm

theorem twoPow_places (hN : N ≠ 0) (n : ℕ) :
    ∀ v : HeightOneSpectrum (𝓞 ℚ), ((2 ^ n : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → v ∈ familyPlaces fam :=
  mem_familyPlaces_of_primes fam hN fun _ hp hpm =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hpm) _) _

/-- The roots of unity of level `F·2^n`. -/
theorem famRoots (hN : N ≠ 0) (n : ℕ) : HasRootsOfUnity ℚ (familyPlaces fam) (famLevel fam n) :=
  hasRootsOfUnity_of_primes (famLevel_places fam hN n)

/-- **Every `χ_x` is trivial on `ker(cycS_{F2^n})` for `n ≥ 2`**: the conductor of `χ_{h(x)}`
divides `4|h(x)| ∣ F·2^n`. -/
theorem ker_cycS_le_famChar (hN : N ≠ 0) {n : ℕ} (hn : 2 ≤ n) (x : Fin fam.b → ZMod 2) :
    (cycS (famRoots fam hN n)).ker ≤ (famChar fam hN x).ker := by
  have hdvd : 4 * (fam.h x).natAbs ∣ famLevel fam n := by
    rw [mul_comm 4, famLevel]
    refine Nat.mul_dvd_mul (oddConductor_dvd_supportProduct fam x) ?_
    have := pow_dvd_pow 2 hn
    simpa using this
  exact ker_cycS_le_ker_quadChar _ (famH_ne_zero fam x) hdvd _
    (sqrtS_sq _ (famConductor_places fam hN x)) (sqrtS_ne_zero _ _)

/-- **`ψ` and `χ₀` are trivial on `ker(cycS_{F2^n})` for `n ≥ 2`** (tex 7058–7066). The proof
goes through character separation (`psi_chi0_factor`), as in the text. -/
theorem ker_cycS_le_famPsi (hN : N ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    (cycS (famRoots fam hN n)).ker ≤ (famPsi fam hN).ker ∧
      (cycS (famRoots fam hN n)).ker ≤ (famChar fam hN 0).ker := by
  have hall : ∀ x : FamG fam →* ℤˣ,
      (cycS (famRoots fam hN n)).ker ≤ (famChar fam hN 0 * x.comp (famPsi fam hN)).ker := by
    intro x σ hσ
    have hpsi : famPsi fam hN σ = 1 := by
      funext y
      change famChar fam hN y σ * famChar fam hN 0 σ = 1
      rw [MonoidHom.mem_ker.mp (ker_cycS_le_famChar fam hN hn y hσ),
        MonoidHom.mem_ker.mp (ker_cycS_le_famChar fam hN hn 0 hσ), one_mul]
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.comp_apply, hpsi, map_one, mul_one]
    exact MonoidHom.mem_ker.mp (ker_cycS_le_famChar fam hN hn 0 hσ)
  have h := psi_chi0_factor (famG_mul_self fam) _ (famPsi fam hN) (famChar fam hN 0) hall
  exact ⟨h.2, h.1⟩

/-! ### `Φ_n` with the factored characters, on genuine cohomology -/

variable {n : ℕ}

/-- `ψ̄ : A_{F,n} → G`, with `ψ = ψ̄ ∘ cycS`. -/
def famPsiBar (hN : N ≠ 0) (hn : 2 ≤ n) : AFn (supportProduct fam) n →* FamG fam :=
  factorCyc (famRoots fam hN n) (cycS_surjective (famLevel_places fam hN n) _) (famPsi fam hN)
    (ker_cycS_le_famPsi fam hN hn).1

/-- `χ̄₀ : A_{F,n} → ℤˣ`, with `χ₀ = χ̄₀ ∘ cycS`. -/
def famChi0Bar (hN : N ≠ 0) (hn : 2 ≤ n) : AFn (supportProduct fam) n →* ℤˣ :=
  factorCyc (famRoots fam hN n) (cycS_surjective (famLevel_places fam hN n) _)
    (famChar fam hN 0) (ker_cycS_le_famPsi fam hN hn).2

theorem famPsiBar_cycS (hN : N ≠ 0) (hn : 2 ≤ n) (σ : GKS ℚ (familyPlaces fam)) :
    famPsiBar fam hN hn (cycS (famRoots fam hN n) σ) = famPsi fam hN σ :=
  factorCyc_apply _ _ _ _ σ

theorem famChi0Bar_cycS (hN : N ≠ 0) (hn : 2 ≤ n) (σ : GKS ℚ (familyPlaces fam)) :
    famChi0Bar fam hN hn (cycS (famRoots fam hN n) σ) = famChar fam hN 0 σ :=
  factorCyc_apply _ _ _ _ σ

/-- **`Φ_n : ℤ[A_{F,n}] → ℤ[Γ_n × G]`, `[s] ↦ χ₀(s)[s̄][ψ(s)]`** (K10). -/
def familyCoefMapS (hN : N ≠ 0) (hn : 2 ≤ n) :
    MonoidAlgebra ℤ (AFn (supportProduct fam) n) →ₐ[ℤ]
      MonoidAlgebra ℤ (GammaLevel n × FamG fam) :=
  familyMap (barMap (supportProduct fam) n) (famPsiBar fam hN hn) (famChi0Bar fam hN hn)

theorem familyCoefMapS_single (hN : N ≠ 0) (hn : 2 ≤ n) (s : AFn (supportProduct fam) n) :
    familyCoefMapS fam hN hn (MonoidAlgebra.single s 1) =
      MonoidAlgebra.single (barMap _ n s, famPsiBar fam hN hn s) (famChi0Bar fam hN hn s : ℤ) := by
  rw [familyCoefMapS, familyMap, weightedMap_single, one_mul]
  rfl

/-- **`Φ_n` on genuine `H¹`**: Shapiro from `G_{ℚ(ζ_{F2^n}),S} = ker(cycS)`, the group-ring
tensor, and the family coefficient map. -/
def familyK10MapS (hN : N ≠ 0) (hn : 2 ≤ n) (E : WeierstrassCurve ℚ) (i : ℕ) :
    subgroupH1 (cycS (famRoots fam hN n)).ker (Lev ℚ (familyPlaces fam) E i) ⟶
      contCohomology ℤ (GKS ℚ (familyPlaces fam))
        (CoefMod (MonoidAlgebra ℤ (GammaLevel n × FamG fam))
          (mapAction (familyCoefMapS fam hN hn).toRingHom
            (inverseDeck (R := ℤ) (cycS (famRoots fam hN n))))
          (Lev ℚ (familyPlaces fam) E i)) 1 :=
  cyclotomicK10Map (famRoots fam hN n) (cycS_surjective (famLevel_places fam hN n) _) E i
    (familyCoefMapS fam hN hn).toRingHom

/-- **The target module of `familyK10MapS` is `E[2^i] ⊗ ℤ[Γ_n × G](χ₀ψκ⁻¹)`**: `g` acts on
the group ring by `χ₀(g)[(κ_n g, ψ g)]⁻¹`, with the actual Galois characters `χ₀`, `ψ` and the
real cyclotomic quotient map `κ_n`. -/
theorem familyK10MapS_action (hN : N ≠ 0) (hn : 2 ≤ n) (g : GKS ℚ (familyPlaces fam)) :
    ((mapAction (familyCoefMapS fam hN hn).toRingHom
        (inverseDeck (R := ℤ) (cycS (famRoots fam hN n))) g :
          (MonoidAlgebra ℤ (GammaLevel n × FamG fam))ˣ) :
        MonoidAlgebra ℤ (GammaLevel n × FamG fam)) =
      MonoidAlgebra.single
        (kappaLevel (hasRootsOfUnity_of_primes (twoPow_places fam hN n)) g, famPsi fam hN g)⁻¹
        (famChar fam hN 0 g : ℤ) := by
  have h := weightedMap_transported_action (cycS (famRoots fam hN n))
    ((barMap (supportProduct fam) n).prod (famPsiBar fam hN hn)) (famChi0Bar fam hN hn)
    (fun a => Int.units_mul_self _) g
  rw [familyCoefMapS, familyMap]
  refine h.trans ?_
  rw [MonoidHom.prod_apply, famPsiBar_cycS, famChi0Bar_cycS]
  congr 3
  rw [kappaLevel_eq (F := supportProduct fam) _ (famRoots fam hN n)]
  rfl

/-- Evaluating `Φ_n` at a character `x` of `G` gives the constituent map `[s] ↦ χ_x(s)[s̄]`
(E.2), with `χ_x = χ₀ · (x ∘ ψ)` read through `A_{F,n}`. -/
theorem specialize_familyCoefMapS (hN : N ≠ 0) (hn : 2 ≤ n) (x : FamG fam →* ℤˣ) :
    (weightedMap (MonoidHom.fst (GammaLevel n) (FamG fam))
        (x.comp (MonoidHom.snd (GammaLevel n) (FamG fam)))).comp (familyCoefMapS fam hN hn) =
      weightedMap (barMap _ n) (famChi0Bar fam hN hn * x.comp (famPsiBar fam hN hn)) :=
  specialize_familyMap _ _ _ x

end FamilyCharacters

end ZInQ.Manuscript.AppEK1
