import ZInQKernel.Contrib.OneProof.AppEK1.RetainedCoefficients

/-!
# The retained class `Z_F` of (K1): definitions and (E.2)

For a print `P : KatoRetainedPrint E N`, a binary family `fam` (support `F = supportProduct fam`,
Galois support `S = prime(2NF) = familyPlaces fam`) and the retained smoothing exponent `e`
(manuscript (K5): `c = d_s = 1 + 2^e · 3 N_odd F`), this file **defines** the finite-level classes
and the retained class of (K1) (manuscript tex 7036–7084, (K1) steps 11–13):

* `zLev`: Kato's class at level `F·2^n`, precision `2^i`, omitted support `prime(2·F2^n·N)`, for
  the retained `c = d`;
* `ZFlev k i = Φ_n(Shapiro(zLev))` at `n = k + 2`: the class in
  `H¹_cont(G_{ℚ,S}, ℤ[Γ_n × G](χ₀ψκ⁻¹) ⊗ E[2^i])` (`familyK10MapS`);
* the transition maps `precH1` (precision) and `levelH1` (level `n+1 → n`), and the inverse limit
  `LimH1 ⊆ ∏_{n,i} H¹_cont(G_{ℚ,S}, M_{n,i})` of compatible families of **finite-level torsion
  classes**;
* the rational class is formed only as `(lim_i H(T/2^i)) ⊗ ℚ`: `ratClass` puts `2^{-cE}` on the
  `ℚ` factor of `ℚ ⊗_ℤ LimH1`. No continuous cohomology of a discrete `ℚ`-module is formed (it
  vanishes, `subsingleton_continuousCohomology_of_module_rat`, which would make the later
  comparisons trivially true).

It also proves (E.2): evaluating `Φ_n` at a character `x` of `G` gives `[s] ↦ χ_{h(x)}(s)[s̄]` with
the **full** quadratic Galois character `χ_{h(x)}` (dyadic part included), `famChar`.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
open scoped TensorProduct

attribute [local instance] levTop continuousSMul_lev

section Family

variable {E : WeierstrassCurve ℚ} {N : ℕ} (fam : BinaryFamily N)

/-- The retained smoothing integer of the family, `c = d_s = 1 + 2^e · 3 N_odd F` (K5). -/
abbrev famSmoothing (e : ℕ) : ℕ := retainedSmoothing e N (supportProduct fam)

variable (N) in
/-- The omitted support `prime(2mN)` of Kato's class at level `m`. -/
abbrev omitted (m : ℕ) : Finset ℕ := (2 * m * N).primeFactors

/-- **The retained data are admissible** at every level `m ≠ 0` whose primes divide `2NF`:
`c = d_s` satisfies Kato's conditions for the omitted support `prime(2mN)`. -/
theorem admissible_family (hN : N ≠ 0) {e : ℕ} (he : 1 ≤ e) (hv : N.factorization 2 ≤ e) {m : ℕ}
    (hm : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ 2 * N * supportProduct fam) :
    KatoAdmissible N (familyPlaces fam) (famSmoothing fam e) (famSmoothing fam e) m
      (omitted N m) := by
  have hF := supportProduct_ne_zero fam
  have hcop := coprime_retainedSmoothing (N := N) (F := supportProduct fam) he
  have hc1 : 1 < famSmoothing fam e :=
    one_lt_smoothing (oddPartN_pos hN) (Nat.pos_of_ne_zero hF)
  have hc6 : Nat.Coprime (famSmoothing fam e) 6 :=
    Nat.Coprime.coprime_dvd_right (Dvd.intro (N * supportProduct fam) (by ring)) hcop
  have hcN : famSmoothing fam e ≡ 1 [MOD N] := by
    have h := smoothing_modEq_one_level (e := e) (v := N.factorization 2) (oddPartN N)
      (supportProduct fam) hv
    rwa [oddPartN_spec N] at h
  -- every prime of `2mN` divides `2NF`
  have hprim : ∀ p ∈ omitted N m, p ∣ 2 * N * supportProduct fam := by
    intro p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    rcases (Nat.Prime.dvd_mul hpp).mp hpd with h | h
    · rcases (Nat.Prime.dvd_mul hpp).mp h with h' | h'
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _
      · exact hm p hpp h'
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  refine ⟨hc1, hc1, Nat.coprime_mul_iff_left.mpr ⟨hc6, hc6⟩, hcN, hcN,
    fun p hp => Nat.prime_of_mem_primeFactors hp, ?_, ?_, ?_⟩
  · exact subset_refl _
  · rw [Finset.disjoint_left]
    intro p hp hpc
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hpc
    have hpc' : p ∣ famSmoothing fam e := ((Nat.Prime.dvd_mul hpp).mp hpd).elim id id
    have h6NF : p ∣ 6 * N * supportProduct fam :=
      (hprim p hp).trans (Dvd.intro 3 (by ring))
    exact hpp.one_lt.ne' (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpc' h6NF))
  · exact mem_familyPlaces_of_primes fam hN fun p hp hpd =>
      (Nat.Prime.dvd_mul hp).mp hpd |>.elim (fun h => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
        (fun h => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)

/-- The places of the family level `F·2^n` lie in `S`. -/
theorem famLevel_primes (n : ℕ) :
    ∀ p : ℕ, p.Prime → p ∣ famLevel fam n → p ∣ 2 * N * supportProduct fam :=
  fun _ hp hpm => primes_dvd_of_familyIndex fam dvd_rfl hp hpm

variable (hN : N ≠ 0)

/-! ### The finite-level classes -/

variable (E) in
/-- **Kato's retained class at level `F·2^n`, precision `2^i`** (omitted support `prime(2·F2^n·N)`,
`c = d_s` retained), in `H¹_cont(G_{ℚ(ζ_{F2^n}),S}, E[2^i])`. -/
def zLev (P : KatoRetainedPrint E N) (e n i : ℕ) :
    subgroupH1 (cycS (famRoots fam hN n)).ker (Lev ℚ (familyPlaces fam) E i) :=
  P.z (familyPlaces fam) (famSmoothing fam e) (famSmoothing fam e) (famLevel fam n)
    (famLevel_places fam hN n) (omitted N (famLevel fam n)) i

/-- The action `g ↦ χ₀(g)[(κ_n g, ψ g)]⁻¹` on `ℤ[Γ_n × G]` at `n = k + 2`
(`familyK10MapS_action`). -/
abbrev famAction (k : ℕ) :
    GKS ℚ (familyPlaces fam) →* (MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam))ˣ :=
  mapAction (familyCoefMapS fam hN (Nat.le_add_left 2 k)).toRingHom
    (inverseDeck (R := ℤ) (cycS (famRoots fam hN (k + 2))))

variable (E) in
/-- The finite coefficient module `M_{n,i} = ℤ[Γ_n × G](χ₀ψκ⁻¹) ⊗ E[2^i]`, `n = k + 2`. -/
abbrev FamMod (k i : ℕ) : Type :=
  CoefMod (MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam)) (famAction fam hN k)
    (Lev ℚ (familyPlaces fam) E i)

variable (E) in
/-- **The finite-level retained class** `Φ_n(Shapiro(z_{F2^n}))` at `n = k + 2`, precision `2^i`,
in `H¹_cont(G_{ℚ,S}, M_{n,i})`. -/
def ZFlev (P : KatoRetainedPrint E N) (e k i : ℕ) :
    contCohomology ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k i) 1 :=
  (familyK10MapS fam hN (Nat.le_add_left 2 k) E i).hom (zLev E fam hN P e (k + 2) i)

/-! ### Transition maps and the inverse limit -/

theorem famAction_apply (k : ℕ) (g : GKS ℚ (familyPlaces fam)) :
    ((famAction fam hN k g : (MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam))ˣ) :
        MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam)) =
      MonoidAlgebra.single
        (kappaLevel (hasRootsOfUnity_of_primes (twoPow_places fam hN (k + 2))) g,
          famPsi fam hN g)⁻¹ (famChar fam hN 0 g : ℤ) :=
  familyK10MapS_action fam hN (Nat.le_add_left 2 k) g

/-- `Γ_{n+1} → Γ_n` is compatible with the real cyclotomic quotient maps `κ`. -/
theorem gammaRed_kappaLevel {S : Set (HeightOneSpectrum (𝓞 ℚ))} (n : ℕ)
    (μ : HasRootsOfUnity ℚ S (2 ^ (n + 1))) (μ' : HasRootsOfUnity ℚ S (2 ^ n))
    (g : GKS ℚ S) : gammaRed n (kappaLevel μ g) = kappaLevel μ' g := by
  simp only [kappaLevel, MonoidHom.comp_apply, gammaRed_gammaProj]
  congr 1
  exact unitsMap_cycS (two_pow_dvd_succ n) μ' μ g

theorem levelRing_famAction (k : ℕ) (g : GKS ℚ (familyPlaces fam)) :
    levelRing (k + 2) (FamG fam) (famAction fam hN (k + 1) g : MonoidAlgebra ℤ _) =
      (famAction fam hN k g : MonoidAlgebra ℤ _) := by
  rw [famAction_apply, famAction_apply, levelRing_single]
  simp only [Prod.fst_inv, Prod.snd_inv, map_inv]
  rw [gammaRed_kappaLevel (k + 2) _ (hasRootsOfUnity_of_primes (twoPow_places fam hN (k + 2)))]
  rfl

variable (E) in
/-- **Precision transition** `H¹(G_{ℚ,S}, M_{n,i+1}) → H¹(G_{ℚ,S}, M_{n,i})`. -/
abbrev precH1 (k i : ℕ) :
    contCohomology ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k (i + 1)) 1 ⟶
      contCohomology ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k i) 1 :=
  contCohomologyMap (ContinuousMonoidHom.id _) (precMap E (famAction fam hN k) i)
    continuous_of_discreteTopology (precMap_smul E (famAction fam hN k) i) 1

variable (E) in
/-- **Level transition** `H¹(G_{ℚ,S}, M_{n+1,i}) → H¹(G_{ℚ,S}, M_{n,i})`, induced by the quotient
of group bases `ℤ[Γ_{n+1} × G] → ℤ[Γ_n × G]` (no factor `(1+τ)/2`, no division). -/
abbrev levelH1 (k i : ℕ) :
    contCohomology ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN (k + 1) i) 1 ⟶
      contCohomology ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k i) 1 :=
  contCohomologyMap (ContinuousMonoidHom.id _)
    (coefChange (levelRing (k + 2) (FamG fam)) (famAction fam hN (k + 1)) (famAction fam hN k))
    continuous_of_discreteTopology
    (coefChange_smul _ _ _ (levelRing_famAction fam hN k)) 1

variable (E) in
/-- **The inverse limit** `lim_{n,i} H¹_cont(G_{ℚ,S}, M_{n,i})` of finite-level torsion classes:
the compatible families in the product, for both transition maps. -/
def LimH1 : AddSubgroup (∀ k i : ℕ,
    contCohomology ℤ (GKS ℚ (familyPlaces fam)) (FamMod E fam hN k i) 1) where
  carrier := {x | ∀ k i, (precH1 E fam hN k i).hom (x k (i + 1)) = x k i ∧
    (levelH1 E fam hN k i).hom (x (k + 1) i) = x k i}
  add_mem' {x y} hx hy k i :=
    ⟨by simp only [Pi.add_apply, map_add, (hx k i).1, (hy k i).1],
     by simp only [Pi.add_apply, map_add, (hx k i).2, (hy k i).2]⟩
  zero_mem' k i := ⟨map_zero _, map_zero _⟩
  neg_mem' {x} hx k i :=
    ⟨by simp only [Pi.neg_apply, map_neg, (hx k i).1], by simp only [Pi.neg_apply, map_neg, (hx k i).2]⟩

variable (E) in
/-- **Rational classes** are elements of `ℚ ⊗_ℤ lim_{n,i} H¹(G_{ℚ,S}, M_{n,i})`. -/
abbrev RatLimH1 : Type := ℚ ⊗[ℤ] LimH1 E fam hN

/-- The class `2^{-c} ⊗ z` in `ℚ ⊗_ℤ lim H¹`. -/
def ratScale (c : ℕ) (z : LimH1 E fam hN) : RatLimH1 E fam hN := ((2 : ℚ) ^ c)⁻¹ ⊗ₜ[ℤ] z

/-! ### (E.2): evaluation at a character -/

/-- Evaluation at a character `x` of `G` on group bases, `ℤ[Γ × G] → ℤ[Γ]`,
`[(γ, g)] ↦ x(g)[γ]`. -/
abbrev evalRing {Γ : Type} [CommGroup Γ] (x : Fin fam.b → ZMod 2) :
    MonoidAlgebra ℤ (Γ × FamG fam) →ₐ[ℤ] MonoidAlgebra ℤ Γ :=
  weightedMap (MonoidHom.fst Γ (FamG fam)) ((Pi.evalMonoidHom _ x).comp (MonoidHom.snd Γ (FamG fam)))

/-- The full quadratic character `χ_{h(x)}` read on `A_{F,n} = (ℤ/F2^n)ˣ`, `n ≥ 2`. -/
def famCharBar {n : ℕ} (hn : 2 ≤ n) (x : Fin fam.b → ZMod 2) : AFn (supportProduct fam) n →* ℤˣ :=
  factorCyc (famRoots fam hN n) (cycS_surjective (famLevel_places fam hN n) _) (famChar fam hN x)
    (ker_cycS_le_famChar fam hN hn x)

theorem famCharBar_cycS {n : ℕ} (hn : 2 ≤ n) (x : Fin fam.b → ZMod 2)
    (σ : GKS ℚ (familyPlaces fam)) :
    famCharBar fam hN hn x (cycS (famRoots fam hN n) σ) = famChar fam hN x σ :=
  factorCyc_apply _ _ _ _ σ

/-- `χ̄₀ · (x ∘ ψ̄) = χ̄_{h(x)}` on `A_{F,n}`. -/
theorem famChi0Bar_mul_eval {n : ℕ} (hn : 2 ≤ n) (x : Fin fam.b → ZMod 2) :
    famChi0Bar fam hN hn * (Pi.evalMonoidHom _ x).comp (famPsiBar fam hN hn) =
      famCharBar fam hN hn x := by
  refine factorCyc_unique _ _ _ _ _ ?_
  ext σ
  simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, famChi0Bar_cycS, famPsiBar_cycS,
    Pi.evalMonoidHom_apply]
  rw [famChar_eq fam hN x σ]

/-- **(E.2)**: evaluating `Φ_n` at `x` gives the scalar coefficient map
`[s] ↦ χ_{h(x)}(s)[s̄]`, `s̄ ∈ Γ_n`, with the full quadratic character (its dyadic part included;
no sign projector), for every `n ≥ 2`. -/
theorem e2 {n : ℕ} (hn : 2 ≤ n) (x : Fin fam.b → ZMod 2) :
    (evalRing fam x).comp (familyCoefMapS fam hN hn) =
      weightedMap (barMap (supportProduct fam) n) (famCharBar fam hN hn x) := by
  rw [← famChi0Bar_mul_eval]
  exact specialize_familyCoefMapS fam hN hn (Pi.evalMonoidHom _ x)

/-- (E.2) on group basis elements. -/
theorem e2_single {n : ℕ} (hn : 2 ≤ n) (x : Fin fam.b → ZMod 2) (s : AFn (supportProduct fam) n) :
    evalRing fam x (familyCoefMapS fam hN hn (MonoidAlgebra.single s 1)) =
      MonoidAlgebra.single (barMap _ n s) (famCharBar fam hN hn x s : ℤ) := by
  have h := congrArg (fun φ => φ (MonoidAlgebra.single s 1)) (e2 fam hN hn x)
  simp only [AlgHom.comp_apply] at h
  rw [h, weightedMap_single, one_mul]

end Family

end ZInQ.Manuscript.AppEK1
