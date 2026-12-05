import ZInQKernel.Contrib.OneProof.RC.EvenUpperCubes.Application
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.X_RC53Assist_EvenUpper_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_AuxInputs_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenUpperCubes.Application` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.EvenUpperCubes

open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols Wiring
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary ZInQ.Contrib.RC53Assist.AuxFactor
attribute [local instance] Nat.fact_prime_two
variable {ℓ : ℕ} {W : WData ℓ} {C : Even.CentralNormalizationNC (Ecurve ℓ)}
/-- Construct a cube from the reading at the base total type. The rank
premise of the downstream scalar comparison is unnecessary here. -/
theorem sourceCubesAt_of_readingNC (hS : SupportSpec W) (P : SourceFamilyNC W C)
    (hN : 0 < N₀ ℓ) (hlevel : ∀ p : ℕ, p.Prime → p ∣ N₀ ℓ → p ∈ W.S)
    {d : ℤ} (hd : SourcePartitionable (withPartitionCertificate W hS (symbolFamilyNC P hS))
      (evenTypes W.S hS.1) (symbolFamilyNC P hS) d)
    (a : ℕ → ℚ_[2]) (δ : ℤ) (F : ℕ → Prop)
    (hread : symbolFamilyNC P hS (primeConfig d.natAbs.primeFactors (evenTypes W.S hS.1).typ).total =
      symb (evenTypes W.S hS.1) (coeffReading a δ F))
    (hfactor : ∀ B, FixedUFactorization (evenTypes W.S hS.1) (coeffReading a δ F) B)
    (hrules : CoefficientRules (evenSign W.S)
      (symb (evenTypes W.S hS.1) (coeffReading a δ F))) (b : ℕ) :
    ∃ fam : Even.BinaryFamily (N₀ ℓ), b ≤ fam.b ∧ fam.h 0 = d ∧
      (∀ x, ∀ p ∈ d.natAbs.primeFactors, (p : ℤ) ∣ fam.h x) ∧
      (∀ x, (primeConfig (fam.h x).natAbs.primeFactors (evenTypes W.S hS.1).typ).total =
        (primeConfig d.natAbs.primeFactors (evenTypes W.S hS.1).typ).total) ∧
      ∀ x, x ≠ 0 → SourceUnit (withPartitionCertificate W hS (symbolFamilyNC P hS))
        (evenTypes W.S hS.1) (symbolFamilyNC P hS) (fam.h x) := by
  obtain ⟨⟨hneg, hsf, havoid⟩, hpart⟩ := hd
  have hc : d.natAbs.Coprime (conductor W.S) :=
    (coprime_conductor hS.1 hS.2.1 _).2
      (fun p hp hpd => havoid p hp (Int.natCast_dvd.mpr hpd))
  have hgood : ∀ p ∈ d.natAbs.primeFactors, (evenTypes W.S hS.1).Good p ∧
      Nat.Coprime p (N₀ ℓ) := by
    intro p hp
    have hg := good_primeFactors hS.1 hc p hp
    exact ⟨hg, (Nat.Prime.coprime_iff_not_dvd hg.1).2 fun h =>
      havoid p (hlevel p hg.1 h) (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))⟩
  rw [hread] at hpart
  obtain ⟨fam, _, hb, hbase, _, hdiv, htotal, hunit⟩ :=
    realized_cubes_with_total (evenTypes W.S hS.1) a δ F hfactor hrules
      (fun q _ hq => evenTypes_typ_one hS q hq) W.S hS.1 hN d hneg hsf havoid hgood hpart
      (max b 1) (le_max_right _ _)
  refine ⟨fam, hb ▸ le_max_left _ _, hbase, hdiv, htotal, fun x hx => ?_⟩
  obtain ⟨hn, ha, hu⟩ := hunit x hx
  refine ⟨⟨hn, fam.sqfree x, ha⟩, ?_⟩
  rw [htotal x, hread]
  exact hu

/-- The App F comparisons on each actual reference source. Both assertions
use the same reading as the auxiliary-factor assembly. -/
def SourceRulesNC (hS : SupportSpec W) (P : SourceFamilyNC W C) : Prop :=
  ∀ τ (h : HasReference W τ),
    (∀ B, FixedUFactorization (evenTypes W.S hS.1) (P τ h).reading B) ∧
    CoefficientRules (evenSign W.S) ((P τ h).symbol hS)

/-- The installed certificate itself guarantees that its base total type
has a reference. This applies across the merged family's entire filter. -/
theorem sourceCubeInputs_of_sourceFamilyNC (hS : SupportSpec W) (P : SourceFamilyNC W C)
    (hRules : SourceRulesNC hS P) (hN : 0 < N₀ ℓ)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ N₀ ℓ → p ∈ W.S) :
    SourceCubeInputs (withPartitionCertificate W hS (symbolFamilyNC P hS))
      (evenTypes W.S hS.1) (symbolFamilyNC P hS) := by
  classical
  intro d hd _ b
  let τ := (primeConfig d.natAbs.primeFactors (evenTypes W.S hS.1).typ).total
  have hRef : HasReference W τ := by
    by_contra hn
    obtain ⟨_, S, _, hu⟩ := hd.2
    change symbolFamilyNC P hS τ ((primeConfig d.natAbs.primeFactors
      (evenTypes W.S hS.1).typ).contractBy S) = 1 at hu
    rw [symbolFamilyNC, dite_eq_right hn] at hu
    exact zero_ne_one hu
  have hr : symbolFamilyNC P hS τ = (P τ hRef).symbol hS := by
    rw [symbolFamilyNC, dite_eq_left hRef]
  exact sourceCubesAt_of_readingNC hS P hN hlevel hd
    (fun D => ((P τ hRef).r D : ℚ_[2])) (P τ hRef).δ (evenFilter W.S τ)
    hr (hRules τ hRef).1 (hRules τ hRef).2 b

/-- The square identity at the very same source and its chosen depth
gives (3.3a) at every observed unit of the merged family. -/
theorem units33a_of_sourceFamilyNC (hS : SupportSpec W) (P : SourceFamilyNC W C)
    (hCW : C.Lstar = W.Lstar) (hRules : SourceRulesNC hS P) :
    ∃ C₀ : ℤ, Units33a (withPartitionCertificate W hS (symbolFamilyNC P hS))
      (SourceUnit (withPartitionCertificate W hS (symbolFamilyNC P hS))
        (evenTypes W.S hS.1) (symbolFamilyNC P hS)) C₀ := by
  classical
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  let U : SqClass (conductor W.S) → ℤ → Prop := fun τ d =>
    SourceUnit (withPartitionCertificate W hS (symbolFamilyNC P hS))
      (evenTypes W.S hS.1) (symbolFamilyNC P hS) d ∧
    (primeConfig d.natAbs.primeFactors (evenTypes W.S hS.1).typ).total = τ
  have hbounds : ∀ τ, ∃ B, Units33a (withPartitionCertificate W hS (symbolFamilyNC P hS)) (U τ) B := by
    intro τ
    by_cases hRef : HasReference W τ
    · let Q := P τ hRef
      refine ⟨2 * Q.δ + padicValRat 2 (W.Lstar (-(Q.D₀ : ℤ))), ?_⟩
      intro d ⟨hd, ht⟩
      have hsf := Int.squarefree_natAbs.mpr hd.1.2.1
      have hc := (coprime_conductor hS.1 hS.2.1 _).2
        (fun p hp hpd => hd.1.2.2 p hp (Int.natCast_dvd.mpr hpd))
      have hv := hd.2
      rw [ht, symbolFamilyNC, dite_eq_left hRef, Q.symbol_primeFactors hS (hRules τ hRef).1 hsf hc] at hv
      unfold coeffSymbol at hv
      split_ifs at hv with hu
      · obtain ⟨hF, hne, hval⟩ := hu
        change (Q.r d.natAbs : ℚ_[2]) ≠ 0 at hne
        have hr : Q.r d.natAbs ≠ 0 := by exact_mod_cast hne
        have hvr : padicValRat 2 (Q.r d.natAbs) = Q.δ + (d.natAbs.primeFactors.card : ℤ) := by
          change Padic.valuation (Q.r d.natAbs : ℚ_[2]) = _ at hval
          rwa [Padic.valuation_ratCast] at hval
        have hneg := hd.1.1
        have he : -(d.natAbs : ℤ) = d := by
          rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega : 0 ≤ -d), neg_neg]
        have hsquare := (Q.coeff d.natAbs hF).2
        rw [hCW, he] at hsquare
        have hLd : W.Lstar d ≠ 0 := by
          intro h0
          exact (pow_ne_zero 2 hr) (by rw [hsquare, h0, zero_div])
        have hcal := congrArg (padicValRat 2) hsquare
        rw [padicValRat.pow, padicValRat.div hLd Q.nonzero] at hcal
        have hcal' : 2 * padicValRat 2 (Q.r d.natAbs) =
            padicValRat 2 (W.Lstar d) - padicValRat 2 (W.Lstar (-(Q.D₀ : ℤ))) := by
          exact_mod_cast hcal
        have hω : (d.natAbs.primeFactors.card : ℤ) = (omega d : ℤ) :=
          EvenUpper.even_omega_eq d
        exact ⟨hneg.ne, hLd, by dsimp only [withPartitionCertificate]; linarith⟩
      · exact (zero_ne_one hv).elim
    · refine ⟨0, fun d ⟨hd, ht⟩ => ?_⟩
      have hv := hd.2
      rw [ht, symbolFamilyNC, dite_eq_right hRef] at hv
      exact (zero_ne_one hv).elim
  choose B hB using hbounds
  refine ⟨∑ τ, max (B τ) 0, fun d hd => ?_⟩
  exact units33a_of_finite_sources U B hB d
    ⟨(primeConfig d.natAbs.primeFactors (evenTypes W.S hS.1).typ).total, hd, rfl⟩

end ZInQ.Manuscript.RC.EvenUpperCubes
