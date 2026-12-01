import ZInQKernel.Contrib.OneProof.Ms7E14.CochainComparison
import ZInQKernel.Contrib.CloudB3RC53.RankCounts.GlobalPrints
import ZInQKernel.Contrib.CloudB3RC53.RankCounts.Inflation
import ZInQKernel.Contrib.RC53Assist.CalibrationShape.CalibrationDischarge

/-!
# Milne ADT I.4.10(c): one input instead of two

`RankCounts.MilneADT_I_4_10_totallyComplex` (Mathlib's homogeneous `continuousCohomology`,
`𝔽₂`-representations of `G_{K,S}`, `S` containing the primes above `2`) and
`CalibrationShape.MilneGlobalDimensionTwo` (standard continuous inhomogeneous cochains with
`ℤ`-coefficients, any finite discrete `G_{K,S}`-module whose order is invertible outside `S`, the
cohomology read in the `ℤ`-indexed complex) are the same printed clause, Milne, *Arithmetic
Duality Theorems*, 2nd ed., Theorem I.4.10(c), p. 57, for a totally complex `K`.

This file proves the first from the second (`milneADT_I_4_10_totallyComplex_of_globalDimensionTwo`),
so `MilneGlobalDimensionTwo` is the only input that remains. The steps:

* `G_{K,S}` is compact (`IsGalois`, from normality and characteristic zero);
* `continuousCohomology n M ≅ contCohomology (ZMod 2) G_{K,S} M n` (`contCohomologyLinearEquiv`);
* for a `ZMod 2`-module the `ℤ`- and `ZMod 2`-coefficient continuous cochain complexes have the
  same cochains and the same differentials, so they are exact at the same degrees;
* the `ℤ`-indexed reading `natCx` of a complex has the same exactness in degrees `≥ 1`;
* a finite `𝔽₂`-module has order `2^d`, so the order condition reduces to `S ⊇ {v ∣ 2}`.

All declarations are proved.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E14

open CategoryTheory NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.RankCounts ZInQ.Contrib.CloudB3RC53.PairedFunctional

/-! ### Exactness and vanishing of homology -/

/-- For a cochain complex of modules indexed by `ℕ`, the degree-`n + 1` homology vanishes as soon
as every cocycle is a coboundary. -/
theorem subsingleton_homology_of_exact {k : Type} [CommRing k] (C : CochainComplex (ModuleCat k) ℕ)
    (n : ℕ) (h : ∀ x : C.X (n + 1), (C.d (n + 1) (n + 2)).hom x = 0 →
      ∃ y : C.X n, (C.d n (n + 1)).hom y = x) :
    Subsingleton (C.homology (n + 1)) := by
  have hex : C.ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff' C n (n + 1) (n + 2) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact h x hx
  exact (ModuleCat.isZero_iff_subsingleton).1 hex.isZero_homology

/-- Conversely, vanishing of the degree-`n + 1` homology of a complex indexed by `ℤ` makes every
cocycle a coboundary. -/
theorem exact_of_subsingleton_homology_int {k : Type} [CommRing k]
    (C : CochainComplex (ModuleCat k) ℤ) (n : ℤ) (h : Subsingleton (C.homology n)) :
    ∀ x : C.X n, (C.d n (n + 1)).hom x = 0 → ∃ y : C.X (n - 1), (C.d (n - 1) n).hom y = x := by
  have hex : C.ExactAt n :=
    (HomologicalComplex.exactAt_iff_isZero_homology C n).2
      ((ModuleCat.isZero_iff_subsingleton).2 h)
  rw [HomologicalComplex.exactAt_iff' C (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  exact hex

/-- The differentials of the `ℤ`-indexed reading in nonnegative degrees. -/
theorem toCC_natCx_d {k : Type} [CommRing k] (C : CochainComplex (ModuleCat k) ℕ) (a b : ℕ)
    (h : (a : ℤ) + 1 = b) (x : C.X a) :
    ((natCx C).toCC.d (a : ℤ) (b : ℤ)).hom x = (C.d a b).hom x := by
  change (if h' : (a : ℤ) + 1 = b then ModuleCat.ofHom ((natCx C).d a b h') else 0).hom x = _
  rw [dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-- The `ℤ`-indexed reading of an `ℕ`-indexed complex: vanishing of its homology in a degree
`n + 1 ≥ 1` makes every cocycle of the original complex in degree `n + 1` a coboundary. -/
theorem exact_of_natCx {k : Type} [CommRing k] (C : CochainComplex (ModuleCat k) ℕ) (n : ℕ)
    (h : Subsingleton ((natCx C).toCC.homology ((n + 1 : ℕ) : ℤ))) :
    ∀ x : C.X (n + 1), (C.d (n + 1) (n + 2)).hom x = 0 →
      ∃ y : C.X n, (C.d n (n + 1)).hom y = x := by
  intro x hx
  have hex : (natCx C).toCC.ExactAt ((n + 1 : ℕ) : ℤ) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((ModuleCat.isZero_iff_subsingleton).2 h)
  rw [HomologicalComplex.exactAt_iff' _ (n : ℤ) ((n + 1 : ℕ) : ℤ) ((n + 2 : ℕ) : ℤ)
    (by simp) (by simp; ring), ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨y, hy⟩ := hex (x : C.X (n + 1)) (by
    change ((natCx C).toCC.d ((n + 1 : ℕ) : ℤ) ((n + 2 : ℕ) : ℤ)).hom x = 0
    rw [toCC_natCx_d C (n + 1) (n + 2) (by push_cast; ring)]
    exact hx)
  refine ⟨y, ?_⟩
  have := toCC_natCx_d C n (n + 1) (by push_cast; ring) y
  exact this.symm.trans hy

/-! ### `ℤ`- versus `ZMod 2`-coefficients -/

section Coeff

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction G M]
  [SMulCommClass G (ZMod 2) M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

omit [DistribMulAction G M] [SMulCommClass G (ZMod 2) M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul G M] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem zmod2_pow_smul (j : ℕ) (m : M) : ((-1 : ZMod 2) ^ j) • m = ((-1 : ℤ) ^ j) • m := by
  rw [← Int.cast_smul_eq_zsmul (ZMod 2)]
  push_cast
  rfl

/-- A `ZMod 2`-coefficient continuous cochain, read with `ℤ`-coefficients. -/
def toInt {m : ℕ} (x : (contCochains (ZMod 2) G M).X m) : (contCochains ℤ G M).X m := by
  refine ⟨?_, ?_⟩
  · exact (contFun x : (Fin m → G) → M)
  · exact x.2

/-- A `ℤ`-coefficient continuous cochain, read with `ZMod 2`-coefficients. -/
def ofInt {m : ℕ} (x : (contCochains ℤ G M).X m) : (contCochains (ZMod 2) G M).X m := by
  refine ⟨?_, ?_⟩
  · exact (contFun x : (Fin m → G) → M)
  · exact x.2

theorem toInt_ofInt {m : ℕ} (x : (contCochains ℤ G M).X m) : toInt (ofInt x) = x := rfl

theorem ofInt_toInt {m : ℕ} (x : (contCochains (ZMod 2) G M).X m) : ofInt (toInt x) = x := rfl

/-- The two coefficient rings give the same differential. -/
theorem toInt_d (m : ℕ) (x : (contCochains (ZMod 2) G M).X m) :
    toInt (((contCochains (ZMod 2) G M).d m (m + 1)).hom x) =
      ((contCochains ℤ G M).d m (m + 1)).hom (toInt x) := by
  apply contCochains_ext
  intro g
  change contFun (((contCochains (ZMod 2) G M).d m (m + 1)).hom x) g = _
  refine (contCochains_d_apply m x g).trans (Eq.trans ?_ (contCochains_d_apply m (toInt x) g).symm)
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact zmod2_pow_smul _ _

theorem exact_zmod2_of_int (n : ℕ)
    (h : ∀ x : (contCochains ℤ G M).X (n + 1),
      ((contCochains ℤ G M).d (n + 1) (n + 2)).hom x = 0 →
        ∃ y : (contCochains ℤ G M).X n, ((contCochains ℤ G M).d n (n + 1)).hom y = x) :
    ∀ x : (contCochains (ZMod 2) G M).X (n + 1),
      ((contCochains (ZMod 2) G M).d (n + 1) (n + 2)).hom x = 0 →
        ∃ y : (contCochains (ZMod 2) G M).X n,
          ((contCochains (ZMod 2) G M).d n (n + 1)).hom y = x := by
  intro x hx
  have hx' : ((contCochains ℤ G M).d (n + 1) (n + 2)).hom (toInt x) = 0 := by
    rw [← toInt_d, hx]
    rfl
  obtain ⟨y, hy⟩ := h (toInt x) hx'
  refine ⟨ofInt y, ?_⟩
  have e := toInt_d n (ofInt y)
  rw [toInt_ofInt, hy] at e
  rw [← ofInt_toInt (((contCochains (ZMod 2) G M).d n (n + 1)).hom (ofInt y)), e, ofInt_toInt]

end Coeff

/-! ### The bridge -/

/-- `K_S/K` is Galois for a number field `K`. -/
instance isGalois_unramifiedOutside (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) : IsGalois K (unramifiedOutside K S) :=
  IsGalois.mk

/-- A nonzero finite `𝔽₂`-module has order `2^d`; a prime containing that order contains `2`. -/
theorem two_mem_of_card_mem (K : Type) [Field K] [NumberField K] (V : Type) [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] (v : HeightOneSpectrum (𝓞 K))
    (h : ((Nat.card V : ℕ) : 𝓞 K) ∈ v.asIdeal) : (2 : 𝓞 K) ∈ v.asIdeal := by
  have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at h
  push_cast at h
  exact v.isPrime.mem_of_pow_mem _ h

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- **Milne ADT I.4.10(c) in Mathlib's homogeneous encoding follows from the standard-cochain
encoding** `MilneGlobalDimensionTwo`. After this, `MilneADT_I_4_10_totallyComplex` is no longer an
input. -/
theorem milneADT_I_4_10_totallyComplex_of_globalDimensionTwo
    (hcd : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo) :
    MilneADT_I_4_10_totallyComplex := by
  intro K _ _ hK S hS hS2 M hfin hdisc hcont n hn
  have : ContinuousSMul (GaloisGroupS K S) M.V := ⟨hcont⟩
  let : DistribMulAction (ZInQ.Manuscript.RC.SelmerComplex.GKS K S) M.V := TopRep.distribMulAction M
  have : ContinuousSMul (ZInQ.Manuscript.RC.SelmerComplex.GKS K S) M.V := ⟨hcont⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : Subsingleton (contCohomology (ZMod 2) (GaloisGroupS K S) M.V (m + 1)) := by
    apply subsingleton_homology_of_exact
    apply exact_zmod2_of_int m
    apply exact_of_natCx
    have hord : ∀ v : HeightOneSpectrum (𝓞 K), ((Nat.card M.V : ℕ) : 𝓞 K) ∈ v.asIdeal →
        v ∈ S := fun v hv => hS2 v (two_mem_of_card_mem K M.V v hv)
    exact hcd K hK S hS M.V hfin hord ((m + 1 : ℕ) : ℤ) (by push_cast; omega)
  exact (contCohomologyLinearEquiv M (m + 1)).symm.toEquiv.subsingleton

end ZInQ.Contrib.OneProof.Ms7E14
