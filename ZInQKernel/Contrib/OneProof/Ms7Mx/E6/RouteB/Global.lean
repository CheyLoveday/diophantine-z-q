import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.RouteB.Local
import ZInQKernel.Contrib.OneProof.Ms7E14.GlobalDimBridge

/-!
# Route B, step 3: global third cohomology of the stage module vanishes

From the cited row `MilneGlobalDimensionTwo` (Milne, *Arithmetic Duality Theorems*, I.4.10(c):
`H^r(G_S, M) = 0` for `r ≥ 3`, `K` totally imaginary, `S` finite, `#M` an `S`-unit), stated for
`ℤ`-coefficient continuous cochains: every `3`-cocycle of the stage coefficient module with
coefficients in the stage ring is a coboundary. The comparison of coefficient rings follows the
`𝔽₂` case of `Ms7E14.GlobalDimBridge`; the order of the stage module is a power of `2`.

* `exact_ring_of_int` (PROVED): exactness of continuous cochains over `ℤ` gives it over `R`;
* `two_mem_of_two_pow_smul` (PROVED): a prime containing the order of a group killed by `2ⁿ`
  contains `2`;
* **`globalH3At_of_milne`** (PROVED): `MilneGlobalDimensionTwo → GlobalH3At P s'` in the
  setting of the stage complex.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E6

open NumberField IsDedekindDomain
open ZInQ.Manuscript.MsEq35 ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped PowerSeries.WithPiTopology

section Coeff

variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module R M] [DistribMulAction G M]
  [SMulCommClass G R M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

omit [DistribMulAction G M] [SMulCommClass G R M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul G M] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The signs of the differential agree over `R` and over `ℤ`. Kind: PROVED. -/
theorem neg_one_pow_smul_int (j : ℕ) (m : M) : ((-1 : R) ^ j) • m = ((-1 : ℤ) ^ j) • m := by
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- An `R`-coefficient continuous cochain, read with `ℤ`-coefficients. -/
def cochToInt {m : ℕ} (x : (contCochains R G M).X m) : (contCochains ℤ G M).X m := by
  refine ⟨?_, ?_⟩
  · exact (contFun x : (Fin m → G) → M)
  · exact x.2

/-- A `ℤ`-coefficient continuous cochain, read with `R`-coefficients. -/
def cochOfInt {m : ℕ} (x : (contCochains ℤ G M).X m) : (contCochains R G M).X m := by
  refine ⟨?_, ?_⟩
  · exact (contFun x : (Fin m → G) → M)
  · exact x.2

theorem cochToInt_ofInt {m : ℕ} (x : (contCochains ℤ G M).X m) :
    cochToInt (cochOfInt (R := R) x) = x := rfl

theorem cochOfInt_toInt {m : ℕ} (x : (contCochains R G M).X m) : cochOfInt (cochToInt x) = x :=
  rfl

/-- The two coefficient rings give the same differential. Kind: PROVED. -/
theorem cochToInt_d (m : ℕ) (x : (contCochains R G M).X m) :
    cochToInt (((contCochains R G M).d m (m + 1)).hom x) =
      ((contCochains ℤ G M).d m (m + 1)).hom (cochToInt x) := by
  apply contCochains_ext
  intro g
  change contFun (((contCochains R G M).d m (m + 1)).hom x) g = _
  refine (contCochains_d_apply m x g).trans
    (Eq.trans ?_ (contCochains_d_apply m (cochToInt x) g).symm)
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact neg_one_pow_smul_int _ _

/-- **Exactness over `ℤ` gives exactness over `R`** for continuous cochains. Kind: PROVED. -/
theorem exact_ring_of_int (n : ℕ)
    (h : ∀ x : (contCochains ℤ G M).X (n + 1),
      ((contCochains ℤ G M).d (n + 1) (n + 2)).hom x = 0 →
        ∃ y : (contCochains ℤ G M).X n, ((contCochains ℤ G M).d n (n + 1)).hom y = x) :
    ∀ x : (contCochains R G M).X (n + 1),
      ((contCochains R G M).d (n + 1) (n + 2)).hom x = 0 →
        ∃ y : (contCochains R G M).X n, ((contCochains R G M).d n (n + 1)).hom y = x := by
  intro x hx
  have hx' : ((contCochains ℤ G M).d (n + 1) (n + 2)).hom (cochToInt x) = 0 := by
    rw [← cochToInt_d, hx]
    rfl
  obtain ⟨y, hy⟩ := h (cochToInt x) hx'
  refine ⟨cochOfInt y, ?_⟩
  have e := cochToInt_d n (cochOfInt (R := R) y)
  rw [cochToInt_ofInt, hy] at e
  rw [← cochOfInt_toInt (((contCochains R G M).d n (n + 1)).hom (cochOfInt y)), e,
    cochOfInt_toInt]

end Coeff

/-- A prime containing the order of a finite group killed by `2ⁿ` contains `2`. Kind: PROVED. -/
theorem two_mem_of_two_pow_smul (K : Type) [Field K] [NumberField K] (V : Type) [AddCommGroup V]
    [Finite V] (n : ℕ) (hV : ∀ m : V, (2 ^ n : ℕ) • m = 0) (v : HeightOneSpectrum (𝓞 K))
    (h : ((Nat.card V : ℕ) : 𝓞 K) ∈ v.asIdeal) : (2 : 𝓞 K) ∈ v.asIdeal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (Multiplicative V) := fun g => ⟨n, by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    exact hV _⟩
  obtain ⟨k, hk⟩ := hp.exists_card_eq
  have hk' : Nat.card V = 2 ^ k := hk
  rw [hk'] at h
  push_cast at h
  exact v.isPrime.mem_of_pow_mem _ h

/-- `2^s = 0` in the stage ring `A_s = Λ/(2^s, t^s)`. Kind: PROVED. -/
theorem stageRing_two_pow (s : ℕ) : (2 : StageRing s) ^ s = 0 := by
  have hm := (Ideal.Quotient.eq_zero_iff_mem (I := stageIdeal s)).2
    (Ideal.subset_span (Set.mem_insert _ _))
  have h2 : (2 : StageRing s) = Ideal.Quotient.mk (stageIdeal s) 2 := (map_ofNat _ 2).symm
  exact (congrArg (· ^ s) h2).trans ((map_pow _ _ _).symm.trans hm)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h k : ℤ} (P : RIPresentation ℓ h k)

omit [(Ecurve ℓ).IsElliptic] in
/-- The stage coefficient module is killed by `2^s`. Kind: PROVED. -/
theorem riM_two_pow_smul (s : ℕ) (m : riM P s s) : (2 ^ s : ℕ) • m = 0 := by
  have h0 : ((2 ^ s : ℕ) : StageRing s) = 0 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact stageRing_two_pow s
  rw [← Nat.cast_smul_eq_nsmul (StageRing s), h0]
  exact zero_smul (StageRing s) m

/-- **Global third cohomology of the stage module vanishes** (Milne, ADT I.4.10(c), through the
row `MilneGlobalDimensionTwo`), in the setting of the stage complex: `K` has no real place, `S₀ s`
is finite and contains the places above `2`. Kind: PROVED. -/
theorem globalH3At_of_milne (hcd : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (s' : ℕ) (hK : ∀ w : InfinitePlace P.K, w.IsComplex)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 P.K), (2 : 𝓞 P.K) ∈ v.asIdeal → v ∈ P.S₀ (s' + 1))
    (hfin : (P.S₀ (s' + 1)).Finite) : GlobalH3At P s' := by
  have hord : ∀ v : HeightOneSpectrum (𝓞 P.K),
      ((Nat.card (riM P (s' + 1) (s' + 1)) : ℕ) : 𝓞 P.K) ∈ v.asIdeal → v ∈ P.S₀ (s' + 1) :=
    fun v hv => h2 v (two_mem_of_two_pow_smul P.K _ (s' + 1) (riM_two_pow_smul P (s' + 1)) v hv)
  have hsub := hcd P.K ⟨hK⟩ (P.S₀ (s' + 1)) hfin (riM P (s' + 1) (s' + 1)) inferInstance hord
    ((2 + 1 : ℕ) : ℤ) (by norm_num)
  have hint := ZInQ.Contrib.OneProof.Ms7E14.exact_of_natCx
    (contCochains ℤ (GKS P.K (P.S₀ (s' + 1))) (riM P (s' + 1) (s' + 1))) 2 hsub
  intro g hg
  exact exact_ring_of_int 2 hint g hg

end ZInQ.Contrib.OneProof.Ms7Mx.E6
