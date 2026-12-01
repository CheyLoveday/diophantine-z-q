import ZInQKernel.Contrib.CloudB3RC53.GenuineInst.LocalSum
import ZInQKernel.Contrib.CloudB3RC53.GenuineInst.NatHomology
import ZInQKernel.Contrib.CloudB3RC53.GenuineInst.CoefResidual
import ZInQKernel.Contrib.CloudB3RC53.RankCounts.ResidualCountsKummer
import ZInQKernel.Contrib.CloudB3RC53.RankCounts.Genus.Final
import ZInQKernel.Contrib.RC53Assist.ResidualBounds.StageBounds
import ZInQKernel.Contrib.CloudB3E1RingClass.CurveData

/-!
# Support-uniform residual counts for the fixed binary coefficient module

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-residual-bound` (tex 4453–4648; PDF p. 61):
the global estimate (tex 4478–4533: Kummer theory, genus theory, Milne ADT I.4.10 and I.5.1) and
the local cohomology of `W = E[2] = 𝔽₂²` (tex 4544–4550: Milne ADT I.2.3 and I.2.8,
`(h⁰, h¹, h²)(K_w, W) = (2, 4 + 2d_w, 2)`).

The producer bound `oldSelmerRankBound` of the standard-old family is a sum of a global term
`fixedGlobalRankBound K S Mb`, a local term `fixedLocalRankBound K S Mb` and one term per place, all
for the residual module `Mb = inflatedResidualModule hS W` (the two-torsion `E(K_{S₀})[2]` inflated
to `G_{K,S}`). Each of these depends on the support. This file bounds them by constants that depend
on the support only through its cardinality, for an imaginary quadratic `K = ℚ(√k)` and a curve
with rational two-torsion:

* `finrank_natCx_homology` (PROVED): the extension by zero has the cohomology of the `ℕ`-indexed
  complex in degrees `≥ 0`;
* `finrank_natCx_triv_eq` (PROVED): continuous cochains with two isomorphic trivial modules have
  cohomology of the same ranks;
* `wgen_finrank_le` (PROVED from Milne ADT I.4.10 and I.5.1): `dim Hⁿ(G_{K,S}, 𝔽₂²) ≤ 2(|S| + r)`
  in every degree, `r` the number of ramified rational primes (Kummer count `h1F2_eq` and genus
  bound `genusBound_proof`, both already PROVED in the tree);
* `localTriv_dims_le` (PROVED from Milne ADT I.2.3 and I.2.8): `dim Hⁿ(K_v, 𝔽₂²) ≤ 8` for
  `n ≤ 2`, uniformly in the place (`d_v ≤ 2` by the fundamental identity);
* `inflated_smul_eq`, `torsTwoLinear` (PROVED): for `W = cubicCurve e₁ e₂ e₃` the module `Mb` has
  trivial action and is `𝔽₂²`;
* **`fixedGlobalRankBound_le`**, **`oldLocalRankMaximum_le`**, **`fixedLocalRankBound_le`**
  (PROVED): `≤ 2(|S| + r)`, `≤ 8`, `≤ 8 |S|`.

Kinds: PROVED (from the named prints).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.GenuineInst
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness)
open ZInQ.Manuscript.RC.Limits (trivialGaloisRep local_cohomology_dims MilneADT_I_2_8
  MilneADT_I_2_3_trivial)

local instance pinnedScalarEquiv_forward {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    RingHomInvPair (e : R →+* S) (e.symm : S →+* R) := RingHomInvPair.of_ringEquiv e

local instance pinnedScalarEquiv_backward {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    RingHomInvPair (e.symm : S →+* R) (e : R →+* S) := by
  simpa only [RingEquiv.symm_symm] using RingHomInvPair.of_ringEquiv e.symm

/-! ### Cohomology of the extension by zero -/

/-- The extension by zero has the cohomology of the `ℕ`-indexed complex in degrees `≥ 0`.
Kind: PROVED. -/
theorem finrank_natCx_homology {k : Type} [CommRing k] (C : CochainComplex (ModuleCat.{0} k) ℕ)
    (n : ℕ) :
    Module.finrank k ((natCx C).toCC.homology (n : ℤ)) = Module.finrank k (C.homology n) := by
  cases n with
  | zero => exact (natH0Iso C).toLinearEquiv.finrank_eq
  | succ m => exact (natPositiveHomologyIso C m).toLinearEquiv.finrank_eq

/-- Negative degrees of the extension by zero have rank zero. Kind: PROVED. -/
theorem finrank_natCx_homology_neg {k : Type} [CommRing k] [Nontrivial k] (C : CochainComplex (ModuleCat.{0} k) ℕ)
    (n : ℤ) (hn : n < 0) : Module.finrank k ((natCx C).toCC.homology n) = 0 := by
  have := natCx_homology_subsingleton_neg C n hn
  exact Module.finrank_zero_of_subsingleton

/-! ### Trivial coefficients -/

section Triv

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M N : Type} [AddCommGroup M] [Module (ZMod 2) M] [DistribMulAction G M]
  [SMulCommClass G (ZMod 2) M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
  [AddCommGroup N] [Module (ZMod 2) N] [DistribMulAction G N]
  [SMulCommClass G (ZMod 2) N] [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul G N]

/-- **Two isomorphic modules with trivial action have continuous cochains of the same cohomology
ranks.** Kind: PROVED. -/
theorem finrank_natCx_triv_eq (hM : ∀ (g : G) (m : M), g • m = m)
    (hN : ∀ (g : G) (x : N), g • x = x) (e : M ≃ₗ[ZMod 2] N) (n : ℤ) :
    Module.finrank (ZMod 2) ((natCx (contCochains (ZMod 2) G M)).toCC.homology n) =
      Module.finrank (ZMod 2) ((natCx (contCochains (ZMod 2) G N)).toCC.homology n) := by
  let eM : M ≃ₛₗ[((RingEquiv.refl (ZMod 2) : ZMod 2 ≃+* ZMod 2) : ZMod 2 →+* ZMod 2)] N :=
    { toFun := e
      invFun := e.symm
      map_add' := e.map_add
      map_smul' := fun c m => e.map_smul c m
      left_inv := e.left_inv
      right_inv := e.right_inv }
  exact (natCochainScalarEquiv (RingEquiv.refl (ZMod 2)) eM
    (fun g m => by
      change e (g • m) = g • e m
      rw [hM g m, hN g (e m)])).finrank_homology n

end Triv

/-! ### The global count -/

section Global

variable {K : Type} [Field K] [NumberField K]

/-- **The global count, uniform in the support** (tex 4478–4533): for an imaginary quadratic
`K = ℚ(√k)` and a finite `S` containing the places above `2`, every cohomology group of
`C^•_cont(G_{K,S}, 𝔽₂²)` has dimension at most `2(|S| + r)`, `r` the number of ramified rational
primes. From the Kummer count `h¹(G_{K,S}, 𝔽₂) = 1 + |S| + rk₂ Cl_S` (`h1F2_eq`), the genus bound
`rk₂ Cl_S + 1 ≤ r` (`genusBound_proof`), Milne ADT I.5.1 (`h⁰ − h¹ + h² = −2`) and I.4.10
(`H^{>2} = 0`). Kind: PROVED from the prints. -/
theorem wgen_finrank_le (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (k : ℤ) (α : 𝓞 K) (hα : IsQuadraticRadicand K k α)
    (hTC : IsTotallyComplex K) (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (n : ℤ) :
    Module.finrank (ZMod 2) ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology n) ≤
      2 * (S.ncard + (ramifiedPrimes K k).card) := by
  have hK2 := hα.1
  have hgen := Genus.genusBound_proof K k α hα hTC S
  have h1F := h1F2_eq K hK2 hTC S hS h2
  have hW1 : hW K S 1 = 2 * h1F2 K S := rc6H1Eq_proof K S
  obtain ⟨hW0, he, -, -, -, -⟩ := globalCountsImagQuad_proof h410 h51 K hK2 hTC S hS h2
    (ZMod 2 × ZMod 2) inferInstance inferInstance finrank_zmod2_sq
  have hW0' : hW K S 0 = 2 := hW0
  have he' : (hW K S 0 : ℤ) - hW K S 1 + hW K S 2 = -2 := he
  have hle1 : hW K S 1 ≤ 2 * (S.ncard + (ramifiedPrimes K k).card) := by omega
  rcases n with m | m
  · rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | rfl | hm
    · calc Module.finrank (ZMod 2) ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology
            ((0 : ℕ) : ℤ)) = Module.finrank (ZMod 2) (genH K S 0) :=
            finrank_natCx_homology _ 0
        _ = hW K S 0 := (genHEquiv K S 0 (by omega)).finrank_eq
        _ ≤ _ := by omega
    · calc Module.finrank (ZMod 2) ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology
            ((1 : ℕ) : ℤ)) = Module.finrank (ZMod 2) (genH K S 1) :=
            finrank_natCx_homology _ 1
        _ = hW K S 1 := (genHEquiv K S 1 (by omega)).finrank_eq
        _ ≤ _ := hle1
    · calc Module.finrank (ZMod 2) ((globalCx (ZMod 2) (GKS K S) (Wgen K S)).toCC.homology
            ((2 : ℕ) : ℤ)) = Module.finrank (ZMod 2) (genH K S 2) :=
            finrank_natCx_homology _ 2
        _ = hW K S 2 := (genHEquiv K S 2 (by omega)).finrank_eq
        _ ≤ _ := by omega
    · have : Finite (Wgen K S) := inferInstanceAs (Finite (ZMod 2 × ZMod 2))
      have := globalBinary_homology_range K S (Wgen K S) h410 hTC hS h2 (Int.ofNat m)
        (Or.inr (by simp only [Int.ofNat_eq_natCast]; omega))
      rw [Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le _
  · rw [finrank_natCx_homology_neg _ _ (Int.negSucc_lt_zero m)]
    exact Nat.zero_le _

end Global

/-! ### The local count -/

section Local

variable {K : Type} [Field K] [NumberField K]

/-- A height-one prime lies above a rational prime. Kind: PROVED. -/
theorem exists_primesAbove (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ v.asIdeal ∈ primesAbove K p := by
  have hN : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  obtain ⟨p, hp, -, hpv⟩ := ZInQ.Contrib.CloudB3E1RingClass.exists_prime_dvd_of_mem v hN
    (Ideal.absNorm_mem v.asIdeal)
  refine ⟨p, hp, (natCast_mem_asIdeal_iff K hp v).mp ?_⟩
  rw [Int.cast_natCast]; exact hpv

/-- **The local cohomology of `𝔽₂²` is bounded uniformly in the place** (tex 4544–4550): for a
quadratic `K` and every finite place `v`, `dim Hⁿ(K_v, 𝔽₂²) ≤ 8` for `n ≤ 2`
(`(h⁰, h¹, h²) = (2, 4 + 2d_v, 2)` with `d_v = [K_v : ℚ₂] ≤ 2`). Kind: PROVED from the prints
Milne ADT I.2.3 and I.2.8. -/
theorem localTriv_dims_le (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hK2 : Module.finrank ℚ K = 2) (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) (hm : m ≤ 2) :
    Module.finrank (ZMod 2) (continuousCohomology m
      (trivialGaloisRep (v.adicCompletion K) (Fin 2 → ZMod 2))) ≤ 8 := by
  obtain ⟨p, hp, hP⟩ := exists_primesAbove v
  let pp : Nat.Primes := ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  have hlo := placeOf_liesOver K pp v.asIdeal hP
  let _ := qpAlg K pp (placeOf K pp.2.ne_zero v.asIdeal hP)
  have hfd := qp_finiteDimensional K pp v.asIdeal hP
  obtain ⟨h0, h1, h2⟩ := local_cohomology_dims h28 h23 p
    ((placeOf K pp.2.ne_zero v.asIdeal hP).adicCompletion K)
  have hef : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ ≤ 2 := by
    have hpr : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp)
    have := (primesAbove_finite (K := K) p).fintype
    have hsum := sum_ramificationIdx_mul_inertiaDeg (K := K) (p := p) hK2
    have hle := Finset.single_le_sum
      (f := fun q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
        q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨v.asIdeal, hP⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)))
    simp only at hle
    omega
  have hd : (if p = 2 then Module.finrank ℚ_[p]
      ((placeOf K pp.2.ne_zero v.asIdeal hP).adicCompletion K) else 0) ≤ 2 := by
    split_ifs
    · rw [finrank_qp K pp (placeOf K pp.2.ne_zero v.asIdeal hP)]
      exact hef
    · omega
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
  · exact h0.le.trans (by norm_num)
  · exact h1.le.trans (by omega)
  · exact h2.le.trans (by norm_num)

/-- **The genuine local complex with trivial `𝔽₂²` coefficients has cohomology of rank at most
`8` in every degree** (tex 4544–4550). Kind: PROVED from the prints Milne ADT I.2.3, I.2.8 and
the local cohomological dimension `MilneLocalDimensionTwo`. -/
theorem locTriv_finrank_le (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hK2 : Module.finrank ℚ K = 2)
    (S : Set (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    Module.finrank (ZMod 2) ((natCx (contCochains (ZMod 2) (Gloc K v)
      (locMod K S (ZMod 2 × ZMod 2) v))).toCC.homology n) ≤ 8 := by
  rcases n with m | m
  · by_cases hm : m ≤ 2
    · calc Module.finrank (ZMod 2) ((natCx (contCochains (ZMod 2) (Gloc K v)
            (locMod K S (ZMod 2 × ZMod 2) v))).toCC.homology ((m : ℕ) : ℤ)) =
            Module.finrank (ZMod 2) (genLocH K S (ZMod 2 × ZMod 2) v m) :=
            finrank_natCx_homology _ m
        _ = Module.finrank (ZMod 2) (genLocH K S W2v v m) := finrank_genLocH_forms K S v m hm
        _ = Module.finrank (ZMod 2) (continuousCohomology m
              (trivialGaloisRep (v.adicCompletion K) W2v)) := finrank_genLocH K S W2v v m hm
        _ ≤ 8 := localTriv_dims_le h28 h23 hK2 v m hm
    · have : Finite (locMod K S (ZMod 2 × ZMod 2) v) :=
        inferInstanceAs (Finite (ZMod 2 × ZMod 2))
      have := hlcd K v (ZMod 2) (locMod K S (ZMod 2 × ZMod 2) v) inferInstance (Int.ofNat m)
        (by simp only [Int.ofNat_eq_natCast]; omega)
      rw [Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le _
  · rw [finrank_natCx_homology_neg _ _ (Int.negSucc_lt_zero m)]
    exact Nat.zero_le _

end Local

/-! ### The residual module of a curve with rational two-torsion -/

section Residual

variable {K : Type} [Field K] [NumberField K]

/-- `G_{K,S}` acts trivially on `E(K_S)[2]` for `W = cubicCurve e₁ e₂ e₃`. Kind: PROVED (the
tree's `smul_torsTwo_cubicCurve`). -/
theorem torsTwo_smul_eq_of_cubic {S : Set (HeightOneSpectrum (𝓞 K))} {W : WeierstrassCurve K}
    {e₁ e₂ e₃ : K} (hW : W = CoefModules.cubicCurve e₁ e₂ e₃) (σ : GKS K S)
    (P : TwoTorsionResidual K S W) : σ • P = P := by
  subst hW
  exact smul_torsTwo_cubicCurve e₁ e₂ e₃ σ P

variable {S S₀ : Set (HeightOneSpectrum (𝓞 K))} (hS : S₀ ⊆ S) (W : WeierstrassCurve K)

/-- **The inflated residual module has trivial action** for `W = cubicCurve e₁ e₂ e₃`.
Kind: PROVED. -/
theorem inflated_smul_eq {e₁ e₂ e₃ : K} (hW : W = CoefModules.cubicCurve e₁ e₂ e₃) (g : GKS K S)
    (m : inflatedResidualModule hS W) : g • m = m :=
  torsTwo_smul_eq_of_cubic hW (inflMap K hS g) m

/-- **The inflated residual module is `𝔽₂²`** under full two-torsion over `K_{S₀}`.
Kind: definition. -/
def torsTwoLinear (h2 : CoefModules.FullTorsion K S₀ W 2) :
    inflatedResidualModule hS W ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
  let e : inflatedResidualModule hS W ≃+ (ZMod 2 × ZMod 2) :=
    (torsTwoEquiv K S₀ W h2).trans (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)).toAddEquiv
  { AddMonoidHom.toZModLinearMap 2 e.toAddMonoidHom with
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv }

/-- `torsTwoLinear` with values in the trivial module of the global complex. Kind: definition. -/
def torsTwoLinearG (h2 : CoefModules.FullTorsion K S₀ W 2) :
    inflatedResidualModule hS W ≃ₗ[ZMod 2] Wgen K S :=
  (torsTwoLinear hS W h2).trans
    (LinearEquiv.refl (ZMod 2) (ZMod 2 × ZMod 2) : (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] Wgen K S)

/-- `torsTwoLinear` at a place, with values in the trivial module of the local complex.
Kind: definition. -/
def torsTwoLinearL (h2 : CoefModules.FullTorsion K S₀ W 2) (v : Places K S) :
    ZInQ.Manuscript.RC.SelmerComplex.ResMod (locMap K S v.1) (inflatedResidualModule hS W) ≃ₗ[ZMod 2]
      locMod K S (ZMod 2 × ZMod 2) v.1 :=
  ((LinearEquiv.refl (ZMod 2) (inflatedResidualModule hS W) :
      ZInQ.Manuscript.RC.SelmerComplex.ResMod (locMap K S v.1) (inflatedResidualModule hS W) ≃ₗ[ZMod 2]
        inflatedResidualModule hS W).trans (torsTwoLinear hS W h2)).trans
    (LinearEquiv.refl (ZMod 2) (ZMod 2 × ZMod 2) :
      (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] locMod K S (ZMod 2 × ZMod 2) v.1)

variable {W}

/-- **The global term of the producer bound, uniformly in the support** (tex 4478–4533).
Kind: PROVED from the prints. -/
theorem fixedGlobalRankBound_le (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) {e₁ e₂ e₃ : K}
    (hW : W = CoefModules.cubicCurve e₁ e₂ e₃) (h2t : CoefModules.FullTorsion K S₀ W 2)
    (k : ℤ) (α : 𝓞 K) (hα : IsQuadraticRadicand K k α) (hTC : IsTotallyComplex K)
    (hSfin : S.Finite) (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    fixedGlobalRankBound K S (inflatedResidualModule hS W) ≤
      2 * (S.ncard + (ramifiedPrimes K k).card) := by
  unfold fixedGlobalRankBound finiteRangeRankBound
  refine Finset.sup_le fun n _ => ?_
  change Module.finrank (ZMod 2) ((natCx (contCochains (ZMod 2) (GKS K S)
    (inflatedResidualModule hS W))).toCC.homology n) ≤ _
  rw [finrank_natCx_triv_eq (inflated_smul_eq hS W hW) (fun _ _ => rfl)
    (N := Wgen K S) (torsTwoLinearG hS W h2t) n]
  exact wgen_finrank_le h410 h51 k α hα hTC S hSfin h2 n

/-- The local complex of the inflated residual module at a place has cohomology of rank at most
`8` in every degree (tex 4544–4550). Kind: PROVED from the prints. -/
theorem locAt_finrank_le (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hK2 : Module.finrank ℚ K = 2) {e₁ e₂ e₃ : K}
    (hW : W = CoefModules.cubicCurve e₁ e₂ e₃) (h2t : CoefModules.FullTorsion K S₀ W 2)
    (v : Places K S) (n : ℤ) :
    Module.finrank (ZMod 2) ((CoefModules.locAt K S (ZMod 2) (inflatedResidualModule hS W)
      v).toCC.homology n) ≤ 8 := by
  change Module.finrank (ZMod 2) ((natCx (contCochains (ZMod 2) (Gloc K v.1)
    (ZInQ.Manuscript.RC.SelmerComplex.ResMod (locMap K S v.1) (inflatedResidualModule hS W)))).toCC.homology n) ≤ 8
  rw [finrank_natCx_triv_eq (G := Gloc K v.1)
    (M := ZInQ.Manuscript.RC.SelmerComplex.ResMod (locMap K S v.1) (inflatedResidualModule hS W))
    (fun g m => inflated_smul_eq hS W hW (locMap K S v.1 g) m)
    (fun _ _ => rfl) (N := locMod K S (ZMod 2 × ZMod 2) v.1) (torsTwoLinearL hS W h2t v) n]
  exact locTriv_finrank_le h28 h23 hlcd hK2 S v.1 n

/-- **The per-place local maximum of the producer bound, uniformly in the place**
(tex 4544–4550). Kind: PROVED from the prints. -/
theorem oldLocalRankMaximum_le (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hK2 : Module.finrank ℚ K = 2) {e₁ e₂ e₃ : K}
    (hW : W = CoefModules.cubicCurve e₁ e₂ e₃) (h2t : CoefModules.FullTorsion K S₀ W 2)
    (v : Places K S) : oldLocalRankMaximum hS W v ≤ 8 := by
  unfold oldLocalRankMaximum finiteRangeRankBound
  exact Finset.sup_le fun n _ => locAt_finrank_le hS h28 h23 hlcd hK2 hW h2t v n

/-- **The local term of the producer bound, linear in the size of the support**
(tex 4544–4582). Kind: PROVED from the prints. -/
theorem fixedLocalRankBound_le (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) [W.IsElliptic]
    (hK2 : Module.finrank ℚ K = 2) {e₁ e₂ e₃ : K}
    (hW : W = CoefModules.cubicCurve e₁ e₂ e₃) (h2t : CoefModules.FullTorsion K S₀ W 2)
    (hSfin : S.Finite) :
    fixedLocalRankBound K S (inflatedResidualModule hS W) ≤ 8 * S.ncard := by
  classical
  let _ : Fintype (Places K S) := hSfin.fintype
  unfold fixedLocalRankBound finiteRangeRankBound
  refine Finset.sup_le fun n _ => ?_
  have hfin : ∀ v : Places K S, Module.Finite (ZMod 2)
      ((CoefModules.locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology n) := by
    intro v
    have : Finite (ZInQ.Manuscript.RC.SelmerComplex.ResMod (locMap K S v.1) (inflatedResidualModule hS W)) :=
      inferInstanceAs (Finite (TwoTorsionResidual K S₀ W))
    have := hloc K v.1 (ZMod 2) (ZInQ.Manuscript.RC.SelmerComplex.ResMod (locMap K S v.1) (inflatedResidualModule hS W))
      inferInstance n
    exact Module.Finite.of_finite
  have hpi := piCx_finrank_homology_le (fun v : Places K S =>
    CoefModules.locAt K S (ZMod 2) (inflatedResidualModule hS W) v) n hfin
  have hsum : ∑ v : Places K S, Module.finrank (ZMod 2)
      ((CoefModules.locAt K S (ZMod 2) (inflatedResidualModule hS W) v).toCC.homology n) ≤
      ∑ _v : Places K S, 8 :=
    Finset.sum_le_sum fun v _ => locAt_finrank_le hS h28 h23 hlcd hK2 hW h2t v n
  have hcard : (∑ _v : Places K S, (8 : ℕ)) = 8 * S.ncard := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  exact (hpi.trans hsum).trans_eq hcard

end Residual

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
