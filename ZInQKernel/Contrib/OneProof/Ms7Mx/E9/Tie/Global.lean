import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Tie.Stage
import ZInQKernel.Contrib.RC53Assist.FrobeniusMatch.Arithmetic

/-!
# The global Frobenius comparison

Manuscript `diophantine_zq.tex`: every new derivative prime has `ρ_T(Fr_ℓ) ≡ ρ_T(τ)` (tex
2868–2870), and the coefficient module is unramified at a new good inert derivative prime (tex
3490–3495); so at the place `v` above an inert prime `ℓ` at which complex conjugation is a
Frobenius, `Frob_v = Frob_ℓ² = τ² = 1` on the field of the stage module, and a Frobenius lift at
`v` acts trivially on it.

* **`exists_fd_fix`** (PROVED): for a finite discrete continuous `G_{K,S}`-module `A`, a finite
  extension `E` of `K` inside `K_S` whose fixing subgroup acts trivially on `A` (stabilizers are
  open, the Krull topology);
* **`exists_poly_fd`** (PROVED): a nonzero `f₀ ∈ ℚ[X]` such that every intermediate field `M` of
  `K̄/ℚ` containing `K` and the roots of `f₀` contains `E`;
* **`decompMap_fix_of_cheb`** (PROVED): at a prime `Q` of a finite Galois `M ⊃ K`, unramified over
  `ℤ`, at which an involution `σ` of `M` is an arithmetic Frobenius, if the place `v = Q ∩ 𝓞_K`
  has `|𝓞_K/v| = ℓ²`, the decomposition image of every arithmetic Frobenius lift at `v` fixes `M`
  pointwise. Proof: the decomposition image is an arithmetic Frobenius at the prime of `K̄` defined
  by `v` (`decompMap_isArithFrobAt`); primes of `K̄` over `v` are conjugate
  (`absolute_primes_conjugate`); restricted to `M` at a prime above `Q`, a conjugate is the
  Frobenius of `Q` over `K`, which is `1` because `σ² = 1` and `|𝓞_K/v| = ℓ²` (Tau Ceti's
  `isArithFrobAt_eq_one_of_pow_eq_one`);
* **`frobComparison`** (PROVED): the named input `FrobComparison N s` at every stage;
* **`exists_splitPlace_unconditional`**, **`StageDataAt0.ofChebG`**, **`noChainTieNq_of_chebG`**,
  **`noChainTieQ_of_chebG`** (PROVED / definition): part C1's results with `FrobComparison`
  discharged.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open NumberField Polynomial IsDedekindDomain TauCeti ValuativeRel
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53.RankCounts (unramifiedOutside resAbs resAbs_apply_coe)
open ZInQ.Contrib.RC53Assist.FrobeniusMatch (localPrime localPrime_under decompMap_isArithFrobAt
  absolute_primes_conjugate)
open ZInQ.Contrib.OneProof.Ms7E9
open scoped PowerSeries.WithPiTopology Pointwise

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

section Fields

variable (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

omit [NumberField K] in
/-- **A finite discrete continuous `G_{K,S}`-module is fixed by the fixing subgroup of a finite
extension of `K` inside `K_S`.** Kind: PROVED. -/
theorem exists_fd_fix (A : Type) [AddCommGroup A] [DistribMulAction (GKS K S) A]
    [TopologicalSpace A] [DiscreteTopology A] [ContinuousSMul (GKS K S) A] [Finite A] :
    ∃ E : IntermediateField K (unramifiedOutside K S), FiniteDimensional K E ∧
      ∀ g : GKS K S,
        (∀ x ∈ E, DFunLike.coe (F := Gal(unramifiedOutside K S/K)) g x = x) →
        ∀ a : A, g • a = a := by
  classical
  have hmem : (⋂ a : A, {g : GKS K S | g • a = a}) ∈ nhds (1 : GKS K S) := by
    refine Filter.iInter_mem.mpr fun a => ?_
    have ho : IsOpen {g : GKS K S | g • a = a} :=
      (continuous_id.smul continuous_const).isOpen_preimage {a} (isOpen_discrete _)
    exact ho.mem_nhds (one_smul _ a)
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff K (unramifiedOutside K S) _).mp hmem
  refine ⟨E, hE, fun g hg a => ?_⟩
  have hg' : g ∈ (⋂ a : A, {g : GKS K S | g • a = a}) :=
    hsub ((IntermediateField.mem_fixingSubgroup_iff E _).mpr hg)
  exact Set.mem_iInter.mp hg' a

/-- **A polynomial cutting out a finite extension of `K` over `K`**: a nonzero `f₀ ∈ ℚ[X]` such
that every intermediate field of `K̄/ℚ` containing `K` and the roots of `f₀` contains `E`.
Kind: PROVED. -/
theorem exists_poly_fd (E : IntermediateField K (unramifiedOutside K S)) [FiniteDimensional K E] :
    ∃ f₀ : ℚ[X], f₀ ≠ 0 ∧ ∀ M : IntermediateField ℚ (AlgebraicClosure K),
      f₀.rootSet (AlgebraicClosure K) ⊆ M →
      (∀ c : K, algebraMap K (AlgebraicClosure K) c ∈ M) →
      ∀ x ∈ E, ((x : unramifiedOutside K S) : AlgebraicClosure K) ∈ M := by
  classical
  have hint : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := isAlgebraic_rat_algClosure K
  let b := Module.finBasis K E
  let e : Fin (Module.finrank K E) → AlgebraicClosure K :=
    fun i => ((b i : unramifiedOutside K S) : AlgebraicClosure K)
  have hi : ∀ i, IsIntegral ℚ (e i) := fun i => (hint.isAlgebraic (e i)).isIntegral
  have hne : ∏ i, minpoly ℚ (e i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => minpoly.ne_zero (hi i)
  refine ⟨∏ i, minpoly ℚ (e i), hne, ?_⟩
  intro M hroot hK x hx
  have hb : ∀ i, e i ∈ M := fun i => hroot ((mem_rootSet).mpr ⟨hne, by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval ℚ (e i))⟩)
  have hrepr := b.sum_repr ⟨x, hx⟩
  have hcoe : ((x : unramifiedOutside K S) : AlgebraicClosure K) =
      ∑ i, algebraMap K (AlgebraicClosure K) (b.repr ⟨x, hx⟩ i) * e i := by
    have h := congrArg (fun y : E => ((y : unramifiedOutside K S) : AlgebraicClosure K)) hrepr
    simp only at h
    rw [← h, IntermediateField.coe_sum, IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntermediateField.coe_smul, IntermediateField.coe_smul, Algebra.smul_def]
  rw [hcoe]
  exact M.sum_mem fun i _ => M.mul_mem (hK _) (hb i)

end Fields

section Global

variable {K : Type} [Field K] [NumberField K]

/-- **The decomposition image of a Frobenius lift at a Chebotarev place fixes the field**
(tex 2868–2870, 3490–3495). Kind: PROVED. -/
theorem decompMap_fix_of_cheb (M : IntermediateField ℚ (AlgebraicClosure K))
    [FiniteDimensional ℚ M] [Normal ℚ M] (jK : K →+* M)
    (hjK : ∀ y : K, (jK y : AlgebraicClosure K) = algebraMap K (AlgebraicClosure K) y)
    (σ : M ≃ₐ[ℚ] M) (hσ2 : ∀ y, σ (σ y) = y) (ℓ' : ℕ) (Q : Ideal (𝓞 M)) [Q.IsPrime]
    (hQℓ : Q.under ℤ = Ideal.span {(ℓ' : ℤ)}) (hunr : Algebra.IsUnramifiedAt ℤ Q)
    (hfrob : IsArithFrobAt ℤ σ Q) (v : HeightOneSpectrum (𝓞 K))
    (hv : v.asIdeal = Q.comap (RingOfIntegers.mapRingHom jK))
    (hcard : Nat.card (𝓞 K ⧸ v.asIdeal) = ℓ' ^ 2) (φ : Gloc K v)
    (hφ : IsArithFrobeniusLift (v.adicCompletion K) φ) (x : AlgebraicClosure K) (hx : x ∈ M) :
    DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (decompMap K v φ) x = x := by
  let _ : Algebra K M := jK.toAlgebra
  let g₀ : Gal(AlgebraicClosure K/K) := decompMap K v φ
  have : NumberField M := ⟨⟩
  have hKM : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast, eq_ratCast, RingHom.algebraMap_toAlgebra, map_ratCast]
  have : IsScalarTower K M (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun y => (hjK y).symm
  have : Normal K M := Normal.tower_top_of_normal ℚ K M
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := Algebra.IsUnramifiedAt.of_restrictScalars ℤ Q
  have : Q.LiesOver (Ideal.span {(ℓ' : ℤ)}) := ⟨hQℓ.symm⟩
  have halg : algebraMap (𝓞 K) (𝓞 M) = RingOfIntegers.mapRingHom jK :=
    RingHom.ext fun _ => RingOfIntegers.ext rfl
  have hQv : Q.under (𝓞 K) = v.asIdeal := by
    rw [Ideal.under_def, halg, hv]
  have hcardQ : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = ℓ' ^ 2 := by rw [hQv]; exact hcard
  have hσsq : σ ^ 2 = 1 := AlgEquiv.ext fun y => by
    rw [pow_two, AlgEquiv.mul_apply, hσ2]
    rfl
  -- a prime of `K̄` above `Q`
  obtain ⟨Qb, -, hQb, hQbQ⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 (AlgebraicClosure K))
    Q ⊥ (by rw [Ideal.under_bot]; exact bot_le)
  have hQbv : Qb.under (𝓞 K) = (localPrime v).under (𝓞 K) := by
    rw [← Ideal.under_under (B := 𝓞 M), hQbQ, hQv, localPrime_under]
  obtain ⟨h, hh⟩ := absolute_primes_conjugate Qb (localPrime v) hQbv
  have hF : IsArithFrobAt (𝓞 K) g₀ (localPrime v) := decompMap_isArithFrobAt v φ hφ
  rw [hh] at hF
  have hF' := hF.conj h⁻¹
  rw [smul_smul, inv_mul_cancel, one_smul] at hF'
  have hR := IsArithFrobAt.restrictNormal (M := M) hF'
  rw [hQbQ] at hR
  have h1 := NumberField.isArithFrobAt_eq_one_of_pow_eq_one (L := M) (M := K) (Q := Q)
    (p := ℓ') (n := 2) (ρ := σ) hfrob hσsq hcardQ hR
  have h2 : AlgEquiv.restrictNormalHom M g₀ = 1 := by
    have h3 : AlgEquiv.restrictNormalHom M (h⁻¹ * g₀ * h⁻¹⁻¹) = 1 := h1
    rw [map_mul, map_mul, map_inv (AlgEquiv.restrictNormalHom M) h⁻¹] at h3
    exact conj_eq_one_iff.mp h3
  have h4 := AlgEquiv.restrictNormal_commutes g₀ M ⟨x, hx⟩
  have h5 : g₀.restrictNormal M = 1 := h2
  have h6 : algebraMap M (AlgebraicClosure K) ⟨x, hx⟩ = x := rfl
  rw [h5, AlgEquiv.one_apply, h6] at h4
  exact h4.symm

end Global

section Stage

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ)

/-- **The global Frobenius comparison holds at every stage** (tex 2868–2870, 3490–3495): the
named input `FrobComparison N s`, with `f₀` cutting out (with `K`) a finite extension of `K` in
`K_{S₀(s)}` over which `M_s` is trivial, and `T₀ = ∅`. Kind: PROVED. -/
theorem frobComparison (s : ℕ) : FrobComparison N s := by
  obtain ⟨E, hE, hfix⟩ := exists_fd_fix C.K (N.S₀ s)
    (Mcoef C.K (N.S₀ s) ((ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).baseChange C.K) s (N.alphaF s s))
  obtain ⟨f₀, hf₀, hroot⟩ := exists_poly_fd C.K (N.S₀ s) E
  refine ⟨f₀, ∅, hf₀, ?_⟩
  intro M _ _ hrootM jK hjK σ hσ2 _ ℓ' Q _ _ _ hQℓ hunr hfrob v hv _ hcard
  obtain ⟨φ, hφ⟩ := TauCeti.exists_isArithFrobeniusLift (v.adicCompletion C.K)
  refine ⟨φ, hφ, hfix _ fun y hy => ?_⟩
  have hK : ∀ c : C.K, algebraMap C.K (AlgebraicClosure C.K) c ∈ M := fun c => by
    rw [← hjK c]
    exact (jK c).2
  apply Subtype.ext
  let g₀ : Gal(AlgebraicClosure C.K/C.K) := decompMap C.K v φ
  change ((resAbs C.K (N.S₀ s) g₀ y : unramifiedOutside C.K (N.S₀ s)) :
    AlgebraicClosure C.K) = y
  rw [resAbs_apply_coe]
  exact decompMap_fix_of_cheb M jK hjK σ hσ2 ℓ' Q hQℓ hunr hfrob v hv hcard φ hφ _
    (hroot M hrootM hK y hy)

/-- **The new inert place by Chebotarev, with the comparison discharged** (tex 2722, 2868–2870,
3490–3495, 5028–5031, 5108–5110). Kind: PROVED. -/
theorem exists_splitPlace_unconditional (h2K : Module.finrank ℚ C.K = 2) [IsTotallyComplex C.K]
    (s : ℕ) (hfin : (N.S₀ s).Finite) (V : Finset (HeightOneSpectrum (𝓞 C.K))) :
    ∃ v : HeightOneSpectrum (𝓞 C.K), v ∉ N.S₀ s ∪ (V : Set (HeightOneSpectrum (𝓞 C.K))) ∧
      ZInQ.Contrib.OneProof.Ms2Switches.IsInertPlace v ∧ SplitPlaceInputs N s V v :=
  exists_splitPlace N h2K s (frobComparison N s) hfin V

variable [∀ s, DecidableEq (Places C.K (N.S₀ s))]

/-- **The stage data of a no-chain switch at Chebotarev places, with the comparison discharged**
(tex 4391–4399, 4808–4830, 5108–5112): from the tie input `ChebTie0` at the proved comparison.
Kind: definition. -/
def StageDataAt0.ofChebG (hfin : ∀ s, (N.S₀ s).Finite) (h2K : Module.finrank ℚ C.K = 2)
    [IsTotallyComplex C.K] (U : Ultrafilter ℕ) {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1]
    [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (Dst : ℕ → ZInQ.Contrib.OneProof.Ms2Switches.SwData ZInQ.Manuscript.RC.Uniform.Lambda
      ι0 ι1 ι2 ι3)
    (htie : ChebTie0 N (frobComparison N) hfin U Dst) : StageDataAt0 N U U Dst :=
  StageDataAt0.ofCheb N (frobComparison N) hfin h2K U Dst htie

variable {P : Ideal ZInQ.Manuscript.RC.Uniform.Lambda} [P.IsPrime] {hP : P.height = 1}

omit [∀ s, DecidableEq (Places C.K (N.S₀ s))] in
/-- **The genuine tie of a nonquadratic no-chain switch, with the comparison discharged.**
Kind: PROVED. -/
theorem noChainTieNq_of_chebG [∀ s, DecidableEq (Places C.K (N.S₀ s))]
    (hfin : ∀ s, (N.S₀ s).Finite) (h2K : Module.finrank ℚ C.K = 2) [IsTotallyComplex C.K]
    (U : Ultrafilter ℕ) {L L' : ZInQ.Contrib.OneProof.Ms2Switches.LimCfg}
    (B : ZInQ.Contrib.OneProof.Ms2Switches.BuiltNqSwitch P hP L L') (hU : B.U = U)
    (htie : ChebTie0 N (frobComparison N) hfin U B.Dst) : noChainTieNq N U B :=
  noChainTieNq_of_cheb N (frobComparison N) hfin h2K U B hU htie

omit [∀ s, DecidableEq (Places C.K (N.S₀ s))] in
/-- **The genuine tie of quadratic no-chain switch data, with the comparison discharged.**
Kind: PROVED. -/
theorem noChainTieQ_of_chebG [∀ s, DecidableEq (Places C.K (N.S₀ s))]
    (hfin : ∀ s, (N.S₀ s).Finite) (h2K : Module.finrank ℚ C.K = 2) [IsTotallyComplex C.K]
    (U : Ultrafilter ℕ) {L L' : ZInQ.Contrib.OneProof.Ms2Switches.LimCfg}
    (B : ZInQ.Contrib.OneProof.Ms2Switches.BuiltQData P hP L L') (hU : B.U = U)
    (htie : ChebTie0 N (frobComparison N) hfin U B.Dst) : noChainTieQ N U B :=
  noChainTieQ_of_cheb N (frobComparison N) hfin h2K U B hU htie

end Stage

end ZInQ.Contrib.OneProof.Ms7Mx.E9
