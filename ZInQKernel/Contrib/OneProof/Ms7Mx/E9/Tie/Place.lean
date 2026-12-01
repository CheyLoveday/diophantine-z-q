import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Tie.FrobLocal
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Tie.Cheb

/-!
# The new inert place of a no-chain stage, chosen by Chebotarev

Manuscript `diophantine_zq.tex`: derivative primes are good inert primes outside all current
supports (tex 2722); every new derivative prime has `ρ_T(Fr_ℓ) ≡ ρ_T(τ)` (tex 2868–2870); the
coefficient module is unramified at a new good inert derivative prime (tex 3490–3495); the
retained congruences give `ℓ = −1` (tex 5028–5031); finite Chebotarev realizes the choice by a
new inert prime, avoiding every previously used prime (tex 5108–5110).

* `CmpProp`, **`FrobComparison N s`** (definitions; the named input of this file): there are a
  nonzero `f₀ ∈ ℚ[X]` and a finite set `T₀` of primes such that, for every finite Galois
  `M ⊂ K̄` over `ℚ`
  containing `K` and the roots of `f₀`, every involution `σ` of `M` nontrivial on `K`, every prime
  `ℓ ∉ T₀` and every prime `Q` of `𝓞_M` above `ℓ`, unramified over `ℤ`, at which `σ` is an
  arithmetic Frobenius, if the place `v = Q ∩ 𝓞_K` lies outside `S₀(s)` and `#(𝓞_K/v) = ℓ²`, a
  Frobenius lift at `v` acts trivially on the stage module `M_s` (`FrobTrivAt`). This is the
  global Frobenius comparison, with `f₀` cutting out the field of `M_s` (with `K`):
  `Frob_v = Frob_ℓ² = σ² = 1` on `M`, by uniqueness of Frobenius at the unramified prime `Q`,
  conjugacy of the primes above `v`, and compatibility of the closures — standard algebraic number
  theory (tex 2868–2870, 3490–3495).
* `mem_primeFactors_absNorm` (PROVED): a rational prime in a place divides its absolute norm;
* `chebAvoid`, **`splitPlace_of_cheb`** (definition, PROVED): the place of every Chebotarev datum
  avoiding `T₀` and the primes of `S₀(s) ∪ V` satisfies the local hypotheses;
* **`exists_splitPlace`** (PROVED from `FrobComparison`, `exists_chebPlace` and
  `splitTriv_of_frobTriv`): for an imaginary quadratic `K`, a finite support `S₀(s)` and finite
  earlier derivative places `V`, there is a place `v ∉ S₀(s) ∪ V` with `IsInertPlace v` and
  `SplitPlaceInputs N s V v`.

Kinds: definitions and PROVED (from the named input `FrobComparison`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open NumberField Polynomial IsDedekindDomain TauCeti ValuativeRel
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.OneProof.Ms7E9
open ZInQ.Contrib.OneProof.Ms2Switches (IsInertPlace)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- **A rational prime lying in a place divides the absolute norm of the place.** Kind: PROVED. -/
theorem mem_primeFactors_absNorm {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {ℓ : ℕ} (hℓ : ℓ.Prime) (h : (ℓ : 𝓞 K) ∈ w.asIdeal) :
    ℓ ∈ (Ideal.absNorm w.asIdeal).primeFactors := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h0 => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h0)
  refine Nat.mem_primeFactors.mpr ⟨hℓ, ?_, h0⟩
  have hℓR : ((ℓ : ℕ) : 𝓞 K ⧸ w.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  have hNR : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 K ⧸ w.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem w.asIdeal)
  have : Nontrivial (𝓞 K ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr w.isPrime.ne_top
  have hc : CharP (𝓞 K ⧸ w.asIdeal) ℓ := (CharP.charP_iff_prime_eq_zero hℓ).mpr hℓR
  exact (CharP.cast_eq_zero_iff (𝓞 K ⧸ w.asIdeal) ℓ _).mp hNR

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ)

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- **The comparison property for `f₀` and `T₀`** (tex 2868–2870, 3490–3495): at every prime `Q`
above `ℓ ∉ T₀` of a finite Galois `M ⊃ K, roots(f₀)`, unramified over `ℤ`, at which an involution
`σ` of `M`, nontrivial on `K`, is an arithmetic Frobenius, if the place `v = Q ∩ 𝓞_K` lies
outside `S₀(s)` and `#(𝓞_K/v) = ℓ²`, a Frobenius lift at `v` acts trivially on `M_s`.
Kind: definition. -/
def CmpProp (s : ℕ) (f₀ : ℚ[X]) (T₀ : Finset ℕ) : Prop :=
  ∀ (M : IntermediateField ℚ (AlgebraicClosure C.K)) [FiniteDimensional ℚ M] [Normal ℚ M],
    f₀.rootSet (AlgebraicClosure C.K) ⊆ M →
    ∀ jK : C.K →+* M,
      (∀ y : C.K, (jK y : AlgebraicClosure C.K) = algebraMap C.K (AlgebraicClosure C.K) y) →
    ∀ σ : M ≃ₐ[ℚ] M, (∀ y, σ (σ y) = y) → (∃ y : C.K, σ (jK y) ≠ jK y) →
    ∀ (ℓ' : ℕ) (Q : Ideal (𝓞 M)) [Q.IsPrime], ℓ'.Prime → ℓ' ∉ T₀ →
      Q.under ℤ = Ideal.span {(ℓ' : ℤ)} → Algebra.IsUnramifiedAt ℤ Q → IsArithFrobAt ℤ σ Q →
      ∀ v : HeightOneSpectrum (𝓞 C.K), v.asIdeal = Q.comap (RingOfIntegers.mapRingHom jK) →
        v ∉ N.S₀ s → Nat.card (𝓞 C.K ⧸ v.asIdeal) = ℓ' ^ 2 → FrobTrivAt N s v

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- **The global Frobenius comparison at the stage `s`** (tex 2868–2870, 3490–3495; the named
input): there are a nonzero `f₀ ∈ ℚ[X]` (cutting out the field of `M_s` with `K`) and a finite
set `T₀` of primes with `CmpProp N s f₀ T₀`. Kind: definition (named input; standard algebraic
number theory: `Frob_v = σ² = 1` on `M`, by uniqueness of Frobenius at the unramified prime `Q`,
conjugacy of the primes above `v` and compatibility of the closures). -/
def FrobComparison (s : ℕ) : Prop :=
  ∃ (f₀ : ℚ[X]) (T₀ : Finset ℕ), f₀ ≠ 0 ∧ CmpProp N s f₀ T₀

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- `ℓ² ≡ 1` in the stage ring `A_s` when `2^{s+1} ∣ ℓ + 1`. Kind: PROVED. -/
theorem sq_cast_eq_one_of_dvd (s : ℕ) {ℓ' : ℕ} (hpos : 1 ≤ ℓ') (h : 2 ^ (s + 1) ∣ ℓ' + 1) :
    ((ℓ' ^ 2 : ℕ) : StageRing s) = 1 := by
  obtain ⟨k, hk⟩ := h
  have e : ℓ' ^ 2 = 1 + 2 ^ s * (2 * k * (ℓ' - 1)) := by
    have h1 : ℓ' ^ 2 = 1 + (ℓ' + 1) * (ℓ' - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpos
      simp only [Nat.add_sub_cancel_left]
      ring
    rw [h1, hk]
    ring
  rw [e]
  push_cast
  rw [ZInQ.Contrib.OneProof.Ms2Retained.stageRing_two_pow s, zero_mul, add_zero]

open Classical in
/-- **The avoidance set**: the rational primes dividing the absolute norm of some place of
`S₀(s) ∪ V` (a finite set of places). Kind: definition. -/
def chebAvoid (s : ℕ) (hfin : (N.S₀ s).Finite) (V : Finset (HeightOneSpectrum (𝓞 C.K))) :
    Finset ℕ :=
  (hfin.toFinset ∪ V).biUnion fun w => (Ideal.absNorm w.asIdeal).primeFactors

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- **The place of a Chebotarev datum satisfies the local hypotheses** (tex 2722, 2868–2870,
3490–3495, 5028–5031): if the avoidance set contains the primes of `T₀` and of `S₀(s) ∪ V`, then
the place `v = Q ∩ 𝓞_K` of every Chebotarev datum lies outside `S₀(s) ∪ V`, above an inert prime,
and satisfies `SplitPlaceInputs`. Kind: PROVED (from the named input, through `hT₀`). -/
theorem splitPlace_of_cheb (s : ℕ) {f₀ : ℚ[X]} {T₀ : Finset ℕ}
    (hT₀ : CmpProp N s f₀ T₀)
    (hfin : (N.S₀ s).Finite) (V : Finset (HeightOneSpectrum (𝓞 C.K)))
    (Dt : ChebPlaceData C.K (T₀ ∪ chebAvoid N s hfin V) s f₀) :
    Dt.v ∉ N.S₀ s ∪ (V : Set (HeightOneSpectrum (𝓞 C.K))) ∧ IsInertPlace Dt.v ∧
      SplitPlaceInputs N s V Dt.v := by
  classical
  have : FiniteDimensional ℚ Dt.M := Dt.fin
  have : Normal ℚ Dt.M := Dt.nrm
  have : Dt.Q.IsPrime := Dt.hQ
  have hℓv : ((Dt.ℓ : ℤ) : 𝓞 C.K) ∈ Dt.v.asIdeal := by
    have : (Dt.ℓ : ℤ) ∈ Dt.v.asIdeal.comap (algebraMap ℤ (𝓞 C.K)) := by
      rw [Dt.hvℓ]
      exact Ideal.mem_span_singleton_self _
    simpa using this
  have hvint : ∀ m : ℤ, (m : 𝓞 C.K) ∈ Dt.v.asIdeal → (Dt.ℓ : ℤ) ∣ m := fun m hm => by
    have : m ∈ Dt.v.asIdeal.comap (algebraMap ℤ (𝓞 C.K)) := by simpa using hm
    rw [Dt.hvℓ, Ideal.mem_span_singleton] at this
    exact this
  have hvW : Dt.v ∉ N.S₀ s ∪ (V : Set (HeightOneSpectrum (𝓞 C.K))) := by
    intro hmem
    apply Dt.hℓT
    refine Finset.mem_union_right _ ?_
    unfold chebAvoid
    rw [Finset.mem_biUnion]
    refine ⟨Dt.v, Finset.mem_union.mpr ?_, ?_⟩
    · rcases hmem with h | h
      · exact Or.inl (hfin.mem_toFinset.mpr h)
      · exact Or.inr h
    · exact mem_primeFactors_absNorm Dt.v Dt.hℓ (by exact_mod_cast hℓv)
  have hv0 : Dt.v ∉ N.S₀ s := fun h => hvW (Or.inl h)
  have hfrob : FrobTrivAt N s Dt.v :=
    hT₀ Dt.M Dt.hroot Dt.jK Dt.hjK Dt.σ Dt.hσ2 Dt.hσK Dt.ℓ Dt.Q Dt.hℓ
      (fun h => Dt.hℓT (Finset.mem_union_left _ h)) Dt.hQℓ Dt.hunr Dt.hfrob Dt.v Dt.hv hv0
      Dt.hcard
  refine ⟨hvW, ⟨Dt.ℓ, Dt.hℓ, Dt.hvℓ, Dt.hcard⟩, ⟨?_, ?_, ?_⟩⟩
  · intro h2
    have := hvint 2 (by exact_mod_cast h2)
    have h' : Dt.ℓ ∣ 2 := by exact_mod_cast this
    exact Dt.hℓ2 ((Nat.prime_dvd_prime_iff_eq Dt.hℓ Nat.prime_two).mp h')
  · exact splitTriv_of_frobTriv N s V Dt.v hv0 hfrob
  · intro m
    rw [ZInQ.Manuscript.RC.Local.natCard_residueField_adicCompletion, Dt.hcard,
      sq_cast_eq_one_of_dvd s Dt.hℓ.one_lt.le Dt.hdvd, one_smul]

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- **The new inert place by Chebotarev** (tex 2722, 2868–2870, 3490–3495, 5028–5031,
5108–5110): for an imaginary quadratic `K`, a finite `S₀(s)` and the global Frobenius comparison,
for every finite set `V` of earlier derivative places there is a place `v ∉ S₀(s) ∪ V` above an
inert prime with the local hypotheses of the split local model. Kind: PROVED (from the named
input `FrobComparison` and the tree's finite Chebotarev). -/
theorem exists_splitPlace (h2K : Module.finrank ℚ C.K = 2) [IsTotallyComplex C.K] (s : ℕ)
    (hcomp : FrobComparison N s) (hfin : (N.S₀ s).Finite)
    (V : Finset (HeightOneSpectrum (𝓞 C.K))) :
    ∃ v : HeightOneSpectrum (𝓞 C.K), v ∉ N.S₀ s ∪ (V : Set (HeightOneSpectrum (𝓞 C.K))) ∧
      IsInertPlace v ∧ SplitPlaceInputs N s V v := by
  obtain ⟨f₀, T₀, hf₀, hT₀⟩ := hcomp
  obtain ⟨Dt⟩ := exists_chebPlace C.K h2K (T₀ ∪ chebAvoid N s hfin V) s f₀ hf₀
  exact ⟨Dt.v, splitPlace_of_cheb N s hT₀ hfin V Dt⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E9
