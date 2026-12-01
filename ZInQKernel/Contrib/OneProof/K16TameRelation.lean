import ZInQKernel.Contrib.OneProof.K16InertiaH1
import ZInQKernel.Contrib.OneProof.TwoAdicInertiaFrobenius
import ZInQKernel.Contrib.OneProof.TwoAdicInertiaSquareRoots

/-!
# K16 lane L4: the tame relation for a Frobenius lift

Setting. `K₀ → Ω` and `K → Ω` are field extensions, `Ω` is a separable closure of `K`, and
`InertiaValuationData K Ω O ϖ` holds (the inertia setting of the cd₂(inertia) lane). A
"Frobenius lift" is `Φ : Ω ≃ₐ[K₀] Ω` such that
* `Φ` maps `K` into `K` (`hΦK`), so that `ψ σ = Φ⁻¹ ∘ σ ∘ Φ` is an endomorphism of
  `Gal(Ω/K)` (`frobConj`), continuous for the Krull topology (`frobConj_continuous`);
* `Φ` fixes the uniformizer `ϖ` (`hϖ`); this holds automatically when `ϖ` comes from `K₀`
  (`frobLift_fixes_of_tower`);
* `Φ` acts on the residue field of `O` as `x ↦ x ^ q`, in the form
  `∀ x ∈ O, v(Φ x - x ^ q) < 1` (`hres`).

From `hres` and `v(2) = 1` we derive `Φ ζ = ζ ^ q` for the chosen primitive `2 ^ k`-th roots
of unity `ζ = kummerZeta k` (`frobLift_zeta`), by induction on `k` (two square roots of the
same element differ by a sign, and `v(2) = 1` forbids the sign `-1` on a unit). This
replaces the injectivity of `μ_{2^k}` into the residue field. In particular `q` is odd
(`frobLift_q_odd`).

Main results.
* `frobConj_pow_apply_root`: for every `σ ∈ Gal(Ω/K)` and every `k`,
  `(Φ⁻¹ σ^q Φ)(α_k) = σ(α_k)`, where `α_k = kummerRoot k`.
* `inv_mul_frobConj_pow_mem_kummerN`: `σ⁻¹ * (ψ σ)^q ∈ kummerN`.
* `htame_of_frobLift`: the tame hypothesis of `frobCocycle_compat` in exactly its form,
  `∀ U open, F⁻¹ * ψ F ^ q ∈ kummerN ⊔ U`, for every `F`.
* `frobCocycle_compat_of_frobLift`, `h1TrivEquiv_frob_of_frobLift`,
  `exists_h1TrivEquiv_frob`: the Frobenius compatibility of `h1TrivEquiv` with no tame
  hypothesis: `q • e [Φ · f] = Fr_M (e [f])`.
-/

universe u v w x

noncomputable section

attribute [local instance] IsSepClosure.sep_closed

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Contrib.TwoAdicCohomology ZInQ.Contrib.TwoAdicInertia

section Conj

variable {K₀ : Type u} {K : Type v} {Ω : Type w} [Field K₀] [Field K] [Field Ω]
  [Algebra K₀ Ω] [Algebra K Ω]

/-- Conjugation `σ ↦ Φ⁻¹ ∘ σ ∘ Φ` by a `K₀`-automorphism `Φ` of `Ω` that maps `K` into `K`,
as an endomorphism of `Gal(Ω/K)`. -/
def frobConj (Φ : Ω ≃ₐ[K₀] Ω)
    (hΦK : ∀ c : K, ∃ c' : K, Φ (algebraMap K Ω c) = algebraMap K Ω c') :
    (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[K] Ω) where
  toFun σ := AlgEquiv.ofRingEquiv
    (f := (Φ.toRingEquiv.trans σ.toRingEquiv).trans Φ.symm.toRingEquiv) (fun c => by
      obtain ⟨c', hc'⟩ := hΦK c
      change Φ.symm (σ (Φ (algebraMap K Ω c))) = algebraMap K Ω c
      rw [hc', σ.commutes, ← hc', Φ.symm_apply_apply])
  map_one' := by
    ext y
    change Φ.symm (Φ y) = y
    exact Φ.symm_apply_apply y
  map_mul' σ τ := by
    ext y
    change Φ.symm (σ (τ (Φ y))) = Φ.symm (σ (Φ (Φ.symm (τ (Φ y)))))
    rw [Φ.apply_symm_apply]

theorem frobConj_apply (Φ : Ω ≃ₐ[K₀] Ω)
    (hΦK : ∀ c : K, ∃ c' : K, Φ (algebraMap K Ω c) = algebraMap K Ω c')
    (σ : Ω ≃ₐ[K] Ω) (y : Ω) : frobConj Φ hΦK σ y = Φ.symm (σ (Φ y)) := rfl

/-- `σ ↦ Φ⁻¹ σ Φ` is continuous for the Krull topology: the preimage of the fixing group of a
finite-dimensional `E` contains the (open) common stabilizer of `Φ(b i)` for a basis `b`. -/
theorem frobConj_continuous [Algebra.IsIntegral K Ω] (Φ : Ω ≃ₐ[K₀] Ω)
    (hΦK : ∀ c : K, ∃ c' : K, Φ (algebraMap K Ω c) = algebraMap K Ω c') :
    Continuous (frobConj Φ hΦK) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  refine Filter.tendsto_def.2 fun A hA => ?_
  obtain ⟨E, hE, hEA⟩ := (krullTopology_mem_nhds_one_iff K Ω A).1 hA
  let b := Module.finBasis K E
  let W : Set (Ω ≃ₐ[K] Ω) :=
    ⋂ i, (MulAction.stabilizer (Ω ≃ₐ[K] Ω) (Φ ((b i : E) : Ω)) : Set (Ω ≃ₐ[K] Ω))
  have hWo : IsOpen W := isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  have h1 : (1 : Ω ≃ₐ[K] Ω) ∈ W :=
    Set.mem_iInter.2 fun i => (MulAction.stabilizer (Ω ≃ₐ[K] Ω) _).one_mem
  refine Filter.mem_of_superset (hWo.mem_nhds h1) fun σ hσ => hEA ?_
  have hb : ∀ i, frobConj Φ hΦK σ ((b i : E) : Ω) = ((b i : E) : Ω) := by
    intro i
    have hi := Set.mem_iInter.1 hσ i
    have hi' : σ (Φ ((b i : E) : Ω)) = Φ ((b i : E) : Ω) := hi
    rw [frobConj_apply, hi', Φ.symm_apply_apply]
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have hy' : y = E.val (∑ i, b.repr ⟨y, hy⟩ i • b i) := by
    rw [b.sum_repr]
    rfl
  rw [hy', map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul]
  exact congrArg _ (hb i)

/-- If the uniformizer comes from `K₀`, every `K₀`-automorphism fixes it. -/
theorem frobLift_fixes_of_tower [Algebra K₀ K] [IsScalarTower K₀ K Ω] (Φ : Ω ≃ₐ[K₀] Ω)
    (ϖ₀ : K₀) :
    Φ (algebraMap K Ω (algebraMap K₀ K ϖ₀)) = algebraMap K Ω (algebraMap K₀ K ϖ₀) := by
  rw [← IsScalarTower.algebraMap_apply, Φ.commutes]

end Conj

section Tame

variable {K₀ : Type u} {K : Type v} {Ω : Type w} [Field K₀] [Field K] [Field Ω]
  [Algebra K₀ Ω] [Algebra K Ω] [IsSepClosure K Ω] {O : ValuationSubring Ω} {ϖ : K}

omit [IsSepClosure K Ω] in
theorem kummerZeta_succ_sq' [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (k : ℕ) :
    kummerZeta Ω h2 (k + 1) ^ 2 = kummerZeta Ω h2 k := by
  cases k with
  | zero => rw [kummerZeta_one, kummerZeta_zero, neg_one_sq]
  | succ k => exact kummerZeta_succ_succ_sq h2 k

/-- A Frobenius lift acting on the residue field as `x ↦ x ^ q` acts on the chosen
`2 ^ k`-th roots of unity as `ζ ↦ ζ ^ q`. -/
theorem frobLift_zeta (h : InertiaValuationData K Ω O ϖ) (Φ : Ω ≃ₐ[K₀] Ω) (q : ℕ)
    (hres : ∀ y ∈ O, O.valuation (Φ y - y ^ q) < 1) :
    ∀ k : ℕ, Φ (kummerZeta Ω h.two_ne_zero k) = kummerZeta Ω h.two_ne_zero k ^ q
  | 0 => by rw [kummerZeta_zero, map_one, one_pow]
  | k + 1 => by
    have ih := frobLift_zeta h Φ q hres k
    have hsq : Φ (kummerZeta Ω h.two_ne_zero (k + 1)) ^ 2 =
        (kummerZeta Ω h.two_ne_zero (k + 1) ^ q) ^ 2 := by
      rw [← map_pow, kummerZeta_succ_sq', ih, ← pow_mul, mul_comm, pow_mul,
        kummerZeta_succ_sq']
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with he | he
    · exact he
    · exfalso
      have hv : O.valuation (kummerZeta Ω h.two_ne_zero (k + 1)) = 1 :=
        Frobenius.valuation_eq_one_of_pow_eq_one O (by positivity)
          (kummerZeta_pow h.two_ne_zero (k + 1))
      have hO : kummerZeta Ω h.two_ne_zero (k + 1) ∈ O := (O.valuation_le_one_iff _).1 hv.le
      have h1 := hres _ hO
      rw [he, show -(kummerZeta Ω h.two_ne_zero (k + 1) ^ q) -
          kummerZeta Ω h.two_ne_zero (k + 1) ^ q =
          (-2) * kummerZeta Ω h.two_ne_zero (k + 1) ^ q by ring, map_mul, Valuation.map_neg,
        h.two, map_pow, hv, one_pow, one_mul] at h1
      exact lt_irrefl _ h1

/-- The residue degree exponent `q` of such a Frobenius lift is odd. -/
theorem frobLift_q_odd (h : InertiaValuationData K Ω O ϖ) (Φ : Ω ≃ₐ[K₀] Ω) (q : ℕ)
    (hres : ∀ y ∈ O, O.valuation (Φ y - y ^ q) < 1) : Odd q := by
  have h1 := frobLift_zeta h Φ q hres 1
  rw [kummerZeta_one, map_neg, map_one] at h1
  exact (neg_one_pow_eq_neg_one_iff_odd (Frobenius.neg_one_ne_one (h2 := h.two_ne_zero))).1
    h1.symm

omit [IsSepClosure K Ω] in
/-- A Frobenius lift fixing `ϖ` multiplies `α_k` by a `2 ^ k`-th root of unity. -/
theorem frobLift_root (hϖ0 : ϖ ≠ 0) [IsSepClosed Ω] (h2 : (2 : Ω) ≠ 0) (Φ : Ω ≃ₐ[K₀] Ω)
    (hϖ : Φ (algebraMap K Ω ϖ) = algebraMap K Ω ϖ) (k : ℕ) :
    ∃ e : ℕ, Φ (kummerRoot K Ω ϖ h2 k) = kummerZeta Ω h2 k ^ e * kummerRoot K Ω ϖ h2 k := by
  have ha := Frobenius.root_ne_zero hϖ0 h2 k
  have hpow : (Φ (kummerRoot K Ω ϖ h2 k) / kummerRoot K Ω ϖ h2 k) ^ (2 ^ k) = 1 := by
    rw [div_pow, ← map_pow, kummerRoot_pow, hϖ, div_self ((map_ne_zero _).2 hϖ0)]
  have hnz : NeZero (2 ^ k) := ⟨by positivity⟩
  obtain ⟨e, -, he⟩ := (Frobenius.isPrimitiveRoot_zeta h2 k).eq_pow_of_pow_eq_one hpow
  exact ⟨e, by rw [he, div_mul_cancel₀ _ ha]⟩

/-- **Tame relation on the Kummer tower.** For every `σ ∈ Gal(Ω/K)` and every `k`,
`(Φ⁻¹ σ^q Φ)(α_k) = σ(α_k)`. -/
theorem frobConj_pow_apply_root (h : InertiaValuationData K Ω O ϖ) (Φ : Ω ≃ₐ[K₀] Ω)
    (hΦK : ∀ c : K, ∃ c' : K, Φ (algebraMap K Ω c) = algebraMap K Ω c')
    (hϖ : Φ (algebraMap K Ω ϖ) = algebraMap K Ω ϖ) (q : ℕ)
    (hres : ∀ y ∈ O, O.valuation (Φ y - y ^ q) < 1) (σ : Ω ≃ₐ[K] Ω) (k : ℕ) :
    (frobConj Φ hΦK σ ^ q) (kummerRoot K Ω ϖ h.two_ne_zero k) =
      σ (kummerRoot K Ω ϖ h.two_ne_zero k) := by
  obtain ⟨i, hi⟩ := Frobenius.exists_zeta_pow h.ne_zero h.two_ne_zero σ k
  obtain ⟨e, he⟩ := frobLift_root h.ne_zero h.two_ne_zero Φ hϖ k
  have hσq := Frobenius.pow_apply_root h σ k i hi q
  rw [← map_pow, frobConj_apply, he, map_mul, map_pow, Frobenius.zeta_fixed h, hσq, hi,
    AlgEquiv.symm_apply_eq, map_mul, map_pow, frobLift_zeta h Φ q hres, he]
  ring

/-- `σ⁻¹ (Φ⁻¹ σ Φ)^q` lies in the Kummer subgroup `N`. -/
theorem inv_mul_frobConj_pow_mem_kummerN (h : InertiaValuationData K Ω O ϖ)
    (Φ : Ω ≃ₐ[K₀] Ω) (hΦK : ∀ c : K, ∃ c' : K, Φ (algebraMap K Ω c) = algebraMap K Ω c')
    (hϖ : Φ (algebraMap K Ω ϖ) = algebraMap K Ω ϖ) (q : ℕ)
    (hres : ∀ y ∈ O, O.valuation (Φ y - y ^ q) < 1) (σ : Ω ≃ₐ[K] Ω) :
    σ⁻¹ * frobConj Φ hΦK σ ^ q ∈ kummerN K Ω ϖ h.two_ne_zero := by
  rw [mem_kummerN_iff]
  intro k
  rw [AlgEquiv.mul_apply, frobConj_pow_apply_root h Φ hΦK hϖ q hres σ k, ← AlgEquiv.mul_apply,
    inv_mul_cancel, AlgEquiv.one_apply]

/-- **The tame hypothesis `htame`** of `frobCocycle_compat`, in exactly its form, for
`N = kummerN`, `ψ = frobConj Φ`, and any `F`. -/
theorem htame_of_frobLift (h : InertiaValuationData K Ω O ϖ) (Φ : Ω ≃ₐ[K₀] Ω)
    (hΦK : ∀ c : K, ∃ c' : K, Φ (algebraMap K Ω c) = algebraMap K Ω c')
    (hϖ : Φ (algebraMap K Ω ϖ) = algebraMap K Ω ϖ) (q : ℕ)
    (hres : ∀ y ∈ O, O.valuation (Φ y - y ^ q) < 1) (F : Ω ≃ₐ[K] Ω) :
    ∀ U : Subgroup (Ω ≃ₐ[K] Ω), IsOpen (U : Set (Ω ≃ₐ[K] Ω)) →
      F⁻¹ * frobConj Φ hΦK F ^ q ∈ kummerN K Ω ϖ h.two_ne_zero ⊔ U :=
  fun _ _ => Subgroup.mem_sup_left (inv_mul_frobConj_pow_mem_kummerN h Φ hΦK hϖ q hres F)

/-- **Frobenius compatibility, no tame hypothesis.** For any `F` with
`HasTwoAdicFrobenius kummerN F` (e.g. the `F` of `exists_kummerFrobenius`) and every 2-primary
module `M` with trivial action: `q • (Φ · f)(F) = Fr_M (f F)`. -/
theorem frobCocycle_compat_of_frobLift (h : InertiaValuationData K Ω O ϖ) (Φ : Ω ≃ₐ[K₀] Ω)
    (hΦK : ∀ c : K, ∃ c' : K, Φ (algebraMap K Ω c) = algebraMap K Ω c')
    (hϖ : Φ (algebraMap K Ω ϖ) = algebraMap K Ω ϖ) (q : ℕ)
    (hres : ∀ y ∈ O, O.valuation (Φ y - y ^ q) < 1) {F : Ω ≃ₐ[K] Ω}
    (hq : HasTwoAdicFrobenius (kummerN K Ω ϖ h.two_ne_zero) F)
    {M : Type x} [AddCommGroup M] [DistribMulAction (Ω ≃ₐ[K] Ω) M]
    (htriv : ∀ (g : Ω ≃ₐ[K] Ω) (m : M), g • m = m) (hM : IsTwoPrimary M) (FrM : M →+ M)
    (f : contCocycles1 (Ω ≃ₐ[K] Ω) M) :
    haveI : Algebra.IsIntegral K Ω := ⟨Algebra.IsSeparable.isIntegral K⟩
    q • evalAt F (frobCocycle htriv (frobConj Φ hΦK) (frobConj_continuous Φ hΦK) FrM f) =
      FrM (evalAt F f) :=
  haveI : Algebra.IsIntegral K Ω := ⟨Algebra.IsSeparable.isIntegral K⟩
  frobCocycle_compat hq htriv hM (frobConj Φ hΦK) (frobConj_continuous Φ hΦK) FrM q
    (htame_of_frobLift h Φ hΦK hϖ q hres F) f

/-- The same statement through `h1TrivEquiv`: `q • e [Φ · f] = Fr_M (e [f])`, i.e. Frobenius
acts on `H¹(Gal(Ω/K), M) ≅ M` as `q⁻¹ Fr_M`. -/
theorem h1TrivEquiv_frob_of_frobLift (h : InertiaValuationData K Ω O ϖ) (Φ : Ω ≃ₐ[K₀] Ω)
    (hΦK : ∀ c : K, ∃ c' : K, Φ (algebraMap K Ω c) = algebraMap K Ω c')
    (hϖ : Φ (algebraMap K Ω ϖ) = algebraMap K Ω ϖ) (q : ℕ)
    (hres : ∀ y ∈ O, O.valuation (Φ y - y ^ q) < 1) {F : Ω ≃ₐ[K] Ω}
    (hq : HasTwoAdicFrobenius (kummerN K Ω ϖ h.two_ne_zero) F)
    {M : Type x} [AddCommGroup M] [DistribMulAction (Ω ≃ₐ[K] Ω) M]
    (htriv : ∀ (g : Ω ≃ₐ[K] Ω) (m : M), g • m = m) (hM : IsTwoPrimary M) (FrM : M →+ M)
    (f : contCocycles1 (Ω ≃ₐ[K] Ω) M) :
    haveI : Algebra.IsIntegral K Ω := ⟨Algebra.IsSeparable.isIntegral K⟩
    q • h1TrivEquiv hq htriv hM (QuotientAddGroup.mk
        (frobCocycle htriv (frobConj Φ hΦK) (frobConj_continuous Φ hΦK) FrM f)) =
      FrM (h1TrivEquiv hq htriv hM (QuotientAddGroup.mk f)) :=
  frobCocycle_compat_of_frobLift h Φ hΦK hϖ q hres hq htriv hM FrM f

/-- **Corollary.** Under `InertiaValuationData` and a Frobenius lift `Φ` as above, there is
`F` (negating `√ϖ`) with `HasTwoAdicFrobenius kummerN F`, and for every 2-primary trivial
module `M`, `h1TrivEquiv : H¹(Gal(Ω/K), M) ≃+ M` intertwines `Φ · (-)` with `q⁻¹ Fr_M`. -/
theorem exists_h1TrivEquiv_frob (h : InertiaValuationData K Ω O ϖ) (Φ : Ω ≃ₐ[K₀] Ω)
    (hΦK : ∀ c : K, ∃ c' : K, Φ (algebraMap K Ω c) = algebraMap K Ω c')
    (hϖ : Φ (algebraMap K Ω ϖ) = algebraMap K Ω ϖ) (q : ℕ)
    (hres : ∀ y ∈ O, O.valuation (Φ y - y ^ q) < 1) :
    ∃ F : Ω ≃ₐ[K] Ω, ∃ hq : HasTwoAdicFrobenius (kummerN K Ω ϖ h.two_ne_zero) F,
      ∀ (M : Type x) [AddCommGroup M] [DistribMulAction (Ω ≃ₐ[K] Ω) M]
        (htriv : ∀ (g : Ω ≃ₐ[K] Ω) (m : M), g • m = m) (hM : IsTwoPrimary M)
        (FrM : M →+ M) (f : contCocycles1 (Ω ≃ₐ[K] Ω) M),
        haveI : Algebra.IsIntegral K Ω := ⟨Algebra.IsSeparable.isIntegral K⟩
        q • h1TrivEquiv hq htriv hM (QuotientAddGroup.mk
            (frobCocycle htriv (frobConj Φ hΦK) (frobConj_continuous Φ hΦK) FrM f)) =
          FrM (h1TrivEquiv hq htriv hM (QuotientAddGroup.mk f)) := by
  obtain ⟨F, hF⟩ := exists_kummerFrobenius h
  have hq : HasTwoAdicFrobenius (kummerN K Ω ϖ h.two_ne_zero) F :=
    ⟨kummerN_normal h, fun U hU => kummerN_odd_index h U hU, hF⟩
  exact ⟨F, hq, fun M _ _ htriv hM FrM f =>
    h1TrivEquiv_frob_of_frobLift h Φ hΦK hϖ q hres hq htriv hM FrM f⟩

end Tame

end ZInQ.Contrib.K16LocalCone
