import Mathlib
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction

/-!
# Prime-to-`q` torsion and good reduction over `ℚ_q` (PROVED from TauCeti)

For a prime `q`, `E/ℚ_q` with good reduction (Mathlib's `HasGoodReduction ℤ_[q]`) and `m` prime to
`q`, the `m`-torsion of `E(ℚ_q)` is isomorphic to the `m`-torsion of Mathlib's reduction
`E.reduction ℤ_[q]` (**`torsionReduction_nonempty`**). This holds at every prime `q`, including
`2` and `3`.

The proof is TauCeti's `WeierstrassCurve.torsionReductionAddEquiv`, at `A = ℤ`, `F = ℚ` and the
place `vq q` of `q`, applied to `C`, the integral model `integralModel ℤ_[q] E` carried to the
completed integers. It is transported along Mathlib's `Padic.adicCompletionEquiv` (`σq`) and
`PadicInt.adicCompletionIntegersEquiv` (`φq`, compatible: `φq_compat`).

* The generic fibre: `E.map σq = C ⊗ ℚ_(q)` (`pointEquivMap`, `pointEquivOfEq`).
* The special fibre: TauCeti's reduced curve is `C ⊗ k`, by `integralModel_baseChange_self`. It is
  `E.reduction ℤ_[q]` carried along the induced residue-field isomorphism.
* `isUnit_Δ_integralModel`: the discriminant of the integral model is a unit, so `C` is elliptic.
* `natCast_notMem_vq`: `m ∉ (q)`.

No model change appears. Mathlib's `reduction` is the reduction of the integral model of `E` itself
(`HasGoodReduction` makes `E` minimal, and its integral model has unit discriminant), and that is
the model TauCeti reduces.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.TorsionReductionQp

open IsDedekindDomain WeierstrassCurve

section Transport

/-- Points of a Weierstrass curve are carried bijectively along a field isomorphism (PROVED). -/
def pointEquivMap {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] (σ : K ≃+* L)
    (W : WeierstrassCurve K) :
    W.toAffine.Point ≃+ (W.map (σ : K →+* L)).toAffine.Point where
  toEquiv := Equiv.ofBijective
    (Affine.Point.mapAlong (W := W) (σ : K →+* L) (σ : K →+* L).injective)
    ⟨Affine.Point.mapAlong_injective _ _, by
      intro P
      cases P with
      | zero => exact ⟨0, rfl⟩
      | some x y h =>
        have h' : W.toAffine.Nonsingular (σ.symm x) (σ.symm y) := by
          refine (Affine.map_nonsingular W.toAffine (f := (σ : K →+* L))
            (σ : K →+* L).injective _ _).1 ?_
          simpa using h
        refine ⟨Affine.Point.some (σ.symm x) (σ.symm y) h', ?_⟩
        rw [Affine.Point.mapAlong_some, Affine.Point.some.injEq]
        exact ⟨σ.apply_symm_apply x, σ.apply_symm_apply y⟩⟩
  map_add' P Q := Affine.Point.mapAlong_add _ (σ : K →+* L).injective P Q

/-- Points of equal curves (PROVED). -/
def pointEquivOfEq {K : Type*} [Field K] [DecidableEq K] {W W' : WeierstrassCurve K} (h : W = W') :
    W.toAffine.Point ≃+ W'.toAffine.Point := by
  subst h
  exact AddEquiv.refl _

/-- An additive isomorphism restricts to the `n`-torsion (PROVED). -/
def torsionEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) (n : ℤ) :
    Submodule.torsionBy ℤ M n ≃+ Submodule.torsionBy ℤ N n where
  toFun x := ⟨e x, by
    rw [Submodule.mem_torsionBy_iff, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 x.2,
      map_zero]⟩
  invFun y := ⟨e.symm y, by
    rw [Submodule.mem_torsionBy_iff, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 y.2,
      map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add e _ _)

end Transport

section Qp

variable (q : ℕ) [hq : Fact q.Prime]

/-- The place of `ℚ` at `q`, as a height-one prime of `ℤ`. -/
abbrev vq : HeightOneSpectrum ℤ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨q, hq.out⟩

/-- `ℚ_q ≃ ℚ` completed at `q` (Mathlib's `Padic.adicCompletionEquiv`). -/
def σq : ℚ_[q] ≃+* (vq q).adicCompletion ℚ :=
  RingEquivClass.toRingEquiv (Padic.adicCompletionEquiv ℤ ⟨q, hq.out⟩)

/-- `ℤ_q ≃` the completed integers (Mathlib's `PadicInt.adicCompletionIntegersEquiv`). -/
def φq : ℤ_[q] ≃+* (vq q).adicCompletionIntegers ℚ :=
  RingEquivClass.toRingEquiv (PadicInt.adicCompletionIntegersEquiv ℤ ⟨q, hq.out⟩)

theorem φq_compat :
    (algebraMap ((vq q).adicCompletionIntegers ℚ) ((vq q).adicCompletion ℚ)).comp
        (φq q : ℤ_[q] →+* _) =
      (σq q : ℚ_[q] →+* _).comp (algebraMap ℤ_[q] ℚ_[q]) := by
  refine RingHom.ext fun x => ?_
  exact PadicInt.coe_adicCompletionIntegersEquiv_apply ℤ ⟨q, hq.out⟩ x

/-- `m ∉ (q)` for `m` prime to `q` (PROVED). -/
theorem natCast_notMem_vq {m : ℕ} (hm : m.Coprime q) : ((m : ℤ) : ℤ) ∉ (vq q).asIdeal := by
  intro hmem
  have hspan := Rat.HeightOneSpectrum.span_natGenerator (R := ℤ) (vq q)
  have hgen : Rat.HeightOneSpectrum.natGenerator (vq q) = q := by
    have := congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).apply_symm_apply
      (⟨q, hq.out⟩ : Nat.Primes))
    exact this
  have h1 : Rat.IsIntegralClosure.intEquiv ℤ (m : ℤ) ∈ Ideal.span {((q : ℕ) : ℤ)} := by
    rw [← hgen, hspan]
    exact Ideal.mem_map_of_mem _ hmem
  rw [map_natCast, Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at h1
  have h2 : q ∣ Nat.gcd m q := Nat.dvd_gcd h1 dvd_rfl
  rw [hm] at h2
  exact hq.out.one_lt.ne' (Nat.dvd_one.mp h2)

/-- The discriminant of the integral model of a curve with good reduction is a unit (PROVED). -/
theorem isUnit_Δ_integralModel (E : WeierstrassCurve ℚ_[q]) [hE : E.HasGoodReduction ℤ_[q]] :
    IsUnit (integralModel ℤ_[q] E).Δ := by
  have hbc : (integralModel ℤ_[q] E).baseChange ℚ_[q] = E := baseChange_integralModel_eq ℤ_[q] E
  have hv := hE.goodReduction
  rw [← hbc, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at hv
  have h1 := (HeightOneSpectrum.valuation_of_algebraMap
    (IsDiscreteValuationRing.maximalIdeal ℤ_[q]) (integralModel ℤ_[q] E).Δ).symm.trans hv
  exact IsLocalRing.notMem_maximalIdeal.mp (HeightOneSpectrum.intValuation_eq_one_iff.mp h1)

/-- **Milne's Corollary 4.2(b), with Remark 4.3, over `ℚ_q`** (PROVED from TauCeti's
`torsionReductionAddEquiv`): for `E/ℚ_q` with good reduction and `m` prime to `q`, the `m`-torsion
of `E(ℚ_q)` is isomorphic to the `m`-torsion of the reduction. -/
theorem torsionReduction_nonempty [DecidableEq ℚ_[q]]
    [DecidableEq (IsLocalRing.ResidueField ℤ_[q])] (E : WeierstrassCurve ℚ_[q])
    [hE : E.HasGoodReduction ℤ_[q]] {m : ℕ} (hm : m.Coprime q) :
    Nonempty (Submodule.torsionBy ℤ E.toAffine.Point (m : ℤ) ≃+
      Submodule.torsionBy ℤ (E.reduction ℤ_[q]).toAffine.Point (m : ℤ)) := by
  classical
  set E₀ := integralModel ℤ_[q] E with hE₀
  have hbc : E₀.baseChange ℚ_[q] = E := baseChange_integralModel_eq ℤ_[q] E
  set C : WeierstrassCurve ((vq q).adicCompletionIntegers ℚ) := E₀.map (φq q : ℤ_[q] →+* _) with hC
  have : C.IsElliptic := ⟨by
    rw [hC, WeierstrassCurve.map_Δ]
    exact (isUnit_Δ_integralModel q E).map _⟩
  have hn := natCast_notMem_vq q hm
  let T := C.torsionReductionAddEquiv (vq q) hn
  -- the generic fibre
  have hL : E.map (σq q : ℚ_[q] →+* _) = C.baseChange ((vq q).adicCompletion ℚ) := by
    rw [← hbc, hC, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_map, WeierstrassCurve.map_map, φq_compat]
  let eL : E.toAffine.Point ≃+ (C.baseChange ((vq q).adicCompletion ℚ)).toAffine.Point :=
    (pointEquivMap (σq q) E).trans (pointEquivOfEq hL)
  -- the special fibre
  let ψ := IsLocalRing.ResidueField.mapEquiv (φq q)
  have hR : (E₀.map (IsLocalRing.residue ℤ_[q])).map (ψ : IsLocalRing.ResidueField ℤ_[q] →+*
        IsLocalRing.ResidueField ((vq q).adicCompletionIntegers ℚ)) =
      (integralModel ((vq q).adicCompletionIntegers ℚ)
          (C.baseChange ((vq q).adicCompletion ℚ))).map
        (IsLocalRing.residue ((vq q).adicCompletionIntegers ℚ)) := by
    rw [integralModel_baseChange_self, hC, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
  let eR : (E.reduction ℤ_[q]).toAffine.Point ≃+ _ :=
    (pointEquivMap ψ (E₀.map (IsLocalRing.residue ℤ_[q]))).trans (pointEquivOfEq hR)
  exact ⟨(torsionEquiv eL (m : ℤ)).trans (T.trans (torsionEquiv eR.symm (m : ℤ)))⟩

end Qp

end ZInQ.Contrib.TorsionReductionQp
