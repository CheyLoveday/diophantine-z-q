import ZInQKernel.Contrib.OneProof.Ms7Mx.G3.Nos
import ZInQKernel.Contrib.OneProof.Ms7E24.GoodReduction.Adapters
import ZInQKernel.Contrib.OneProof.Ms2Final.Pre
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia

/-!
# Two-power division towers at good odd places

The local Kummer conditions and the moving-prime inertia argument in Theorem 5.3 use division
points at good places away from `2`. Good reduction gives an integral model with unit
discriminant over the completion. The vendored Tau Ceti theorem on
division points applies on that model. The change of variables commutes with the Galois action,
so it gives the result on the original curve and for every compatible tower.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.G3

open NumberField IsDedekindDomain ValuativeRel WeierstrassCurve
open scoped WithZero
open ZInQ.Manuscript.RC.CoefModules (FullTorsion ptEquiv smul_basePt smul_ptEquiv)
open ZInQ.Contrib.CloudB3RC53 (Adm Ecurve)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (KummerUnramifiedGoodOdd
  kummerUnramifiedGoodOdd_of_divTower)

/-- Inertia fixes all the points in a two-power division tower of a local point at a good odd
place. The division-point theorem used here is the vendored proof of the good-reduction
implication of Silverman, *The Arithmetic of Elliptic Curves*, VIII.1.5(b). -/
theorem divTowersUnramifiedGoodOdd_proved {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] : DivTowersUnramifiedGoodOdd W := by
  classical
  intro q hq Q σ hσ R hR n
  let F := q.adicCompletion K
  let B := W.baseChange F
  obtain ⟨C, ha₁, ha₂, ha₃, ha₄, ha₆, hΔ⟩ :=
    Ms7E24.hasGoodReductionOverCompletion_of_hasGoodReductionAt q W hq.2
  have hval := ValuativeRel.isEquiv (ValuativeRel.valuation F) (Valued.v : Valuation F ℤᵐ⁰)
  have lift : ∀ z : F, (Valued.v : Valuation F ℤᵐ⁰) z ≤ 1 →
      ∃ r : 𝒪[F], algebraMap 𝒪[F] F r = z :=
    fun _ hz => (Valuation.integer.integers (ValuativeRel.valuation F)).exists_of_le_one
      (hval.le_one_iff_le_one.mpr hz)
  letI : WeierstrassCurve.IsIntegral 𝒪[F] (C • B) :=
    isIntegral_of_exists_lift _ (lift _ ha₁) (lift _ ha₂) (lift _ ha₃) (lift _ ha₄) (lift _ ha₆)
  letI : (integralModel 𝒪[F] (C • B)).IsElliptic := by
    rw [isElliptic_iff,
      (Valuation.integer.integers (ValuativeRel.valuation F)).isUnit_iff_valuation_eq_one,
      integralModel_Δ_eq]
    exact hval.eq_one_iff_eq_one.mpr hΔ
  have hinertia : σ ∈ TauCeti.inertiaSubgroup F := by
    refine TauCeti.mem_inertiaSubgroup_iff.2 fun x hx => ?_
    let y : TauCeti.maximalUnramifiedExtension F (AlgebraicClosure F) := ⟨x, hx⟩
    have hrestrict : σ.restrictNormal (TauCeti.maximalUnramifiedExtension F (AlgebraicClosure F))
        = 1 := hσ
    simpa only [hrestrict, AlgEquiv.one_apply] using
      (AlgEquiv.restrictNormal_commutes σ _ y).symm
  have hm : ((2 ^ n : ℕ) : 𝓀[F]) ≠ 0 := by
    rw [← map_natCast (IsLocalRing.residue 𝒪[F]), IsLocalRing.residue_ne_zero_iff_isUnit,
      Nat.cast_pow]
    exact ((q.isUnit_natCast_integer_adicCompletion_iff (K := K) 2).2 hq.1).pow n
  let P := (ptEquiv F B).symm (R n)
  have hP : ptEquiv F B P = R n := (ptEquiv F B).apply_symm_apply (R n)
  have hmultiple : Affine.Point.map (W' := B) σ.toAlgHom ((2 ^ n : ℕ) • P) =
      (2 ^ n : ℕ) • P := by
    apply (ptEquiv F B).injective
    rw [← smul_ptEquiv, map_nsmul, hP, hR.two_pow_smul, smul_basePt]
  let e := B.pointEquivVariableChange (AlgebraicClosure F) C
  have hmultiple' : Affine.Point.map (W' := C • B) σ.toAlgHom ((2 ^ n : ℕ) • e.symm P) =
      (2 ^ n : ℕ) • e.symm P := by
    rw [← map_nsmul e.symm, map_pointEquivVariableChange_symm, hmultiple]
  have hfixed' := Affine.Point.map_eq_self_of_mem_inertiaSubgroup_algebraicClosure
    hm hinertia hmultiple'
  have hfixed : Affine.Point.map (W' := B) σ.toAlgHom P = P := by
    apply e.symm.injective
    rw [← map_pointEquivVariableChange_symm]
    exact hfixed'
  rw [← hP, smul_ptEquiv, hfixed]

/-- The `hDT` input to Theorem 5.3, edition MS7.7, at every admissible level. -/
theorem divTowersUnramifiedGoodOdd_at_admissible (ℓ : ℕ) (hadm : Adm ℓ) :
    letI := Ms2Final.pre2_isElliptic hadm
    ∀ (K : Type) [Field K] [NumberField K],
      DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K) := by
  letI := Ms2Final.pre2_isElliptic hadm
  exact fun K _ _ => divTowersUnramifiedGoodOdd_proved ((Ecurve ℓ).baseChange K)

/-- The good odd Kummer cocycles vanish on inertia. -/
theorem kummerUnramifiedGoodOdd_proved {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (W : WeierstrassCurve K) [W.IsElliptic]
    (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) : KummerUnramifiedGoodOdd W hFull :=
  kummerUnramifiedGoodOdd_of_divTower W hFull
    (divTowerUnramifiedGoodOdd_of_divTowers W (divTowersUnramifiedGoodOdd_proved W))

/-- Theorem 5.3's torsion inertia input at the primes away from twice the newform level. -/
theorem nosInertiaTwoPower_proved {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    (hls : Ms7E1.LevelSupport3) (hadm : Adm ℓ) : Ms7E6.NOSInertiaTwoPower ℓ :=
  nosInertiaTwoPower_of_divTowers hls hadm (fun K _ _ =>
    divTowersUnramifiedGoodOdd_proved ((Ecurve ℓ).baseChange K))

#print axioms divTowersUnramifiedGoodOdd_proved
#print axioms divTowersUnramifiedGoodOdd_at_admissible
#print axioms kummerUnramifiedGoodOdd_proved
#print axioms nosInertiaTwoPower_proved

end ZInQ.Contrib.OneProof.Ms7Mx.G3
