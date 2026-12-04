import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.TraceTwistIncl
import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.FibreTwist

/-!
# G-E, E4.5 (D), part 3: the `χ`-weighted trace of the actual Heegner point

The `χ`-version of main's `Ms3Coherence.actualTrace_heegnerActual_finsum` /
`actualTrace_heegnerActual_eq_gen`, for the stage at `(h, r)`:

* `actualTraceχ_heegnerActual_finsum` (PROVED): the `χ`-weighted trace through the fibre is
  `∑ᶠ_δ χ(out δ) out δ • P_{hr}`;
* **`incS_actualTraceχ_eq`** (PROVED): read in `E(K̄)`, it is the image of
  `Σ_{ρ ∈ Gal(H_h H_{hr}/K)} χ_h(ρ) ρ y_{hr}`, when `χ(out δ) = χ_h(res δ)` (the sign match,
  `quadChar_eq_chiF`).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.PrintsArith (Qbar HeegnerPointData GalQ)
open ZInQ.Contrib.OneProof.Ms3Coherence (tauOf tauOf_apply fixesK_tauOf liftQ_tauOf
  inflMap_refl_eq)
open ZInQ.Contrib.CloudB3RC53.RankCounts (unramifiedOutside resAbs resAbs_surjective resUnr_comp
  resAbs_apply_coe resUnr_surjective)
open WeierstrassCurve WeierstrassCurve.Affine TensorProduct
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields ZInQ.Contrib.CloudB3RC53.CST
open NumberField IsDedekindDomain

section Main

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass groupRingTop ptSAction
attribute [local instance] charZero_sub

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve ℚ)
  {S S₀ : Set (HeightOneSpectrum (𝓞 K))} (hS : S₀ ⊆ S) (h01 : S₀ ⊆ S)
  [(E.baseChange K).IsElliptic] (i : ℕ) [NeZero i] (s : KS K S₀) {h : K}
  (hs : s ^ 2 = algebraMap K (KS K S₀) h) (hs0 : s ≠ 0)
  (hFull : FullTorsion K S₀ (E.baseChange K) (2 ^ i))
  [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] (π : GKS K S₀ →* Δ) [IsOpenKer (alphaShap s hs hs0 π)]
  (ψ : Δ →* (Acoef i)ˣ) (Pk : Set (HeightOneSpectrum (𝓞 K))) (hψ : Function.Injective ψ)
  (hΨ : PsiTrivialAt2N i π ψ Pk) {ι : Type} (place : ι × Bool → Places K S)
  {cp : CSTParam E} {emb : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K}
  {D : HeegnerPointData E}

/-- **The `χ`-weighted trace of the actual Heegner point through the fibre `t = 0`**
(PROVED; the `χ`-version of main's `actualTrace_heegnerActual_finsum`). -/
theorem actualTraceχ_heegnerActual_finsum (ψ' : Δ →* (Acoef i)ˣ) (χ : GKS K S →* ℤˣ)
    (hA : FullAnchor E K cp emb κ D) {Tp : Finset ι}
    {S'' : Set (HeightOneSpectrum (𝓞 K))} (h'' : S'' ⊆ S) (d : ℕ) [NeZero d]
    (hcop : Nat.Coprime d (D.N * D.DK.natAbs))
    (hSd : ∀ v : HeightOneSpectrum (𝓞 K), (d : 𝓞 K) ∈ v.asIdeal → v ∈ S'')
    (hmS : ∀ v : HeightOneSpectrum (𝓞 K), ((2 ^ i : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S'')
    (hgood : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S'' →
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt (E.baseChange K) v)
    (hα : fixH (h''.trans (Set.Subset.refl S)) (heegnerL d hSd) ≤ (alphaInfl hS s hs hs0 π).ker)
    (hplace : ∀ j, j.1 ∉ Tp → (place j).1 ∉ S'') :
    actualTraceχ ψ' χ (heegnerActual E hS h01 (Set.Subset.refl S) i s hs hs0 hFull π ψ Pk hψ hΨ
        place hA h'' d hcop hSd hmS hgood hα hplace) =
      ∑ᶠ δ : GKS K S ⧸ fixH (h''.trans (Set.Subset.refl S)) (heegnerL d hSd),
        ((χ (Quotient.out δ) : ℤˣ) : ℤ) • (Quotient.out δ • ptMap h'' (E.baseChange K)
          (realize E S'' κ.toAlgHom (D.H d) (field_ii hA d hcop S'' hSd) (D.y d)
            (anchor_coords hA.anchor (Nat.pos_of_ne_zero (NeZero.ne d)) hcop))) := by
  have := finite_quotient_fixH (h''.trans (Set.Subset.refl S)) (heegnerL d hSd)
  let := Fintype.ofFinite (GKS K S ⧸ fixH (h''.trans (Set.Subset.refl S)) (heegnerL d hSd))
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [inflMap_refl_eq]
  congr 2
  have : Fact (1 < 2 ^ i) := ⟨Nat.one_lt_two_pow (NeZero.ne i)⟩
  change ZInQ.Contrib.OneProof.Ms2Heegner.ambFib (E.baseChange K) i ψ'
    (CoefMod.equiv (MonoidAlgebra ℤ Δ) 1 _ ((1 : MonoidAlgebra ℤ Δ) ⊗ₜ _)) = _
  rw [ZInQ.Contrib.OneProof.Ms2Heegner.ambFib_tmul, ZInQ.Contrib.OneProof.Ms2Heegner.epsA_one,
    map_one, ZMod.val_one, Nat.cast_one, one_zsmul]

open Classical in
/-- **The `χ`-weighted trace of the actual Heegner point of conductor `hr`, read in `E(K̄)`, is
the image of `Σ_ρ χ_h(ρ) ρ y_{hr}`** (PROVED; the `χ`-version of main's
`actualTrace_heegnerActual_eq_gen`), given the sign match `hχ`. -/
theorem incS_actualTraceχ_eq (ψ' : Δ →* (Acoef i)ˣ) (χ : GKS K S →* ℤˣ)
    (hA : FullAnchor E K cp emb κ D) {Tp : Finset ι}
    {S'' : Set (HeightOneSpectrum (𝓞 K))} (h'' : S'' ⊆ S) (c r : ℕ) [NeZero c] [NeZero r]
    (hcop : Nat.Coprime (c * r) (D.N * D.DK.natAbs))
    (hSd : ∀ v : HeightOneSpectrum (𝓞 K), ((c * r : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S'')
    (hmS : ∀ v : HeightOneSpectrum (𝓞 K), ((2 ^ i : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S'')
    (hgood : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S'' →
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt (E.baseChange K) v)
    (hα : fixH (h''.trans (Set.Subset.refl S)) (heegnerL (c * r) hSd) ≤
      (alphaInfl hS s hs hs0 π).ker)
    (hplace : ∀ j, j.1 ∉ Tp → (place j).1 ∉ S'') (hadm : D.Admissible c r)
    {w : ringField K c} {a : K} (hw : w ^ 2 = algebraMap K _ a) (hw0 : w ≠ 0)
    (hχ : ∀ δ, χ (Quotient.out δ) =
      chiF r hw hw0 (resStageAt κ (h''.trans (Set.Subset.refl S)) c r hSd δ)) :
    incS S (E.baseChange K) (actualTraceχ ψ' χ (heegnerActual E hS h01 (Set.Subset.refl S) i s
        hs hs0 hFull π ψ Pk hψ hΨ place hA h'' (c * r) hcop hSd hmS hgood hα hplace)) =
      compQ E κ.toAlgHom (Point.map (W' := E.toAffine) (embQ κ (stageFieldAt K c r))
        (∑ ρ, ((chiF r hw hw0 ρ : ℤˣ) : ℤ) • galAct E ρ (stageYhr hA c r hadm))) := by
  have := finite_quotient_fixH (h''.trans (Set.Subset.refl S)) (heegnerL (c * r) hSd)
  rw [actualTraceχ_heegnerActual_finsum E hS h01 i s hs hs0 hFull π ψ Pk hψ hΨ place ψ' χ hA h''
    (c * r) hcop hSd hmS hgood hα hplace]
  rw [map_sum, map_sum, map_finsum _ (Set.toFinite _), ← finsum_eq_sum_of_fintype,
    ← finsum_comp_equiv (Equiv.ofBijective _
      (resStageAt_bijective κ (h''.trans (Set.Subset.refl S)) c r hSd))]
  refine finsum_congr fun δ => ?_
  rw [Equiv.ofBijective_apply, map_zsmul, map_zsmul, map_zsmul, hχ δ]
  congr 1
  rw [← ptMap_smul h'' (E.baseChange K) (Quotient.out δ), incS_ptMap h'',
    ← compQ_map_of_agree E S'' κ.toAlgHom (D.H (c * r)) (field_ii hA (c * r) hcop S'' hSd)
      (D.y (c * r)) _ (tauOf κ (liftAbs (Quotient.out δ))) (inflMap K h'' (Quotient.out δ)) ?hag,
    ← embQ_stageYhr hA c r hadm]
  · exact congrArg (compQ E κ.toAlgHom) (map_embQ_galAct κ E (stageFieldAt K c r) _ _
      (liftQ_spec κ _ _ (fixesK_tauOf κ _)) _)
  · intro x hx
    rw [inflMap_apply_of_resAbs h'' (Quotient.out δ) _ (resAbs_liftAbs _)]
    exact κ.apply_symm_apply _

end Main

end ZInQ.Contrib.OneProof.Ms7Mx.GE
