import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreClass
import ZInQKernel.Contrib.OneProof.Ms2Heegner.RingClassOne
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.StageOfAnchor

/-!
# The trace of the actual Heegner point of conductor `r` is the weighted point of the stage

Manuscript `diophantine_zq.tex`, the anchored Heegner points and their traces (tex 2914–2936) and
the fibre `t = 0` of the stage (tex 3912–3916).

The actual Heegner point of conductor `d` (lane E2's `heegnerActual`) is `1 ⊗ P_d`, `P_d ∈ E(K_{S''})`
the realization of `y_d` along `κ`, with the transfer subgroup `G_{H_d}` and the transversal
`δ ↦ out δ`. Its trace `∑_δ r_δ (1 ⊗ P_d)` read through the fibre `t = 0` is
`∑_{δ ∈ G_{K,S}/G_{H_d}} δ(P_d)`. For `d = r` this is the weighted point
`W = Tr_{F_r/K} y_r` of the split-norm stage (`stageW`, `F_r = H_1 H_r = H_r`) read in `E(K_S)`.

The proof maps both sides injectively to `E(K̄)` (through `κ` on the side of `ℚ̄`); both become
sums of conjugates of `y_r`, and the restriction `G_{K,S}/G_{H_r} → Gal(F_r/K)` is a bijection
(injective by the definition of `G_{H_r}`, and both sides have `[H_r : K]` elements).

* `tauOf`, `fixesK_tauOf`, `liftQ_tauOf`: an automorphism of `K̄` over `K` read in `G_ℚ` along
  `κ`, and the element of `Gal(L/K)` it induces;
* `compQ_embQ_baseChange`: `E(K) → E(F) → E(ℚ̄) → E(K̄)` is `E(K) → E(K_S) → E(K̄)`;
* `actualTrace_heegnerActual_finsum`: the trace of the actual point is `∑ᶠ_δ out δ • P_d`;
* `resStage`, `resStage_bijective`: the restriction `G_{K,S}/G_{H_d} → Gal(F_d/K)`;
* **`actualTrace_heegnerActual_eq_gen`**, **`actualTrace_heegnerActual_eq`**,
  **`actualTrace_actualPt_zero_eq`** (PROVED): the trace is the weighted point.

Kinds: definitions and PROVED.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace ZInQ.Contrib.OneProof.Ms3Coherence

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.PrintsArith (Qbar HeegnerPointData GalQ)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.OneProof.Ms2Heegner (actualTrace inclK)
open ZInQ.Contrib.CloudB3RC53.RankCounts (unramifiedOutside resAbs resAbs_surjective resUnr_comp
  resAbs_apply_coe resUnr_surjective)
open WeierstrassCurve WeierstrassCurve.Affine TensorProduct
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields ZInQ.Contrib.CloudB3RC53.CST

/-! ### `Gal(K̄/K)` read in `G_ℚ` -/

section Galois

variable {K : Type} [Field K] [NumberField K] (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K)

/-- An automorphism of `K̄` over `K`, read in `G_ℚ` along `κ`. Kind: definition. -/
def tauOf (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : GalQ :=
  (κ.trans (σ.restrictScalars ℚ)).trans κ.symm

/-- `tauOf κ σ = κ⁻¹ ∘ σ ∘ κ`. Kind: PROVED. -/
theorem tauOf_apply (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (x : Qbar) :
    tauOf κ σ x = κ.symm (σ (κ x)) := rfl

/-- `tauOf κ σ` fixes (the image of) `K`. Kind: PROVED. -/
theorem fixesK_tauOf (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    FixesK κ (tauOf κ σ) := fun a => by
  rw [tauOf_apply, AlgEquiv.apply_symm_apply, AlgEquiv.commutes]

/-- The element of `Gal(L/K)` induced by `tauOf κ σ` is the restriction of `σ` to `L`.
Kind: PROVED. -/
theorem liftQ_tauOf (L : IntermediateField K (SeparableClosure K)) [Normal K L]
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (z : L) :
    sepIncl K (liftQ κ L (tauOf κ σ) (fixesK_tauOf κ σ) z : SeparableClosure K) =
      σ (sepIncl K (z : SeparableClosure K)) := by
  have h := liftQ_spec κ L (tauOf κ σ) (fixesK_tauOf κ σ) z
  rw [tauOf_apply, embQ_apply, embQ_apply, AlgEquiv.apply_symm_apply] at h
  exact (κ.symm.injective h).symm

/-- `G_{K,S} → G_{K,S}` along `S ⊆ S` is the identity. Kind: PROVED. -/
theorem inflMap_refl_eq {S : Set (HeightOneSpectrum (𝓞 K))} (g : GKS K S) :
    inflMap K (Set.Subset.refl S) g = g := by
  obtain ⟨σ, rfl⟩ := resAbs_surjective K S g
  exact resUnr_comp K (Set.Subset.refl S) σ

end Galois

/-! ### Points of `E(K)` -/

section Base

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve ℚ)
  (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K) (L : IntermediateField K (SeparableClosure K))
  (S : Set (HeightOneSpectrum (𝓞 K)))

open Classical in
/-- **`E(K) → E(F) → E(ℚ̄) → E(K̄)` is `E(K) → E(K_S) → E(K̄)`** (along `κ`). Kind: PROVED. -/
theorem compQ_embQ_baseChange (Wpt : (E.baseChange K).toAffine.Point) :
    compQ E κ.toAlgHom (Point.map (W' := E.toAffine) (embQ κ L)
        (Point.baseChange (W' := E.toAffine) K L Wpt)) =
      incS S (E.baseChange K) (inclK (E.baseChange K) S Wpt) := by
  rcases Wpt with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, map_zero, map_zero, map_zero]
    erw [map_zero]
  · simp only [Point.baseChange, inclK, incS, Point.map_some]
    obtain ⟨h', hc⟩ := compQ_some E κ.toAlgHom
      ((E.toAffine.baseChange_nonsingular (embQ κ L).injective _ _).2
        ((E.toAffine.baseChange_nonsingular (Algebra.ofId K L).injective _ _).2 h))
    rw [hc]
    erw [Point.map_some]
    simp only [Point.some.injEq]
    constructor
    · simp [embQ_apply]
    · simp [embQ_apply]

end Base

/-! ### The restriction `G_{K,S}/G_{H_d} → Gal(F_d/K)` -/

section Res

variable {K : Type} [Field K] [NumberField K] (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K)
  {S S'' : Set (HeightOneSpectrum (𝓞 K))} (h'' : S'' ⊆ S) (d : ℕ) [NeZero d]
  (hSd : ∀ v : HeightOneSpectrum (𝓞 K), (d : 𝓞 K) ∈ v.asIdeal → v ∈ S'')

/-- **The restriction `G_{K,S}/G_{H_d} → Gal(F_d/K)`** of the chosen representative (through a
lift to `Gal(K̄/K)`). Kind: definition. -/
def resStage (δ : GKS K S ⧸ fixH h'' (heegnerL d hSd)) : stageField K d ≃ₐ[K] stageField K d :=
  liftQ κ (stageField K d) (tauOf κ (liftAbs (Quotient.out δ))) (fixesK_tauOf κ _)

/-- `resStage δ` is the restriction of the lift of `out δ` to `F_d`. Kind: PROVED. -/
theorem resStage_spec (δ : GKS K S ⧸ fixH h'' (heegnerL d hSd)) (z : stageField K d) :
    sepIncl K (resStage κ h'' d hSd δ z : SeparableClosure K) =
      liftAbs (Quotient.out δ) (sepIncl K (z : SeparableClosure K)) :=
  liftQ_tauOf κ (stageField K d) _ z

/-- **The restriction is injective**: two representatives with the same restriction to
`F_d ⊇ H_d` differ by an element of `G_{H_d}`. Kind: PROVED. -/
theorem resStage_injective : Function.Injective (resStage κ h'' d hSd) := by
  intro δ δ' he
  have key : ∀ z : stageField K d, liftAbs (Quotient.out δ) (sepIncl K (z : SeparableClosure K)) =
      liftAbs (Quotient.out δ') (sepIncl K (z : SeparableClosure K)) := fun z => by
    rw [← resStage_spec κ h'' d hSd δ z, ← resStage_spec κ h'' d hSd δ' z, he]
  rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' δ', QuotientGroup.eq, mem_fixH]
  intro x hx
  apply Subtype.ext
  rw [inflMap_apply_of_resAbs h'' _ ((liftAbs (Quotient.out δ))⁻¹ * liftAbs (Quotient.out δ'))
    (by rw [map_mul, map_inv, resAbs_liftAbs, resAbs_liftAbs]; rfl)]
  rw [mem_heegnerL] at hx
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  let w : stageField K d := ⟨y, le_sup_right (a := ringField K 1) hy⟩
  have hw : sepIncl K (w : SeparableClosure K) = (x : AlgebraicClosure K) := hyx
  rw [← hw, AlgEquiv.mul_apply, ← key w, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

/-- `G_{K,S}/G_{H_d}` and `Gal(F_d/K)` have the same number of elements (`F_d = H_1 H_d = H_d`).
Kind: PROVED. -/
theorem card_quotient_eq_card_stage :
    Nat.card (GKS K S ⧸ fixH h'' (heegnerL d hSd)) =
      Nat.card (stageField K d ≃ₐ[K] stageField K d) := by
  have hs : Function.Surjective ((AlgEquiv.restrictNormalHom (heegnerL d hSd)).comp
      (show GKS K S →* (KS K S'' ≃ₐ[K] KS K S'') from (inflMap K h'').toMonoidHom)) :=
    (AlgEquiv.restrictNormalHom_surjective (KS K S'')).comp (resUnr_surjective K h'')
  let ε0 : heegnerL d hSd ≃ₐ[K] ringField K d :=
    (IntermediateField.restrictAlgEquiv (ringClassField_le_KS _ S''
      (cond_primes d hSd))).symm.trans
      (IntermediateField.equivMap (ringClassField (conductorOrder K d))
        (separableClosure K (AlgebraicClosure K)).val).symm
  let ε : heegnerL d hSd ≃ₐ[K] stageField K d :=
    ε0.trans (IntermediateField.equivOfEq
      (ZInQ.Contrib.OneProof.Ms2Heegner.stageField_eq_ringField d).symm)
  exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hs).toEquiv).trans
    (Nat.card_congr (AlgEquiv.autCongr ε).toEquiv)

/-- **The restriction `G_{K,S}/G_{H_d} → Gal(F_d/K)` is a bijection**. Kind: PROVED. -/
theorem resStage_bijective : Function.Bijective (resStage κ h'' d hSd) := by
  have := finite_quotient_fixH h'' (heegnerL d hSd)
  exact (resStage_injective κ h'' d hSd).bijective_of_nat_card_le
    (card_quotient_eq_card_stage h'' d hSd).ge

end Res

/-! ### The trace of the actual Heegner point -/

section Main

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass groupRingTop ptSAction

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

/-- **The trace of the actual Heegner point through the fibre `t = 0`** (tex 3203–3215,
3912–3916): `∑_δ r_δ (1 ⊗ P_d)` read through the fibre is `∑ᶠ_δ out δ • P_d`, `P_d` the realized
Heegner point. Kind: PROVED. -/
theorem actualTrace_heegnerActual_finsum (ψ' : Δ →* (Acoef i)ˣ)
    (hA : FullAnchor E K cp emb κ D) {Tp : Finset ι}
    {S'' : Set (HeightOneSpectrum (𝓞 K))} (h'' : S'' ⊆ S) (d : ℕ) [NeZero d]
    (hcop : Nat.Coprime d (D.N * D.DK.natAbs))
    (hSd : ∀ v : HeightOneSpectrum (𝓞 K), (d : 𝓞 K) ∈ v.asIdeal → v ∈ S'')
    (hmS : ∀ v : HeightOneSpectrum (𝓞 K), ((2 ^ i : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S'')
    (hgood : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S'' →
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt (E.baseChange K) v)
    (hα : fixH (h''.trans (Set.Subset.refl S)) (heegnerL d hSd) ≤ (alphaInfl hS s hs hs0 π).ker)
    (hplace : ∀ j, j.1 ∉ Tp → (place j).1 ∉ S'') :
    actualTrace ψ' (heegnerActual E hS h01 (Set.Subset.refl S) i s hs hs0 hFull π ψ Pk hψ hΨ place
        hA h'' d hcop hSd hmS hgood hα hplace) =
      ∑ᶠ δ : GKS K S ⧸ fixH (h''.trans (Set.Subset.refl S)) (heegnerL d hSd),
        Quotient.out δ • ptMap h'' (E.baseChange K)
          (realize E S'' κ.toAlgHom (D.H d) (field_ii hA d hcop S'' hSd) (D.y d)
            (anchor_coords hA.anchor (Nat.pos_of_ne_zero (NeZero.ne d)) hcop)) := by
  have := finite_quotient_fixH (h''.trans (Set.Subset.refl S)) (heegnerL d hSd)
  let := Fintype.ofFinite (GKS K S ⧸ fixH (h''.trans (Set.Subset.refl S)) (heegnerL d hSd))
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [inflMap_refl_eq]
  congr 1
  have : Fact (1 < 2 ^ i) := ⟨Nat.one_lt_two_pow (NeZero.ne i)⟩
  change ZInQ.Contrib.OneProof.Ms2Heegner.ambFib (E.baseChange K) i ψ'
    (CoefMod.equiv (MonoidAlgebra ℤ Δ) 1 _ ((1 : MonoidAlgebra ℤ Δ) ⊗ₜ _)) = _
  rw [ZInQ.Contrib.OneProof.Ms2Heegner.ambFib_tmul, ZInQ.Contrib.OneProof.Ms2Heegner.epsA_one,
    map_one, ZMod.val_one, Nat.cast_one, one_zsmul]

open Classical in
/-- **The trace of the actual Heegner point of conductor `d` is the weighted point of the stage at
`d`** (tex 2914–2936, 3912–3916), for a general support with `S₁ = S`: both sides read in `E(K̄)`
are `∑_{σ ∈ Gal(F_d/K)} σ(y_d)`. Kind: PROVED. -/
theorem actualTrace_heegnerActual_eq_gen (ψ' : Δ →* (Acoef i)ˣ)
    (hA : FullAnchor E K cp emb κ D) {Tp : Finset ι}
    {S'' : Set (HeightOneSpectrum (𝓞 K))} (h'' : S'' ⊆ S) (d : ℕ) [NeZero d]
    (hcop : Nat.Coprime d (D.N * D.DK.natAbs))
    (hSd : ∀ v : HeightOneSpectrum (𝓞 K), (d : 𝓞 K) ∈ v.asIdeal → v ∈ S'')
    (hmS : ∀ v : HeightOneSpectrum (𝓞 K), ((2 ^ i : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S'')
    (hgood : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S'' →
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt (E.baseChange K) v)
    (hα : fixH (h''.trans (Set.Subset.refl S)) (heegnerL d hSd) ≤ (alphaInfl hS s hs hs0 π).ker)
    (hplace : ∀ j, j.1 ∉ Tp → (place j).1 ∉ S'') (hadm : D.Admissible 1 d) :
    actualTrace ψ' (heegnerActual E hS h01 (Set.Subset.refl S) i s hs hs0 hFull π ψ Pk hψ hΨ place
        hA h'' d hcop hSd hmS hgood hα hplace) =
      inclK (E.baseChange K) S (stageW hA hadm) := by
  have := finite_quotient_fixH (h''.trans (Set.Subset.refl S)) (heegnerL d hSd)
  apply incS_injective S (E.baseChange K)
  rw [actualTrace_heegnerActual_finsum E hS h01 i s hs hs0 hFull π ψ Pk hψ hΨ place ψ' hA h'' d
    hcop hSd hmS hgood hα hplace]
  rw [← compQ_embQ_baseChange E κ (stageField K d) S, stageW_spec, map_sum, map_sum,
    map_finsum _ (Set.toFinite _), ← finsum_eq_sum_of_fintype,
    ← finsum_comp_equiv (Equiv.ofBijective _
      (resStage_bijective κ (h''.trans (Set.Subset.refl S)) d hSd))]
  refine finsum_congr fun δ => ?_
  rw [Equiv.ofBijective_apply, ← ptMap_smul h'' (E.baseChange K) (Quotient.out δ), incS_ptMap h'',
    ← compQ_map_of_agree E S'' κ.toAlgHom (D.H d) (field_ii hA d hcop S'' hSd) (D.y d) _
      (tauOf κ (liftAbs (Quotient.out δ))) (inflMap K h'' (Quotient.out δ)) ?hag,
    ← embQ_stageYr hA d hadm]
  · exact congrArg (compQ E κ.toAlgHom) (map_embQ_galAct κ E (stageField K d) _ _
      (liftQ_spec κ _ _ (fixesK_tauOf κ _)) _)
  · intro x hx
    rw [inflMap_apply_of_resAbs h'' (Quotient.out δ) _ (resAbs_liftAbs _)]
    exact κ.apply_symm_apply _

end Main

/-! ### The stage of the staged presentation -/

section Stage

attribute [local instance] acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x G.toFamily} {t : ℕ}

/-- **The trace of the actual Heegner point of conductor `d = r` at the stage `t + 1` is the
weighted point `W = Tr_{F_r/K} y_r` of the split-norm stage** (tex 2914–2936, 3912–3916), for an
arbitrary anchored datum `(cp, emb, κ, H)` with `FullAnchor` and an admissible `(1, r)`,
read in `E(K_S)`. Kind: PROVED. -/
theorem actualTrace_heegnerActual_eq {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K} {H : HeegnerPointData (Ecurve ℓ)}
    (hA : FullAnchor (Ecurve ℓ) C.K cp emb κ H) {Tp : Finset P.ι}
    {S'' : Set (HeightOneSpectrum (𝓞 C.K))} (h'' : S'' ⊆ P.S (t + 1)) (d : ℕ) [NeZero d]
    (hcop : Nat.Coprime d (H.N * H.DK.natAbs))
    (hSd : ∀ v : HeightOneSpectrum (𝓞 C.K), (d : 𝓞 C.K) ∈ v.asIdeal → v ∈ S'')
    (hmS : ∀ v : HeightOneSpectrum (𝓞 C.K), ((2 ^ (t + 1) : ℕ) : 𝓞 C.K) ∈ v.asIdeal → v ∈ S'')
    (hgood : ∀ v : HeightOneSpectrum (𝓞 C.K), v ∉ S'' →
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt ((Ecurve ℓ).baseChange C.K) v)
    (hα : fixH (h''.trans (Set.Subset.refl (P.S (t + 1)))) (heegnerL d hSd) ≤
      (alphaInfl (Δ := (Acoef (t + 1))ˣ) (P.hS (t + 1)) (P.sh (t + 1)) (P.hs (t + 1))
        (P.hs0 (t + 1)) (P.piU (t + 1))).ker)
    (hplace : ∀ j, j.1 ∉ Tp → (P.place (t + 1) j).1 ∉ S'')
    {r : ℕ} [NeZero r] (hdr : d = r) (hadm : H.Admissible 1 r) :
    actualTrace (MonoidHom.id (Acoef (t + 1))ˣ)
      (let mk := heegnerActual (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ) (P.hS (t + 1)) (P.hS (t + 1))
        (Set.Subset.refl (P.S (t + 1))) (t + 1) (P.sh (t + 1)) (P.hs (t + 1)) (P.hs0 (t + 1))
        (HasFullTwoTorsion.full (t + 1)) (P.piU (t + 1)) (MonoidHom.id _) P.Pk
       mk (id_units_injective (t + 1)) (P.psiTrivialU (t + 1)) (P.place (t + 1)) (Tp := Tp) hA h''
        d hcop hSd hmS hgood hα hplace) =
      inclK ((Ecurve ℓ).baseChange C.K) (P.S (t + 1)) (stageW hA hadm) := by
  subst hdr
  let mk := actualTrace_heegnerActual_eq_gen (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ) (P.hS (t + 1))
    (P.hS (t + 1)) (t + 1) (P.sh (t + 1)) (P.hs (t + 1)) (P.hs0 (t + 1))
    (HasFullTwoTorsion.full (t + 1)) (P.piU (t + 1)) (MonoidHom.id _) P.Pk
  exact mk (id_units_injective (t + 1)) (P.psiTrivialU (t + 1)) (P.place (t + 1)) (MonoidHom.id _)
    hA h'' d hcop hSd hmS hgood hα hplace hadm

/-- **`E2TraceCoherence` for the stage's own inputs** (tex 2914–2936, 3912–3916): the trace of
lane E2's actual point `I.actualPt 0` (conductor `I.d = r`, the anchored datum `I.datum`) is the
weighted point `stageW` of the same anchored datum at `r`, read in `E(K_S)`. Kind: PROVED. -/
theorem actualTrace_actualPt_zero_eq (I : E2ChainInputsS P t) {r : ℕ} [NeZero r]
    (hd : I.d = r) (hadm : I.datum.Admissible 1 r) :
    actualTrace (MonoidHom.id (Acoef (t + 1))ˣ) (I.actualPt 0) =
      inclK ((Ecurve ℓ).baseChange C.K) (P.S (t + 1)) (stageW I.anchor hadm) :=
  haveI : NeZero (chainCond I.d P.ps 0) := ⟨(I.chainCond_pos 0).ne'⟩
  actualTrace_heegnerActual_eq I.anchor (I.classSupport_subset 0) (chainCond I.d P.ps 0)
    (I.hcop 0) (I.hSd 0) (I.hm 0) (I.hgood' 0) (I.hα 0) (I.hpl 0) hd hadm

end Stage

end ZInQ.Contrib.OneProof.Ms3Coherence
