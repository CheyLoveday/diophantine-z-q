import ZInQKernel.Contrib.CloudB3E2Norm.H20PresClassMatch

/-!
# G-E, E2: the step identity for a given anchored datum

Manuscript `diophantine_zq.tex`, tex 2914–2936 (one choice of CM points), 3080–3084, 3915,
4157–4172.

Main's chain `hnorm_of_full_anchor` → `gx_step_anchored` → `gx_step_heegner` →
`gx_step_heegner_at` starts from `∃ D, D.NormRelations ∧ FullAnchor … D` and returns the step
identity for *some* anchored datum. Every proof passes the datum through unchanged. Here the same
statements are proved for a **given** anchored datum `D` (for instance main's
`MsHeegnerStages.printDatum`), so that all stages of an address, and all addresses of a chain, use
one datum. The text makes one choice of CM points (tex 2914–2930).

* `hnorm_univ` (PROVED): `hnorm` for the realized points of `D` (cf. `hnorm_of_full_anchor`).
  Admissibility is used only through main's `admissible_coprime_d`/`_dq` and the field lemmas.
* `gx_step_anchored_univ` (PROVED), `gx_step_heegner_univ` (PROVED),
  **`gx_step_heegner_at_univ`** (PROVED): the step identities of main for the given `D`.

The universal forms add the binder `[NeZero q]` at the first two levels; main's `gx_step_heegner`
and `gx_step_heegner_at` already carry it.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Contrib.CloudB3RC53.HeegnerCohomology.TwistedTransfer
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.Limits
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Central (pointFactor)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open NumberField IsDedekindDomain TensorProduct WeierstrassCurve
open ZInQ.Manuscript.RC.PrintsArith ZInQ.Contrib.CloudB3RC53.CST
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped WeierstrassCurve

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass groupRingTop ptSAction

/-! ### `hnorm` for a given anchored datum -/

section Norm

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve ℚ)
  {S S₀ : Set (HeightOneSpectrum (𝓞 K))} (hS : S₀ ⊆ S) [(E.baseChange K).IsElliptic]
  {Δ : Type} [CommGroup Δ] [Finite Δ]

/-- **`hnorm` for the realized points of a given anchored datum** (PROVED; the statement of
main's `hnorm_of_full_anchor` for the given `D`). -/
theorem hnorm_univ {p : CSTParam E} {ι : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K}
    (D : HeegnerPointData E) (hD : D.NormRelations) (hA : FullAnchor E K p ι κ D) :
    ∀ {d q : ℕ} [NeZero d] [NeZero q] (_ : D.Admissible d q) (_ : jacobiSym D.DK q = 1)
      (hSd : ∀ v : HeightOneSpectrum (𝓞 K), (d : 𝓞 K) ∈ v.asIdeal → v ∈ S₀)
      (hκP : ∀ x ∈ D.H d, κ x ∈ unramifiedOutside K S₀)
      (hκR : ∀ x ∈ D.H (d * q), κ x ∈ unramifiedOutside K S₀)
      (HP HR : Subgroup (GKS K S))
      (_ : ∀ g : GKS K S, g ∈ HP ↔ ∀ x (hx : x ∈ D.H d),
        ((galS K S₀ (inflMap K hS g) ⟨κ x, hκP x hx⟩ : unramifiedOutside K S₀) :
          AlgebraicClosure K) = κ x)
      (_ : ∀ g : GKS K S, g ∈ HR ↔ ∀ x (hx : x ∈ D.H (d * q)),
        ((galS K S₀ (inflMap K hS g) ⟨κ x, hκR x hx⟩ : unramifiedOutside K S₀) :
          AlgebraicClosure K) = κ x)
      (U : Subgroup HP) (_ : ∀ h : HP, h ∈ U ↔ (h : GKS K S) ∈ HR) [Fintype (HP ⧸ U)]
      (t : HP ⧸ U → HP) (_ : ∀ τ : HP ⧸ U, (QuotientGroup.mk (t τ) : HP ⧸ U) = τ),
      ∃ (𝔮 : HeightOneSpectrum (𝓞 K)) (_ : (q : 𝓞 K) ∈ 𝔮.asIdeal)
        (h : 𝔮.asIdeal ∈ integralIdealsPrimeTo (conductorOrder K d).conductorModulus),
        ∀ σ : GKS K S, (∀ z : ringClassField (conductorOrder K d),
            ((galS K S₀ (inflMap K hS σ) ⟨sepIncl K z, sepIncl_mem d hSd z⟩ :
              unramifiedOutside K S₀) : AlgebraicClosure K) =
            sepIncl K (ringClassArtinEquiv (conductorOrder K d)
              ((conductorOrder K d).picClass ⟨𝔮.asIdeal, h⟩) z)) →
          ∃ (hyR : ∃ Y' : (E.baseChange (D.H (d * q))).toAffine.Point,
              Affine.Point.map (W' := E) (D.H (d * q)).val Y' = D.y (d * q))
            (hyP : ∃ Y' : (E.baseChange (D.H d)).toAffine.Point,
              Affine.Point.map (W' := E) (D.H d).val Y' = D.y d),
            ∑ τ : HP ⧸ U, ambRhoU hS (E.baseChange K) Δ (t τ : GKS K S)
                (yPt E hS (Δ := Δ)
                  (realize E S₀ κ.toAlgHom (D.H (d * q)) hκR (D.y (d * q)) hyR)) =
              (E.LFunction q : ℤ) •
                  yPt E hS (Δ := Δ) (realize E S₀ κ.toAlgHom (D.H d) hκP (D.y d) hyP) -
                ambRhoU hS (E.baseChange K) Δ σ
                  (yPt E hS (Δ := Δ) (realize E S₀ κ.toAlgHom (D.H d) hκP (D.y d) hyP)) -
                ambRhoU hS (E.baseChange K) Δ σ⁻¹
                  (yPt E hS (Δ := Δ) (realize E S₀ κ.toAlgHom (D.H d) hκP (D.y d) hyP)) := by
  intro d q _ _ hadm hsplit hSd hκP hκR HP HR hHP hHR U hU _ t ht
  have hcopP := admissible_coprime_d hadm
  have hcopR := admissible_coprime_dq hadm
  have hyR := anchor_coords hA.anchor (Nat.pos_of_ne_zero (NeZero.ne (d * q))) hcopR
  have hyP := anchor_coords hA.anchor (Nat.pos_of_ne_zero (NeZero.ne d)) hcopP
  obtain ⟨e, he⟩ := field_iii hS hA hadm hκP hκR HP HR hHP hHR U hU t ht
  obtain ⟨𝔮, hq', h, hiv⟩ := field_iv hS hA hadm hsplit hSd hκP
  refine ⟨𝔮, hq', h, fun σ hσ => ⟨hyR, hyP, ?_⟩⟩
  exact hnorm_of_fields E hS HP U t D hD hadm hsplit σ κ.toAlgHom hyR hyP hκR hκP
    e he (hiv σ hσ) (field_iv_stab hA hadm hsplit)

end Norm

/-! ### The step identities for a given anchored datum -/

section Step

attribute [local instance] mcoefModuleK

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve ℚ)
  {S S₀ S₁ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (h01 : S₀ ⊆ S₁) (h1 : S₁ ⊆ S) [(E.baseChange K).IsElliptic] (i : ℕ)
  [NeZero i] (s : KS K S₀) {h : K} (hs : s ^ 2 = algebraMap K (KS K S₀) h) (hs0 : s ≠ 0)
  (hFull : FullTorsion K S₀ (E.baseChange K) (2 ^ i))
  [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] (π : GKS K S₀ →* Δ) (ψ : Δ →* (Acoef i)ˣ)
  [IsOpenKer (alphaShap s hs hs0 π)] [IsOpenKer (alphaStage i s hs hs0 π ψ)]
  (P : Set (HeightOneSpectrum (𝓞 K))) (hψ : Function.Injective ψ) (hΨ : PsiTrivialAt2N i π ψ P)
  (k : Type) [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [StageIsoA k i]
  [DecidableEq (Places K S₀)] {ι : Type} [DecidableEq ι] (place : ι × Bool → Places K S)

/-- **The step identity for the anchored points of a given datum** (PROVED; the statement of
main's `gx_step_anchored` for the given `D`, with `[NeZero q]`). -/
theorem gx_step_anchored_univ {cp : CSTParam E} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K}
    (D : HeegnerPointData E) (hD : D.NormRelations) (hA : FullAnchor E K cp emb κ D) :
    ∀ {d q : ℕ} [NeZero d] [NeZero q] (_ : D.Admissible d q) (_ : jacobiSym D.DK q = 1)
      (_ : ∀ v : HeightOneSpectrum (𝓞 K), (d : 𝓞 K) ∈ v.asIdeal → v ∈ S₁)
      (hκP : ∀ x ∈ D.H d, κ x ∈ unramifiedOutside K S₁)
      (hκR : ∀ x ∈ D.H (d * q), κ x ∈ unramifiedOutside K S₁)
      {Tp : Finset ι} {p : ι}
      (AT : ActualPoint hS h01 h1 (E.baseChange K) i s hs hs0 hFull π P place Tp)
      (AR : ActualPoint hS h01 h1 (E.baseChange K) i s hs hs0 hFull π P place (insert p Tp))
      (_ : ∀ g : GKS K S, g ∈ AT.H ↔ ∀ x (hx : x ∈ D.H d),
        ((galS K S₁ (inflMap K h1 g) ⟨κ x, hκP x hx⟩ : unramifiedOutside K S₁) :
          AlgebraicClosure K) = κ x)
      (_ : ∀ g : GKS K S, g ∈ AR.H ↔ ∀ x (hx : x ∈ D.H (d * q)),
        ((galS K S₁ (inflMap K h1 g) ⟨κ x, hκR x hx⟩ : unramifiedOutside K S₁) :
          AlgebraicClosure K) = κ x)
      (U : Subgroup AT.H) (_ : ∀ x : AT.H, x ∈ U ↔ (x : GKS K S) ∈ AR.H) [Fintype (AT.H ⧸ U)]
      (t : AT.H ⧸ U → AT.H) (_ : ∀ τ : AT.H ⧸ U, (QuotientGroup.mk (t τ) : AT.H ⧸ U) = τ)
      (hyP : ∃ Y' : (E.baseChange (D.H d)).toAffine.Point,
        Affine.Point.map (W' := E) (D.H d).val Y' = D.y d)
      (hyR : ∃ Y' : (E.baseChange (D.H (d * q))).toAffine.Point,
        Affine.Point.map (W' := E) (D.H (d * q)).val Y' = D.y (d * q))
      (_ : AT.y = yPt E h1 (Δ := Δ) (realize E S₁ κ.toAlgHom (D.H d) hκP (D.y d) hyP))
      (_ : AR.y = yPt E h1 (Δ := Δ)
        (realize E S₁ κ.toAlgHom (D.H (d * q)) hκR (D.y (d * q)) hyR)),
      ∃ 𝔮 : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ 𝔮.asIdeal ∧
        ∀ (w : NewPlaces K S₀ S) (_ : w.1 = 𝔮) (_ : (d : 𝓞 K) ∉ w.1.asIdeal)
          (_ : w.1.asIdeal ∈ TauCeti.GlobalNumberFields.integralIdealsPrimeTo
            (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder K d).conductorModulus)
          (_ : w.1.asIdeal ∈ TauCeti.GlobalNumberFields.integralIdealsPrimeTo
            (ZInQ.Contrib.CloudB3E1RingClass.ringClassOrder (K := K) d
              (NeZero.ne d)).conductorModulus),
          ∃ bG : (globalCx k (GKS K S) (MinS hS (E.baseChange K) i
              (alphaStage i s hs hs0 π ψ))).X 0,
            gx hS h01 h1 (E.baseChange K) i s hs hs0 hFull π ψ P k place AR =
              pointFactor ((E.LFunction q : ℤ) : k)
                  ((eK k i).symm (alphaStage i s hs hs0 π ψ (urFrobElt K w) : Acoef i))
                  ((eK k i).symm (((alphaStage i s hs hs0 π ψ (urFrobElt K w))⁻¹ :
                    (Acoef i)ˣ) : Acoef i)) •
                gx hS h01 h1 (E.baseChange K) i s hs hs0 hFull π ψ P k place AT +
              (globalCx k (GKS K S) (MinS hS (E.baseChange K) i
                (alphaStage i s hs hs0 π ψ))).d 0 1 rfl bG := by
  intro d q _ _ hadm hsplit hSd hκP hκR Tp p AT AR hHP hHR U hU _ t ht hyP hyR hyT hyR'
  have hle : AR.H ≤ AT.H := fun g hg => (hHP g).2 fun x hx =>
    (hHR g).1 hg x (heegnerField_le_mul hA hadm x hx)
  obtain ⟨𝔮, hq, h𝔮, hall⟩ :=
    hnorm_univ E h1 (Δ := Δ) D hD hA hadm hsplit hSd hκP hκR AT.H AR.H hHP hHR U hU t ht
  refine ⟨𝔮, hq, fun w hw𝔮 hwd hpr hJ => ?_⟩
  obtain ⟨φ, hφ, -, hσ⟩ := exists_sigma_field_iv hS h1 d hSd w hwd hpr hJ
  have hσ' : ∀ z : TauCeti.ClassFieldTheory.ringClassField
      (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder K d),
      ((galS K S₁ (inflMap K h1 (locMap K S w.1 φ)) ⟨sepIncl K z, sepIncl_mem d hSd z⟩ :
          unramifiedOutside K S₁) : AlgebraicClosure K) =
        sepIncl K (TauCeti.ClassFieldTheory.ringClassArtinEquiv
          (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder K d)
          ((ZInQ.Contrib.CloudB3RC53.CST.conductorOrder K d).picClass ⟨𝔮.asIdeal, h𝔮⟩) z) := by
    subst hw𝔮
    exact hσ
  obtain ⟨hyR₀, hyP₀, hsum⟩ := hall (locMap K S w.1 φ) hσ'
  have e1 : hyR₀ = hyR := Subsingleton.elim _ _
  have e2 : hyP₀ = hyP := Subsingleton.elim _ _
  subst e1 e2
  rw [← hyT, ← hyR'] at hsum
  exact gx_step_frob hS h01 h1 (E.baseChange K) i s hs hs0 hFull π ψ P k place AT AR hle U hU t
    ht (E.LFunction q) w φ hφ hsum

/-- **The step identity for the actual Heegner points of a given datum** (PROVED; the statement
of main's `gx_step_heegner` for the given `D`). -/
theorem gx_step_heegner_univ {cp : CSTParam E} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K}
    (D : HeegnerPointData E) (hD : D.NormRelations) (hA : FullAnchor E K cp emb κ D) :
    ∀ {d q : ℕ} [NeZero d] [NeZero q] (hadm : D.Admissible d q) (_ : jacobiSym D.DK q = 1)
      {Tp : Finset ι} {p : ι} {ST SR : Set (HeightOneSpectrum (𝓞 K))}
      (hT : ST ⊆ S₁) (hR : SR ⊆ S₁)
      (hSdT : ∀ v : HeightOneSpectrum (𝓞 K), (d : 𝓞 K) ∈ v.asIdeal → v ∈ ST)
      (hSdR : ∀ v : HeightOneSpectrum (𝓞 K), ((d * q : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ SR)
      (hmT : ∀ v : HeightOneSpectrum (𝓞 K), ((2 ^ i : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ ST)
      (hmR : ∀ v : HeightOneSpectrum (𝓞 K), ((2 ^ i : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ SR)
      (hgoodT : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ ST →
        ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt (E.baseChange K) v)
      (hgoodR : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ SR →
        ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt (E.baseChange K) v)
      (hαT : fixH (hT.trans h1) (heegnerL d hSdT) ≤ (alphaInfl hS s hs hs0 π).ker)
      (hαR : fixH (hR.trans h1) (heegnerL (d * q) hSdR) ≤ (alphaInfl hS s hs hs0 π).ker)
      (hplT : ∀ j, j.1 ∉ Tp → (place j).1 ∉ ST)
      (hplR : ∀ j, j.1 ∉ insert p Tp → (place j).1 ∉ SR),
      ∃ 𝔮 : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ 𝔮.asIdeal ∧
        ∀ (w : NewPlaces K S₀ S) (_ : w.1 = 𝔮) (_ : (d : 𝓞 K) ∉ w.1.asIdeal)
          (_ : w.1.asIdeal ∈ TauCeti.GlobalNumberFields.integralIdealsPrimeTo
            (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder K d).conductorModulus)
          (_ : w.1.asIdeal ∈ TauCeti.GlobalNumberFields.integralIdealsPrimeTo
            (ZInQ.Contrib.CloudB3E1RingClass.ringClassOrder (K := K) d
              (NeZero.ne d)).conductorModulus),
          ∃ bG : (globalCx k (GKS K S) (MinS hS (E.baseChange K) i
              (alphaStage i s hs hs0 π ψ))).X 0,
            gx hS h01 h1 (E.baseChange K) i s hs hs0 hFull π ψ P k place
                (heegnerActual E hS h01 h1 i s hs hs0 hFull π ψ P hψ hΨ place hA hR (d * q)
                  (admissible_coprime_dq hadm) hSdR hmR hgoodR hαR hplR) =
              pointFactor ((E.LFunction q : ℤ) : k)
                  ((eK k i).symm (alphaStage i s hs hs0 π ψ (urFrobElt K w) : Acoef i))
                  ((eK k i).symm (((alphaStage i s hs hs0 π ψ (urFrobElt K w))⁻¹ :
                    (Acoef i)ˣ) : Acoef i)) •
                gx hS h01 h1 (E.baseChange K) i s hs hs0 hFull π ψ P k place
                  (heegnerActual E hS h01 h1 i s hs hs0 hFull π ψ P hψ hΨ place hA hT d
                    (admissible_coprime_d hadm) hSdT hmT hgoodT hαT hplT) +
              (globalCx k (GKS K S) (MinS hS (E.baseChange K) i
                (alphaStage i s hs hs0 π ψ))).d 0 1 rfl bG := by
  intro d q _ _ hadm hsplit Tp p ST SR hT hR hSdT hSdR hmT hmR hgoodT hgoodR hαT hαR hplT hplR
  have hcopP := admissible_coprime_d hadm
  have hcopR := admissible_coprime_dq hadm
  have hSd₁ : ∀ v : HeightOneSpectrum (𝓞 K), (d : 𝓞 K) ∈ v.asIdeal → v ∈ S₁ :=
    fun v hv => hT (hSdT v hv)
  have hSdq₁ : ∀ v : HeightOneSpectrum (𝓞 K), ((d * q : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S₁ :=
    fun v hv => hR (hSdR v hv)
  have hκP := field_ii hA d hcopP S₁ hSd₁
  have hκR := field_ii hA (d * q) hcopR S₁ hSdq₁
  set AT := heegnerActual E hS h01 h1 i s hs hs0 hFull π ψ P hψ hΨ place hA hT d hcopP hSdT hmT
    hgoodT hαT hplT
  set AR := heegnerActual E hS h01 h1 i s hs hs0 hFull π ψ P hψ hΨ place hA hR (d * q) hcopR
    hSdR hmR hgoodR hαR hplR
  have : AR.H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let U : Subgroup AT.H := AR.H.subgroupOf AT.H
  let : Fintype (AT.H ⧸ U) := Subgroup.fintypeQuotientOfFiniteIndex
  obtain ⟨𝔮, hq, hw⟩ := gx_step_anchored_univ E hS h01 h1 i s hs hs0 hFull π ψ P k place D hD hA
    hadm hsplit hSd₁ hκP hκR AT AR
    (mem_fixH_heegnerL E h1 hA hT d hcopP hSdT hκP)
    (mem_fixH_heegnerL E h1 hA hR (d * q) hcopR hSdR hκR) U
    (fun x => Subgroup.mem_subgroupOf) (fun τ => Quotient.out τ) (fun τ => Quotient.out_eq' τ)
    (anchor_coords hA.anchor (Nat.pos_of_ne_zero (NeZero.ne d)) hcopP)
    (anchor_coords hA.anchor (Nat.pos_of_ne_zero (NeZero.ne (d * q))) hcopR)
    (congrArg (fun Y => ((1 : MonoidAlgebra ℤ Δ) ⊗ₜ Y :
      MonoidAlgebra ℤ Δ ⊗[ℤ] PtS K S₁ (E.baseChange K))) (ptMap_realize hT _ _ hκP _ _))
    (congrArg (fun Y => ((1 : MonoidAlgebra ℤ Δ) ⊗ₜ Y :
      MonoidAlgebra ℤ Δ ⊗[ℤ] PtS K S₁ (E.baseChange K))) (ptMap_realize hR _ _ hκR _ _))
  exact ⟨𝔮, hq, hw⟩

/-- **The step identity at the places of the presentation for a given datum** (PROVED; the
statement of main's `gx_step_heegner_at` for the given `D`). -/
theorem gx_step_heegner_at_univ {cp : CSTParam E} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K}
    (D : HeegnerPointData E) (hD : D.NormRelations) (hA : FullAnchor E K cp emb κ D) :
    ∀ {d q : ℕ} [NeZero d] [NeZero q] (hadm : D.Admissible d q) (_ : jacobiSym D.DK q = 1)
      {Tp : Finset ι} {p : ι} {ST SR : Set (HeightOneSpectrum (𝓞 K))}
      (hT : ST ⊆ S₁) (hR : SR ⊆ S₁)
      (hSdT : ∀ v : HeightOneSpectrum (𝓞 K), (d : 𝓞 K) ∈ v.asIdeal → v ∈ ST)
      (hSdR : ∀ v : HeightOneSpectrum (𝓞 K), ((d * q : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ SR)
      (hmT : ∀ v : HeightOneSpectrum (𝓞 K), ((2 ^ i : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ ST)
      (hmR : ∀ v : HeightOneSpectrum (𝓞 K), ((2 ^ i : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ SR)
      (hgoodT : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ ST →
        ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt (E.baseChange K) v)
      (hgoodR : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ SR →
        ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt (E.baseChange K) v)
      (f : ℕ) [NeZero f] (hθ : ThetaOfDelta hS h1 s hs hs0 π f) (hfd : f ∣ d)
      (hplT : ∀ j, j.1 ∉ Tp → (place j).1 ∉ ST)
      (hplR : ∀ j, j.1 ∉ insert p Tp → (place j).1 ∉ SR)
      (w₀ w₁ : NewPlaces K S₀ S)
      (_ : ∀ I : Ideal (𝓞 K), I.IsPrime → (q : 𝓞 K) ∈ I →
        I = w₀.1.asIdeal ∨ I = w₁.1.asIdeal)
      (_ : AnticyclotomicAt (alphaStage i s hs hs0 π ψ) w₀ w₁)
      (_ : ∀ w ∈ [w₀, w₁], (d : 𝓞 K) ∉ w.1.asIdeal ∧
        w.1.asIdeal ∈ TauCeti.GlobalNumberFields.integralIdealsPrimeTo
          (ZInQ.Contrib.CloudB3RC53.CST.conductorOrder K d).conductorModulus ∧
        w.1.asIdeal ∈ TauCeti.GlobalNumberFields.integralIdealsPrimeTo
          (ZInQ.Contrib.CloudB3E1RingClass.ringClassOrder (K := K) d
            (NeZero.ne d)).conductorModulus),
          ∃ bG : (globalCx k (GKS K S) (MinS hS (E.baseChange K) i
              (alphaStage i s hs hs0 π ψ))).X 0,
            gx hS h01 h1 (E.baseChange K) i s hs hs0 hFull π ψ P k place
                (heegnerActual E hS h01 h1 i s hs hs0 hFull π ψ P hψ hΨ place hA hR (d * q)
                  (admissible_coprime_dq hadm) hSdR hmR hgoodR
                  (hα_of_theta hS h1 s hs hs0 π hR f hθ (hfd.mul_right q) hSdR) hplR) =
              pointFactor ((E.LFunction q : ℤ) : k)
                  ((eK k i).symm (alphaStage i s hs hs0 π ψ (urFrobElt K w₀) : Acoef i))
                  ((eK k i).symm (((alphaStage i s hs hs0 π ψ (urFrobElt K w₀))⁻¹ :
                    (Acoef i)ˣ) : Acoef i)) •
                gx hS h01 h1 (E.baseChange K) i s hs hs0 hFull π ψ P k place
                  (heegnerActual E hS h01 h1 i s hs hs0 hFull π ψ P hψ hΨ place hA hT d
                    (admissible_coprime_d hadm) hSdT hmT hgoodT
                    (hα_of_theta hS h1 s hs hs0 π hT f hθ hfd hSdT) hplT) +
              (globalCx k (GKS K S) (MinS hS (E.baseChange K) i
                (alphaStage i s hs hs0 π ψ))).d 0 1 rfl bG := by
  intro d q _ _ hadm hsplit Tp p ST SR hT hR hSdT hSdR hmT hmR hgoodT hgoodR f _ hθ hfd hplT hplR
    w₀ w₁ habove hanti hwd
  obtain ⟨𝔮, hq, hw⟩ := gx_step_heegner_univ E hS h01 h1 i s hs hs0 hFull π ψ P hψ hΨ k place
    D hD hA hadm hsplit hT hR hSdT hSdR hmT hmR hgoodT hgoodR
    (hα_of_theta hS h1 s hs hs0 π hT f hθ hfd hSdT)
    (hα_of_theta hS h1 s hs hs0 π hR f hθ (hfd.mul_right q) hSdR) hplT hplR
  rcases habove 𝔮.asIdeal 𝔮.isPrime hq with h₀ | h₁
  · obtain ⟨a₁, a₂, a₃⟩ := hwd w₀ (by simp)
    exact hw w₀ (HeightOneSpectrum.ext h₀.symm) a₁ a₂ a₃
  · obtain ⟨a₁, a₂, a₃⟩ := hwd w₁ (by simp)
    obtain ⟨bG, hbG⟩ := hw w₁ (HeightOneSpectrum.ext h₁.symm) a₁ a₂ a₃
    refine ⟨bG, ?_⟩
    rw [hbG]
    unfold AnticyclotomicAt at hanti
    rw [hanti, inv_inv, pointFactor_swap]

end Step

end ZInQ.Contrib.OneProof.Ms7Mx.GE
