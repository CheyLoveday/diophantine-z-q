import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreJCycleKummer

/-!
# The Kummer cycle `j_{t+1}(b₁)` of the specified point on the fibre Selmer cone

Manuscript `diophantine_zq.tex`, display (4.5) in the fibre `t = 0` (tex 3895–3925, 3912–3916),
with the local conditions of `C_∅` (tex 2743–2760, 3470–3498, 4142–4146): the Kummer condition at
the places above `2N`, the full condition at the other old places of `S₀`, the unramified condition
at all places of the chain (the support is `∅`).

For `P ∈ E(K)`, a division point `2^{t+1} Q = P` in `E(K_{S₀})` (`exists_divQ`) and the lift
`c = jLift` of the Kummer cocycle `g ↦ g Q − Q` to the stage global cochains:

* `d c ∈ t C²` (`jLift_d_mem`);
* at an old place above `2N` the restriction of `c` lies in the Kummer condition exactly
  (`exists_kummer_decomp`); at the other old places in the full condition;
* at a place of the chain the restriction of `c` is congruent modulo `t` to the image of the
  unramified condition (`jLift_urLift`);

hence (`selBc_cycle_of_mod`) `(1 ⊗ c, 1 ⊗ u, 1 ⊗ ℓ)` is a cycle of the fibre cone, and the class of
`1 ⊗ c` is the Kummer class of `P` (`fibCls_jLift`).

* `iotaV` (definition): the Kummer coefficient map at an old place; `jLift_res_kummer`,
  `jLift_kummer_mem`, `jLift_res_d`, `jLift_oldLift`, `jLift_chainLift`, `jLift_liftMod` (PROVED,
  for `h_x = 1`);
* **`exists_jCycle`** (PROVED, for `h_x = 1`): the target statement.

Kinds: definitions and PROVED.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom)
open ZInQ.Manuscript.RC.KummerMaps (oneTmul oneTmul_apply kummerIotaS isElliptic_localTwist
  ne_zero_of_sqrt localTwist)
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x G.toFamily} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {Gs : Set ℕ}

/-- The coefficient map `ι_v` of the Kummer condition at an old place `v`. Kind: definition. -/
abbrev iotaV (t : ℕ) (v₀ : Places C.K (P.S₀ (t + 1))) :=
  kummerIotaS (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1) (P.sh (t + 1)) (P.hs (t + 1))
    (P.hs0 (t + 1)) (P.alphaF (t + 1) (t + 1))
    (ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion.full (t + 1)) ⟨v₀.1, P.hS (t + 1) v₀.2⟩

/-- **The restriction of the global lift at a place above `2N` is a Kummer cocycle plus a
coboundary** (for `h_x = 1`; tex 2743–2760, 3413–3438, 3912–3916; `exists_kummer_decomp`).
Kind: PROVED. -/
theorem jLift_res_kummer (hh : Fam.h x = 1) (t : ℕ)
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (P.S₀ (t + 1)) Pt)
    (v₀ : Places C.K (P.S₀ (t + 1))) (hP : (v₀ : HeightOneSpectrum (𝓞 C.K)) ∈ P.Pk)
    [(localTwist ((Ecurve ℓ).baseChange C.K) ((Fam.h x : ℤ) : C.K) v₀.1).IsElliptic] :
    ∃ (P' : (localTwist ((Ecurve ℓ).baseChange C.K) ((Fam.h x : ℤ) : C.K) v₀.1).toAffine.Point)
      (m₀ : ResMod (locMap C.K (P.S (t + 1)) v₀.1) (famM P (t + 1) (t + 1))),
      ((stageSelData P (t + 1)).res.f 1 1 rfl (jLift P t Pt Q hQ) (Sum.inl v₀) :
        contCochain (StageRing (t + 1)) (Gloc C.K v₀.1)
          (ResMod (locMap C.K (P.S (t + 1)) v₀.1) (famM P (t + 1) (t + 1))) 1) =
        kummerCocycleIn (k := StageRing (t + 1)) (iotaV t v₀) 1 P' +
          contD (StageRing (t + 1)) (Gloc C.K v₀.1)
            (ResMod (locMap C.K (P.S (t + 1)) v₀.1) (famM P (t + 1) (t + 1))) 0
            (constCochain m₀) := by
  have hχ : ∀ σ : Gloc C.K v₀.1, quadChar (P.sh (t + 1)) (P.hs (t + 1)) (P.hs0 (t + 1))
      (locMap C.K (P.S₀ (t + 1)) v₀.1 σ) = 1 :=
    fun σ => quadChar_eq_one (P.sh (t + 1)) (by rw [P.hs (t + 1), hh]) (P.hs0 (t + 1)) _
  have hα : ∀ σ : Gloc C.K v₀.1, P.alphaF (t + 1) (t + 1) (locMap C.K (P.S₀ (t + 1)) v₀.1 σ) = 1 :=
    fun σ => by
      rw [isLocallyQuadAt_stage (t + 1) (P.sh (t + 1)) (P.hs (t + 1)) (P.hs0 (t + 1)) (P.ξ (t + 1))
        (P.ψf (t + 1) (t + 1)) (P.hΨ (t + 1) (t + 1)) v₀.1 hP σ, hχ σ, map_one]
  have hd := exists_kummer_decomp (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1)
    (P.sh (t + 1)) (P.hs (t + 1)) (P.hs0 (t + 1)) (P.alphaF (t + 1) (t + 1))
    (ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion.full (t + 1)) v₀.1 Pt Q hQ hχ hα
  rcases hd with ⟨P', hd⟩
  rcases hd with ⟨t₀, hdec⟩
  refine ⟨P', oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
    (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀, ?_⟩
  apply Subtype.ext
  funext g
  have h2 := cfun_contD_constCochain (k := StageRing (t + 1)) (G := Gloc C.K v₀.1)
    (M := ResMod (locMap C.K (P.S (t + 1)) v₀.1) (famM P (t + 1) (t + 1)))
    (oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
      (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀) g
  change (show ResMod (locMap C.K (P.S (t + 1)) v₀.1) (famM P (t + 1) (t + 1)) from
      oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
        (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ))
        (kumQ (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1) Pt Q hQ
          (locMap C.K (P.S (t + 1)) v₀.1 (g 0)))) =
    (1 : StageRing (t + 1)) • iotaV t v₀ (kummerFun (v₀.1.adicCompletion C.K)
      (localTwist ((Ecurve ℓ).baseChange C.K) ((Fam.h x : ℤ) : C.K) v₀.1) (2 ^ (t + 1)) P' (g 0)) +
      cfun (contD (StageRing (t + 1)) (Gloc C.K v₀.1)
        (ResMod (locMap C.K (P.S (t + 1)) v₀.1) (famM P (t + 1) (t + 1))) 0
        (constCochain (oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
          (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀))) g
  rw [h2, one_smul]
  have h3 : (show Gloc C.K v₀.1 from g 0) • (show ResMod (locMap C.K (P.S (t + 1)) v₀.1) (famM P (t + 1) (t + 1)) from
      oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
        (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀) =
      (show ResMod (locMap C.K (P.S (t + 1)) v₀.1) (famM P (t + 1) (t + 1)) from
        locMap C.K (P.S₀ (t + 1)) v₀.1 (g 0) • oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
          (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀) := by
    change inflMap C.K (P.hS (t + 1)) (locMap C.K (P.S (t + 1)) v₀.1 (g 0)) •
        oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
          (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀ =
      locMap C.K (P.S₀ (t + 1)) v₀.1 (g 0) • oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
          (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀
    exact congrArg (fun γ => γ • oneTmul (Acoef (t + 1)) (P.alphaF (t + 1) (t + 1))
      (TorsS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) ((2 ^ (t + 1) : ℕ) : ℤ)) t₀)
      (locMap_compat C.K (P.hS (t + 1)) v₀.1 (g 0))
  rw [h3]
  exact hdec (g 0)

/-- **The restriction of the global lift at a place above `2N` lies in the Kummer condition**
(for `h_x = 1`; tex 2743–2760, 3413–3438). Kind: PROVED. -/
theorem jLift_kummer_mem (hh : Fam.h x = 1) (t : ℕ)
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (P.S₀ (t + 1)) Pt)
    (v₀ : Places C.K (P.S₀ (t + 1))) (hP : (v₀ : HeightOneSpectrum (𝓞 C.K)) ∈ P.Pk)
    [(localTwist ((Ecurve ℓ).baseChange C.K) ((Fam.h x : ℤ) : C.K) v₀.1).IsElliptic] :
    ((stageSelData P (t + 1)).res.f 1 1 rfl (jLift P t Pt Q hQ) (Sum.inl v₀) :
        contCochain (StageRing (t + 1)) (Gloc C.K v₀.1)
          (ResMod (locMap C.K (P.S (t + 1)) v₀.1) (famM P (t + 1) (t + 1))) 1) ∈
      kummerZ' (StageRing (t + 1)) (iotaV t v₀) ⊔
        contB1 (StageRing (t + 1)) (Gloc C.K v₀.1)
          (ResMod (locMap C.K (P.S (t + 1)) v₀.1) (famM P (t + 1) (t + 1))) := by
  have hd := jLift_res_kummer hh t Pt Q hQ v₀ hP
  rcases hd with ⟨P', hd⟩
  rcases hd with ⟨m₀, hR⟩
  have hmem := Submodule.add_mem_sup (kummerCocycleIn_mem (k := StageRing (t + 1)) (iotaV t v₀) 1 P')
    ((mem_contB1_iff (k := StageRing (t + 1)) (G := Gloc C.K v₀.1)
      (M := ResMod (locMap C.K (P.S (t + 1)) v₀.1) (famM P (t + 1) (t + 1))) _).2
      ⟨constCochain m₀, rfl⟩)
  exact (congrArg (fun z => z ∈ kummerZ' (StageRing (t + 1)) (iotaV t v₀) ⊔
    contB1 (StageRing (t + 1)) (Gloc C.K v₀.1)
      (ResMod (locMap C.K (P.S (t + 1)) v₀.1) (famM P (t + 1) (t + 1)))) hR).mpr hmem

/-- **`d(res c) = res(d c) ∈ t L²`** at every place. Kind: PROVED. -/
theorem jLift_res_d (t : ℕ) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (P.S₀ (t + 1)) Pt)
    (c'' : (stageSelData P (t + 1)).G.X 2)
    (hc : (stageSelData P (t + 1)).G.d 1 2 rfl (jLift P t Pt Q hQ) = tauS (t + 1) • c'')
    (v : Places C.K (P.S₀ (t + 1)) ⊕ P.ι × Bool) :
    ((stageSelData P (t + 1)).L.d 1 2 rfl
        ((stageSelData P (t + 1)).res.f 1 1 rfl (jLift P t Pt Q hQ))) v =
      tauS (t + 1) • ((stageSelData P (t + 1)).res.f 2 2 rfl c'') v := by
  have h := (stageSelData P (t + 1)).res.comm 1 2 1 2 rfl rfl rfl rfl (jLift P t Pt Q hQ)
  rw [hc, map_smul] at h
  exact (congrFun h v).symm

/-- **The local lift at an old place** (for `h_x = 1`; tex 2743–2760, 3413–3438): at a place
above `2N` the restriction of the global lift lies in the Kummer condition (`jLift_res_kummer`),
at the other old places in the full condition (`jLift_res_d`). Kind: PROVED. -/
theorem jLift_oldLift (hh : Fam.h x = 1) (t : ℕ) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (P.S₀ (t + 1)) Pt)
    (c'' : (stageSelData P (t + 1)).G.X 2)
    (hc : (stageSelData P (t + 1)).G.d 1 2 rfl (jLift P t Pt Q hQ) = tauS (t + 1) • c'')
    (v₀ : Places C.K (P.S₀ (t + 1))) :
    LiftMod (tauS (t + 1)) ((famConds P (t + 1) (t + 1)).i v₀)
      ((stageSelData P (t + 1)).res.f 1 1 rfl (jLift P t Pt Q hQ) (Sum.inl v₀)) := by
  change LiftMod (tauS (t + 1)) (condK (P.hS (t + 1)) ((Ecurve ℓ).baseChange C.K) (t + 1)
    (P.sh (t + 1)) (P.hs (t + 1)) (P.hs0 (t + 1)) _ (P.ξ (t + 1)) (P.ψf (t + 1) (t + 1)) P.Pk
    (P.hΨ (t + 1) (t + 1)) (StageRing (t + 1)) v₀).i _
  unfold condK
  by_cases hP : (v₀ : HeightOneSpectrum (𝓞 C.K)) ∈ P.Pk
  · rw [dite_eq_left hP]
    have := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
      (ne_zero_of_sqrt (P.sh (t + 1)) (P.hs (t + 1)) (P.hs0 (t + 1))) v₀.1
    exact liftMod_cocycleCondition (tauS (t + 1)) _ _ _ (jLift_kummer_mem hh t Pt Q hQ v₀ hP)
  · rw [dite_eq_right hP]
    exact liftMod_id (tauS (t + 1)) (locAt C.K (P.S (t + 1)) (StageRing (t + 1))
      (famM P (t + 1) (t + 1)) ⟨v₀.1, P.hS (t + 1) v₀.2⟩) _
      ⟨_, jLift_res_d t Pt Q hQ c'' hc (Sum.inl v₀)⟩

/-- **The local lift at a place of the chain** (for `h_x = 1`; tex 3470–3498, 4142–4146): the
condition of the support `∅` (the unramified condition, `jLift_urLift`; the full condition is
covered as well). Kind: PROVED. -/
theorem jLift_chainLift (hh : Fam.h x = 1) (t : ℕ)
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (P.S₀ (t + 1)) Pt)
    (c'' : (stageSelData P (t + 1)).G.X 2)
    (hc : (stageSelData P (t + 1)).G.d 1 2 rfl (jLift P t Pt Q hQ) = tauS (t + 1) • c'')
    (j : P.ι × Bool) (b : Bool) :
    LiftMod (tauS (t + 1)) (condιS C.K (P.S (t + 1)) (StageRing (t + 1)) (famM P (t + 1) (t + 1))
        (P.place (t + 1)) (famX P (t + 1) (t + 1)) (famEU P (t + 1) (t + 1)) j b)
      ((stageSelData P (t + 1)).res.f 1 1 rfl (jLift P t Pt Q hQ) (Sum.inr j)) := by
  cases b with
  | false => exact jLift_urLift hh t Pt Q hQ j
  | true =>
    exact liftMod_id (tauS (t + 1)) (genuineLq C.K (P.S (t + 1)) (StageRing (t + 1))
      (famM P (t + 1) (t + 1)) (P.place (t + 1) j)) _
      ⟨_, jLift_res_d t Pt Q hQ c'' hc (Sum.inr j)⟩

/-- **The local component of the Kummer cycle modulo `t`** (for `h_x = 1`): `LiftMod` for the
local conditions of `C_∅` and the restriction of the global lift. Kind: PROVED. -/
theorem jLift_liftMod (hh : Fam.h x = 1) (t : ℕ)
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (Q : PtS C.K (P.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) (P.S₀ (t + 1)) Pt) :
    LiftMod (tauS (t + 1)) (stageSelData P (t + 1)).ι
      ((stageSelData P (t + 1)).res.f 1 1 rfl (jLift P t Pt Q hQ)) := by
  obtain ⟨c'', hc⟩ := jLift_d_mem hh t Pt Q hQ
  refine liftMod_pi (tauS (t + 1)) _ _ fun v => ?_
  rcases v with v₀ | j
  · exact jLift_oldLift hh t Pt Q hQ c'' hc v₀
  · exact jLift_chainLift hh t Pt Q hQ c'' hc j (decide (j.1 ∈ (∅ : Finset P.ι)))

/-- **The stage Kummer cycle `j_{t+1}(b₁)` of a point of `E(K)` as a cycle of the Selmer cone in
the fibre `t = 0`** (tex 3895–3925, display (4.5) at 3912–3916; local conditions tex 2743–2760,
3470–3498, 4142–4146), for `h_x = 1`: a cycle `(j_G, j_U, j_L)` of the fibre cone whose global
class is the Kummer class `fibKummer` of the point. Kind: PROVED. -/
theorem exists_jCycle (hh : Fam.h x = 1) (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t) {t : ℕ}
    (hs : t + 1 ∈ Gs) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) :
    ∃ (jG : (stageFibreData P (t + 1)).G.X 1) (jU : (stageFibreData P (t + 1)).U.X 1)
      (jL : (stageFibreData P (t + 1)).L.X 0),
      (stageFibreData P (t + 1)).G.d 1 2 rfl jG = 0 ∧
        (stageFibreData P (t + 1)).U.d 1 2 rfl jU = 0 ∧
        (stageFibreData P (t + 1)).res.f 1 1 rfl jG - (stageFibreData P (t + 1)).ι.f 1 1 rfl jU =
          (stageFibreData P (t + 1)).L.d 0 1 rfl jL ∧
        fibCls P (t + 1) jG = fibKummer P t (I t hs) Pt := by
  obtain ⟨Q, hQ⟩ := exists_divQ t (I t hs) Pt
  obtain ⟨c'', hc⟩ := jLift_d_mem hh t Pt Q hQ
  obtain ⟨u, ℓ', hu, hl⟩ := exists_cone_of_liftMod (tauS (t + 1)) (stageSelData P (t + 1))
    (jLift P t Pt Q hQ) (jLift_liftMod hh t Pt Q hQ)
  obtain ⟨h1, h2, h3⟩ := selBc_cycle_of_mod (fib0 (t + 1)) (fib0_surjective _) (tauS (t + 1))
    (ker_fib0 _) (stageSelData P (t + 1)) (jLift P t Pt Q hQ) u ℓ' ⟨c'', hc⟩ hu hl
  let _ := (fib0 (t + 1)).toAlgebra
  exact ⟨(1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] jLift P t Pt Q hQ,
    (1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] u, (1 : Rz (t + 1)) ⊗ₜ[StageRing (t + 1)] ℓ',
    h1, h2, h3, fibCls_jLift t (I t hs) Pt Q hQ⟩

end ZInQ.Contrib.OneProof.Ms2Heegner
