import ZInQKernel.Contrib.OneProof.Ms7E10.StepData

/-!
# Lane E2's classes are cocycles: `ProviderClosed` for the staged provider

Manuscript `diophantine_zq.tex`, tex 4153, 4157–4171 (the classes `z_T` of the actual points of
the supports `T`, used as classes of the support complexes `C_T`).

`ProviderClosed P G HC` (lane E10) asks that the presentation classes `(g_j, u_j, 0)` of the
provider be closed. The combining lemma `providerClosed_of_cocycles` reduces it to the closedness
of the global classes `g_j` and of the chosen local lifts `u_j`. This file proves both for lane
E2's provider `e2ProviderOnS`:

* `dInh_kummerCochain` (PROVED): the Kummer cochain `x ↦ ρ(x₀) Q − Q` is a cocycle of `H`;
* **`shapClass_closed`** (PROVED): the Shapiro-level class of an actual point is a cocycle. Its
  image under the injective equivariant map `ambIotaS` is the twisted transfer of the Kummer
  cocycle of the division point, and the transfer of a cocycle is a cocycle (`T_cocycle`);
* **`gx_closed`** (PROVED): so is its push `gx` to a stage ring;
* `e2_g_closed` (PROVED): the global classes `g_j` of the inputs at a stage are cocycles;
* `presCondS_i_injective2` (PROVED): at a positive stage every local condition map of the
  presentation is injective in degree `2` (the Kummer conditions are subcomplexes, the full and
  relaxed conditions are identities, the unramified conditions are split inclusions);
* `ux_closed_of` (PROVED): a lift `u` with `ι(u) = res(g)` of a closed `g` is closed when `ι` is
  injective in degree `2`;
* **`providerClosed_e2`** (PROVED): `ProviderClosed P Gs (e2ProviderOnS P I)` for every set `Gs`
  of positive stages and every family of inputs `I`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx

open ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Contrib.CloudB3RC53.HeegnerCohomology.TwistedTransfer
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.Limits
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.SelmerDuality ZInQ.Contrib.CloudB3RC53.PairedFunctional
open NumberField IsDedekindDomain TensorProduct

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass groupRingTop ptSAction

/-- **The Kummer cochain is a cocycle** (PROVED): `x ↦ ρ(x₀) Q − Q` is an inhomogeneous
`1`-cocycle of `H`. -/
theorem dInh_kummerCochain {G : Type*} [Group G] {A : Type*} {M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (ρ : G →* Module.End A M) (H : Subgroup G) (Q : M) :
    dInh (fun (x : H) (m : M) => ρ (x : G) m) 1 (kummerCochain ρ H Q) = 0 := by
  funext g
  rw [Pi.zero_apply]
  unfold dInh kummerCochain
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have e0 : (Fin.contractNth (0 : Fin (1 + 1)) (fun x1 x2 : H => x1 * x2) g) 0 = g 0 * g 1 := by
    simp [Fin.contractNth]
  have e1 : (Fin.contractNth (Fin.succ (0 : Fin 1)) (fun x1 x2 : H => x1 * x2) g) 0 = g 0 := by
    simp [Fin.contractNth]
  rw [e0, e1]
  simp only [Fin.val_zero, Fin.val_succ, Fin.tail, Subgroup.coe_mul, map_mul, Module.End.mul_apply,
    map_sub, zero_add, pow_one, one_smul, neg_smul]
  abel_nf
  simp only [neg_one_zsmul, add_neg_cancel]

section Point

variable {K : Type} [Field K] [NumberField K] {S S₀ S₁ : Set (HeightOneSpectrum (𝓞 K))}
  {hS : S₀ ⊆ S} {h01 : S₀ ⊆ S₁} {h1 : S₁ ⊆ S} {W : WeierstrassCurve K} [W.IsElliptic] {i : ℕ}
  [NeZero i] {s : KS K S₀} {h : K} {hs : s ^ 2 = algebraMap K (KS K S₀) h} {hs0 : s ≠ 0}
  {hFull : FullTorsion K S₀ W (2 ^ i)}
  [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] {π : GKS K S₀ →* Δ} [IsOpenKer (alphaShap s hs hs0 π)]
  {P : Set (HeightOneSpectrum (𝓞 K))} {ι : Type} {place : ι × Bool → Places K S}

/-- **The Shapiro-level class of an actual point is a cocycle** (PROVED; tex 3203–3215,
4157–4170): `ι ∘ shapClass` is the twisted transfer of the Kummer cocycle of the division point
(`shapClass_spec`), `ι` is injective and equivariant for the twisted action
(`ambIotaS_injective`, `ambIotaS_equivariantH`), and the transfer of a cocycle is a cocycle
(`T_cocycle`). -/
theorem shapClass_closed {Tp : Finset ι}
    (A : ActualPoint hS h01 h1 W i s hs hs0 hFull π P place Tp) :
    (globalCx (MonoidAlgebra ℤ Δ) (GKS K S) (shapMod hS W i s hs hs0 π)).d 1 2 rfl A.shapClass
      = 0 := by
  refine Subtype.ext (funext fun g => ?_)
  change asFun (MonoidAlgebra ℤ Δ) (GKS K S) (shapMod hS W i s hs hs0 π)
    (((contSubCx (MonoidAlgebra ℤ Δ) (GKS K S) (shapMod hS W i s hs hs0 π)).el
      (((contCochains (MonoidAlgebra ℤ Δ) (GKS K S)
        (shapMod hS W i s hs hs0 π)).d 1 (1 + 1)).hom A.shapClass) :
      contCochain (MonoidAlgebra ℤ Δ) (GKS K S) (shapMod hS W i s hs hs0 π) (1 + 1)) : _) g =
    (0 : shapMod hS W i s hs hs0 π)
  have hd := contCochains_d_apply (k := MonoidAlgebra ℤ Δ) (G := GKS K S)
    (M := shapMod hS W i s hs hs0 π) 1 A.shapClass g
  rw [hd]
  apply ambIotaS_injective hS h01 h1 W i s hs hs0 π
  have hsp : ∀ x : Fin 1 → GKS K S, ambIotaS hS h01 h1 W i s hs hs0 π
      (asFun (MonoidAlgebra ℤ Δ) (GKS K S) (shapMod hS W i s hs hs0 π)
        ((contSubCx (MonoidAlgebra ℤ Δ) (GKS K S) (shapMod hS W i s hs hs0 π)).el A.shapClass :
          contCochain (MonoidAlgebra ℤ Δ) (GKS K S) (shapMod hS W i s hs hs0 π) 1) x) =
      T A.H A.r A.hr (ambRhoU h1 W Δ) (thetaH hS s hs hs0 π A.H A.hH) 1
        (kummerCochain (ambRhoU h1 W Δ) A.H A.Q) x := fun x => A.shapClass_spec x
  have hT := congrFun (T_cocycle A.H A.r A.hr (ambRhoU h1 W Δ) (thetaH hS s hs hs0 π A.H A.hH) 1
    (kummerCochain (ambRhoU h1 W Δ) A.H A.Q) (dInh_kummerCochain _ _ _)) g
  rw [map_zero, map_add, map_sum, ambIotaS_equivariantH hS h01 h1 W i s hs hs0 π A.H A.hH, hsp]
  simp only [map_smul, hsp]
  unfold dInh at hT
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hT ⊢
  simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_one, Pi.zero_apply] at hT ⊢
  simp only [neg_one_smul, Nat.reduceAdd, neg_one_sq, one_smul, Int.reduceNeg] at hT ⊢
  exact hT

end Point

section Stage

attribute [local instance] mcoefModuleK

variable {K : Type} [Field K] [NumberField K] {S S₀ S₁ : Set (HeightOneSpectrum (𝓞 K))}
  {hS : S₀ ⊆ S} {h01 : S₀ ⊆ S₁} {h1 : S₁ ⊆ S} {W : WeierstrassCurve K} [W.IsElliptic] {i : ℕ}
  [NeZero i] {s : KS K S₀} {h : K} {hs : s ^ 2 = algebraMap K (KS K S₀) h} {hs0 : s ≠ 0}
  {hFull : FullTorsion K S₀ W (2 ^ i)}
  [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] {π : GKS K S₀ →* Δ} {ψ : Δ →* (Acoef i)ˣ}
  [IsOpenKer (alphaShap s hs hs0 π)] [IsOpenKer (alphaStage i s hs hs0 π ψ)]
  {P : Set (HeightOneSpectrum (𝓞 K))} {k : Type} [CommRing k] [TopologicalSpace k]
  [DiscreteTopology k] [StageIsoA k i] {ι : Type} {place : ι × Bool → Places K S}

/-- **The class of an actual point at a stage is a cocycle** (PROVED; tex 4157–4170,
4385–4451): the push `gx` of a cocycle by the equivariant semilinear map `shapPushK`. -/
theorem gx_closed {Tp : Finset ι}
    (A : ActualPoint hS h01 h1 W i s hs hs0 hFull π P place Tp) :
    (globalCx k (GKS K S) (MinS hS W i (alphaStage i s hs hs0 π ψ))).d 1 2 rfl
      (gx hS h01 h1 W i s hs hs0 hFull π ψ P k place A) = 0 := by
  have h0 := congrFun (congrArg Subtype.val (shapClass_closed A))
  refine Subtype.ext (funext fun g => ?_)
  change asFun k (GKS K S) (MinS hS W i (alphaStage i s hs hs0 π ψ))
    (((contSubCx k (GKS K S) (MinS hS W i (alphaStage i s hs hs0 π ψ))).el
      (((contCochains k (GKS K S) (MinS hS W i (alphaStage i s hs hs0 π ψ))).d 1 (1 + 1)).hom
        (gx hS h01 h1 W i s hs hs0 hFull π ψ P k place A)) :
      contCochain k (GKS K S) (MinS hS W i (alphaStage i s hs hs0 π ψ)) (1 + 1)) : _) g =
    (0 : MinS hS W i (alphaStage i s hs hs0 π ψ))
  have hd := contCochains_d_apply (k := k) (G := GKS K S)
    (M := MinS hS W i (alphaStage i s hs hs0 π ψ)) 1
    (gx hS h01 h1 W i s hs hs0 hFull π ψ P k place A) g
  rw [hd]
  have hda := h0 g
  change asFun (MonoidAlgebra ℤ Δ) (GKS K S) (shapMod hS W i s hs hs0 π)
    (((contSubCx (MonoidAlgebra ℤ Δ) (GKS K S) (shapMod hS W i s hs hs0 π)).el
      (((contCochains (MonoidAlgebra ℤ Δ) (GKS K S)
        (shapMod hS W i s hs hs0 π)).d 1 (1 + 1)).hom A.shapClass) :
      contCochain (MonoidAlgebra ℤ Δ) (GKS K S) (shapMod hS W i s hs hs0 π) (1 + 1)) : _) g =
    (0 : shapMod hS W i s hs hs0 π) at hda
  have hda' := contCochains_d_apply (k := MonoidAlgebra ℤ Δ) (G := GKS K S)
    (M := shapMod hS W i s hs hs0 π) 1 A.shapClass g
  rw [hda'] at hda
  have hpush := congrArg (shapPushK hS W i s hs hs0 π ψ k) hda
  rw [map_zero, map_add, shapPushK_smul, map_sum] at hpush
  simp only [map_smulₛₗ, map_pow, map_neg, map_one] at hpush
  exact hpush

end Stage

section Staged

open ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.Ms7E10

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {Fam : Family}
  {x : Addr Fam.b}

attribute [local instance] acoefTop acoefTop_discrete stageIsoA

open scoped PowerSeries.WithPiTopology

/-- **Lane E2's global classes at a stage are cocycles** (PROVED; tex 4157–4170). -/
theorem e2_g_closed {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
    {P : StagedPresentation C D Fam x G.toFamily} {t : ℕ} (I : E2ChainInputsS P t) (j : ℕ) :
    (globalCx (StageRing (t + 1)) (GKS C.K (P.S (t + 1))) (famM P (t + 1) (t + 1))).d 1 2 rfl
      (I.g j) = 0 := by
  have h := gx_closed (k := StageRing (t + 1)) (ψ := MonoidHom.id _) (I.actualPt j)
  exact h

/-- A condition chosen by a decidable proposition is injective in degree `2` when both branches
are (PROVED). -/
theorem dite_inj2 {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M]
    [SMulCommClass (GKS K S) k M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M]
    [ContinuousSMul (GKS K S) M] {v : Places K S} {p : Prop} {dp : Decidable p}
    (a : p → CondAt K S k M v) (b : ¬ p → CondAt K S k M v)
    (ha : ∀ h, Function.Injective ((a h).i.f 2 2 rfl))
    (hb : ∀ h, Function.Injective ((b h).i.f 2 2 rfl)) :
    Function.Injective ((@dite _ p dp a b).i.f 2 2 rfl) := by
  by_cases hp : p
  · generalize hX : @dite _ p dp a b = X
    rw [dite_eq_left_of_eq_true (eq_true hp)] at hX
    subst hX
    exact ha _
  · generalize hX : @dite _ p dp a b = X
    rw [dite_eq_right_of_eq_false (eq_false hp)] at hX
    subst hX
    exact hb _

/-- **The local condition maps of the presentation are injective in degree `2` at a positive
stage** (PROVED; tex 3470–3498): the Kummer conditions at the places of `Pk` are subcomplexes of
the local cochains, the other old places carry the full condition, and at the places of the chain
the condition is the identity (relaxed) or a split inclusion (unramified). -/
theorem presCondS_i_injective2 {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
    (P : StagedPresentation C D Fam x Ψ) (t : ℕ) (T : Finset P.ι) :
    Function.Injective ((piMap (presCondS C.K (P.S₀ (t + 1)) (P.S (t + 1)) (StageRing (t + 1))
      (famM P (t + 1) (t + 1)) (famConds P (t + 1) (t + 1)) (P.place (t + 1))
      (famX P (t + 1) (t + 1)) (famEU P (t + 1) (t + 1)) T).i).f 2 2 rfl) := by
  apply piMap_injective
  rintro (v | j)
  · show Function.Injective (((famConds P (t + 1) (t + 1)).i v).f 2 2 rfl)
    simp only [famConds, stageCondsK, condK]
    refine dite_inj2 _ _ (fun _ => ?_) (fun _ => ?_)
    · exact fun a b hab => Subtype.ext hab
    · exact fun a b hab => hab
  · show Function.Injective ((condιS C.K (P.S (t + 1)) (StageRing (t + 1)) (famM P (t + 1) (t + 1))
      (P.place (t + 1)) (famX P (t + 1) (t + 1)) (famEU P (t + 1) (t + 1)) j
      (decide (j.1 ∈ T))).f 2 2 rfl)
    cases decide (j.1 ∈ T)
    · exact (famEU P (t + 1) (t + 1) j).inj 2
    · exact fun a b hab => hab

/-- **A local lift of a closed global class is closed** (PROVED): if `ι(u) = res(g)`, `d g = 0`
and `ι` is injective in degree `2`, then `d u = 0`. -/
theorem ux_closed_of {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
    {P : StagedPresentation C D Fam x Ψ} {s : ℕ} (HC : StageClassesAtS P s) (j : ℕ)
    (hg : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).d 1 2 rfl (HC.gx j) = 0)
    (hinj : Function.Injective ((piMap (presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s)
      (famConds P s s) (P.place s) (famX P s s) (famEU P s s) (chainT P.pidx j)).i).f 2 2 rfl)) :
    (piCx (presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s) (P.place s)
      (famX P s s) (famEU P s s) (chainT P.pidx j)).U).d 1 2 rfl (HC.ux j) = 0 := by
  apply hinj
  rw [map_zero, (piMap _).comm 1 2 1 2 rfl rfl rfl rfl, HC.hux j,
    ← (resS _ _ _ _ _).comm 1 2 1 2 rfl rfl rfl rfl, hg, map_zero]

/-- **`ProviderClosed` for lane E2's staged provider** (PROVED; tex 4153, 4157–4171): for every
set `Gs` of positive stages and every family of inputs, the presentation classes of
`e2ProviderOnS` are closed. -/
theorem providerClosed_e2 {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
    {P : StagedPresentation C D Fam x G.toFamily} {Gs : Set ℕ} (hpos : ∀ s ∈ Gs, 0 < s)
    (I : (t : ℕ) → t + 1 ∈ Gs → E2ChainInputsS P t) :
    ProviderClosed P Gs (e2ProviderOnS P I) := by
  have hg : ∀ (s : ℕ) (h : s ∈ Gs), ∀ j ≤ P.ps.length,
      (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).d 1 2 rfl
        ((e2ProviderOnS P I s h).gx j) = 0 := by
    intro s h j hj
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by have := hpos s h; omega⟩
    rw [e2ProviderOnS_succ]
    unfold StageClassesAtS.gx
    simp only [hj, ↓reduceIte]
    exact e2_g_closed (I t h) j
  refine providerClosed_of_cocycles hg (fun s h j hj => ?_)
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by have := hpos s h; omega⟩
  exact ux_closed_of _ j (hg (t + 1) h j hj) (presCondS_i_injective2 P t _)

end Staged

end ZInQ.Contrib.OneProof.Ms7Mx
