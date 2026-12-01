import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.KummerFreeCore
import ZInQKernel.Contrib.CloudB3E2Norm.H20PresStage

/-!
# The actual old local conditions have free terms

Manuscript `diophantine_zq.tex`, the old conditions of Definition `ex:arith-data` (tex 2743–2760),
Lemma `ex:arith-local-kummer` (tex 3413–3468, coefficient extension at tex 3430–3438) and Lemma
`ex:limits-inner-limit` (tex 4391–4451, flatness and freeness at tex 4409–4414).

The old conditions `condK` (the Kummer condition of `kummerIotaS` at `v ∈ P`, the full condition
otherwise) over a stage ring `k ≃ A_i`:

* **`free_kumTerm_stage`** (PROVED): the degree-one Kummer term at `v ∈ P` is free;
* **`free_condK_X`** (PROVED): every term of every old condition is free.

Kinds: PROVED.
-/

noncomputable section


namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree

open ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.TwistDictionary
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open NumberField IsDedekindDomain

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (W : WeierstrassCurve K) [W.IsElliptic] (i : ℕ) [NeZero i] (s : KS K S₀) {h : K}
  (hs : s ^ 2 = algebraMap K (KS K S₀) h) (hs0 : s ≠ 0) (hFull : FullTorsion K S₀ W (2 ^ i))
  [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] (π : GKS K S₀ →* Δ) (ψ : Δ →* (Acoef i)ˣ)
  [IsOpenKer (alphaShap s hs hs0 π)] [IsOpenKer (alphaStage i s hs hs0 π ψ)]
  (P : Set (HeightOneSpectrum (𝓞 K))) (hΨ : PsiTrivialAt2N i π ψ P)
  (k : Type) [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [StageIsoA k i]

attribute [local instance] mcoefModuleK

include hΨ in
open scoped Classical in
/-- **The degree-one Kummer term of the actual old condition is free** (tex 2724–2727, 3413–3438,
4409–4414): at `v ∈ P` (the places above `2N`, where the moving character is trivial) the term
`kummerZ' k ι ⊔ B¹` for the actual coefficient map `ι = kummerIotaS` (`t ↦ 1 ⊗ j⁻¹(φ_q t)`) into
`M_i = (E[2^i] ⊗ A_i)(α)` is a free `k`-module, `k ≃ A_i`. The hypotheses of `free_kumTerm` are
`coef_span`, `coef_sep` for `A_i ⊗ E[2^i]` and the coordinates of the power basis of
`A_i = (ℤ/2^i)[t]/(t^i)`. Kind: PROVED. -/
theorem free_kumTerm_stage (v : Places K S₀) (hP : v.1 ∈ P) :
    haveI := isElliptic_localTwist W (ne_zero_of_sqrt s hs hs0) v.1
    Module.Free k (kumTerm k (ResMod (locMap K S v.1) (MinS hS W i (alphaStage i s hs hs0 π ψ)))
      (kummerIotaS hS W i s hs hs0 (alphaStage i s hs hs0 π ψ) hFull ⟨v.1, hS v.2⟩)) := by
  have := isElliptic_localTwist W (ne_zero_of_sqrt s hs hs0) v.1
  let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := ZMod (2 ^ i)) i)
  have hT : ∀ t : TorsS K S₀ W ((2 ^ i : ℕ) : ℤ), (2 ^ i) • t = 0 := fun t =>
    Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.1 t.2)
  let ψe : TorsAlg (v.1.adicCompletion K) (localTwist W h v.1) (2 ^ i) ≃+
      TorsS K S₀ W ((2 ^ i : ℕ) : ℤ) :=
    (twistTors (W.baseChange (v.1.adicCompletion K)) (algebraMap K (v.1.adicCompletion K) h)
      two_ne_zero (localSqrt_ne_zero s hs0 v.1) (localSqrt_sq s hs v.1) (2 ^ i)).trans
      (compTorsEquiv W (2 ^ i) hFull v.1).symm
  let Θ : CoefMod (Acoef i) (alphaStage i s hs hs0 π ψ) (TorsS K S₀ W ((2 ^ i : ℕ) : ℤ)) ≃+
      ResMod (locMap K S v.1) (MinS hS W i (alphaStage i s hs hs0 π ψ)) := AddEquiv.refl _
  have hΘ : ∀ (c : k) x, Θ (eK k i c • x) = c • Θ x := fun _ _ => rfl
  have hιeq : ∀ u, kummerIotaS hS W i s hs hs0 (alphaStage i s hs hs0 π ψ) hFull ⟨v.1, hS v.2⟩ u =
      Θ (oneTmul (Acoef i) (alphaStage i s hs hs0 π ψ) _ (ψe u)) := fun _ => rfl
  refine free_kumTerm _ (kummerIotaS_smul hS W i s hs hs0 (alphaStage i s hs hs0 π ψ) hFull
      ⟨v.1, hS v.2⟩ (isLocallyQuadAt_stage i s hs hs0 π ψ hΨ v.1 hP))
    (coef_span _ (eK k i) Θ hΘ ψe _ hιeq)
    (fun j => (pb.basis.coord j).toAddMonoidHom.comp (eK k i).toAddMonoidHom)
    (fun j => Classical.choose (coef_sep _ hT (eK k i) Θ hΘ ψe _ hιeq
      (pb.basis.coord j).toAddMonoidHom))
    (fun j a t => Classical.choose_spec (coef_sep _ hT (eK k i) Θ hΘ ψe _ hιeq
      (pb.basis.coord j).toAddMonoidHom) a t) ?_
  intro a ha
  apply (eK k i).injective
  rw [map_zero]
  exact pb.basis.forall_coord_eq_zero_iff.1 ha

open scoped Classical in
/-- **Every term of every actual old condition is free** (tex 2743–2760, 3413–3438, 4409–4414):
the Kummer condition at `v ∈ P` (`free_kummerConditionIn_X`, `free_kumTerm_stage`), the full
local cochains at `v ∉ P`, over a local `k ≃ A_i` with nilpotent maximal ideal. Kind: PROVED. -/
theorem free_condK_X [IsLocalRing k] (hnil : IsNilpotent (IsLocalRing.maximalIdeal k))
    [Module.Flat k (Mcoef K S₀ W i (alphaStage i s hs hs0 π ψ))] (v : Places K S₀) (n : ℤ) :
    Module.Free k ((condK hS W i s hs hs0 hFull π ψ P hΨ k v).U.X n) := by
  have hM : Module.Flat k (ResMod (locMap K S v.1) (MinS hS W i (alphaStage i s hs hs0 π ψ))) :=
    inferInstanceAs (Module.Flat k (Mcoef K S₀ W i (alphaStage i s hs hs0 π ψ)))
  by_cases hP : v.1 ∈ P
  · have e₂ : condK hS W i s hs hs0 hFull π ψ P hΨ k v =
        (haveI := isElliptic_localTwist W (ne_zero_of_sqrt s hs hs0) v.1
        kummerAt ⟨v.1, hS v.2⟩ (localTwist W h v.1) (2 ^ i)
          (kummerIotaS hS W i s hs hs0 (alphaStage i s hs hs0 π ψ) hFull ⟨v.1, hS v.2⟩)
          (kummerIotaS_smul hS W i s hs hs0 (alphaStage i s hs hs0 π ψ) hFull ⟨v.1, hS v.2⟩
            (isLocallyQuadAt_stage i s hs hs0 π ψ hΨ v.1 hP))) := by
      unfold condK
      exact dite_eq_left_of_eq_true (eq_true hP)
    rw [e₂]
    have := isElliptic_localTwist W (ne_zero_of_sqrt s hs hs0) v.1
    exact free_kummerConditionIn_X hnil _
      (kummerIotaS_smul hS W i s hs hs0 (alphaStage i s hs hs0 π ψ) hFull ⟨v.1, hS v.2⟩
        (isLocallyQuadAt_stage i s hs hs0 π ψ hΨ v.1 hP))
      (free_kumTerm_stage hS W i s hs hs0 hFull π ψ P hΨ k v hP) n
  · have e₂ : condK hS W i s hs hs0 hFull π ψ P hΨ k v =
        fullAt K S k (MinS hS W i (alphaStage i s hs hs0 π ψ)) ⟨v.1, hS v.2⟩ := by
      unfold condK
      exact dite_eq_right_of_eq_false (eq_false hP)
    rw [e₂]
    exact ZInQ.Contrib.RC53Assist.InnerLimitArith.free_natX _ (fun j =>
      ZInQ.Contrib.RC53Assist.InnerLimitArith.free_contCochains (R := k) (G := Gloc K v.1)
        (M := ResMod (locMap K S v.1) (MinS hS W i (alphaStage i s hs hs0 π ψ))) hnil j) n

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree
