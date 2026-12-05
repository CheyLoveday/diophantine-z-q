import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StagedConj
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ConjSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.StagedFrame

/-!
# S2 chain τ, part 2: the old-place conditions of the staged frame along the conjugation

Manuscript `diophantine_zq.tex`: the conjugate datum at a chain address carries the conditions at the
old places to the transported ones at the conjugate places (tex 2794–2813, 3808–3810).

At a staged presentation `P` without pads, at a positive stage, for an old place `w ∈ S₀`:

* `hWES`, `alphaF_conjS` (PROVED): `E/ℚ` is conjugation-fixed and `α_s ∘ c = α_s⁻¹` (from
  `P.xiConj`, as CP-A3's `hWE`, `alphaF_conj`);
* `locAtWS` (definition): the local transport over the staged support at `w`, from `κ⁻¹(w)`;
* `condMapES` (definition): the maps `U_{κ⁻¹ w} → U_w` from the presentation's conditions to SV2's
  transported conditions `famCondsTS` (Kummer above `2N` by `conjCondMapS`, full elsewhere), with the
  inclusions commuting on the nose.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

namespace ChainTau

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GHom GCx)
open ZInQ.Contrib.OneProof.Ms7Mx.Q2
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (famMDS famCondsTS condPairS CondPairS condKDS oldPlace
  alphaDS condPairS_of_mem condPairS_of_not_mem)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage stageCondsK condK)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped Classical
open scoped PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ)
  (hnp : ∀ p, ∃ i < P.ps.length, P.pidx i = p)

omit [(Ecurve ℓ).IsElliptic] in
/-- `E/ℚ` is fixed by the conjugation. PROVED. -/
theorem hWES (s : ℕ) :
    ((Ecurve ℓ).baseChange C.K).map ((P.Cc s).κ : C.K →+* C.K) = (Ecurve ℓ).baseChange C.K := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact congrArg (Ecurve ℓ).map (RingHom.ext_rat _ _)

omit [(Ecurve ℓ).IsElliptic] in
/-- The twisting parameter is fixed by the conjugation. PROVED. -/
theorem hκhES (s : ℕ) : (P.Cc s).κ (F.h x : C.K) = F.h x := map_intCast _ _

omit [(Ecurve ℓ).IsElliptic] in
/-- **`α_s ∘ c = α_s⁻¹`** at the staged presentation (from `P.xiConj`). PROVED. -/
theorem alphaF_conjS (s s' : ℕ) (σ : GKS C.K (P.S₀ s)) :
    P.alphaF s s' ((P.Cc s).conj σ) = (P.alphaF s s' σ)⁻¹ :=
  alphaStage_conj (P.Cc s) (P.sh s) (P.hs s) (P.hs0 s) (hκhES P s) (P.ξ s) s' (P.ψf s s')
    (fun σ => by
      change P.ψf s s' (P.ξ s ((P.Cc s).conj σ)) = (P.ψf s s' (P.ξ s σ))⁻¹
      rw [show P.ξ s ((P.Cc s).conj σ) = (P.ξ s σ)⁻¹ from P.xiConj s σ, map_inv]) σ

attribute [local instance] acoefTop acoefTop_discrete
  ZInQ.Contrib.CloudB3E2.NormCochain.stageIsoA
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.alphaDS_isOpenKer
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSModule
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSSMulComm
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSContinuousConstSMul

/-- **The local transport over the staged support at an old place `w`**, from `κ⁻¹(w)`.
Kind: definition. -/
abbrev locAtWS (s : ℕ) (w : Places C.K (P.S₀ s)) :=
  natHom (conjLocS (P.hS s) (P.Cc s) (stagedS_stable P hnp s) ((Ecurve ℓ).baseChange C.K)
    (hWES P s) s (P.alphaF s s) (alphaF_conjS P s s)
    (trPlEquiv_spec (P.Cc s).κ (conjRel (P.Cc s)) w))

/-- Transport of a condition map along an equality of target conditions. Kind: definition. -/
def castCondS {s : ℕ} {w : Places C.K (P.S s)} {X : GCx (StageRing s)}
    {c c' : CondAt C.K (P.S s) (StageRing s) (famMDS P s s) w} (h : c = c')
    (ψ : ∀ n : ℤ, X.X n → (locAt C.K (P.S s) (StageRing s) (famMDS P s s) w).X n)
    (g : {g : GHom X c.U // ∀ (n : ℤ) (y : X.X n), c.i.f n n rfl (g.f n n rfl y) = ψ n y}) :
    {g : GHom X c'.U // ∀ (n : ℤ) (y : X.X n), c'.i.f n n rfl (g.f n n rfl y) = ψ n y} :=
  h ▸ g

/-- Transport of a condition map along an equality of source conditions. Kind: definition. -/
def castSrcS {s : ℕ} {v w : Places C.K (P.S s)} {T : GCx (StageRing s)}
    {c c' : CondAt C.K (P.S s) (StageRing s) (famM P s s) v} (h : c = c')
    (ιT : ∀ n : ℤ, T.X n → (locAt C.K (P.S s) (StageRing s) (famMDS P s s) w).X n)
    (φ : GHom (locAt C.K (P.S s) (StageRing s) (famM P s s) v)
      (locAt C.K (P.S s) (StageRing s) (famMDS P s s) w))
    (g : {g : GHom c.U T // ∀ (n : ℤ) (y : c.U.X n),
      ιT n (g.f n n rfl y) = φ.f n n rfl (c.i.f n n rfl y)}) :
    {g : GHom c'.U T // ∀ (n : ℤ) (y : c'.U.X n),
      ιT n (g.f n n rfl y) = φ.f n n rfl (c'.i.f n n rfl y)} :=
  h ▸ g

/-- **The maps of the old-place conditions at a positive stage** `U_{κ⁻¹ w} → U_w`: Kummer above
`2N` (`conjCondMapS`), full elsewhere, the inclusions commuting on the nose. Kind: definition. -/
def condMapES (s' : ℕ) (w : Places C.K (P.S₀ (s' + 1))) :
    {g : GHom ((famConds P (s' + 1) (s' + 1)).U
          (trPlEquiv (P.Cc (s' + 1)).κ (conjRel (P.Cc (s' + 1))) w))
        ((famCondsTS P (s' + 1) (s' + 1)).U w) //
      ∀ (n : ℤ) (y : ((famConds P (s' + 1) (s' + 1)).U
          (trPlEquiv (P.Cc (s' + 1)).κ (conjRel (P.Cc (s' + 1))) w)).X n),
        ((famCondsTS P (s' + 1) (s' + 1)).i w).f n n rfl (g.f n n rfl y) =
          (locAtWS P hnp (s' + 1) w).f n n rfl
            (((famConds P (s' + 1) (s' + 1)).i
              (trPlEquiv (P.Cc (s' + 1)).κ (conjRel (P.Cc (s' + 1))) w)).f n n rfl y)} := by
  haveI : NeZero (s' + 1) := ⟨Nat.succ_ne_zero s'⟩
  have hwv := trPlEquiv_spec (P.Cc (s' + 1)).κ (conjRel (P.Cc (s' + 1))) w
  let cK := condK (P.hS (s' + 1)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (P.sh (s' + 1))
    (P.hs (s' + 1)) (P.hs0 (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) (P.ξ (s' + 1))
    (P.ψf (s' + 1) (s' + 1)) P.Pk (P.hΨ (s' + 1) (s' + 1)) (StageRing (s' + 1))
    (trPlEquiv (P.Cc (s' + 1)).κ (conjRel (P.Cc (s' + 1))) w)
  change {g : GHom cK.U ((condPairS P (s' + 1) s' (oldPlace P (s' + 1) w)).cT.U) //
      ∀ (n : ℤ) (y : cK.U.X n),
        (condPairS P (s' + 1) s' (oldPlace P (s' + 1) w)).cT.i.f n n rfl (g.f n n rfl y) =
          (locAtWS P hnp (s' + 1) w).f n n rfl (cK.i.f n n rfl y)}
  by_cases hv : (trPlEquiv (P.Cc (s' + 1)).κ (conjRel (P.Cc (s' + 1))) w).1 ∈ P.Pk
  · have hw' : w.1 ∈ P.Pk := by
      rw [P.hPk] at hv ⊢
      exact hwv ▸ (placesTwoN_conj _ _).2 hv
    haveI := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
      (ne_zero_of_sqrt (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1)))
      (trPlEquiv (P.Cc (s' + 1)).κ (conjRel (P.Cc (s' + 1))) w).1
    haveI := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
      (ne_zero_of_sqrt (P.sh (s' + 1)) (P.hs (s' + 1)) (P.hs0 (s' + 1))) w.1
    have hlv := ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (s' + 1) (P.sh (s' + 1))
      (P.hs (s' + 1)) (P.hs0 (s' + 1)) (P.ξ (s' + 1)) (P.ψf (s' + 1) (s' + 1))
      (P.hΨ (s' + 1) (s' + 1)) _ hv
    have hlw := isLocallyQuadAt_charInv
      (ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (s' + 1) (P.sh (s' + 1))
        (P.hs (s' + 1)) (P.hs0 (s' + 1)) (P.ξ (s' + 1)) (P.ψf (s' + 1) (s' + 1))
        (P.hΨ (s' + 1) (s' + 1)) _ hw')
    let g := conjCondMapS (P.hS (s' + 1)) (P.Cc (s' + 1)) (stagedS_stable P hnp (s' + 1))
          ((Ecurve ℓ).baseChange C.K) (hWES P (s' + 1)) (hκhES P (s' + 1)) (P.sh (s' + 1))
          (P.hs (s' + 1)) (P.hs0 (s' + 1)) (s' + 1) (P.alphaF (s' + 1) (s' + 1))
          (alphaF_conjS P (s' + 1) (s' + 1)) (HasFullTwoTorsion.full (s' + 1))
          (vP := oldPlace P (s' + 1) (trPlEquiv (P.Cc (s' + 1)).κ (conjRel (P.Cc (s' + 1))) w))
          (wP := oldPlace P (s' + 1) w) hwv hlw hlv
    have eS : cK = _ := dite_eq_left hv
    have eT := congrArg CondPairS.cT (condPairS_of_mem P (s' + 1) s' (oldPlace P (s' + 1) w) hw')
    exact castSrcS P eS.symm _ _ <| castCondS P eT.symm _
      ⟨g, conjCondMapS_ι (P.hS (s' + 1)) (P.Cc (s' + 1)) (stagedS_stable P hnp (s' + 1))
          ((Ecurve ℓ).baseChange C.K) (hWES P (s' + 1)) (hκhES P (s' + 1)) (P.sh (s' + 1))
          (P.hs (s' + 1)) (P.hs0 (s' + 1)) (s' + 1) (P.alphaF (s' + 1) (s' + 1))
          (alphaF_conjS P (s' + 1) (s' + 1)) (HasFullTwoTorsion.full (s' + 1))
          (vP := oldPlace P (s' + 1) (trPlEquiv (P.Cc (s' + 1)).κ (conjRel (P.Cc (s' + 1))) w))
          (wP := oldPlace P (s' + 1) w) hwv hlw hlv⟩
  · have hw' : w.1 ∉ P.Pk := fun h => hv (by
      rw [P.hPk] at h ⊢
      exact (placesTwoN_conj _ _).1 (hwv ▸ h))
    have eT := congrArg CondPairS.cT
      (condPairS_of_not_mem P (s' + 1) s' (oldPlace P (s' + 1) w) hw')
    exact castCondS P eT.symm _ ⟨ghomComp (locAtWS P hnp (s' + 1) w) cK.i, fun _ _ => rfl⟩

end ChainTau

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
