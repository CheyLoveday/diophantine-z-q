import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.KummerFibre
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.Fibre

/-!
# Q2′, part 10: the local Kummer comparison at `v ∣ 2N` and the row R-K

Lemma 8.8 (M: tex 3413–3438, 3470–3499) at the places `v ∣ 2N` of the no-chain slots. The stage
map `ιₛ` of the comparison is, on the local condition at such a place, the map

  `μ_v : Rz s ⊗_{ℤ₂} U^T_v → Rz s ⊗_{A_s} U^s_v`,   `b ⊗ u ↦ b ⊗ κ_v ∘ u`,

from the base change of the `2`-adic Kummer condition of the twist `W = E^{(h)}` (the tree's
`tateKummerCondition`) to the fibre at `t = 0` of the stage Kummer condition (the tree's
`kummerAt` of the local twist with coefficients `M_s` along `ι_v = kummerIotaS`), with the
coefficient map `κ_v = ι_v ∘ (curve transport) ∘ j_W ∘ projLev s` (`j_W = compTorsEquiv`).

* `kapV` (definition): `κ_v`; `kapV_continuous`, `kapV_smul`, `kapV_gal` (PROVED): it is
  continuous, `ℤ₂`-semilinear and `G_{K_v}`-equivariant (`IsLocallyQuadAt`).
* `kapV_mem` (PROVED): `κ_v` maps the `2`-adic Kummer cocycles into the stage Kummer cocycles up
  to coboundaries (the level-`s` Kummer cocycle of a tower is that of the chosen division point up
  to a coboundary).
* `muV` (definition): `μ_v`, the base change of the map of cocycle conditions (`condBC`).
* **`KummerFibreRowAt`** (row R-K at one stage, statement level): `μ_v` is an isomorphism on
  cohomology in every degree (`GHomBound (muV …) 1`, the order form with `e_v = 0`).

Row R-K. Rated LEAF by a reader and found TRUE with `e_v = 0` by a red team: given
`IsLocallyQuadAt` (`α|_{G_v} = χ_h`), the
reduction of the stage condition to the finite-level Kummer condition is a termwise isomorphism
(`M_s|_{G_v} = A_s ⊗_{ℤ/2^s} B[2^s]`, flat base change along the free `A_s`), the reduction of
the `2`-adic condition is a quasi-isomorphism (tower arguments and finite-level Kummer
injectivity), and `μ_v` is their composite up to the coefficient identification `T/2^s ≅ M_s⁰`.
Optional hardening: prove the row in Lean (the stage half first, about 430–650 lines).

Kinds: definitions, PROVED, and one row (`KummerFibreRowAt`, a hypothesis of its consumers, not
posited here).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap Places ResMod contCochain asFun)
open ZInQ.Manuscript.RC.CoefModules (KS TorsS TorsAlg MinS FullTorsion quadChar IsOpenKer
  kummerZ' kummerZ'_cocycle kummerConditionIn kummerCocycleIn kummerCocycleIn_mem kummerFun
  kummerCocycle kummerCocycleOf kummerCocycleOf_sub_mem contB1 contD cfun mem_contB1_iff
  cocycleCondition)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.KummerMaps (localTwist localTwist_eq_baseChange compTorsEquiv
  compTorsEquiv_apply compTors compTors_smul kummerIotaS kummerIotaS_smul IsLocallyQuadAt
  isElliptic_localTwist)
open ZInQ.Manuscript.RC.LambdaCoef (TateS Lev projLev continuous_projLev projLev_smul resN
  TateS.pt_padicSmul)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerZ tateKummerZ_cocycle
  tateKummerCondition tateKummerCocycle tateKummerFunOf compTors_tateKummerFunOf
  isDivTower_divTower towerKummerOf)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Wiring (StageRing)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz fib0 bcCx)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage alphaShap StageIsoA mcoefModuleK)
open TensorProduct
open scoped PowerSeries.WithPiTopology

/-- Transport of torsion along an equality of curves commutes with the Galois action. PROVED. -/
theorem torsCast_smul {F : Type} [Field F] {B B' : WeierstrassCurve F} (e : B = B') (m : ℕ)
    (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B m) :
    torsCast e m (σ • t) = σ • torsCast e m t := by
  subst e
  rfl

/-- Transport of torsion along an equality of curves carries Kummer functions to Kummer
functions. PROVED. -/
theorem exists_torsCast_kummerFun {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {B B' : WeierstrassCurve F} [B.IsElliptic] [B'.IsElliptic] (e : B = B') (m : ℕ) [NeZero m]
    (P : B.toAffine.Point) :
    ∃ P' : B'.toAffine.Point, ∀ σ : Field.absoluteGaloisGroup F,
      torsCast e m (kummerFun F B m P σ) = kummerFun F B' m P' σ := by
  subst e
  exact ⟨P, fun σ => rfl⟩

section Row

variable {K : Type} [Field K] [NumberField K] {S₀ S : Set (HeightOneSpectrum (𝓞 K))}
  (E : WeierstrassCurve K) [E.IsElliptic] (i : ℕ) [NeZero i] (sh : KS K S₀) {h : K}
  (hs : sh ^ 2 = algebraMap K (KS K S₀) h) (hs0 : sh ≠ 0) (hFull : FullTorsion K S₀ E (2 ^ i))
  [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] (π : GKS K S₀ →* Δ) (ψ : Δ →* (Acoef i)ˣ)
  [IsOpenKer (alphaShap sh hs hs0 π)] [IsOpenKer (alphaStage i sh hs hs0 π ψ)]
  [StageIsoA (StageRing i) i]
  [(twistK E h).IsElliptic] (hFullW : ∀ n : ℕ, FullTorsion K S (twistK E h) (2 ^ n))
  (v : Places K S₀) [DecidableEq (v.1.adicCompletion K)] [(localTwist E h v.1).IsElliptic]

attribute [local instance] mcoefModuleK fibAlgebra

/-- **The coefficient map `κ_v`**: `x ↦ ι_v(j_W(x_s))` on the Tate module of `W = E^{(h)}`,
through the transport of the local curve (`localTwist_eq_baseChange`). Definition. -/
def kapV : ResMod (locMap K S v.1) (TateS K S (twistK E h)) →+
    ResMod (locMap K S₀ v.1) (MinS (Set.Subset.refl S₀) E i (alphaStage i sh hs hs0 π ψ)) :=
  (kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0 (alphaStage i sh hs hs0 π ψ) hFull v).comp
    ((torsCast (localTwist_eq_baseChange E h v.1).symm (2 ^ i)).toAddMonoidHom.comp
      ((compTorsEquiv (twistK E h) (2 ^ i) (hFullW i) v.1).toAddMonoidHom.comp (projLev i)))

omit [NeZero i] [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)] [Finite Δ]
  [IsOpenKer (alphaShap sh hs hs0 π)] [IsOpenKer (alphaStage i sh hs hs0 π ψ)]
  [StageIsoA (StageRing i) i] [DecidableEq (v.1.adicCompletion K)]
  [(localTwist E h v.1).IsElliptic] in
theorem kapV_apply (x : ResMod (locMap K S v.1) (TateS K S (twistK E h))) :
    kapV E i sh hs hs0 hFull π ψ hFullW v x =
      kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0 (alphaStage i sh hs hs0 π ψ) hFull v
        (torsCast (localTwist_eq_baseChange E h v.1).symm (2 ^ i)
          (compTorsEquiv (twistK E h) (2 ^ i) (hFullW i) v.1 (projLev i x))) :=
  rfl

omit [NeZero i] [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)] [Finite Δ]
  [IsOpenKer (alphaShap sh hs hs0 π)] [IsOpenKer (alphaStage i sh hs hs0 π ψ)]
  [StageIsoA (StageRing i) i] [DecidableEq (v.1.adicCompletion K)]
  [(localTwist E h v.1).IsElliptic] in
theorem kapV_continuous : Continuous (kapV E i sh hs hs0 hFull π ψ hFullW v) := by
  let _ := ZInQ.Manuscript.RC.LambdaCoef.levTop K S (twistK E h) i
  have : DiscreteTopology (Lev K S (twistK E h) i) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := fun y : Lev K S (twistK E h) i =>
    kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0
    (alphaStage i sh hs hs0 π ψ) hFull v (torsCast (localTwist_eq_baseChange E h v.1).symm (2 ^ i)
      (compTorsEquiv (twistK E h) (2 ^ i) (hFullW i) v.1 y)))).comp (continuous_projLev i)

variable (hv : IsLocallyQuadAt i (alphaStage i sh hs hs0 π ψ) (quadChar sh hs hs0) v.1)

omit [NeZero i] [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)] [Finite Δ]
  [IsOpenKer (alphaShap sh hs hs0 π)] [IsOpenKer (alphaStage i sh hs hs0 π ψ)]
  [StageIsoA (StageRing i) i] [DecidableEq (v.1.adicCompletion K)]
  [(localTwist E h v.1).IsElliptic] in
include hv in
/-- **`κ_v` is `G_{K_v}`-equivariant.** PROVED. -/
theorem kapV_gal (σ : Gloc K v.1) (x : ResMod (locMap K S v.1) (TateS K S (twistK E h))) :
    kapV E i sh hs hs0 hFull π ψ hFullW v (σ • x) =
      σ • kapV E i sh hs hs0 hFull π ψ hFullW v x := by
  rw [kapV_apply, kapV_apply]
  change kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0 (alphaStage i sh hs hs0 π ψ) hFull v
      (torsCast (localTwist_eq_baseChange E h v.1).symm (2 ^ i)
        (compTorsEquiv (twistK E h) (2 ^ i) (hFullW i) v.1
          (projLev i (locMap K S v.1 σ • (show TateS K S (twistK E h) from x))))) = _
  rw [projLev_smul, compTorsEquiv_apply, compTors_smul, ← compTorsEquiv_apply, torsCast_smul,
    kummerIotaS_smul (Set.Subset.refl S₀) E i sh hs hs0 _ hFull v hv]

omit [NeZero i] [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)]
  [StageIsoA (StageRing i) i] in
/-- In `A_s = Λ/(2^s, t^s)` a `2`-adic integer acts as its residue modulo `2^s`. PROVED. -/
theorem algebraMap_stageRing (c : ℤ_[2]) :
    algebraMap ℤ_[2] (StageRing i) c = ((resN i c : ℕ) : StageRing i) := by
  have h1 : c - ((resN i c : ℕ) : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow (p := 2) i) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, resN, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  obtain ⟨d, hd⟩ := h1
  have h2 : algebraMap ℤ_[2] (StageRing i) (((2 : ℕ) : ℤ_[2]) ^ i) = 0 := by
    rw [map_pow, map_natCast, ← map_natCast (Ideal.Quotient.mk
      (ZInQ.Manuscript.RC.Limits.stageIdeal i)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    have e : ((2 : ℕ) : ZInQ.Manuscript.RC.Limits.Lambda) ^ i = 2 ^ i := by norm_num
    rw [e]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have h3 : c = ((resN i c : ℕ) : ℤ_[2]) + ((2 : ℕ) : ℤ_[2]) ^ i * d := by
    rw [← hd]
    ring
  have h4 : algebraMap ℤ_[2] (StageRing i) c =
      algebraMap ℤ_[2] (StageRing i) (((resN i c : ℕ) : ℤ_[2]) + ((2 : ℕ) : ℤ_[2]) ^ i * d) :=
    congrArg _ h3
  rw [h4, map_add, map_mul, h2, zero_mul, add_zero, map_natCast]

omit hv [NeZero i] [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)] [Finite Δ]
  [IsOpenKer (alphaShap sh hs hs0 π)] [IsOpenKer (alphaStage i sh hs hs0 π ψ)]
  [DecidableEq (v.1.adicCompletion K)] [(localTwist E h v.1).IsElliptic] in
/-- **`κ_v` is `ℤ₂`-semilinear** for `ℤ₂ → A_s`. PROVED. -/
theorem kapV_smul (c : ℤ_[2]) (x : ResMod (locMap K S v.1) (TateS K S (twistK E h))) :
    kapV E i sh hs hs0 hFull π ψ hFullW v (c • x) =
      algebraMap ℤ_[2] (StageRing i) c • kapV E i sh hs hs0 hFull π ψ hFullW v x := by
  have hp : projLev i (c • (x : TateS K S (twistK E h))) =
      resN i c • projLev i (x : TateS K S (twistK E h)) := by
    apply Subtype.ext
    exact TateS.pt_padicSmul c x i
  rw [kapV_apply, kapV_apply, algebraMap_stageRing, Nat.cast_smul_eq_nsmul]
  change kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0 (alphaStage i sh hs hs0 π ψ) hFull v
      (torsCast (localTwist_eq_baseChange E h v.1).symm (2 ^ i)
        (compTorsEquiv (twistK E h) (2 ^ i) (hFullW i) v.1
          (projLev i (c • (x : TateS K S (twistK E h)))))) = _
  rw [hp, map_nsmul, map_nsmul, map_nsmul]

/-- The coefficient map of the stage condition read on the local curve `W_v`
(`ι_v ∘ transport`). Definition. -/
abbrev iotaW : TorsAlg (v.1.adicCompletion K) ((twistK E h).baseChange (v.1.adicCompletion K))
    (2 ^ i) →+
      ResMod (locMap K S₀ v.1) (MinS (Set.Subset.refl S₀) E i (alphaStage i sh hs hs0 π ψ)) :=
  (kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0 (alphaStage i sh hs hs0 π ψ) hFull v).comp
    (torsCast (localTwist_eq_baseChange E h v.1).symm (2 ^ i)).toAddMonoidHom

omit [NeZero i] [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)] [Finite Δ]
  [IsOpenKer (alphaShap sh hs hs0 π)] [IsOpenKer (alphaStage i sh hs hs0 π ψ)]
  [StageIsoA (StageRing i) i] [(twistK E h).IsElliptic] [DecidableEq (v.1.adicCompletion K)]
  [(localTwist E h v.1).IsElliptic] in
theorem iotaW_continuous : Continuous (iotaW E i sh hs hs0 hFull π ψ v) :=
  continuous_of_discreteTopology

omit [NeZero i] [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)] [Finite Δ]
  [IsOpenKer (alphaShap sh hs hs0 π)] [IsOpenKer (alphaStage i sh hs hs0 π ψ)]
  [(twistK E h).IsElliptic] [DecidableEq (v.1.adicCompletion K)]
  [(localTwist E h v.1).IsElliptic] in
theorem iotaW_smul (n : ℤ) (t : TorsAlg (v.1.adicCompletion K)
    ((twistK E h).baseChange (v.1.adicCompletion K)) (2 ^ i)) :
    iotaW E i sh hs hs0 hFull π ψ v (n • t) =
      algebraMap ℤ (StageRing i) n • iotaW E i sh hs hs0 hFull π ψ v t := by
  rw [map_zsmul, eq_intCast, Int.cast_smul_eq_zsmul]

omit [NeZero i] [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)] [Finite Δ]
  [IsOpenKer (alphaShap sh hs hs0 π)] [IsOpenKer (alphaStage i sh hs hs0 π ψ)]
  [StageIsoA (StageRing i) i] [(twistK E h).IsElliptic] [DecidableEq (v.1.adicCompletion K)]
  [(localTwist E h v.1).IsElliptic] in
include hv in
theorem iotaW_gal (σ : Gloc K v.1) (t : TorsAlg (v.1.adicCompletion K)
    ((twistK E h).baseChange (v.1.adicCompletion K)) (2 ^ i)) :
    iotaW E i sh hs hs0 hFull π ψ v (σ • t) = σ • iotaW E i sh hs hs0 hFull π ψ v t := by
  change kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0 (alphaStage i sh hs hs0 π ψ) hFull v
      (torsCast (localTwist_eq_baseChange E h v.1).symm (2 ^ i) (σ • t)) = _
  rw [torsCast_smul, kummerIotaS_smul (Set.Subset.refl S₀) E i sh hs hs0 _ hFull v hv]
  rfl

omit [(localTwist E h v.1).IsElliptic] in
/-- `κ_v` on the `2`-adic Kummer cocycle of a point is the extended level-`s` Kummer cocycle of
the tower's division point. PROVED. -/
theorem kapV_tate_eq (P : ((twistK E h).baseChange (v.1.adicCompletion K)).toAffine.Point) :
    kapC (StageRing i) (kapV E i sh hs hs0 hFull π ψ hFullW v)
        (kapV_continuous E i sh hs hs0 hFull π ψ hFullW v) 1
        (tateKummerCocycle (twistK E h) hFullW v.1 P) =
      kapC (StageRing i) (iotaW E i sh hs hs0 hFull π ψ v)
        (iotaW_continuous E i sh hs hs0 hFull π ψ v) 1
          (kummerCocycleOf _ _ (2 ^ i) ((isDivTower_divTower _ _ P).two_pow_smul i)) := by
  apply Subtype.ext
  funext g
  change kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0 (alphaStage i sh hs hs0 π ψ) hFull v
      (torsCast (localTwist_eq_baseChange E h v.1).symm (2 ^ i)
        (compTorsEquiv (twistK E h) (2 ^ i) (hFullW i) v.1 (projLev i
          (tateKummerFunOf (twistK E h) hFullW v.1 (isDivTower_divTower _ _ P) (g 0))))) = _
  rw [compTorsEquiv_apply, compTors_tateKummerFunOf]
  rfl

/-- The extended Kummer cocycle of the chosen division point lies in the stage Kummer
submodule. PROVED. -/
theorem iotaW_kummer_mem (P : ((twistK E h).baseChange (v.1.adicCompletion K)).toAffine.Point) :
    kapC (StageRing i) (iotaW E i sh hs hs0 hFull π ψ v)
        (iotaW_continuous E i sh hs hs0 hFull π ψ v) 1 (kummerCocycle _ _ (2 ^ i) P) ∈
      kummerZ' (StageRing i)
        (kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0 (alphaStage i sh hs hs0 π ψ) hFull v) := by
  obtain ⟨P', hP'⟩ := exists_torsCast_kummerFun (localTwist_eq_baseChange E h v.1).symm (2 ^ i) P
  convert kummerCocycleIn_mem
    (kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0 (alphaStage i sh hs hs0 π ψ) hFull v)
    (1 : StageRing i) P' using 1
  apply Subtype.ext
  funext g
  change kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0 (alphaStage i sh hs hs0 π ψ) hFull v
      (torsCast (localTwist_eq_baseChange E h v.1).symm (2 ^ i)
        (kummerFun _ _ (2 ^ i) P (g 0))) =
    (1 : StageRing i) • kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0
      (alphaStage i sh hs hs0 π ψ) hFull v (kummerFun _ _ (2 ^ i) P' (g 0))
  rw [hP', one_smul]

/-- The stage coefficient module at `v`, `Res_v M_s`. Definition. -/
abbrev MstV :=
  ResMod (locMap K S₀ v.1) (MinS (Set.Subset.refl S₀) E i (alphaStage i sh hs hs0 π ψ))

omit [(twistK E h).IsElliptic] [DecidableEq (v.1.adicCompletion K)]
  [(localTwist E h v.1).IsElliptic] in
include hv in
/-- The extended coboundaries are coboundaries. PROVED. -/
theorem iotaW_cobound_mem (w : contCochain ℤ (Gloc K v.1) (TorsAlg (v.1.adicCompletion K)
      ((twistK E h).baseChange (v.1.adicCompletion K)) (2 ^ i)) 1)
    (hw : w ∈ contB1 ℤ (Gloc K v.1) (TorsAlg (v.1.adicCompletion K)
      ((twistK E h).baseChange (v.1.adicCompletion K)) (2 ^ i))) :
    kapC (StageRing i) (iotaW E i sh hs hs0 hFull π ψ v)
        (iotaW_continuous E i sh hs hs0 hFull π ψ v) 1 w ∈
      contB1 (StageRing i) (Gloc K v.1) (MstV E i sh hs hs0 π ψ v) := by
  obtain ⟨c, rfl⟩ := (mem_contB1_iff _).1 hw
  rw [kapC_d (iotaW E i sh hs hs0 hFull π ψ v) (iotaW_continuous E i sh hs hs0 hFull π ψ v)
    (iotaW_smul E i sh hs hs0 hFull π ψ v) (iotaW_gal E i sh hs hs0 hFull π ψ v hv) 0 c]
  exact (mem_contB1_iff _).2 ⟨_, rfl⟩

omit [(localTwist E h v.1).IsElliptic] in
/-- The tower's extended cocycle splits as the chosen one plus the difference. PROVED. -/
theorem iotaW_split (P : ((twistK E h).baseChange (v.1.adicCompletion K)).toAffine.Point) :
    kapC (StageRing i) (iotaW E i sh hs hs0 hFull π ψ v)
        (iotaW_continuous E i sh hs hs0 hFull π ψ v) 1
          (kummerCocycleOf _ _ (2 ^ i) ((isDivTower_divTower _ _ P).two_pow_smul i)) =
      kapC (StageRing i) (iotaW E i sh hs hs0 hFull π ψ v)
        (iotaW_continuous E i sh hs hs0 hFull π ψ v) 1 (kummerCocycle _ _ (2 ^ i) P) +
      kapC (StageRing i) (iotaW E i sh hs hs0 hFull π ψ v)
        (iotaW_continuous E i sh hs hs0 hFull π ψ v) 1
          (kummerCocycleOf _ _ (2 ^ i) ((isDivTower_divTower _ _ P).two_pow_smul i) -
            kummerCocycle _ _ (2 ^ i) P) := by
  rw [← kapC_add, add_sub_cancel]

include hv in
/-- **`κ_v` carries the `2`-adic Kummer cocycle of a point into the stage Kummer condition**: it
is the extended level-`s` Kummer cocycle of the tower's division point, which differs from that of
the chosen division point by a coboundary. PROVED. -/
theorem kapV_tate_mem (P : ((twistK E h).baseChange (v.1.adicCompletion K)).toAffine.Point) :
    kapC (StageRing i) (kapV E i sh hs hs0 hFull π ψ hFullW v)
        (kapV_continuous E i sh hs hs0 hFull π ψ hFullW v) 1
        (tateKummerCocycle (twistK E h) hFullW v.1 P) ∈
      kummerZ' (StageRing i)
          (kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0 (alphaStage i sh hs hs0 π ψ) hFull v) ⊔
        contB1 (StageRing i) (Gloc K v.1) (MstV E i sh hs hs0 π ψ v) := by
  rw [kapV_tate_eq E i sh hs hs0 hFull π ψ hFullW v P, iotaW_split E i sh hs hs0 hFull π ψ v P]
  exact Submodule.add_mem_sup (iotaW_kummer_mem E i sh hs hs0 hFull π ψ v P)
    (iotaW_cobound_mem E i sh hs hs0 hFull π ψ v hv _
      (kummerCocycleOf_sub_mem _ _ (2 ^ i) ((isDivTower_divTower _ _ P).two_pow_smul i)))

include hv in
/-- `κ_v` carries the `2`-adic Kummer submodule into the stage Kummer condition. PROVED. -/
theorem kapV_mem (z : contCochain ℤ_[2] (Gloc K v.1)
      (ResMod (locMap K S v.1) (TateS K S (twistK E h))) 1)
    (hz : z ∈ tateKummerZ (twistK E h) hFullW v.1) :
    kapC (StageRing i) (kapV E i sh hs hs0 hFull π ψ hFullW v)
        (kapV_continuous E i sh hs hs0 hFull π ψ hFullW v) 1 z ∈
      kummerZ' (StageRing i)
          (kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0 (alphaStage i sh hs hs0 π ψ) hFull v) ⊔
        contB1 (StageRing i) (Gloc K v.1) (MstV E i sh hs hs0 π ψ v) :=
  kapC_mem_span (kapV E i sh hs hs0 hFull π ψ hFullW v)
    (kapV_continuous E i sh hs hs0 hFull π ψ hFullW v)
    (kapV_smul E i sh hs hs0 hFull π ψ hFullW v)
    (fun _ hP => by
      obtain ⟨P, rfl⟩ := hP
      exact kapV_tate_mem E i sh hs hs0 hFull π ψ hFullW v hv P) z hz

omit [NeZero i] [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)]
  [StageIsoA (StageRing i) i] in
/-- `ℤ₂ → A_s → Rz s` is the reduction `ℤ₂ → Rz s`. PROVED. -/
theorem stageRz_tower : IsScalarTower ℤ_[2] (StageRing i) (Rz i) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change Ideal.Quotient.mk _ c =
      fib0 i (ZInQ.Manuscript.RC.Wiring.stageMk i (algebraMap ℤ_[2] _ c))
    rw [ZInQ.Contrib.OneProof.MsHeegnerStages.fib0_stageMk]
    congr 1

omit [NeZero i] [TopologicalSpace (Acoef i)] [DiscreteTopology (Acoef i)]
  [StageIsoA (StageRing i) i] in
theorem stageRz_comm : SMulCommClass (StageRing i) ℤ_[2] (Rz i) :=
  ⟨fun a c b => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] stageRz_tower stageRz_comm

/-- **The stage map on the local condition at `v ∣ 2N`**:
`μ_v : Rz s ⊗_{ℤ₂} U^T_v → Rz s ⊗_{A_s} U^s_v`, `b ⊗ u ↦ b ⊗ κ_v ∘ u`, from the base change of the
`2`-adic Kummer condition of `W = E^{(h)}` to the fibre at `t = 0` of the stage Kummer condition
(`kummerAt` of the local twist along `ι_v`; the target is `GCx.baseChange (fib0 s)` of its
`U`-complex). Definition. -/
def muV :
    GHom (bcCx (Rz i) (tateKummerCondition (twistK E h) hFullW v.1))
      (bcCx (Rz i) (kummerConditionIn (StageRing i)
        (kummerIotaS (Set.Subset.refl S₀) E i sh hs hs0 (alphaStage i sh hs hs0 π ψ) hFull v)
        (kummerIotaS_smul (Set.Subset.refl S₀) E i sh hs hs0 _ hFull v hv))) :=
  condBC (B := Rz i) (kapV E i sh hs hs0 hFull π ψ hFullW v)
    (kapV_continuous E i sh hs hs0 hFull π ψ hFullW v)
    (kapV_smul E i sh hs hs0 hFull π ψ hFullW v) (kapV_gal E i sh hs hs0 hFull π ψ hFullW v hv)
    (tateKummerZ_cocycle (twistK E h) hFullW v.1)
    (kummerZ'_cocycle (StageRing i) _
      (kummerIotaS_smul (Set.Subset.refl S₀) E i sh hs hs0 _ hFull v hv))
    (kapV_mem E i sh hs hs0 hFull π ψ hFullW v hv)

/-- **Row R-K at one stage** (statement level; a hypothesis of its consumers): at a place `v` where
`α_s = χ_h` on `G_{K_v}` (`IsLocallyQuadAt`, supplied at `v ∣ 2N` by the triviality of `Ψ`
there), the stage map `μ_v` on the local Kummer conditions is an isomorphism on cohomology in every
degree (the order form with `e_v = 0`). Rated LEAF by a reader; red team TRUE with
`e_v = 0`. Definition (row). -/
def KummerFibreRowAt : Prop :=
  GHomBound (muV E i sh hs hs0 hFull π ψ hFullW v hv) 1

end Row

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
