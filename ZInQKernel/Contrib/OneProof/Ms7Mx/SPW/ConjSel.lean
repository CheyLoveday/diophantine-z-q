import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ConjKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.StartPinF
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.UniformClass

/-!
# A3, part 3: the conjugation transport `C_∅ → τ^*C_∅` at every stage, and the tie C3

Manuscript `diophantine_zq.tex`: the conjugate datum `τ^*C_∅ = C_∅(M(α⁻¹))` with the conditions
transported from the conjugate places (tex 2794–2813, 3808–3810), the conjugate classes `c(z)` of the
τ-conjugate Heegner points (tex 3843–3848, 3941–3943, 3966).

At a no-chain presentation `N` and a stage `s`, with the actual complex conjugation `N.Cc s`:

* `selTransport` (definition): for local conditions `Δ₁` on `M(α)` and `Δ₂` on `M(α⁻¹)` over the
  places of `S`, and maps of the conditions `U_{κ⁻¹ w} → U_w` over the local transports, the map of
  Selmer complexes `C(Δ₁) → C(Δ₂)`: the map of Selmer data `(c^* f, φ_U, f_w)` into the data with
  restrictions twisted by the inner defects, then main's `Q2.trSelHtpy` for the conjugation homotopy
  `Q2.trConjHomotopy` place by place;
* `placesTwoN_conj` (PROVED): the places above `2N` are `κ`-stable;
* `alphaF_conj` (PROVED): `α_s ∘ c = α_s^{-1}` (from `xiConj`, `Wiring.alphaStage_conj`);
* `condMapE` (definition): the maps of conditions `U_v → U_{κ v}` (Kummer above `2N`, by
  `conj_kummer_mem`; full elsewhere; relaxed at the zero stage);
* **`tauSel N s : GHom (selCx (selE N s)) (selCx (selT N s))`** (definition): SV1's τ slot;
* **`cS`** (definition): the conjugate classes `τ_s(z_s)` of the classes `zL` of G-E;
  **`cS_closed`** (PROVED); **`c3Tie_cS`** (PROVED, `rfl`): `C3Tie` for the start pin with
  `c := cS`; `cS_closed_one` (PROVED): the non-vacuity probe at the stage `s = 1`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Limits (stageEquiv)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GHom GCx SelData selT selCx)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (selCxMap)
open ZInQ.Contrib.OneProof.Ms7Mx.Q2

/-! ### Composition of graded chain maps -/

section Comp

variable {R : Type} [CommRing R]

/-- The composite of two relation-indexed chain maps. Kind: definition. -/
def ghomComp {A B C : GCx R} (g : GHom B C) (f : GHom A B) : GHom A C where
  f i j h := (g.f j j rfl).comp (f.f i j h)
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    rw [LinearMap.comp_apply, LinearMap.comp_apply, f.comm i i₁ i i₁ rfl h₁ h₂ rfl x,
      g.comm i i₁ i i₁ rfl h₂ h₂ rfl]

theorem ghomComp_f {A B C : GCx R} (g : GHom B C) (f : GHom A B) (i : ℤ) (x : A.X i) :
    (ghomComp g f).f i i rfl x = g.f i i rfl (f.f i i rfl x) := rfl

end Comp

/-! ### The transport of Selmer complexes over the places of `S` -/

section Transport

open scoped Classical

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (C : ActualConj K S) (W : WeierstrassCurve K) [W.IsElliptic] (hW : W.map (C.κ : K →+* K) = W)
  (i : ℕ) (α : GKS K S →* (Acoef i)ˣ) [IsOpenKer α] (hα : ∀ σ, α (C.conj σ) = (α σ)⁻¹)
  (place : Empty × Bool → Places K S)

attribute [local instance] acoefTop acoefTop_discrete

local instance mcoefStageS (α : GKS K S →* (Acoef i)ˣ) :
    Module (StageRing i) (Mcoef K S W i α) :=
  stageCompModule i α _

local instance mcoefStageCommS (α : GKS K S →* (Acoef i)ˣ) :
    SMulCommClass (GKS K S) (StageRing i) (Mcoef K S W i α) :=
  stageComp_smulCommClass i α _

local instance mcoefStageContS (α : GKS K S →* (Acoef i)ˣ) :
    ContinuousConstSMul (StageRing i) (MinS (Set.Subset.refl S) W i α) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

local instance charInvOpenS : IsOpenKer (charInv α) := isOpenKer_charInv _

/-- The reindexing of the places: `w ↦ κ⁻¹(w)` (no chain index). Kind: definition. -/
def placeRe : Places K S ⊕ (Empty × Bool) → Places K S ⊕ (Empty × Bool) :=
  Sum.map (trPlEquiv C.κ (conjRel C)) id

/-- The local transport at the place `w`, from `κ⁻¹(w)`. Kind: definition. -/
abbrev locAtW (w : Places K S) :=
  natHom (conjLoc C W hW i α hα (trPlEquiv_spec C.κ (conjRel C) w))

variable
  (Δ₁ : LocalConditions (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
    (MinS (Set.Subset.refl S) W i α))
  (Δ₂ : LocalConditions (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
    (MinS (Set.Subset.refl S) W i (charInv α)))
  (φU : ∀ w : Places K S, GHom (Δ₁.U (.inl (trPlEquiv C.κ (conjRel C) w))) (Δ₂.U (.inl w)))
  (hφU : ∀ (w : Places K S) (n : ℤ) (x : (Δ₁.U (.inl (trPlEquiv C.κ (conjRel C) w))).X n),
    (Δ₂.i (.inl w)).f n n rfl ((φU w).f n n rfl x) =
      (locAtW C W hW i α hα w).f n n rfl ((Δ₁.i (.inl (trPlEquiv C.κ (conjRel C) w))).f n n rfl x))

/-- The restrictions of the target data twisted by the inner defects. Kind: definition. -/
def resTw : GHom (selData (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
      (MinS (Set.Subset.refl S) W i (charInv α)) Δ₂).G
    (selData (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
      (MinS (Set.Subset.refl S) W i (charInv α)) Δ₂).L :=
  piLift fun w => match w with
    | .inl w => natHom (trConjMap (StageRing i) (MinS (Set.Subset.refl S) W i (charInv α))
        (trLocS C.κ (trPlEquiv_spec C.κ (conjRel C) w) C.τ C.hτ S) ≫
          resCochains (k := StageRing i) (locMap K S w.1))
    | .inr j => j.1.elim

/-- **The map of Selmer data** `(c^* f, φ_U, f_w)` into the data with twisted restrictions.
Kind: definition. -/
def selMapTw : GHom
    (selCx (selData (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
      (MinS (Set.Subset.refl S) W i α) Δ₁))
    (selCx (trWithRes (selData (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
      (MinS (Set.Subset.refl S) W i (charInv α)) Δ₂) (resTw C W i α place Δ₂))) :=
  selCxMap (natHom (conjGlob C W hW i α hα))
    (trPiRe (placeRe C) fun w => match w with
      | .inl w => φU w
      | .inr j => j.1.elim)
    (trPiRe (placeRe C) fun w => match w with
      | .inl w => locAtW C W hW i α hα w
      | .inr j => j.1.elim)
    (fun n j h a => by
      subst h
      funext w
      rcases w with w | j
      · exact trNatSq (conjResSquare C W hW i α hα (trPlEquiv_spec C.κ (conjRel C) w)) n a
      · exact j.1.elim)
    (fun n j h u => by
      subst h
      funext w
      rcases w with w | j
      · exact (hφU w n (u (.inl (trPlEquiv C.κ (conjRel C) w)))).symm
      · exact j.1.elim)

/-- The homotopy `h = res ∘ H` between the twisted and the untwisted restrictions, place by place
(as `Q2.trHrel`). Kind: definition. -/
def hRelTw : ∀ n j : ℤ, j + 1 = n →
    (selData (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
      (MinS (Set.Subset.refl S) W i (charInv α)) Δ₂).G.X n →ₗ[StageRing i]
    (selData (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
      (MinS (Set.Subset.refl S) W i (charInv α)) Δ₂).L.X j := fun n j h => by
  subst h
  exact LinearMap.pi fun w => match w with
    | .inl w => trHz (resCochains (k := StageRing i) (locMap K S w.1))
        (trConjHtpy (StageRing i) (MinS (Set.Subset.refl S) W i (charInv α))
          (trLocS C.κ (trPlEquiv_spec C.κ (conjRel C) w) C.τ C.hτ S)) j
    | .inr j' => j'.1.elim

omit [W.IsElliptic] in
/-- The twisted restrictions are homotopic to the restrictions (as `Q2.trHres`). PROVED. -/
theorem hResTw (n j l n' : ℤ) (hij : n = j) (hl : l + 1 = n) (hi' : n + 1 = n')
    (x : (selData (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
      (MinS (Set.Subset.refl S) W i (charInv α)) Δ₂).G.X n) :
    (resTw C W i α place Δ₂).f n j hij x =
      (selData (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
          (MinS (Set.Subset.refl S) W i (charInv α)) Δ₂).res.f n j hij x +
        hRelTw C W i α place Δ₂ n' j (by omega)
          ((selData (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
            (MinS (Set.Subset.refl S) W i (charInv α)) Δ₂).G.d n n' hi' x) +
        (selData (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
          (MinS (Set.Subset.refl S) W i (charInv α)) Δ₂).L.d l j (by omega)
          (hRelTw C W i α place Δ₂ n l hl x) := by
  subst hij hi' hl
  funext w
  rcases w with w | j'
  · exact trHz_spec
      (trConjHtpy_comm (k := StageRing i) (M := MinS (Set.Subset.refl S) W i (charInv α))
        (trLocS C.κ (trPlEquiv_spec C.κ (conjRel C) w) C.τ C.hτ S))
      (trConjHtpy_comm_zero (k := StageRing i) (M := MinS (Set.Subset.refl S) W i (charInv α))
        (trLocS C.κ (trPlEquiv_spec C.κ (conjRel C) w) C.τ C.hτ S)) l x
  · exact j'.1.elim

/-- **The conjugation transport of Selmer complexes** `C(Δ₁) → C(Δ₂)`: the map of Selmer data
into the twisted data, then the isomorphism of homotopic restrictions. Kind: definition. -/
def selTransport : GHom
    (selCx (selData (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
      (MinS (Set.Subset.refl S) W i α) Δ₁))
    (selCx (selData (StageRing i) (GKS K S) (presGv K S S place) (presLoc K S S place)
      (MinS (Set.Subset.refl S) W i (charInv α)) Δ₂)) :=
  ghomComp (trSelHtpy _ (resTw C W i α place Δ₂) (hRelTw C W i α place Δ₂)
      (hResTw C W i α place Δ₂))
    (selMapTw C W hW i α hα place Δ₁ Δ₂ φU hφU)

end Transport

/-! ### At the no-chain presentation -/

section Stage

open scoped Classical
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms7E9
open ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage stageCondsK condK)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.SPF

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
/-- `E/ℚ` is fixed by the conjugation. PROVED. -/
theorem hWE (s : ℕ) :
    ((Ecurve ℓ).baseChange C.K).map ((N.Cc s).κ : C.K →+* C.K) = (Ecurve ℓ).baseChange C.K := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact congrArg (Ecurve ℓ).map (RingHom.ext_rat _ _)

omit [(Ecurve ℓ).IsElliptic] in
/-- The twisting parameter `h_x ∈ ℤ` is fixed by the conjugation. PROVED. -/
theorem hκhE (s : ℕ) : (N.Cc s).κ (F.h x : C.K) = F.h x := map_intCast _ _

omit [(Ecurve ℓ).IsElliptic] in
/-- **`α_s ∘ c = α_s⁻¹`** (tex 2786–2795, from `xiConj`). PROVED. -/
theorem alphaF_conj (s s' : ℕ) (σ : GKS C.K (N.S₀ s)) :
    N.alphaF s s' ((N.Cc s).conj σ) = (N.alphaF s s' σ)⁻¹ :=
  ZInQ.Manuscript.RC.Wiring.alphaStage_conj (N.Cc s) (N.sh s) (N.hs s) (N.hs0 s) (hκhE N s)
    (N.ξ s) s' (N.ψf s s') (fun σ => by
      change N.ψf s s' (N.ξ s ((N.Cc s).conj σ)) = (N.ψf s s' (N.ξ s σ))⁻¹
      rw [show N.ξ s ((N.Cc s).conj σ) = (N.ξ s σ)⁻¹ from N.xiConj s σ, map_inv]) σ

omit [(Ecurve ℓ).IsElliptic] in
/-- **The places above `2N` are `κ`-stable.** PROVED (the level enters by name only). -/
theorem placesTwoN_conj (κ : C.K ≃+* C.K) (v : HeightOneSpectrum (𝓞 C.K)) :
    trPlace κ v ∈ placesTwoN C.K ℓ ↔ v ∈ placesTwoN C.K ℓ := by
  simp only [placesTwoN, Set.mem_ofPred_eq]
  rw [← trPlace_mem_iff κ v, map_natCast]

attribute [local instance] acoefTop acoefTop_discrete

/-- Transport of a condition map along an equality of target conditions. Kind: definition. -/
def castCond {s' : ℕ} {w : Places C.K (N.S₀ (s' + 1))} {X : GCx (StageRing (s' + 1))}
    {c c' : CondAt C.K (N.S₀ (s' + 1)) (StageRing (s' + 1)) (famMD N (s' + 1) (s' + 1)) w}
    (h : c = c')
    (ψ : ∀ n : ℤ, X.X n →
      (locAt C.K (N.S₀ (s' + 1)) (StageRing (s' + 1)) (famMD N (s' + 1) (s' + 1)) w).X n)
    (g : {g : GHom X c.U // ∀ (n : ℤ) (y : X.X n), c.i.f n n rfl (g.f n n rfl y) = ψ n y}) :
    {g : GHom X c'.U // ∀ (n : ℤ) (y : X.X n), c'.i.f n n rfl (g.f n n rfl y) = ψ n y} :=
  h ▸ g

/-- Transport of a condition map along an equality of source conditions. Kind: definition. -/
def castSrc {s' : ℕ} {v w : Places C.K (N.S₀ (s' + 1))} {T : GCx (StageRing (s' + 1))}
    {c c' : CondAt C.K (N.S₀ (s' + 1)) (StageRing (s' + 1)) (famM0 N (s' + 1) (s' + 1)) v}
    (h : c = c')
    (ιT : ∀ n : ℤ, T.X n →
      (locAt C.K (N.S₀ (s' + 1)) (StageRing (s' + 1)) (famMD N (s' + 1) (s' + 1)) w).X n)
    (φ : GHom (locAt C.K (N.S₀ (s' + 1)) (StageRing (s' + 1)) (famM0 N (s' + 1) (s' + 1)) v)
      (locAt C.K (N.S₀ (s' + 1)) (StageRing (s' + 1)) (famMD N (s' + 1) (s' + 1)) w))
    (g : {g : GHom c.U T // ∀ (n : ℤ) (y : c.U.X n),
      ιT n (g.f n n rfl y) = φ.f n n rfl (c.i.f n n rfl y)}) :
    {g : GHom c'.U T // ∀ (n : ℤ) (y : c'.U.X n),
      ιT n (g.f n n rfl y) = φ.f n n rfl (c'.i.f n n rfl y)} :=
  h ▸ g

/-- **The maps of the conditions at a positive stage** `U_{κ⁻¹ w} → U_w`: the Kummer conditions
above `2N` by `conj_kummer_mem` (`conjCondMap`), the full conditions at the other places, with the
inclusions commuting on the nose. Kind: definition. -/
def condMapE (s' : ℕ) (w : Places C.K (N.S₀ (s' + 1))) :
    {g : GHom ((famConds0 N (s' + 1) (s' + 1)).U
          (trPlEquiv (N.Cc (s' + 1)).κ (conjRel (N.Cc (s' + 1))) w))
        ((famCondsT N (s' + 1) (s' + 1)).U w) //
      ∀ (n : ℤ) (y : ((famConds0 N (s' + 1) (s' + 1)).U
          (trPlEquiv (N.Cc (s' + 1)).κ (conjRel (N.Cc (s' + 1))) w)).X n),
        ((famCondsT N (s' + 1) (s' + 1)).i w).f n n rfl (g.f n n rfl y) =
          (locAtW (N.Cc (s' + 1)) ((Ecurve ℓ).baseChange C.K) (hWE N (s' + 1)) (s' + 1)
              (N.alphaF (s' + 1) (s' + 1)) (alphaF_conj N (s' + 1) (s' + 1)) w).f n n rfl
            (((famConds0 N (s' + 1) (s' + 1)).i
              (trPlEquiv (N.Cc (s' + 1)).κ (conjRel (N.Cc (s' + 1))) w)).f n n rfl y)} := by
  haveI : NeZero (s' + 1) := ⟨Nat.succ_ne_zero s'⟩
  have hwv := trPlEquiv_spec (N.Cc (s' + 1)).κ (conjRel (N.Cc (s' + 1))) w
  dsimp only [famConds0, stageCondsK, condK, famCondsT, ofCondAt, condT]
  split_ifs with hv
  · have hw' : w.1 ∈ placesTwoN C.K ℓ := hwv ▸ (placesTwoN_conj _ _).2 hv
    haveI := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
      (ne_zero_of_sqrt (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1)))
      (trPlEquiv (N.Cc (s' + 1)).κ (conjRel (N.Cc (s' + 1))) w).1
    haveI := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
      (ne_zero_of_sqrt (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1))) w.1
    have hlv := ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (s' + 1) (N.sh (s' + 1))
      (N.hs (s' + 1)) (N.hs0 (s' + 1)) (N.ξ (s' + 1)) (N.ψf (s' + 1) (s' + 1))
      (N.hΨ (s' + 1) (s' + 1)) _ hv
    have hlw := isLocallyQuadAt_charInv
      (ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (s' + 1) (N.sh (s' + 1))
        (N.hs (s' + 1)) (N.hs0 (s' + 1)) (N.ξ (s' + 1)) (N.ψf (s' + 1) (s' + 1))
        (N.hΨ (s' + 1) (s' + 1)) _ hw')
    exact castSrc N (dite_eq_left hv).symm _ _ <| castCond N
      (show (condPair N (s' + 1) s' w).cT = condKD N (s' + 1) s' w hw' from
        congrArg CondPair.cT (dite_eq_left hw')).symm _
      ⟨conjCondMap (N.Cc (s' + 1)) ((Ecurve ℓ).baseChange C.K) (hWE N (s' + 1))
        (hκhE N (s' + 1)) (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1)) (s' + 1)
        (N.alphaF (s' + 1) (s' + 1)) (alphaF_conj N (s' + 1) (s' + 1))
        (HasFullTwoTorsion.full (s' + 1)) hwv hlw hlv,
      conjCondMap_ι (N.Cc (s' + 1)) ((Ecurve ℓ).baseChange C.K) (hWE N (s' + 1))
        (hκhE N (s' + 1)) (N.sh (s' + 1)) (N.hs (s' + 1)) (N.hs0 (s' + 1)) (s' + 1)
        (N.alphaF (s' + 1) (s' + 1)) (alphaF_conj N (s' + 1) (s' + 1))
        (HasFullTwoTorsion.full (s' + 1)) hwv hlw hlv⟩
  · have hw' : w.1 ∉ placesTwoN C.K ℓ := fun h => hv ((placesTwoN_conj _ _).1 (hwv ▸ h))
    exact castSrc N (dite_eq_right hv).symm _ _ <| castCond N (show (condPair N (s' + 1) s' w).cT =
        fullAt C.K (N.S₀ (s' + 1)) (StageRing (s' + 1)) (famMD N (s' + 1) (s' + 1)) w from
        congrArg CondPair.cT (dite_eq_right hw')).symm _
      ⟨locAtW (N.Cc (s' + 1)) ((Ecurve ℓ).baseChange C.K) (hWE N (s' + 1)) (s' + 1)
        (N.alphaF (s' + 1) (s' + 1)) (alphaF_conj N (s' + 1) (s' + 1)) w, fun _ _ => rfl⟩

/-- **The conjugation transport `τ_s : C_∅ → τ^*C_∅` at every stage** (tex 2794–2813,
3808–3810, 3843–3848): SV1's τ slot. Kind: definition. -/
def tauSel : ∀ s, GHom (selCx (selE N s)) (selCx (selT N s))
  | 0 => selTransport (N.Cc 0) ((Ecurve ℓ).baseChange C.K) (hWE N 0) 0 (N.alphaF 0 0)
      (alphaF_conj N 0 0) (placeE N 0) _ _
      (fun w => locAtW (N.Cc 0) ((Ecurve ℓ).baseChange C.K) (hWE N 0) 0 (N.alphaF 0 0)
        (alphaF_conj N 0 0) w)
      (fun _ _ _ => rfl)
  | s' + 1 => selTransport (N.Cc (s' + 1)) ((Ecurve ℓ).baseChange C.K) (hWE N (s' + 1)) (s' + 1)
      (N.alphaF (s' + 1) (s' + 1)) (alphaF_conj N (s' + 1) (s' + 1)) (placeE N (s' + 1)) _ _
      (fun w => (condMapE N s' w).1) (fun w => (condMapE N s' w).2)

end Stage

/-! ### The conjugate classes and the tie C3 -/

section Classes

open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms7E9
open ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs noChainPresOf)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (zL zL_closed StartPin0F)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  (I : NoChainInputs (D := D) (x := x) G) (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
  (hcomp : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
  (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (L : ℤ)

/-- **The conjugate classes** `c_s = τ_s(z_s)` of G-E's classes `z_s = L · z_act` (tex 3843–3848,
3864–3866). Kind: definition. -/
def cS (s : ℕ) : ↑((selCx (selT (noChainPresOf I) s)).X 1) :=
  (tauSel (noChainPresOf I) s).f 1 1 rfl (zL I cd hcomp hrk L s)

/-- **The conjugate classes are cocycles** (from `zL_closed` and the chain map). PROVED. -/
theorem cS_closed (s : ℕ) :
    (selCx (selT (noChainPresOf I) s)).d 1 2 rfl (cS I cd hcomp hrk L s) = 0 := by
  rw [cS, ← (tauSel (noChainPresOf I) s).comm 1 2 1 2 rfl rfl rfl rfl]
  exact (congrArg ((tauSel (noChainPresOf I) s).f 2 2 rfl) (zL_closed I cd hcomp hrk L s)).trans
    (map_zero _)

/-- **Non-vacuity probe (rule 7)**: the conjugate class at the stage `s = 1` is a cocycle. PROVED. -/
theorem cS_closed_one :
    (selCx (selT (noChainPresOf I) 1)).d 1 2 rfl (cS I cd hcomp hrk L 1) = 0 :=
  cS_closed I cd hcomp hrk L 1

/-- **C3 by `rfl`**: a start pin whose conjugate classes are `cS` satisfies `C3Tie` for the
transport `tauSel` and the classes `zL`. PROVED. -/
theorem c3Tie_cS (P : StartPin0F I) (hc : P.c = cS I cd hcomp hrk L) :
    P.C3Tie (tauSel (noChainPresOf I)) (zL I cd hcomp hrk L) := fun s => by
  rw [hc]
  rfl

/-- The same for the pin built with `c := cS` (definitionally). PROVED (`rfl`). -/
theorem c3Tie_mk (pin : SPF.StartPinLim (noChainPresOf I) ZInQ.Contrib.OneProof.GenuineSelmerW.famU
      ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat ZInQ.Contrib.OneProof.Ms7Mx.LimFun.OAt2
      (cS I cd hcomp hrk L)) :
    (⟨cS I cd hcomp hrk L, pin⟩ : StartPin0F I).C3Tie (tauSel (noChainPresOf I))
      (zL I cd hcomp hrk L) := fun _ => rfl

end Classes

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
