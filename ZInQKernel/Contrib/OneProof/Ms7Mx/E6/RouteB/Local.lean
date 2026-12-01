import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.H3Dual
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.RouteB.Cone

/-!
# Route B, step 2: the local reduction for the stage complex

At a positive stage `s = s' + 1` the old local conditions of the stage complex are the Kummer
conditions at the places of `P.Pk` (cocycle conditions: no terms in degrees `≥ 2`) and the full
conditions elsewhere (the identity of the local complex).

* `riConds_place` (PROVED): this dichotomy in degrees `2` and `3`;
* `GlobalH3At P s'` (definition; derived from `MilneGlobalDimensionTwo` in `Global.lean`): every
  global `3`-cocycle is a coboundary;
* `GlobalSolveAt P s'` (definition; derived from the Poitou–Tate row in a later step): every
  family of local `2`-cocycles at the places of `P.Pk`, multiplied by `t`, is the restriction of a
  global `2`-cocycle up to local coboundaries;
* **`stageH3KilledT_riCx_of_solve`** (PROVED): `t` kills `H³` of the stage complex from these two.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E6

open NumberField IsDedekindDomain
open ZInQ.Manuscript.MsEq35 ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Contrib.OneProof.Ms3Eq35 (tS)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped PowerSeries.WithPiTopology Classical

section Cocycle

variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type} [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M] [ContinuousSMul G M]

/-- A cocycle condition has no term in degree `2`. Kind: PROVED. -/
theorem cocycleCondition_X_two_subsingleton (Z : Submodule R (contCochain R G M 1))
    (hZ : ∀ z ∈ Z, contD R G M 1 z = 0) : Subsingleton ((cocycleCondition Z hZ).X 2) := by
  change Subsingleton ↥(⊥ : Submodule R (contCochain R G M 2))
  infer_instance

/-- A cocycle condition has no term in degree `3`. Kind: PROVED. -/
theorem cocycleCondition_X_three_subsingleton (Z : Submodule R (contCochain R G M 1))
    (hZ : ∀ z ∈ Z, contD R G M 1 z = 0) : Subsingleton ((cocycleCondition Z hZ).X 3) := by
  change Subsingleton ↥(⊥ : Submodule R (contCochain R G M 3))
  infer_instance

end Cocycle

section Steps

variable {R : Type} [CommRing R]

/-- The full-place step: through an injective `ι³`, `d b = t u` follows from `ι² b = y` and
`d y = t ι³ u`. Kind: PROVED. -/
theorem fullPlace_step {U L : GCx R} (ι : GHom U L) (hinj : Function.Injective (ι.f 3 3 rfl))
    (t : R) (b : U.X 2) (u : U.X 3) (y : L.X 2) (hb : ι.f 2 2 rfl b = y)
    (hy : L.d 2 3 rfl y = t • ι.f 3 3 rfl u) : U.d 2 3 rfl b = t • u := by
  apply hinj
  rw [ι.comm 2 3 2 3 rfl rfl rfl rfl b, hb, hy, map_smul]

/-- `d (r − d c − t l) = t ι u` when `d r = 0` and `ι u + d l = 0`. Kind: PROVED. -/
theorem fullPlace_dy {U L : GCx R} (ι : GHom U L) (t : R) (u : U.X 3) (r l : L.X 2)
    (c : L.X 1) (hr : L.d 2 3 rfl r = 0) (hl : ι.f 3 3 rfl u + L.d 2 3 rfl l = 0) :
    L.d 2 3 rfl (r - L.d 1 2 rfl c - t • l) = t • ι.f 3 3 rfl u := by
  rw [map_sub, map_sub, map_smul, hr, L.d_d 1 2 3 rfl rfl c, sub_zero, zero_sub,
    eq_neg_of_add_eq_zero_right hl, smul_neg, neg_neg]

end Steps

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h k : ℤ} (P : RIPresentation ℓ h k)

/-- **The old local conditions at a positive stage, in degrees `2` and `3`**: Kummer places have
no terms there, full places map bijectively. Kind: PROVED. -/
theorem riConds_place (s' : ℕ) (v : Places P.K (P.S₀ (s' + 1))) :
    (v.1 ∈ P.Pk → Subsingleton (((riConds P (s' + 1) (s' + 1)).U v).X 2) ∧
      Subsingleton (((riConds P (s' + 1) (s' + 1)).U v).X 3)) ∧
    (v.1 ∉ P.Pk → Function.Surjective (((riConds P (s' + 1) (s' + 1)).i v).f 2 2 rfl) ∧
      Function.Injective (((riConds P (s' + 1) (s' + 1)).i v).f 3 3 rfl)) := by
  let _ := acoefTop (s' + 1)
  have _ := acoefTop_discrete (s' + 1)
  let _ := stageIsoA (s' + 1)
  change (v.1 ∈ P.Pk → Subsingleton ((condK _ _ _ _ _ _ _ _ _ _ _ _ v).U.X 2) ∧
      Subsingleton ((condK _ _ _ _ _ _ _ _ _ _ _ _ v).U.X 3)) ∧
    (v.1 ∉ P.Pk → Function.Surjective ((condK _ _ _ _ _ _ _ _ _ _ _ _ v).i.f 2 2 rfl) ∧
      Function.Injective ((condK _ _ _ _ _ _ _ _ _ _ _ _ v).i.f 3 3 rfl))
  unfold condK
  refine condAt_dite _ _ (fun c => (v.1 ∈ P.Pk → Subsingleton (c.U.X 2) ∧
      Subsingleton (c.U.X 3)) ∧ (v.1 ∉ P.Pk → Function.Surjective (c.i.f 2 2 rfl) ∧
      Function.Injective (c.i.f 3 3 rfl))) ?_ ?_
  · intro hp
    exact ⟨fun _ => ⟨cocycleCondition_X_two_subsingleton _ _,
      cocycleCondition_X_three_subsingleton _ _⟩, fun hn => absurd hp hn⟩
  · intro hp
    exact ⟨fun hn => absurd hn hp, fun _ => ⟨Function.surjective_id, Function.injective_id⟩⟩

/-- The local complex of the stage coefficient module at a place of `S₀ (s' + 1)`. -/
abbrev stLoc (s' : ℕ) (w : Places P.K (P.S₀ (s' + 1))) : GCx (StageRing (s' + 1)) :=
  localCx (StageRing (s' + 1)) (GKS P.K (P.S₀ (s' + 1))) (fun v => Gloc P.K v.1)
    (fun v => locMap P.K (P.S₀ (s' + 1)) v.1) (riM P (s' + 1) (s' + 1)) w

/-- The global complex of the stage coefficient module. -/
abbrev stGlob (s' : ℕ) : GCx (StageRing (s' + 1)) :=
  globalCx (StageRing (s' + 1)) (GKS P.K (P.S₀ (s' + 1))) (riM P (s' + 1) (s' + 1))

/-- **The global solvability of `t`-multiples of local `2`-cocycles at the Kummer places**: for
local `2`-cochains `l` that are cocycles at the places of `P.Pk`, there are a global `2`-cocycle
`a` and local `1`-cochains `c` with `res_w a − d c_w = t l_w` at those places. Kind: definition
(derived from the Poitou–Tate row and the pairing in a later step). -/
def GlobalSolveAt (s' : ℕ) : Prop :=
  ∀ l : ∀ w : Places P.K (P.S₀ (s' + 1)), (stLoc P s' w).X 2,
    (∀ w, w.1 ∈ P.Pk → (stLoc P s' w).d 2 3 rfl (l w) = 0) →
    ∃ (a : (stGlob P s').X 2) (c : ∀ w, (stLoc P s' w).X 1), (stGlob P s').d 2 3 rfl a = 0 ∧
      ∀ w, w.1 ∈ P.Pk → (natHom (resCochains (k := StageRing (s' + 1))
        (locMap P.K (P.S₀ (s' + 1)) w.1))).f 2 2 rfl a - (stLoc P s' w).d 1 2 rfl (c w) =
          tS (s' + 1) • l w

/-- **Global third cohomology vanishes** for the stage coefficient module (every global
`3`-cocycle is a coboundary). Kind: definition (derived from `MilneGlobalDimensionTwo` in
`Global.lean`). -/
def GlobalH3At (s' : ℕ) : Prop :=
  ∀ g : (stGlob P s').X 3, (stGlob P s').d 3 4 rfl g = 0 → ∃ g', (stGlob P s').d 2 3 rfl g' = g

/-- The Selmer data of the stage complex. -/
abbrev stD (s' : ℕ) : SelData (StageRing (s' + 1)) :=
  suppDataS P.K (P.S₀ (s' + 1)) (P.S₀ (s' + 1)) (StageRing (s' + 1)) (riM P (s' + 1) (s' + 1))
    (riConds P (s' + 1) (s' + 1)) (noPlace P (s' + 1)) (fun j => j.1.elim) (fun j => j.1.elim) ∅

omit [(Ecurve ℓ).IsElliptic] in
/-- The stage complex is the Selmer cone of `stD`. Kind: PROVED. -/
theorem riCx_eq_selCx (s' : ℕ) [(Ecurve ℓ).IsElliptic] : riCx P (s' + 1) = selCx (stD P s') :=
  rfl

/-- **`t` kills `H³` of the stage complex at a positive stage**, from the global vanishing and
the global solvability. Kind: PROVED. -/
theorem stageH3KilledT_riCx_of_solve (s' : ℕ) (hG : GlobalH3At P s')
    (hS : GlobalSolveAt P s') :
    ZInQ.Contrib.OneProof.Ms3Eq35.StageH3KilledT (riCx P (s' + 1)) := by
  rw [riCx_eq_selCx]
  intro x hx
  refine selCone_killed (stD P s') (tS (s' + 1)) hG ?_ x hx
  intro u l hu hrel
  have hcomp : ∀ v, (((stD P s').ι.f 3 3 rfl u) v) + (((stD P s').L.d 2 3 rfl l) v) = 0 :=
    fun v => congrArg (fun f => f v) hrel
  let Δ := riConds P (s' + 1) (s' + 1)
  let lw : ∀ w, (stLoc P s' w).X 2 := fun w => l (.inl w)
  let uw : ∀ w, (Δ.U w).X 3 := fun w => u (.inl w)
  have hc' : ∀ w, (Δ.i w).f 3 3 rfl (uw w) + (stLoc P s' w).d 2 3 rfl (lw w) = 0 :=
    fun w => hcomp (.inl w)
  have hu0 : ∀ w, w.1 ∈ P.Pk → uw w = 0 := fun w hw =>
    have := ((riConds_place P s' w).1 hw).2
    Subsingleton.elim _ _
  have hK : ∀ w, w.1 ∈ P.Pk → (stLoc P s' w).d 2 3 rfl (lw w) = 0 := fun w hw => by
    have e := hc' w
    rw [hu0 w hw, LinearMap.map_zero, zero_add] at e
    exact e
  obtain ⟨a, c, ha, hac⟩ := hS lw hK
  let ra : ∀ w, (stLoc P s' w).X 2 := fun w =>
    (natHom (resCochains (k := StageRing (s' + 1)) (locMap P.K (P.S₀ (s' + 1)) w.1))).f 2 2 rfl a
  let bw : ∀ w, (Δ.U w).X 2 := fun w =>
    if hw : w.1 ∈ P.Pk then 0 else
      Classical.choose (((riConds_place P s' w).2 hw).1
        (ra w - (stLoc P s' w).d 1 2 rfl (c w) - tS (s' + 1) • lw w))
  have hbw : ∀ w, w.1 ∉ P.Pk → (Δ.i w).f 2 2 rfl (bw w) =
      ra w - (stLoc P s' w).d 1 2 rfl (c w) - tS (s' + 1) • lw w :=
    fun w hw => by
      simp only [bw, hw]
      exact Classical.choose_spec (((riConds_place P s' w).2 hw).1 _)
  have hra : ∀ w, (stLoc P s' w).d 2 3 rfl (ra w) = 0 := fun w => by
    have e := (natHom (resCochains (k := StageRing (s' + 1))
      (locMap P.K (P.S₀ (s' + 1)) w.1))).comm 2 3 2 3 rfl rfl rfl rfl a
    rw [ha, LinearMap.map_zero] at e
    exact e.symm
  refine ⟨a, fun v => match v with | .inl w => bw w | .inr j => j.1.elim,
    fun v => match v with | .inl w => c w | .inr j => j.1.elim, ha, ?_, ?_⟩
  · funext v
    match v with
    | .inr j => exact j.1.elim
    | .inl w =>
      show (Δ.U w).d 2 3 rfl (bw w) = tS (s' + 1) • uw w
      by_cases hw : w.1 ∈ P.Pk
      · have := ((riConds_place P s' w).1 hw).2
        exact Subsingleton.elim _ _
      · exact fullPlace_step (Δ.i w) ((riConds_place P s' w).2 hw).2 (tS (s' + 1)) (bw w) (uw w)
          _ (hbw w hw)
          (fullPlace_dy (Δ.i w) (tS (s' + 1)) (uw w) (ra w) (lw w) (c w) (hra w) (hc' w))
  · funext v
    match v with
    | .inr j => exact j.1.elim
    | .inl w =>
      have key : ra w - (Δ.i w).f 2 2 rfl (bw w) - (stLoc P s' w).d 1 2 rfl (c w) =
          tS (s' + 1) • lw w := by
        by_cases hw : w.1 ∈ P.Pk
        · have hb0 : bw w = 0 := dite_eq_left_iff.mpr (fun h => absurd hw h)
          rw [hb0, LinearMap.map_zero, sub_zero]
          exact hac w hw
        · rw [hbw w hw]
          abel
      exact key

end ZInQ.Contrib.OneProof.Ms7Mx.E6
