import ZInQKernel.Contrib.OneProof.Eq35Leaf.StatementCheck

/-!
**Theorem 5.3: the (3.5) leaf pinned to a ring-instance datum**

Proposition `ex:limits-uniform-lower-bound` (tex 4909–5202) at the ring instances `(h, k')` of
Proposition `ex:sec7-genus-lower` (tex 2418–2446).

**The restatement.** In `Eq35InputsGenuineABoundedR` and its variants, `u_prim` is a free
existential witness, the genuineness `IsGenuineTwoTermModel` is asked of an outer family that is
itself existential, and nothing ties the starting outer model of a companion pair to the instance
(so the leaf is conclusion-shaped, `StatementCheck.lean`). Here the leaf is stated over a
**ring-instance datum** `D : RingInstanceDatum W`: at every ring instance `r = (h, k')` a retained
instance model `D.X r` over `𝒪` (the integral two-term model, the actual retained class, the actual
paired functional and a complement; tex 4927–4940, 3864–3869, 3882–3892) whose matrix is a genuine
two-term model (`D.hgen`, of THAT matrix), and whose actual coordinate lies in `ι_𝒪 (Frac Λ)`.
Then:

* `u_prim` is **defined** from the datum: `D.uprim r` is the `ι_𝒪`-preimage of the actual
  coordinate `(D.X r).coord` (`RetainedInstanceModel.coord`; unique, `ι_𝒪` being a field
  embedding: `RingInstanceDatum.uprim_unique`);
* the regularity conjunct is `RegularityInputsILP ℓ h k' (D.uprim r)` (the faithful pin of the
  height-one leaf);
* the (4.6) conjunct is that of the leaf, at `D.uprim r`;
* for every `A`, the outer family's starting model at a companion pair `i` IS the datum's model
  at the ring instance of `i` (equality of sized models, `⟨T.nOf [], T.model i []⟩ = ⟨D.n r, D.X r⟩`).

`Eq35InputsPinnedWith W Reg` takes the regularity predicate as a parameter;
`Eq35InputsPinned W` is the instance `Reg = RegularityInputsILP ℓ`.

PROVED:
* `Eq35InputsPinned.toRP`: Pinned ⟹ `Eq35InputsGenuineABoundedRP W`, hence
  `eq35Target_of_inputsPinned` (Pinned ⟹ RP ⟹ `Eq35Target W`, through `eq35Target_of_inputsARP`)
  and `Eq35InputsPinned.toRL` (Pinned ⟹ the minimal form);
* `Eq35InputsPinnedWith.toR`: the pinned form with the regularity predicate of the current leaf
  (`RegularityInputsHPK`) implies the current leaf type `Eq35InputsGenuineABoundedR W`; and
  `Eq35InputsPinnedWith.mono` (a stronger regularity predicate gives a stronger pinned form), so
  the pinned form with both predicates (`RegularityInputsILP ∧ RegularityInputsHPK`) implies both
  `Eq35InputsPinned W` and the current leaf type (`Eq35InputsPinnedBoth.toPinned`,
  `Eq35InputsPinnedBoth.toR`);
* `eq35InputsPinnedWith_of_not_prepared`: degenerate satisfiability (no ring instances).

**Not proved.** `Eq35InputsPinned W ⟹ Eq35InputsGenuineABoundedR W` with the faithful-pin
regularity alone: the current leaf asks for `RegularityInputsHPK` (homology-level switching data
at every height-one prime), which the faithful pin gives only in its quadratic branch; no
implication `RegularityInputsILP ⟹ RegularityInputsHPK` is available. The pinned form with the
`HPK` predicate (or both predicates) does imply the current leaf type, as above.

**Scope.** The datum is still data: its identification with the actual arithmetic instance (the
actual minimal model, retained class and paired functional) is OPEN (ELLIOT + GLUE). What the pin
adds is that `u_prim`, the genuineness witness and the starting outer models are one and the same
datum, rather than three independent existentials.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Wiring.Eq35Leaf

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring
  Module CategoryTheory Filter
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.RC53Assist.OuterRealization (RetainedInstanceModel RetainedOuterModels
  RetainedOuterSwitchData IsGenuineTwoTermModel)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} (W : WData ℓ)

/-- **A ring instance** (tex 2418–2446): a known simple zero `h` of the prepared filter and a
rough companion `k'` of `h`. Kind: definition. -/
structure RingInstance : Type where
  h : ℤ
  k : ℤ
  prepared : W.prepared h
  simpleZero : AnalyticRank (Etw ℓ h) 1
  rough : W.IsRoughCompanion h k

variable {W}

/-- The ring instance of a companion pair. Kind: definition. -/
def _root_.ZInQ.Manuscript.RC.Wiring.CompanionPair.toRingInstance {A : ℕ} (i : CompanionPair W A) :
    RingInstance W :=
  ⟨i.h, i.k, i.prepared, i.simpleZero, i.rough⟩

variable (W)

/-- **A ring-instance genuine datum** (tex 4927–4940, 3864–3869, 3877–3892): at every ring
instance `r` a retained instance model `X r` over `𝒪` of size `n r` (integral two-term model,
actual retained class, actual paired functional, complement), whose matrix is a genuine two-term
model (`hgen`, of this matrix), and whose actual coordinate lies in `ι_𝒪 (Frac Λ)`.
Kind: definition. -/
structure RingInstanceDatum where
  n : RingInstance W → ℕ
  X : ∀ r, RetainedInstanceModel OO (FractionRing OO) (n r)
  hgen : ∀ r, IsGenuineTwoTermModel (X r).M
  hrange : ∀ r, (X r).coord ∈ Set.range iotaO

namespace RingInstanceDatum

variable {W} (D : RingInstanceDatum W)

/-- **`u_prim` defined from the datum**: the `ι_𝒪`-preimage of the actual coordinate
`(D.X r).coord` (tex 3877–3892). Kind: definition. -/
def uprim (r : RingInstance W) : FractionRing Lambda :=
  (D.hrange r).choose

/-- `ι_𝒪 u_prim` is the actual coordinate of the datum. Kind: PROVED. -/
theorem iotaO_uprim (r : RingInstance W) : iotaO (D.uprim r) = (D.X r).coord :=
  (D.hrange r).choose_spec

/-- `u_prim` is the only element of `Frac Λ` with `ι_𝒪 u = (D.X r).coord` (`ι_𝒪` is a field
embedding). Kind: PROVED. -/
theorem uprim_unique (r : RingInstance W) (u : FractionRing Lambda)
    (hu : iotaO u = (D.X r).coord) : u = D.uprim r :=
  iotaO.injective (hu.trans (D.iotaO_uprim r).symm)

open Classical in
/-- `u_prim` as a function of `(h, k')`: `D.uprim` at ring instances, `0` elsewhere.
Kind: definition. -/
def uprimFun (h k' : ℤ) : FractionRing Lambda :=
  if hr : W.prepared h ∧ AnalyticRank (Etw ℓ h) 1 ∧ W.IsRoughCompanion h k' then
    D.uprim ⟨h, k', hr.1, hr.2.1, hr.2.2⟩
  else 0

theorem uprimFun_eq {h k' : ℤ} (hp : W.prepared h) (hr : AnalyticRank (Etw ℓ h) 1)
    (hro : W.IsRoughCompanion h k') : D.uprimFun h k' = D.uprim ⟨h, k', hp, hr, hro⟩ := by
  unfold uprimFun
  split_ifs with hc
  · rfl
  · exact absurd ⟨hp, hr, hro⟩ hc

theorem uprimFun_companion {A : ℕ} (i : CompanionPair W A) :
    D.uprimFun i.h i.k = D.uprim i.toRingInstance :=
  D.uprimFun_eq i.prepared i.simpleZero i.rough

end RingInstanceDatum

/-- **The (3.5) leaf pinned to a ring-instance datum, with regularity predicate `Reg`** (tex
4909–5202 at the ring instances of tex 2418–2446): a datum `D`, `C₀`, the regularity `Reg h k'
(D.uprim r)` at every ring instance, (4.6) at `D.uprim r` (tex 3987–4047), and for every `A` a
retained outer family with sizes at most the cap of (5.1), genuine two-term models, whose starting
model at each companion pair is the datum's model at its ring instance, and the switch input for
every sequence of instances (tex 4927–4953, 4453–4460). Kind: definition. -/
def Eq35InputsPinnedWith (Reg : ℤ → ℤ → FractionRing Lambda → Prop) : Prop :=
  ∃ (D : RingInstanceDatum W) (C₀ : ℤ),
    (∀ r : RingInstance W, Reg r.h r.k (D.uprim r)) ∧
    (∀ r : RingInstance W, ∀ uh : LambdaHalf, lambdaHalfToFrac uh = D.uprim r →
        ∃ (t : ℕ → ℕ) (err : ℤ), (∀ p, t p ≤ 2) ∧ |err| ≤ C₀ ∧
          v2 (centralSpecialization uh) =
            ((2 * W.jrc r.h r.k - 4 * (omega r.h : ℤ) - sFun ℓ r.h - sFun ℓ (r.h * r.k) -
              ∑ p ∈ r.k.natAbs.primeFactors, (t p : ℤ) + err : ℤ) : WithTop ℤ)) ∧
    ∀ A : ℕ, ∃ (Pl : Type)
      (T : RetainedOuterModels OO (FractionRing OO) (CompanionPair W A) Pl),
      (∀ l, T.nOf l ≤ eq51Cap ℓ A l.length) ∧
      (∀ i l, IsGenuineTwoTermModel (T.model i l).M) ∧
      (∀ i : CompanionPair W A,
        (⟨T.nOf [], T.model i []⟩ : Σ n, RetainedInstanceModel OO (FractionRing OO) n) =
          ⟨D.n i.toRingInstance, D.X i.toRingInstance⟩) ∧
      ∀ inst : ℕ → CompanionPair W A,
        RetainedOuterSwitchData (Filter.hyperfilter ℕ) (2 : OO) T inst

/-- **The pinned (3.5) leaf** (regularity: the faithful pin `RegularityInputsILP`, tex
4976–5200). Kind: definition. -/
def Eq35InputsPinned : Prop :=
  Eq35InputsPinnedWith W fun h k u => RegularityInputsILP ℓ h k u

/-- **The pinned (3.5) leaf with both regularity predicates** (the faithful pin and the
homology-level predicate of the current leaf). Kind: definition. -/
def Eq35InputsPinnedBoth : Prop :=
  Eq35InputsPinnedWith W fun h k u => RegularityInputsILP ℓ h k u ∧ RegularityInputsHPK u

variable {W}

/-- A stronger regularity predicate gives a stronger pinned form. Kind: PROVED. -/
theorem Eq35InputsPinnedWith.mono {Reg Reg' : ℤ → ℤ → FractionRing Lambda → Prop}
    (hR : ∀ h k u, Reg h k u → Reg' h k u) (hin : Eq35InputsPinnedWith W Reg) :
    Eq35InputsPinnedWith W Reg' := by
  obtain ⟨D, C₀, hreg, h46, hout⟩ := hin
  exact ⟨D, C₀, fun r => hR _ _ _ (hreg r), h46, hout⟩

/-- The coordinate clause of the leaves from the pin. Kind: PROVED. -/
theorem coord_of_pin (D : RingInstanceDatum W) {A : ℕ} {Pl : Type}
    {T : RetainedOuterModels OO (FractionRing OO) (CompanionPair W A) Pl} (i : CompanionPair W A)
    (hpin : (⟨T.nOf [], T.model i []⟩ : Σ n, RetainedInstanceModel OO (FractionRing OO) n) =
      ⟨D.n i.toRingInstance, D.X i.toRingInstance⟩) :
    vO (T.model i []).coord = vO (iotaO (D.uprimFun i.h i.k)) := by
  have hc := congrArg
    (fun p : Σ n, RetainedInstanceModel OO (FractionRing OO) n => p.2.coord) hpin
  simp only at hc
  rw [hc, D.uprimFun_companion, D.iotaO_uprim]

/-- **The pinned form with regularity `Reg` gives the retained leaf shape with `Reg`**, at
`u_prim = D.uprimFun`: the general transfer behind `toRP` and `toR`. Kind: PROVED. -/
theorem Eq35InputsPinnedWith.toLeafShape {Reg : ℤ → ℤ → FractionRing Lambda → Prop}
    (hin : Eq35InputsPinnedWith W Reg) :
    ∃ (uprim : ℤ → ℤ → FractionRing Lambda) (C₀ : ℤ),
      (∀ h k' : ℤ, W.prepared h → AnalyticRank (Etw ℓ h) 1 → W.IsRoughCompanion h k' →
        Reg h k' (uprim h k')) ∧
      (∀ h k' : ℤ, W.prepared h → AnalyticRank (Etw ℓ h) 1 → W.IsRoughCompanion h k' →
        ∀ uh : LambdaHalf, lambdaHalfToFrac uh = uprim h k' →
          ∃ (t : ℕ → ℕ) (err : ℤ), (∀ p, t p ≤ 2) ∧ |err| ≤ C₀ ∧
            v2 (centralSpecialization uh) =
              ((2 * W.jrc h k' - 4 * (omega h : ℤ) - sFun ℓ h - sFun ℓ (h * k') -
                ∑ p ∈ k'.natAbs.primeFactors, (t p : ℤ) + err : ℤ) : WithTop ℤ)) ∧
      ∀ A : ℕ, ∃ (Pl : Type)
        (T : RetainedOuterModels OO (FractionRing OO) (CompanionPair W A) Pl),
        (∀ l, T.nOf l ≤ eq51Cap ℓ A l.length) ∧
        (∀ i l, IsGenuineTwoTermModel (T.model i l).M) ∧
        (∀ i : CompanionPair W A, vO (T.model i []).coord = vO (iotaO (uprim i.h i.k))) ∧
        ∀ inst : ℕ → CompanionPair W A,
          RetainedOuterSwitchData (Filter.hyperfilter ℕ) (2 : OO) T inst := by
  obtain ⟨D, C₀, hreg, h46, hout⟩ := hin
  refine ⟨D.uprimFun, C₀, ?_, ?_, ?_⟩
  · intro h k' hp hr hro
    rw [D.uprimFun_eq hp hr hro]
    exact hreg ⟨h, k', hp, hr, hro⟩
  · intro h k' hp hr hro uh huh
    rw [D.uprimFun_eq hp hr hro] at huh
    exact h46 ⟨h, k', hp, hr, hro⟩ uh huh
  · intro A
    obtain ⟨Pl, T, hcap, hgen, hpin, hsw⟩ := hout A
    exact ⟨Pl, T, hcap, hgen, fun i => coord_of_pin D i (hpin i), hsw⟩

/-- **Pinned ⟹ RP** (the faithful-pin regularity at `u_prim = D.uprimFun`; tex 4909–5202).
Kind: PROVED. -/
theorem Eq35InputsPinned.toRP (hin : Eq35InputsPinned W) : Eq35InputsGenuineABoundedRP W :=
  Eq35InputsPinnedWith.toLeafShape hin

/-- **Pinned ⟹ RP ⟹ (3.5)** (through `eq35Target_of_inputsARP`). Kind: PROVED (from the
inputs). -/
theorem eq35Target_of_inputsPinned (hin : Eq35InputsPinned W) : Eq35Target W :=
  eq35Target_of_inputsARP W hin.toRP

/-- **Pinned ⟹ the minimal form** (through `Eq35InputsGenuineABoundedRP.toRL`). Kind: PROVED. -/
theorem Eq35InputsPinned.toRL (hin : Eq35InputsPinned W) : Eq35InputsGenuineABoundedRL W :=
  Eq35InputsGenuineABoundedRP.toRL W hin.toRP

/-- **The pinned form with the regularity predicate of the current leaf gives the current leaf
type** `Eq35InputsGenuineABoundedR W`. Kind: PROVED. -/
theorem Eq35InputsPinnedWith.toR (hin : Eq35InputsPinnedWith W fun _ _ u => RegularityInputsHPK u) :
    Eq35InputsGenuineABoundedR W :=
  Eq35InputsPinnedWith.toLeafShape hin

/-- The pinned form with both predicates gives the pinned form. Kind: PROVED. -/
theorem Eq35InputsPinnedBoth.toPinned (hin : Eq35InputsPinnedBoth W) : Eq35InputsPinned W :=
  hin.mono fun _ _ _ h => h.1

/-- **The pinned form with both predicates gives the current leaf type**
`Eq35InputsGenuineABoundedR W`. Kind: PROVED. -/
theorem Eq35InputsPinnedBoth.toR (hin : Eq35InputsPinnedBoth W) : Eq35InputsGenuineABoundedR W :=
  (hin.mono fun _ _ _ h => h.2).toR

/-- **Degenerate satisfiability** (no ring instances): every pinned form holds. Kind: PROVED. -/
theorem eq35InputsPinnedWith_of_not_prepared (hW : ∀ h, ¬ W.prepared h)
    (Reg : ℤ → ℤ → FractionRing Lambda → Prop) : Eq35InputsPinnedWith W Reg := by
  refine ⟨⟨fun _ => 0, fun r => (hW r.h r.prepared).elim, fun r => (hW r.h r.prepared).elim,
    fun r => (hW r.h r.prepared).elim⟩, 0, fun r => (hW r.h r.prepared).elim,
    fun r => (hW r.h r.prepared).elim, fun A => ?_⟩
  refine ⟨Unit, ⟨fun _ => 0, fun i => (hW i.h i.prepared).elim⟩, fun _ => Nat.zero_le _,
    fun i => (hW i.h i.prepared).elim, fun i => (hW i.h i.prepared).elim,
    fun inst => (hW (inst 0).h (inst 0).prepared).elim⟩

end ZInQ.Manuscript.RC.Wiring.Eq35Leaf
