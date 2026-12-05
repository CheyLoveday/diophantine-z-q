import ZInQKernel.Contrib.CloudB3RC53.SwitchInputs.TruncIsotropy
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Prints

/-!
# A degree-three trace on a cone from a cokernel functional (S2, lane a1-T, generic part)

Manuscript `diophantine_zq.tex`, the global trace on the compactly supported cochains
(tex 3750–3752, 3820–3831, 3980–3981); Nekovář, *Selmer complexes* (Astérisque 310), 5.3.1.1,
5.4.1. For a chain map `f : E → E_L` and its cone `C = Cone(E → E_L)[−1]`
(`C³ = E³ ⊕ E_L²`, `d(e, x) = (de, f e − dx)`):

* `ConeTraceInput f` (data): `H³(E) = 0` on cycles, and a functional `φ` on the degree-two cycles
  of `E_L` whose kernel is exactly `f(Z²(E)) + d(E_L¹)` and which takes the value `1` (this is
  `H³(C) ≅ coker(H²(E) → H²(E_L)) ≅ S` at cycle level);
* `ConeTraceInput.cycleTrace` (definition): the induced functional on the degree-three cycles of
  the cone, `(a, x) ↦ φ(x − f b)` for any `b` with `db = a` (well defined and linear);
* `ConeTraceInput.trace` (definition): an extension to all of `C³`, for a self-injective scalar
  ring (`Module.Baer S S`);
* `trace_closed`, `trace_inducesIsoH3` (PROVED): it kills coboundaries and induces `H³(C) ≅ S`;
* `inducesIsoH3_trT` (PROVED): a trace inducing `H³ ≅ S` on `Cone(E → E_L)[−1]` descends to one on
  `Cone(E → τ≥2 E_L)[−1]` (Nekovář 6.3.1, the truncated target), via `SelPairDataTrunc.trT`.

Everything is stated for an arbitrary chain map, so the same lemmas serve every presentation of
the support set. Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Manuscript.RC.SelmerComplex

section Cone

variable {S : Type} [CommRing S] {E EL : GCx S} (f : GHom E EL)

/-- The degree-three cycles of the cone. -/
abbrev coneZ3 : Submodule S ((coneCx f).X 3) := LinearMap.ker ((coneCx f).d 3 4 rfl)

/-- The degree-two cycles of the local target (indexed as in the cone). -/
abbrev locZ2 (EL : GCx S) : Submodule S (EL.X (3 - 1)) :=
  LinearMap.ker (EL.d (3 - 1) (4 - 1) (by norm_num))

/-- **The input of the cone trace** (data): `H³(E)` vanishes on cycles, and `φ` is a functional on
the degree-two local cycles with kernel `f(Z²(E)) + d(E_L¹)`, taking the value `1`. -/
structure ConeTraceInput where
  /-- every degree-three cycle of `E` is a coboundary -/
  hE3 : ∀ a : E.X 3, E.d 3 4 rfl a = 0 → ∃ b : E.X 2, E.d 2 3 rfl b = a
  /-- the functional on the local degree-two cycles -/
  φ : locZ2 EL →ₗ[S] S
  /-- its kernel is the image of the global cycles plus the local coboundaries -/
  hφ : ∀ x : locZ2 EL, φ x = 0 ↔ ∃ b : E.X 2, E.d 2 3 rfl b = 0 ∧
    ∃ y : EL.X (2 - 1), f.f 2 (3 - 1) (by norm_num) b - EL.d (2 - 1) (3 - 1) (by norm_num) y = x.1
  /-- it takes the value `1` -/
  hφ1 : ∃ x : locZ2 EL, φ x = 1

variable {f}

theorem coneZ3_fst (z : coneZ3 f) : E.d 3 4 rfl (z.1 : coneT f 3).1 = 0 :=
  congrArg Prod.fst z.2

theorem coneZ3_snd (z : coneZ3 f) :
    f.f 3 (4 - 1) (by norm_num) (z.1 : coneT f 3).1 =
      EL.d (3 - 1) (4 - 1) (by norm_num) (z.1 : coneT f 3).2 :=
  sub_eq_zero.1 (congrArg Prod.snd z.2)

/-- The pairs `(b, z)` with `db` the global part of the cycle `z`: the relation. -/
def liftRel (f : GHom E EL) : (E.X 2 × coneZ3 f) →ₗ[S] E.X 3 :=
  E.d 2 3 rfl ∘ₗ LinearMap.fst S _ _ -
    (LinearMap.fst S (E.X 3) (EL.X (3 - 1)) ∘ₗ (coneZ3 f).subtype) ∘ₗ LinearMap.snd S _ _

/-- The lifted cycles `(b, z)`, `db = z.1`. -/
abbrev liftW (f : GHom E EL) : Submodule S (E.X 2 × coneZ3 f) := LinearMap.ker (liftRel f)

theorem liftW_eq (w : liftW f) : E.d 2 3 rfl w.1.1 = (w.1.2.1 : coneT f 3).1 :=
  sub_eq_zero.1 w.2

/-- The local part of the cycle minus the restriction of the lift. -/
def liftLoc (f : GHom E EL) : liftW f →ₗ[S] EL.X (3 - 1) :=
  ((LinearMap.snd S (E.X 3) (EL.X (3 - 1)) ∘ₗ (coneZ3 f).subtype) ∘ₗ LinearMap.snd S _ _ -
    f.f 2 (3 - 1) (by norm_num) ∘ₗ LinearMap.fst S _ _) ∘ₗ (liftW f).subtype

theorem liftLoc_apply (w : liftW f) :
    liftLoc f w = (w.1.2.1 : coneT f 3).2 - f.f 2 (3 - 1) (by norm_num) w.1.1 :=
  rfl

theorem liftLoc_mem (w : liftW f) : liftLoc f w ∈ locZ2 EL := by
  change EL.d (3 - 1) (4 - 1) _ (liftLoc f w) = 0
  rw [liftLoc_apply, map_sub, ← coneZ3_snd w.1.2,
    ← f.comm 2 3 (3 - 1) (4 - 1) (by norm_num) rfl (by norm_num) (by norm_num) w.1.1, liftW_eq,
    sub_self]

/-- The projection of a lifted cycle to the cycle. -/
def liftπ (f : GHom E EL) : liftW f →ₗ[S] coneZ3 f :=
  LinearMap.snd S _ _ ∘ₗ (liftW f).subtype

variable (I : ConeTraceInput f)
include I

theorem liftπ_surjective : Function.Surjective (liftπ f) := by
  intro z
  obtain ⟨b, hb⟩ := I.hE3 _ (coneZ3_fst z)
  exact ⟨⟨(b, z), sub_eq_zero.2 hb⟩, rfl⟩

/-- The functional on lifted cycles. -/
def ConeTraceInput.liftφ : liftW f →ₗ[S] S :=
  I.φ ∘ₗ (liftLoc f).codRestrict (locZ2 EL) liftLoc_mem

theorem ConeTraceInput.liftφ_apply (w : liftW f) :
    I.liftφ w = I.φ ⟨liftLoc f w, liftLoc_mem w⟩ :=
  rfl

theorem ConeTraceInput.ker_le : LinearMap.ker (liftπ f) ≤ LinearMap.ker I.liftφ := by
  intro w hw
  have hz : w.1.2 = 0 := hw
  have hb : E.d 2 3 rfl w.1.1 = 0 := by rw [liftW_eq, hz]; rfl
  change I.liftφ w = 0
  rw [I.liftφ_apply, I.hφ]
  refine ⟨-w.1.1, by rw [map_neg, hb, neg_zero], 0, ?_⟩
  show f.f 2 (3 - 1) _ (-w.1.1) - EL.d (2 - 1) (3 - 1) _ 0 = liftLoc f w
  rw [liftLoc_apply, hz, map_zero, sub_zero, map_neg]
  exact (zero_sub _).symm

/-- **The trace on the degree-three cycles of the cone**: `(a, x) ↦ φ(x − f b)` with `db = a`. -/
def ConeTraceInput.cycleTrace : coneZ3 f →ₗ[S] S :=
  (LinearMap.ker (liftπ f)).liftQ I.liftφ I.ker_le ∘ₗ
    ((liftπ f).quotKerEquivOfSurjective (liftπ_surjective I)).symm.toLinearMap

theorem ConeTraceInput.cycleTrace_lift (w : liftW f) : I.cycleTrace (liftπ f w) = I.liftφ w := by
  have h : ((liftπ f).quotKerEquivOfSurjective (liftπ_surjective I)).symm (liftπ f w) =
      Submodule.Quotient.mk w := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  change (LinearMap.ker (liftπ f)).liftQ I.liftφ I.ker_le
    (((liftπ f).quotKerEquivOfSurjective (liftπ_surjective I)).symm (liftπ f w)) = _
  rw [h]
  rfl

/-- The value of the cycle trace at a cycle with a chosen lift. -/
theorem ConeTraceInput.cycleTrace_eq (z : coneZ3 f) (b : E.X 2)
    (hb : E.d 2 3 rfl b = (z.1 : coneT f 3).1) :
    I.cycleTrace z = I.φ ⟨liftLoc f ⟨(b, z), sub_eq_zero.2 hb⟩, liftLoc_mem _⟩ :=
  I.cycleTrace_lift ⟨(b, z), sub_eq_zero.2 hb⟩

variable (hB : Module.Baer S S)
include hB

theorem ConeTraceInput.exists_trace :
    ∃ tr : (coneCx f).X 3 →ₗ[S] S, tr ∘ₗ (coneZ3 f).subtype = I.cycleTrace :=
  hB.extension_property (coneZ3 f).subtype Subtype.val_injective I.cycleTrace

/-- **The cone trace** (definition): an extension of the cycle trace to all of `C³`. -/
def ConeTraceInput.trace : (coneCx f).X 3 →ₗ[S] S :=
  (I.exists_trace hB).choose

theorem ConeTraceInput.trace_cycle (z : coneZ3 f) : I.trace hB z.1 = I.cycleTrace z :=
  LinearMap.congr_fun (I.exists_trace hB).choose_spec z

/-- **The cone trace kills coboundaries.** PROVED. -/
theorem ConeTraceInput.trace_closed (y : (coneCx f).X 2) :
    I.trace hB ((coneCx f).d 2 3 rfl y) = 0 := by
  let z : coneZ3 f := ⟨(coneCx f).d 2 3 rfl y, (coneCx f).d_d 2 3 4 rfl rfl y⟩
  change I.trace hB z.1 = 0
  rw [I.trace_cycle, I.cycleTrace_eq z (y : coneT f 2).1 rfl, I.hφ]
  refine ⟨0, map_zero _, (y : coneT f 2).2, ?_⟩
  show _ = liftLoc f _
  rw [map_zero, liftLoc_apply]
  change _ = (f.f 2 (3 - 1) _ (y : coneT f 2).1 - EL.d (2 - 1) (3 - 1) _ (y : coneT f 2).2) - _
  abel

/-- **The cone trace induces `H³(C) ≅ S`.** PROVED. -/
theorem ConeTraceInput.trace_inducesIsoH3 : InducesIsoH3 (I.trace hB) := by
  refine ⟨fun z hz ht => ?_, ?_⟩
  · let z' : coneZ3 f := ⟨z, hz⟩
    obtain ⟨b, hb⟩ := I.hE3 _ (coneZ3_fst z')
    have h0 := I.cycleTrace_eq z' b hb
    rw [← I.trace_cycle hB, show I.trace hB z'.1 = 0 from ht] at h0
    obtain ⟨b', hb', y, hy⟩ := (I.hφ _).1 h0.symm
    have hy' : f.f 2 (3 - 1) (by norm_num) b' - EL.d (2 - 1) (3 - 1) (by norm_num) y =
        (z : coneT f 3).2 - f.f 2 (3 - 1) (by norm_num) b := hy
    refine ⟨((b + b', y) : coneT f 2), Prod.ext ?_ ?_⟩
    · change E.d 2 3 rfl (b + b') = (z : coneT f 3).1
      rw [map_add, hb', add_zero, hb]
    · change f.f 2 (3 - 1) _ (b + b') - EL.d (2 - 1) (3 - 1) _ y = (z : coneT f 3).2
      rw [map_add, add_sub_assoc, hy']
      abel
  · obtain ⟨x, hx⟩ := I.hφ1
    let z : coneT f 3 := (0, x.1)
    have hz : (coneCx f).d 3 4 rfl z = 0 := by
      refine Prod.ext (map_zero _) ?_
      change f.f 3 (4 - 1) _ 0 - EL.d (3 - 1) (4 - 1) _ x.1 = 0
      rw [map_zero, x.2, sub_zero]
    refine ⟨z, hz, ?_⟩
    rw [show I.trace hB z = I.trace hB (⟨z, hz⟩ : coneZ3 f).1 from rfl, I.trace_cycle,
      I.cycleTrace_eq ⟨z, hz⟩ 0 (map_zero _), ← hx]
    congr 1
    refine Subtype.ext ?_
    show liftLoc f _ = x.1
    rw [liftLoc_apply, map_zero, sub_zero]

end Cone

section Trunc

variable {S : Type} [CommRing S] {D D' : SelData S}

/-- The differential of the truncated cone on a lifted element. PROVED. -/
theorem truncCone_d (Q : SelPairDataTrunc D D') (i j : ℤ) (h : i + 1 = j) (a : Q.E.X i)
    (x : Q.EL.X (i - 1)) :
    (coneCx Q.toSelPairData.resE).d i j h ((a, (truncSub Q.EL (i - 1)).mkQ x) :
        coneT Q.toSelPairData.resE i) =
      ((Q.E.d i j h a, (truncSub Q.EL (j - 1)).mkQ (Q.resE.f i (j - 1) (by omega) a -
        Q.EL.d (i - 1) (j - 1) (by omega) x)) : coneT Q.toSelPairData.resE j) :=
  Prod.ext rfl (by exact (map_sub (truncSub Q.EL (j - 1)).mkQ _ _).symm)

/-- **A trace inducing `H³ ≅ S` on `Cone(E → E_L)[−1]` descends to one on
`Cone(E → τ≥2 E_L)[−1]`** (the cone of the truncated pair data, Nekovář 6.3.1). PROVED. -/
theorem inducesIsoH3_trT (Q : SelPairDataTrunc D D') (tr0 : (coneCx Q.resE).X 3 →ₗ[S] S)
    (htr0 : ∀ z, tr0 ((coneCx Q.resE).d 2 3 rfl z) = 0) (hiso : InducesIsoH3 tr0) :
    InducesIsoH3 (Q.trT tr0 htr0) := by
  refine ⟨fun z hz ht => ?_, ?_⟩
  · obtain ⟨x, hx⟩ :=
      (truncSub Q.EL (3 - 1)).mkQ_surjective (z : coneT Q.toSelPairData.resE 3).2
    let w : coneT Q.resE 3 := ((z : coneT Q.toSelPairData.resE 3).1, x)
    have hz1 : Q.E.d 3 4 rfl w.1 = 0 := congrArg Prod.fst hz
    have hz2 : (truncSub Q.EL (4 - 1)).mkQ (Q.resE.f 3 (4 - 1) (by norm_num) w.1 -
        Q.EL.d (3 - 1) (4 - 1) (by norm_num) x) = 0 := by
      rw [map_sub, ← truncGe2_d_mk, hx]
      exact congrArg Prod.snd hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, truncSub_of_ge Q.EL (by norm_num),
      Submodule.mem_bot] at hz2
    have hw : (coneCx Q.resE).d 3 4 rfl w = 0 := Prod.ext hz1 hz2
    have hzw : z = ((w.1, (truncSub Q.EL (3 - 1)).mkQ w.2) : coneT Q.toSelPairData.resE 3) :=
      Prod.ext rfl hx.symm
    have ht0 : tr0 w = 0 := by
      rw [← Q.trT_mk tr0 htr0 w.1 w.2, ← hzw]
      exact ht
    obtain ⟨y, hy⟩ := hiso.1 w hw ht0
    have hy1 : Q.E.d 2 3 rfl (y : coneT Q.resE 2).1 = w.1 := congrArg Prod.fst hy
    have hy2 : Q.resE.f 2 (3 - 1) (by norm_num) (y : coneT Q.resE 2).1 -
        Q.EL.d (2 - 1) (3 - 1) (by norm_num) (y : coneT Q.resE 2).2 = w.2 := congrArg Prod.snd hy
    refine ⟨(((y : coneT Q.resE 2).1, (truncSub Q.EL (2 - 1)).mkQ (y : coneT Q.resE 2).2) :
      coneT Q.toSelPairData.resE 2), ?_⟩
    rw [hzw, truncCone_d Q 2 3 rfl, hy1, hy2]
  · obtain ⟨w, hw, h1⟩ := hiso.2
    have hw1 : Q.E.d 3 4 rfl (w : coneT Q.resE 3).1 = 0 := congrArg Prod.fst hw
    have hw2 : Q.resE.f 3 (4 - 1) (by norm_num) (w : coneT Q.resE 3).1 -
        Q.EL.d (3 - 1) (4 - 1) (by norm_num) (w : coneT Q.resE 3).2 = 0 := congrArg Prod.snd hw
    refine ⟨(((w : coneT Q.resE 3).1, (truncSub Q.EL (3 - 1)).mkQ (w : coneT Q.resE 3).2) :
      coneT Q.toSelPairData.resE 3), ?_, ?_⟩
    · rw [truncCone_d Q 3 4 rfl, hw1, hw2, map_zero]
      rfl
    · rw [Q.trT_mk]
      exact h1

end Trunc

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
