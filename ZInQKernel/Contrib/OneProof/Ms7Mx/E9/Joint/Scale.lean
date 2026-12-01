import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.All

/-!
# Joint witness (A): scaling the primitive functional of a limit chain

For stage chain matrices `c, c'` that agree except in the primitive functional, with
`lP0(c' s) ≡ t · lP0(c s)` modulo the stage ideal at `U`-many stages, the primitive coordinate of
the limit chain scales by `t`:

* `ulimHom_const` (PROVED): the ultralimit of a constant sequence;
* `withLP0` (definition): a chain matrix with its primitive functional replaced;
* `chainV_withLP0_smul` (PROVED): the primitive coordinate is linear in the primitive functional
  (`kmCoord_smul_lam`);
* **`fracChain_chainV_scale`** (PROVED): the limit statement.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint

open Filter ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (stageIdeal ulimHom ulim)
open scoped PowerSeries.WithPiTopology

/-- The ultralimit of a constant sequence is its value. PROVED. -/
theorem ulimHom_const (U : Ultrafilter ℕ) (t : LamI) : ulimHom U (fun _ => t) = t := by
  show ulim U (fun _ => t) = t
  have h1 := Ultrafilter.le_nhds_lim (Ultrafilter.map (fun _ : ℕ => t) U)
  have h2 : ((Ultrafilter.map (fun _ : ℕ => t) U : Ultrafilter LamI) : Filter LamI) ≤ nhds t := by
    rw [Ultrafilter.coe_map, Filter.map_const]
    exact pure_le_nhds t
  exact tendsto_nhds_unique (Filter.tendsto_id'.2 h1) (Filter.tendsto_id'.2 h2)

variable {m0 m1 m2 : ℕ}

/-- A chain matrix with its primitive functional replaced. Definition. -/
abbrev withLP0 {R : Type} [CommRing R] (c : ChainMat R m0 m1 m2)
    (l : cD2 m1 m2 0 → R) : ChainMat R m0 m1 m2 :=
  { c with lP0 := l }

/-- The primitive coordinate depends on a chain only through the chain. PROVED. -/
theorem chainV_congr {F : Type} [Field F] {X Y : ChainMat F m0 m1 m2} (e : X = Y)
    {f : FrobSeq F} {n : ℕ} (H : X.Holds ⊥ f n) {f' : FrobSeq F} {n' : ℕ}
    (H' : Y.Holds ⊥ f' n') : X.chainV H 0 = Y.chainV H' 0 := by
  subst e
  rfl

/-- **The primitive coordinate is linear in the primitive functional** (`kmCoord_smul_lam`).
PROVED. -/
theorem chainV_withLP0_smul {F : Type} [Field F] (X : ChainMat F m0 m1 m2) (t : F)
    {f : FrobSeq F} {n : ℕ} (H : X.Holds ⊥ f n) {f' : FrobSeq F} {n' : ℕ}
    (H' : (withLP0 X (t • X.lP0)).Holds ⊥ f' n') :
    (withLP0 X (t • X.lP0)).chainV H' 0 = t * X.chainV H 0 := by
  show ZInQ.Contrib.CloudB3RC53.Torsion.kmCoord _ _ _ _ _ _ =
    t * ZInQ.Contrib.CloudB3RC53.Torsion.kmCoord _ _ _ _ _ _
  exact ZInQ.Manuscript.RC.Wiring.kmCoord_smul_lam _ _ _ _ t

/-- The limit of chains agreeing except in the primitive functional. PROVED. -/
theorem fracChain_withLP0 (c c' : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ)
    (hc : ∀ s, c' s = withLP0 (c s) (c' s).lP0) :
    fracChain c' U = withLP0 (fracChain c U) (fracChain c' U).lP0 := by
  have e : c' = fun s => withLP0 (c s) (c' s).lP0 := funext hc
  rw [e]
  rfl

/-- **Scaling the primitive functional of the stage chains scales the primitive coordinate of
the limit chain.** PROVED. -/
theorem fracChain_chainV_scale (c c' : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (t : LamI)
    (hc : ∀ s, c' s = withLP0 (c s) (c' s).lP0)
    (hl : ∀ᶠ s in (U : Filter ℕ), ∀ a, (c' s).lP0 a - t * (c s).lP0 a ∈ stageIdeal s)
    {f : FrobSeq FracLam} {n : ℕ} (H : (fracChain c U).Holds ⊥ f n)
    {f' : FrobSeq FracLam} {n' : ℕ} (H' : (fracChain c' U).Holds ⊥ f' n') :
    (fracChain c' U).chainV H' 0 = lamToF t * (fracChain c U).chainV H 0 := by
  have hL : (fracChain c' U).lP0 = lamToF t • (fracChain c U).lP0 := by
    funext a
    show lamToF (ulimHom U (fun s => (c' s).lP0 a)) =
      lamToF t * lamToF (ulimHom U (fun s => (c s).lP0 a))
    have e1 : ulimHom U (fun s => (c' s).lP0 a) =
        ulimHom U ((fun _ => t) * fun s => (c s).lP0 a) :=
      ulimHom_eq_of_stage hU (hl.mono fun s h => h a)
    rw [e1, map_mul, ulimHom_const, map_mul]
  have e := fracChain_withLP0 c c' U hc
  rw [hL] at e
  have H'' : (withLP0 (fracChain c U) (lamToF t • (fracChain c U).lP0)).Holds ⊥ f' n' :=
    e ▸ H'
  rw [chainV_congr e H' H'']
  exact chainV_withLP0_smul _ _ H H''

end ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint
