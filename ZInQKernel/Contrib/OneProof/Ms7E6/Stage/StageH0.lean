import ZInQKernel.Contrib.OneProof.Ms7E6.Stage.SelmerSplit

/-!
# `d⁰` of the stage complex of a ring instance splits up to `t`

Manuscript `diophantine_zq.tex`: Lemma `ex:limits-kernel-detection` (tex 4774–4777: "To
eliminate residual invariants, use moving-prime inertia: its scalar difference is `t`, invertible
in `𝔽₂((t))`"), on the primitive stage complex of a ring instance (tex 2720–2760, 4391–4399).

The stage complex `riCx P s` is the Selmer complex of the global continuous cochains of
`G_{K, S₀ s}` with coefficients `M_s = riM P s s`, the old local conditions `riConds P s s` at the
places of `S₀ s`, and no new places. Its degree-zero term is `C⁰(G, M) × ∏_v U_v⁰` (the local
term of degree `−1` vanishes), and `d⁰(a, u) = (d a, d u, res a − ι u)`.

* **`riConds_bij`** (PROVED): every degree-zero local-condition map `ι_v⁰ : U_v⁰ → C⁰(G_v, M)`
  of the old conditions is bijective (full conditions: the identity; Kummer conditions: all
  `0`-cochains in degree zero; at the zero ring: the relaxed conditions);
* `MovingScalarAt P s` (definition; the Galois input of tex 4774–4777): an element of
  `G_{K, S₀ s}` acts on `M_s` as the scalar `1 + t`;
* **`stageH0SplitT_riCx`** (PROVED): `MovingScalarAt P s → StageH0SplitT (riCx P s)`;
* **`stageRing_zero_subsingleton`**, **`movingScalarAt_zero`**, **`stageH0SplitT_riCx_zero`**
  (PROVED): at `s = 0` the stage ring `A_0 = Λ/(1, 1)` is the zero ring and both hold outright.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open ZInQ.Manuscript.MsEq35 ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Contrib.OneProof.Ms3Eq35 (StageH0SplitT tS)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open scoped PowerSeries.WithPiTopology Classical

/-- `stageIdeal 0 = (2⁰, t⁰) = Λ`. Kind: PROVED. -/
theorem stageIdeal_zero_eq_top : stageIdeal 0 = ⊤ := by
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) ?_
  rw [pow_zero]
  exact isUnit_one

/-- **The stage ring `A_0` is the zero ring.** Kind: PROVED. -/
instance stageRing_zero_subsingleton : Subsingleton (StageRing 0) :=
  Ideal.Quotient.subsingleton_iff.2 stageIdeal_zero_eq_top

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {h k : ℤ}
  (P : RIPresentation ℓ h k)

/-- **The degree-zero maps of the old local conditions are bijective** (tex 2743–2760,
3413–3438): the relaxed conditions at the zero ring and the full conditions are the identity in
degree zero, and the Kummer conditions contain every `0`-cochain (`stageCondK_surjective₀`) as a
subcomplex (`kummerAt_isInjective`). Kind: PROVED. -/
theorem riConds_bij (s : ℕ) (v : Places P.K (P.S₀ s)) :
    Function.Bijective (((riConds P s s).i v).f 0 0 rfl) := by
  cases s with
  | zero => exact Function.bijective_id
  | succ n =>
    let _ := acoefTop (n + 1)
    have _ := acoefTop_discrete (n + 1)
    let _ := stageIsoA (n + 1)
    constructor
    · change Function.Injective ((condK _ _ _ _ _ _ _ _ _ _ _ _ v).i.f 0 0 rfl)
      unfold condK
      exact condAt_dite _ _ (fun c => Function.Injective (c.i.f 0 0 rfl))
        (fun _ => kummerAt_isInjective _ _ _ _ _ 0) (fun _ => fullAt_isInjective _ _ _ _ _ 0)
    · exact stageCondK_surjective₀ _ _ _ _ _ _ _ _ _ _ _ _ v

/-- **Moving-prime inertia acts on `M_s` as the scalar `1 + t`** (tex 2724–2737, 4774–4777): an
element of `G_{K, S₀ s}` acting on the coefficient module `M_s = (E[2^s] ⊗ A_s)(χ_h Ψ_s)` as
multiplication by `1 + t`. Kind: definition (a statement; the Galois input of tex 4774–4777,
derived from printed and manuscript facts in `MovingInertia.lean`). -/
def MovingScalarAt (s : ℕ) : Prop :=
  ∃ γ : GKS P.K (P.S₀ s), ∀ m : riM P s s, γ • m = (1 + tS s) • m

/-- **`d⁰` of the stage complex has a left inverse up to `t`** (tex 4774–4777) from the
moving-prime scalar: evaluate the global `1`-cochain at `γ` (`(d⁰ a)(γ) = (1 + t) a − a = t a`)
and recover the local-condition component through the inverse of the bijective `ι⁰`.
Kind: PROVED. -/
theorem stageH0SplitT_riCx (s : ℕ) (hM : MovingScalarAt P s) : StageH0SplitT (riCx P s) := by
  obtain ⟨γ, hγ⟩ := hM
  unfold StageH0SplitT riCx
  refine selData_h0Split _ γ (1 + tS s) 1 (tS s) hγ (by ring)
    (fun v => match v with
      | .inl v₀ => (LinearEquiv.ofBijective _ (riConds_bij P s v₀)).symm.toLinearMap
      | .inr j => j.1.elim) ?_
  intro v x
  match v with
  | .inl v₀ => exact (LinearEquiv.ofBijective _ (riConds_bij P s v₀)).symm_apply_apply x
  | .inr j => exact j.1.elim

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- At `s = 0` the moving scalar holds outright (`M_0` is a module over the zero ring).
Kind: PROVED. -/
theorem movingScalarAt_zero : MovingScalarAt P 0 := by
  have : Subsingleton (riM P 0 0) := Module.subsingleton (StageRing 0) _
  exact ⟨1, fun _ => Subsingleton.elim _ _⟩

/-- **`StageH0SplitT` at `s = 0`**, with no input. Kind: PROVED. -/
theorem stageH0SplitT_riCx_zero : StageH0SplitT (riCx P 0) :=
  stageH0SplitT_riCx P 0 (movingScalarAt_zero P)

end ZInQ.Contrib.OneProof.Ms7E6
