import ZInQKernel.Contrib.OneProof.Ms7E6.Stage.MovingInertia

/-!
# `t` kills `H³` of the stage complex: conjugate duality and the dual moving scalar

Manuscript `diophantine_zq.tex`: Lemma `ex:arith-conjugate-duality` (tex 2761–2831: the
pullback `τ^*M_i ≃ M_i^*(1)` and finite Selmer duality `C_U(M_i) ≃ RHom_{R_i}(C_{U^⊥}(M_i^*(1)),
R_i)[−3]`; the dual local conditions: Kummer conditions at `2N` transported, a full condition
paired with the zero condition, tex 2810–2815) and tex 4774–4777 (moving-prime inertia, "for
the same reason" on the dual side).

* `conjM P s` (definition): the pullback `τ^*M_s` of the Galois action along the actual complex
  conjugation of the presentation (the tree's `PullMod`), `σ ⋆ m = τστ^{-1} m`;
* `ConjDualityAt P s` (definition; manuscript Lemma `ex:arith-conjugate-duality`, printed form:
  Nekovář, Selmer complexes, 6.3; UNREAD): local conditions `U'` on `τ^*M_s` whose degree-zero
  maps have left inverses, and a quasi-isomorphism from the stage complex `riCx P s` to
  `Hom(C_{U'}(τ^*M_s), A_s)[−3]`. Over the self-injective stage ring `A_s` the complex
  `Hom(C', A_s)` computes `RHom(C', A_s)`. The text's `U' = U^⊥` (transported Kummer conditions
  at `2N`, which contain every `0`-cochain, and zero conditions elsewhere) has the left-inverse
  property; the statement quantifies over `U'` only through it;
* **`movingScalar_conj`** (PROVED): the conjugate `τγτ^{-1}` of the moving-prime element acts on
  `τ^*M_s` as `1 + t` (`τ² = 1`, `conj_conj`);
* **`stageH3KilledT_riCx`** (PROVED): `ConjDualityAt P s → MovingScalarAt P s →
  StageH3KilledT (riCx P s)`; **`stageH3KilledT_riCx_of_prints`** from the printed facts of
  `MovingInertia.lean`;
* **`conjDualityAt_zero`**, **`stageH3KilledT_riCx_zero`** (PROVED): at `s = 0` (the zero ring)
  the duality statement is inhabited and `StageH3KilledT` holds outright.

Kinds: definitions (statements) and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open ZInQ.Manuscript.MsEq35 ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.OneProof.Ms3Eq35 (StageH3KilledT tS)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open scoped PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h k : ℤ} (P : RIPresentation ℓ h k)

/-- **The conjugate coefficient module `τ^*M_s`** (tex 2765, 2795–2805): `M_s` with the Galois
action pulled back along the actual complex conjugation. Kind: definition. -/
abbrev conjM (s : ℕ) : Type := PullMod (P.Cc s).conj (riM P s s)

/-- `τ^*M_s` is discrete for the stage ring. Kind: PROVED. -/
instance conjM_continuousConstSMul (s : ℕ) : ContinuousConstSMul (StageRing s) (conjM P s) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

/-- **Conjugate Selmer duality at the stage `s`** (manuscript Lemma `ex:arith-conjugate-duality`,
tex 2761–2772, 2822–2829; printed form: Nekovář, Selmer complexes, 6.3, UNREAD): there are local
conditions `U'` on `τ^*M_s` at the places of `S₀ s` whose degree-zero maps have left inverses
(as the text's `U^⊥`, tex 2810–2815), and a quasi-isomorphism
`C_U(M_s) → Hom_{A_s}(C_{U'}(τ^*M_s), A_s)[−3]`. Kind: definition (a statement; manuscript
input). -/
def ConjDualityAt (s : ℕ) : Prop :=
  ∃ U' : LocalConditions (StageRing s) (GKS P.K (P.S₀ s))
      (fun v : Places P.K (P.S₀ s) => Gloc P.K v.1) (fun v => locMap P.K (P.S₀ s) v.1)
      (conjM P s),
    (∀ v, ∃ r : (localCx (StageRing s) (GKS P.K (P.S₀ s))
        (fun v : Places P.K (P.S₀ s) => Gloc P.K v.1) (fun v => locMap P.K (P.S₀ s) v.1)
        (conjM P s) v).X 0 →ₗ[StageRing s] (U'.U v).X 0,
      ∀ x, r ((U'.i v).f 0 0 rfl x) = x) ∧
    ∃ φ : GHom (riCx P s) (dualCx3 (selCx (selData (StageRing s) (GKS P.K (P.S₀ s))
        (fun v : Places P.K (P.S₀ s) => Gloc P.K v.1) (fun v => locMap P.K (P.S₀ s) v.1)
        (conjM P s) U'))),
      GQuasiIso φ

omit [(Ecurve ℓ).IsElliptic] in
/-- **The dual moving scalar** (tex 2786–2808, 4774–4777): if `γ` acts on `M_s` as `1 + t`, then
`τγτ^{-1}` acts on `τ^*M_s` as `1 + t`. Kind: PROVED. -/
theorem movingScalar_conj (s : ℕ) (γ : GKS P.K (P.S₀ s))
    (hγ : ∀ m : riM P s s, γ • m = (1 + tS s) • m) :
    ∀ m : conjM P s, (P.Cc s).conj γ • m = (1 + tS s) • m := by
  intro m
  have e := PullMod.smul_def (P.Cc s).conj (riM P s s) ((P.Cc s).conj γ) m
  rw [ActualConj.conj_conj] at e
  exact e.trans (hγ m)

/-- **`t` kills `H³` of the stage complex** (tex 2765–2777 with 4774–4777): by duality `H³` of
`riCx P s` embeds in `Hom(C_{U'}(τ^*M_s)^0, A_s)` modulo the transposes of `d⁰`, and `d⁰` of the
dual complex has a left inverse up to `t` (the dual moving scalar). Kind: PROVED. -/
theorem stageH3KilledT_riCx (s : ℕ) (hD : ConjDualityAt P s) (hM : MovingScalarAt P s) :
    StageH3KilledT (riCx P s) := by
  obtain ⟨U', hU', φ, hφ⟩ := hD
  obtain ⟨γ, hγ⟩ := hM
  choose r hr using hU'
  obtain ⟨E, hE⟩ := selData_h0Split U' ((P.Cc s).conj γ) (1 + tS s) 1 (tS s)
    (movingScalar_conj P s γ hγ) (by ring) r hr
  exact h3Killed_of_quasiIso φ hφ (tS s) E hE

/-- **`StageH3KilledT (riCx P s)` from duality and the printed facts** (tex 2765–2777,
4774–4777). Kind: PROVED. -/
theorem stageH3KilledT_riCx_of_prints (hN : NOSInertiaTwoPower ℓ) (hQ : SqrtInertiaFixed)
    (s : ℕ) (hr : MovingPrimeOffH P s) (hD : ConjDualityAt P s) :
    StageH3KilledT (riCx P s) :=
  stageH3KilledT_riCx P s hD (movingScalarAt_of_prints P hN hQ s hr)

/-- **The duality statement is inhabited at `s = 0`**: over the zero ring every module is zero,
so the relaxed conditions and the zero chain map witness it. Kind: PROVED. -/
theorem conjDualityAt_zero : ConjDualityAt P 0 := by
  have hs : ∀ (X : ModuleCat (StageRing 0)), Subsingleton X := fun X =>
    Module.subsingleton (StageRing 0) X
  refine ⟨relaxedConditions (StageRing 0) (GKS P.K (P.S₀ 0))
    (fun v : Places P.K (P.S₀ 0) => Gloc P.K v.1) (fun v => locMap P.K (P.S₀ 0) v.1)
    (conjM P 0), fun v => ⟨0, fun x => (hs _).elim _ _⟩, ⟨fun _ _ _ => 0,
      fun _ _ _ _ _ _ _ _ _ => (hs _).elim _ _⟩, ⟨?_, ?_⟩⟩
  · intro i j l hij hjl x _ y _
    exact ⟨0, (hs _).elim _ _⟩
  · intro i j l hij hjl z _
    exact ⟨0, (hs _).elim _ _, 0, (hs _).elim _ _⟩

/-- **`StageH3KilledT` at `s = 0`**, with no input. Kind: PROVED. -/
theorem stageH3KilledT_riCx_zero : StageH3KilledT (riCx P 0) :=
  stageH3KilledT_riCx P 0 (conjDualityAt_zero P) (movingScalarAt_zero P)

end ZInQ.Contrib.OneProof.Ms7E6
