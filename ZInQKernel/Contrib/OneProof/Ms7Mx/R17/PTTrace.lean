import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTCoef
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.ConeCoc

/-!
# Trace normalization

Let `tr` be a degree-three trace on the compact cone of `T` that kills coboundaries and induces
an isomorphism on degree-three cohomology, and let `t_v` be local invariants. Then on the local
part, `tr(0, ū) = Σ_v t_v(u_v)` for every local `2`-cocycle `u`. The proof uses the Poitou–Tate
sequence for the pairing `T × T → T`: a local `2`-cocycle with `Σ_v t_v = 0` is a restriction
up to a coboundary, and `tr` kills restrictions of global cocycles.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTTrace

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.PTBasic
open ZInQ.Contrib.OneProof.Ms7Mx.R17.PTCoef

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {A A' T : Type}
  [AddCommGroup A] [Module (ZMod 2) A] [DistribMulAction (GKS K S) A]
  [SMulCommClass (GKS K S) (ZMod 2) A] [TopologicalSpace A] [ContinuousAdd A]
  [ContinuousConstSMul (ZMod 2) A] [ContinuousSMul (GKS K S) A]
  [AddCommGroup A'] [Module (ZMod 2) A'] [DistribMulAction (GKS K S) A']
  [SMulCommClass (GKS K S) (ZMod 2) A'] [TopologicalSpace A'] [ContinuousAdd A']
  [ContinuousConstSMul (ZMod 2) A'] [ContinuousSMul (GKS K S) A']
  [AddCommGroup T] [Module (ZMod 2) T] [DistribMulAction (GKS K S) T]
  [SMulCommClass (GKS K S) (ZMod 2) T] [TopologicalSpace T] [DiscreteTopology T]
  [ContinuousAdd T] [ContinuousConstSMul (ZMod 2) T] [ContinuousSMul (GKS K S) T]
  (β : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] T)
  (hβ : ∀ (g : GKS K S) (a : A) (b : A'), β (g • a) (g • b) = g • β a b)
  (hβc : Continuous fun x : A × A' => β x.1 x.2)

/-- The cup-product data of the strict conditions over `ℤ/2`. -/
abbrev Qd : SelPairData (selData (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) A
      (strictConditions (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) A))
    (selData (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) A'
      (strictConditions (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
        (fun v => locMap K S v.1) A')) :=
  strictPairData (ZMod 2) (GKS K S) (fun v : Places K S => Gloc K v.1)
    (fun v => locMap K S v.1) β hβ hβc

omit [DiscreteTopology T] in
theorem resE_apply (n : ℤ) (c : (gl K S T).X n) :
    (Qd β hβ hβc).resE.f n n rfl c = (truncSub (lo K S T) n).mkQ ((rs K S T).f n n rfl c) :=
  rfl

omit [DiscreteTopology T] in
theorem mem_truncSub_two (w : (lo K S T).X 1) :
    (lo K S T).d 1 2 rfl w ∈ truncSub (lo K S T) 2 := by
  unfold truncSub
  split_ifs with h1 h2
  · exact absurd h1 (by norm_num)
  · exact ⟨w, rfl⟩
  · exact absurd rfl h2

omit [DiscreteTopology T] in
theorem truncSub_three : truncSub (lo K S T) 3 = ⊥ := by
  unfold truncSub
  split_ifs with h1 h2
  · exact absurd h1 (by norm_num)
  · exact absurd h2 (by norm_num)
  · rfl

/-- The local part of the trace: `u ↦ tr(0, ū)`. -/
def lam (tr : (coneCx (Qd β hβ hβc).resE).X 3 →ₗ[ZMod 2] ZMod 2) :
    (lo K S T).X 2 →ₗ[ZMod 2] ZMod 2 :=
  tr ∘ₗ (LinearMap.inr (ZMod 2) ((gl K S T).X 3) ((truncGe2 (lo K S T)).X 2) ∘ₗ
    (truncSub (lo K S T) 2).mkQ)

omit [DiscreteTopology T] in
theorem lam_apply (tr : (coneCx (Qd β hβ hβc).resE).X 3 →ₗ[ZMod 2] ZMod 2)
    (u : (lo K S T).X 2) :
    lam β hβ hβc tr u = tr ((0, (truncSub (lo K S T) 2).mkQ u) : coneT (Qd β hβ hβc).resE 3) :=
  rfl

omit [DiscreteTopology T] in
/-- The cone differential of `(c, 0)` in degree two. -/
theorem cone_d_c_zero (c : (gl K S T).X 2) :
    (coneCx (Qd β hβ hβc).resE).d 2 3 rfl ((c, 0) : coneT (Qd β hβ hβc).resE 2) =
      ((((gl K S T).d 2 3 rfl c), (truncSub (lo K S T) 2).mkQ ((rs K S T).f 2 2 rfl c)) :
        coneT (Qd β hβ hβc).resE 3) := by
  refine Prod.ext rfl ?_
  change (Qd β hβ hβc).resE.f 2 (3 - 1) rfl c - (Qd β hβ hβc).EL.d (2 - 1) (3 - 1) (by omega) 0 = _
  rw [map_zero, sub_zero]
  rfl

omit [DiscreteTopology T] in
/-- `tr` kills the restriction of a global `2`-cocycle. -/
theorem lam_res (tr : (coneCx (Qd β hβ hβc).resE).X 3 →ₗ[ZMod 2] ZMod 2)
    (htr : ∀ z, tr ((coneCx (Qd β hβ hβc).resE).d 2 3 rfl z) = 0)
    (c : (gl K S T).X 2) (hc : IsCoc _ 2 c) :
    lam β hβ hβc tr ((rs K S T).f 2 2 rfl c) = 0 := by
  have h := htr ((c, 0) : coneT (Qd β hβ hβc).resE 2)
  rw [cone_d_c_zero] at h
  have hc' : (gl K S T).d 2 3 rfl c = 0 := hc
  rw [hc'] at h
  exact h

omit [DiscreteTopology T] in
/-- `tr` kills local coboundaries. -/
theorem lam_d (tr : (coneCx (Qd β hβ hβc).resE).X 3 →ₗ[ZMod 2] ZMod 2)
    (w : (lo K S T).X 1) : lam β hβ hβc tr ((lo K S T).d 1 2 rfl w) = 0 := by
  have hz : (truncSub (lo K S T) 2).mkQ ((lo K S T).d 1 2 rfl w) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (mem_truncSub_two w)
  show tr (LinearMap.inr (ZMod 2) ((gl K S T).X 3) ((truncGe2 (lo K S T)).X 2)
    ((truncSub (lo K S T) 2).mkQ ((lo K S T).d 1 2 rfl w))) = 0
  rw [hz]
  exact map_zero tr

omit [DiscreteTopology T] in
/-- Cone `3`-cocycles of the form `(0, ū)` come from local `2`-cocycles. -/
theorem coc_of_zero_mk (u : (lo K S T).X 2)
    (hz : (coneCx (Qd β hβ hβc).resE).d 3 4 rfl
      ((0, (truncSub (lo K S T) 2).mkQ u) : coneT (Qd β hβ hβc).resE 3) = 0) :
    IsCoc _ 2 u := by
  have h2 : (Qd β hβ hβc).resE.f 3 (4 - 1) rfl 0 -
      (Qd β hβ hβc).EL.d (3 - 1) (4 - 1) (by omega) ((truncSub (lo K S T) 2).mkQ u) = 0 :=
    congrArg Prod.snd hz
  rw [map_zero, zero_sub, neg_eq_zero] at h2
  have h2' : (truncSub (lo K S T) 3).mkQ ((lo K S T).d 2 3 rfl u) = 0 := h2
  have h3 := (Submodule.Quotient.mk_eq_zero _).mp h2'
  rw [truncSub_three] at h3
  exact (Submodule.mem_bot _).mp h3

section Main

variable [hfin : Finite (Places K S)]

omit [NumberField K] [DiscreteTopology T] in
theorem finsum_sub' (f g : Places K S → ZMod 2) :
    ∑ᶠ v, (f v - g v) = ∑ᶠ v, f v - ∑ᶠ v, g v :=
  finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)

omit [NumberField K] [DiscreteTopology T] in
theorem finsum_add' (f g : Places K S → ZMod 2) :
    ∑ᶠ v, (f v + g v) = ∑ᶠ v, f v + ∑ᶠ v, g v :=
  finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

omit hfin in
/-- The pairing `P²(T) × P⁰(T) → ℤ/2` against a restricted global `0`-cochain. -/
theorem xi_betaT (htriv : ∀ (g : GKS K S) (x : T), g • x = x) (e : T ≃ₗ[ZMod 2] ZMod 2)
    (t : ∀ v : Places K S, (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2)
    (u : (lo K S T).X 2) (y : (gl K S T).X 0) :
    xi (betaT e) (betaT_equivariant htriv e) (betaT_continuous e) t 2 0 rfl u
        ((rs K S T).f 0 0 rfl y) =
      e (cFun (y : (contCochains (ZMod 2) (GKS K S) T).X 0) Fin.elim0) * ∑ᶠ v, t v (u v) := by
  unfold xi
  simp only [cup_res_zero htriv e, map_smul, smul_eq_mul]
  exact (mul_finsum _ _).symm

/-- Evaluation of a global `0`-cochain, followed by `e`. -/
def evalZero (e : T ≃ₗ[ZMod 2] ZMod 2) : (gl K S T).X 0 →ₗ[ZMod 2] ZMod 2 :=
  e.toLinearMap ∘ₗ
    { toFun := fun y => cFun (y : (contCochains (ZMod 2) (GKS K S) T).X 0) Fin.elim0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [NumberField K] [DiscreteTopology T] hfin in
/-- The constant global `0`-cochain with value `e⁻¹(1)`, a cocycle. -/
theorem exists_const_coc (htriv : ∀ (g : GKS K S) (x : T), g • x = x)
    (e : T ≃ₗ[ZMod 2] ZMod 2) :
    ∃ y : (gl K S T).X 0, IsCoc _ 0 y ∧
      e (cFun (y : (contCochains (ZMod 2) (GKS K S) T).X 0) Fin.elim0) = 1 := by
  let y : (contCochains (ZMod 2) (GKS K S) T).X 0 :=
    (⟨(fun _ => e.symm 1 : (Fin 0 → GKS K S) → T), continuous_const⟩ :
      contCochain (ZMod 2) (GKS K S) T 0)
  refine ⟨y, ?_, e.apply_symm_apply 1⟩
  apply cochain_ext
  intro g
  refine (contCochains_d_apply 0 y g).trans ?_
  change g 0 • e.symm 1 + ∑ j : Fin 1, (-1 : ZMod 2) ^ ((j : ℕ) + 1) • e.symm 1 = 0
  rw [htriv, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul]
  rw [add_neg_cancel]

/-- **Trace normalization.** -/
theorem lam_eq_sum (htriv : ∀ (g : GKS K S) (x : T), g • x = x) (e : T ≃ₗ[ZMod 2] ZMod 2)
    (t : ∀ v : Places K S, (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2)
    (HT : PoitouTateMod2 (betaT e) (betaT_equivariant htriv e) (betaT_continuous e) t)
    (tr : (coneCx (Qd β hβ hβc).resE).X 3 →ₗ[ZMod 2] ZMod 2)
    (htr : ∀ z, tr ((coneCx (Qd β hβ hβc).resE).d 2 3 rfl z) = 0) (h3 : InducesIsoH3 tr)
    (u : (lo K S T).X 2) (hu : IsCoc _ 2 u) :
    lam β hβ hβc tr u = ∑ᶠ v, t v (u v) := by
  -- a local cocycle with `Σ t = 0` is killed
  have hzero : ∀ u : (lo K S T).X 2, IsCoc _ 2 u → ∑ᶠ v, t v (u v) = 0 →
      lam β hβ hβc tr u = 0 := by
    intro u hu h0
    obtain ⟨a, ha, w, hw⟩ := (HT.exact_P2 u hu).mp (fun y _ => by
      rw [xi_betaT htriv e t, h0, mul_zero])
    have hw' : (lo K S T).d 1 2 rfl w = u - (rs K S T).f 2 2 rfl a := hw
    have hu' : u = (rs K S T).f 2 2 rfl a + (lo K S T).d 1 2 rfl w := by
      rw [hw']; abel
    rw [hu', map_add, lam_res β hβ hβc tr htr a ha, lam_d, add_zero]
  -- a local cocycle with `Σ t = 1`
  obtain ⟨y₀, hy₀, hy₀1⟩ := exists_const_coc htriv e
  obtain ⟨u₀, hu₀, hu₀φ⟩ := HT.exact_H0dual (evalZero e)
  have hsum₀ : ∑ᶠ v, t v (u₀ v) = 1 := by
    have h := hu₀φ y₀ hy₀
    rw [xi_betaT htriv e t, hy₀1, one_mul] at h
    rw [← h]
    exact hy₀1
  -- `lam = c · Σ t` on cocycles
  have hlin : ∀ u : (lo K S T).X 2, IsCoc _ 2 u →
      lam β hβ hβc tr u = lam β hβ hβc tr u₀ * ∑ᶠ v, t v (u v) := by
    intro u hu
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (∑ᶠ v, t v (u v)) with h | h
    · rw [h, mul_zero]
      exact hzero u hu h
    · have hd : IsCoc _ 2 (u - u₀) := by
        unfold IsCoc at hu hu₀ ⊢
        rw [map_sub, hu, hu₀, sub_zero]
      have hs : ∑ᶠ v, t v ((u - u₀) v) = 0 := by
        have : ∀ v, t v ((u - u₀) v) = t v (u v) - t v (u₀ v) := fun v => map_sub _ _ _
        simp only [this]
        rw [finsum_sub', h, hsum₀, sub_self]
      have h0 := hzero _ hd hs
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, h, mul_one]
  -- the constant is one
  have hc : lam β hβ hβc tr u₀ = 1 := by
    obtain ⟨z, hz, hz1⟩ := h3.2
    obtain ⟨e3, q⟩ := z
    have hzc := (ZInQ.Contrib.OneProof.Ms7Mx.R17.ConeCoc.cone_coc_iff _ 3 e3 q).mp hz
    obtain ⟨c2, hc2⟩ := HT.vanish_T 3 e3 le_rfl hzc.1
    have hc2' : (Qd β hβ hβc).E.d 2 3 rfl c2 = e3 := hc2
    let q0 : (lo K S T).X 2 ⧸ truncSub (lo K S T) 2 := q
    obtain ⟨u', hu'⟩ := Submodule.Quotient.mk_surjective (truncSub (lo K S T) 2)
      (q0 - (truncSub (lo K S T) 2).mkQ ((rs K S T).f 2 2 rfl c2))
    have hD := cone_d_c_zero β hβ hβc c2
    have hW : @id ((coneCx (Qd β hβ hβc).resE).X 3)
          ((0, (truncSub (lo K S T) 2).mkQ u') : coneT (Qd β hβ hβc).resE 3) =
        @id ((coneCx (Qd β hβ hβc).resE).X 3) ((e3, q) : coneT (Qd β hβ hβc).resE 3) -
          (coneCx (Qd β hβ hβc).resE).d 2 3 rfl ((c2, 0) : coneT (Qd β hβ hβc).resE 2) := by
      rw [hD]
      refine Prod.ext ?_ ?_
      · change (0 : (Qd β hβ hβc).E.X 3) = e3 - (Qd β hβ hβc).E.d 2 3 rfl c2
        rw [hc2', sub_self]
      · exact hu'
    have hcoc' : IsCoc _ 2 u' := by
      apply coc_of_zero_mk β hβ hβc u'
      change (coneCx (Qd β hβ hβc).resE).d 3 4 rfl (@id ((coneCx (Qd β hβ hβc).resE).X 3)
        ((0, (truncSub (lo K S T) 2).mkQ u') : coneT (Qd β hβ hβc).resE 3)) = 0
      have h2 := (coneCx (Qd β hβ hβc).resE).d_d 2 3 4 rfl rfl
        ((c2, 0) : coneT (Qd β hβ hβc).resE 2)
      rw [hW, map_sub]
      exact (congrArg₂ (fun a b => a - b) hz h2).trans (sub_zero _)
    have hl : lam β hβ hβc tr u' = 1 := by
      change tr (@id ((coneCx (Qd β hβ hβc).resE).X 3)
        ((0, (truncSub (lo K S T) 2).mkQ u') : coneT (Qd β hβ hβc).resE 3)) = 1
      rw [hW, map_sub]
      exact (congrArg₂ (fun a b => a - b) hz1 (htr _)).trans (sub_zero _)
    rw [hlin u' hcoc'] at hl
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (lam β hβ hβc tr u₀) with h | h
    · rw [h, zero_mul] at hl
      exact absurd hl (by decide)
    · exact h
  rw [hlin u hu, hc, one_mul]

end Main

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTTrace
