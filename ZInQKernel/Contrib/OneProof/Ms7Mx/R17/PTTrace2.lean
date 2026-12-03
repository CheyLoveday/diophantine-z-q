import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTTrace

/-!
# Trace normalization from a cocycle of trace one, and the `H³` condition

The trace normalization of `PTTrace` only uses one cocycle of trace one. With it, a trace on the
mod-two compact cone that kills coboundaries and takes the value one on some cocycle induces an
isomorphism on `H³`: the cohomology is a line, by the Poitou–Tate sequence for `T × T → T`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.PTTrace2

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.OneProof.Ms7Mx.R17.NSWPT ZInQ.Contrib.OneProof.Ms7Mx.R17.PTBasic
open ZInQ.Contrib.OneProof.Ms7Mx.R17.PTCoef ZInQ.Contrib.OneProof.Ms7Mx.R17.PTTrace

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

section Main

variable [hfin : Finite (Places K S)]

/-- **Trace normalization**, from a cocycle of trace one alone. -/
theorem lam_eq_sum' (htriv : ∀ (g : GKS K S) (x : T), g • x = x) (e : T ≃ₗ[ZMod 2] ZMod 2)
    (t : ∀ v : Places K S, (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2)
    (HT : PoitouTateMod2 (betaT e) (betaT_equivariant htriv e) (betaT_continuous e) t)
    (tr : (coneCx (Qd β hβ hβc).resE).X 3 →ₗ[ZMod 2] ZMod 2)
    (htr : ∀ z, tr ((coneCx (Qd β hβ hβc).resE).d 2 3 rfl z) = 0) (h3 : ∃ z, (coneCx (Qd β hβ hβc).resE).d 3 4 rfl z = 0 ∧ tr z = 1)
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
    obtain ⟨z, hz, hz1⟩ := h3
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

/-- **The `H³` condition from a cocycle of trace one** (mod two). -/
theorem inducesIsoH3_of_exists (htriv : ∀ (g : GKS K S) (x : T), g • x = x)
    (e : T ≃ₗ[ZMod 2] ZMod 2) (t : ∀ v : Places K S, (lc K S T v).X 2 →ₗ[ZMod 2] ZMod 2)
    (HT : PoitouTateMod2 (betaT e) (betaT_equivariant htriv e) (betaT_continuous e) t)
    (tr : (coneCx (Qd β hβ hβc).resE).X 3 →ₗ[ZMod 2] ZMod 2)
    (htr : ∀ z, tr ((coneCx (Qd β hβ hβc).resE).d 2 3 rfl z) = 0)
    (h3 : ∃ z, (coneCx (Qd β hβ hβc).resE).d 3 4 rfl z = 0 ∧ tr z = 1) :
    InducesIsoH3 tr := by
  refine ⟨fun z hz htz => ?_, h3⟩
  have hnorm := lam_eq_sum' β hβ hβc htriv e t HT tr htr h3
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
    have h2 := (coneCx (Qd β hβ hβc).resE).d_d 2 3 4 rfl rfl
      ((c2, 0) : coneT (Qd β hβ hβc).resE 2)
    change (coneCx (Qd β hβ hβc).resE).d 3 4 rfl (@id ((coneCx (Qd β hβ hβc).resE).X 3)
      ((0, (truncSub (lo K S T) 2).mkQ u') : coneT (Qd β hβ hβc).resE 3)) = 0
    rw [hW, map_sub]
    exact (congrArg₂ (fun a b => a - b) hz h2).trans (sub_zero _)
  have hl : lam β hβ hβc tr u' = 0 := by
    change tr (@id ((coneCx (Qd β hβ hβc).resE).X 3)
      ((0, (truncSub (lo K S T) 2).mkQ u') : coneT (Qd β hβ hβc).resE 3)) = 0
    rw [hW, map_sub]
    exact (congrArg₂ (fun a b => a - b) htz (htr _)).trans (sub_zero _)
  rw [hnorm u' hcoc'] at hl
  obtain ⟨a, ha, w, hw⟩ := (HT.exact_P2 u' hcoc').mp (fun y _ => by
    rw [xi_betaT htriv e t, hl, mul_zero])
  have hw' : (lo K S T).d 1 2 rfl w = u' - (rs K S T).f 2 2 rfl a := hw
  have hDa := cone_d_c_zero β hβ hβc a
  let c2' : (gl K S T).X 2 := c2
  refine ⟨((c2' + a, 0) : coneT (Qd β hβ hβc).resE 2), ?_⟩
  have hsplit : ((c2' + a, 0) : coneT (Qd β hβ hβc).resE 2) =
      ((c2, 0) : coneT (Qd β hβ hβc).resE 2) + ((a, 0) : coneT (Qd β hβ hβc).resE 2) :=
    Prod.ext rfl (add_zero 0).symm
  have hmk : (truncSub (lo K S T) 2).mkQ ((rs K S T).f 2 2 rfl a) =
      (truncSub (lo K S T) 2).mkQ u' := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hneg : (rs K S T).f 2 2 rfl a - u' = (lo K S T).d 1 2 rfl (-w) := by
      rw [map_neg, hw', neg_sub]
    rw [hneg]
    exact mem_truncSub_two (-w)
  have ha' : (Qd β hβ hβc).E.d 2 3 rfl a = 0 := ha
  have hz' : @id ((coneCx (Qd β hβ hβc).resE).X 3) ((e3, q) : coneT (Qd β hβ hβc).resE 3) =
      (coneCx (Qd β hβ hβc).resE).d 2 3 rfl ((c2, 0) : coneT (Qd β hβ hβc).resE 2) +
        @id ((coneCx (Qd β hβ hβc).resE).X 3)
          ((0, (truncSub (lo K S T) 2).mkQ u') : coneT (Qd β hβ hβc).resE 3) := by
    rw [hW]; abel
  refine (congrArg _ hsplit).trans ?_
  refine (LinearMap.map_add _ _ _).trans ?_
  rw [hDa]
  refine Eq.trans ?_ hz'.symm
  congr 1
  exact Prod.ext ha' hmk

end Main

end ZInQ.Contrib.OneProof.Ms7Mx.R17.PTTrace2
