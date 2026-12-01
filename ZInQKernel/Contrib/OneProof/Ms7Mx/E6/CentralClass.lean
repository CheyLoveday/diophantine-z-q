import ZInQKernel.Contrib.OneProof.Ms7E6.Central.Pre

/-!
# Lemma 8.8 at a ring instance: the comparison and the central fibre facts separated

Manuscript `diophantine_zq.tex`, Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986) and
the proof of Proposition `ex:limits-uniform-lower-bound` (tex 4927–4934).

`Ms7E6.CentralComparisonPre C` asks, for some curve `E'`, support `S`, repair `Z`, point `Pt` and
multiplier `m`, the comparison `e₁(m • κ(Pt)) = cls` (this is `Ms7E6.CompCore C`) together with
`KummerCentralFacts`: `H⁰(K₀) = 0`, `dim H¹(K₀) ≤ 1`, `κ(Pt) ≠ 0` and `m ≠ 0`, for the rational
compact Kummer complex `K₀`. Its consumers read it only as `CompCore C` and as the three central
fibre facts `CentralFibreFacts` of the inner-limit model. Through the realization of the central
fibre by `K₀` (a quasi-isomorphism and linear equivalences on cohomology), the four statements
about `K₀`, `Pt` and `m` are equivalent, given the comparison, to the three fibre facts. Here:

* **`centralFibreFacts_realization_iff`** (PROVED): for a realization `R` of the central fibre by
  `K₀` and a class `κ` with `e₁ κ = cls`, the fibre facts hold iff `H⁰(K₀) = 0`,
  `dim H¹(K₀) ≤ 1` and `κ ≠ 0`;
* **`centralClassNonzeroQ_iff`** (PROVED): the fibre fact `cls` (the class of `z(0)` is not a
  boundary) is exactly `clsQ ≠ 0`, the nonvanishing of the central class;
* **`centralComparisonPre_iff`** (PROVED): `CentralComparisonPre C ↔ CompCore C ∧
  CentralFibreFacts C.limit`;
* **`centralComparisonPre_of_comp`** (PROVED): the adapter from the narrowed pair.

So the manuscript inputs behind `central` are the comparison `CompCore C` (Lemma 8.8) and the
three facts of the central fibre: `d0(0)` injective, central dimension one, and the nonvanishing of
the central class (tex 4928–4934, "at a known simple zero the ordinary class is nonzero").

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E6

open Matrix
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.RC.Limits (Lambda)
open ZInQ.Contrib.OneProof.GenuineSelmerB (matH1)
open ZInQ.Contrib.OneProof.MsLemma88 (CentralRealization)
open ZInQ.Contrib.OneProof.Ms3Eq35 (CentralFibreFacts CentralH0ZeroQ CentralClassNonzeroQ ev0Q)
open ZInQ.Contrib.OneProof.Ms7E6 (RICore CentralComparisonPre CompCore fibreQ clsQ
  centralFibreFacts_of_pre centralClassNonzeroQ_of_cls smul_ne_zero_of_field)

section Fibre

variable {a : Fin 4 → ℕ}

/-- **`d0(0)` has trivial kernel from the fibre fact `h0`.** Kind: PROVED. -/
theorem ker_d0_eq_bot_of_centralH0ZeroQ (c : FourModel Lambda a) (hc : c.Holds)
    (h : CentralH0ZeroQ c.d0) : LinearMap.ker (fibreQ c hc).d0.mulVecLin = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun y hy => ?_
  rw [Matrix.mulVecLin_apply] at hy
  exact h y hy

/-- **`dim H¹ ≤ 1` at the central fibre from central dimension one** (the converse of
`Ms7E6.dim1_of_finrank_matH1`, by rank–nullity). Kind: PROVED. -/
theorem finrank_matH1_le_of_dim1 (c : FourModel Lambda a) (hc : c.Holds)
    (h0 : LinearMap.ker (fibreQ c hc).d0.mulVecLin = ⊥)
    (h1 : a 1 ≤ (c.d1.map ev0Q).rank + a 0 + 1) :
    Module.finrank ℚ_[2] (matH1 (fibreQ c hc)) ≤ 1 := by
  classical
  let _ : HasRankNullity.{0, 0} ℚ_[2] := DivisionRing.hasRankNullity
  set C := fibreQ c hc
  set f0 := C.d0.mulVecLin
  set f1 := C.d1.mulVecLin
  set N := (LinearMap.range f0).comap (LinearMap.ker f1).subtype
  have hk1 : Module.finrank ℚ_[2] (LinearMap.range f1) +
      Module.finrank ℚ_[2] (LinearMap.ker f1) = a 1 := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]
  have hr1 : Module.finrank ℚ_[2] (LinearMap.range f1) = (c.d1.map ev0Q).rank := rfl
  have hk0 : Module.finrank ℚ_[2] (LinearMap.range f0) +
      Module.finrank ℚ_[2] (LinearMap.ker f0) = a 0 := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]
  have hz0 : Module.finrank ℚ_[2] (LinearMap.ker f0) = 0 := by
    rw [show LinearMap.ker f0 = ⊥ from h0, finrank_bot]
  have hle : LinearMap.range f0 ≤ LinearMap.ker f1 := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      C.d10, Matrix.zero_mulVec]
  have hN : Module.finrank ℚ_[2] N = Module.finrank ℚ_[2] (LinearMap.range f0) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hq : Module.finrank ℚ_[2] ((LinearMap.ker f1) ⧸ N) + Module.finrank ℚ_[2] N =
      Module.finrank ℚ_[2] (LinearMap.ker f1) := Submodule.finrank_quotient_add_finrank N
  have hH : Module.finrank ℚ_[2] (matH1 C) = Module.finrank ℚ_[2] ((LinearMap.ker f1) ⧸ N) := rfl
  omega

/-- **The fibre fact `cls` is the nonvanishing of the central class.** Kind: PROVED. -/
theorem centralClassNonzeroQ_iff (c : FourModel Lambda a) (hc : c.Holds) :
    CentralClassNonzeroQ c.d0 c.z ↔ clsQ c hc ≠ 0 := by
  refine ⟨fun h h0 => ?_, centralClassNonzeroQ_of_cls c hc⟩
  rw [clsQ, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  obtain ⟨y, hy⟩ := h0
  exact h y hy.symm

/-- **The three central fibre facts against a realization** (tex 3951–3974, 4927–4934): for a
realization `R` of the central fibre by `K₀` and a class `κ` of `H¹(K₀)` realizing the class of
`z(0)`, the fibre facts hold iff `H⁰(K₀) = 0`, `dim H¹(K₀) ≤ 1` and `κ ≠ 0`. Kind: PROVED. -/
theorem centralFibreFacts_realization_iff (c : FourModel Lambda a) (hc : c.Holds)
    {K₀ : CochainComplex (ModuleCat.{0} ℚ_[2]) ℤ}
    (R : CentralRealization (fibreQ c hc) K₀) (κ : K₀.homology 1)
    (hcls : R.e1 κ = clsQ c hc) :
    CentralFibreFacts c ↔ (Module.finrank ℚ_[2] (K₀.homology 0) = 0 ∧
      Module.finrank ℚ_[2] (K₀.homology 1) ≤ 1 ∧ κ ≠ 0) := by
  constructor
  · intro h
    have hker := ker_d0_eq_bot_of_centralH0ZeroQ c hc h.h0
    refine ⟨?_, ?_, ?_⟩
    · rw [((R.hi 0).trans R.f0).finrank_eq, hker, finrank_bot]
    · rw [R.e1.finrank_eq]
      exact finrank_matH1_le_of_dim1 c hc hker h.dim1
    · intro hκ
      apply (centralClassNonzeroQ_iff c hc).1 h.cls
      rw [← hcls, hκ, map_zero]
  · rintro ⟨d0, d1, hκ⟩
    exact Ms7E6.centralFibreFacts_of_realization c hc R d0 d1 κ hκ hcls

end Fibre

open scoped PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {r : RingInstance W}

/-- **The comparison with the facts from the comparison and the central fibre facts** (tex
3895–3986, 4927–4934): the facts about `C_K ⊗ ℚ₂`, the point and the multiplier are read off the
realization of the comparison. Kind: PROVED. -/
theorem centralComparisonPre_of_comp {C : RICore r} (hcomp : CompCore C)
    (hf : CentralFibreFacts C.limit) : CentralComparisonPre C := by
  obtain ⟨E', hE', hD, S, hFull, hdiv, Z, hst, Pt, m, hE, hcls⟩ := hcomp
  obtain ⟨d0, d1, hκ⟩ := (centralFibreFacts_realization_iff C.limit C.limit_holds
    (Z.toRealization C.hU C.fibre_d0_eq C.fibre_d1_eq C.fibre_d2_eq) _ hcls).1 hf
  refine ⟨E', hE', hD, S, hFull, hdiv, Z, hst, Pt, m, hE, hcls, ⟨d0, d1, ?_, ?_⟩⟩
  · intro hp
    apply hκ
    rw [hp, smul_zero]
  · intro hm
    apply hκ
    rw [hm, zero_smul]

/-- **The split of Lemma 8.8 at the instance**: the comparison with the facts about `C_K ⊗ ℚ₂`
is the comparison together with the three central fibre facts. Kind: PROVED. -/
theorem centralComparisonPre_iff (C : RICore r) :
    CentralComparisonPre C ↔ CompCore C ∧ CentralFibreFacts C.limit :=
  ⟨fun h => ⟨h.comp, centralFibreFacts_of_pre h⟩, fun h => centralComparisonPre_of_comp h.1 h.2⟩

/-- **The nonvanishing of the central class at the instance** is the fibre fact `cls`.
Kind: PROVED. -/
theorem cls_ne_zero_iff (C : RICore r) :
    CentralClassNonzeroQ C.limit.d0 C.limit.z ↔ C.cls ≠ 0 :=
  centralClassNonzeroQ_iff C.limit C.limit_holds

/-- **The central class is nonzero, from the comparison with the facts.** Kind: PROVED. -/
theorem cls_ne_zero_of_pre {C : RICore r} (h : CentralComparisonPre C) : C.cls ≠ 0 :=
  (cls_ne_zero_iff C).1 (centralFibreFacts_of_pre h).cls

end ZInQ.Contrib.OneProof.Ms7Mx.E6
