import ZInQKernel.Contrib.OneProof.GenuineSelmerB.Core

/-!
# The degree-one map `ι` tied to the degree-one isomorphism of the central comparison

Manuscript `diophantine_zq.tex`, Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986):
the comparison `i : K₀ → R₀` is a quasi-isomorphism, and `z₀ = i(LmP)` (tex 3958–3962). In the
restated base-zero core the degree-one map `ι : H¹(K₀) → ℚ₂^N` was a free injective linear map,
not related to the degree-one isomorphism `H¹(K₀) ≃ H¹(R₀)` of the field `central`. Here it is
tied: `ι` is a cochain-level lift of the degree-one isomorphism `e₁`, i.e. every `ι x` is a cycle
of the central fibre and its class is `e₁ x` (`IotaTied`). Then:

* **`IotaTied.injective`** (PROVED): a tied `ι` is injective, so the field `hiota` is derived;
* `exists_iotaTied` (PROVED): tied lifts exist for every `e₁` (non-vacuity; all of them induce
  `e₁` on cohomology);
* `centralKummerDims_of` (PROVED): the field `central` from the dimensions, the isomorphisms in
  degrees `0, 2, 3` and the degree-one isomorphism `e₁` itself;
* `BaseZeroCoreChain.ofTied` (definition): the restated core from tied data, with `hiota` and the
  degree-one part of `central` derived from `e₁`;
* **`BaseZeroCoreChain.centralClass_eq`** (PROVED, tex 3958–3962): for a core built from tied data,
  the central cycle `z̄` is a cycle whose class is `e₁(L μ · κ_K(P))`, `κ_K` the genuine rational
  Kummer class and `L μ` the multiplier of the retained boundary (4.5): `z₀ = i(LmP)` in
  cohomology.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsLemma88

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.GenuineSelmerB

section Tie

variable {K : Type*} [Field K] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  {V : Type*} [AddCommGroup V] [Module K V] {N : ℕ}

/-- **`ι` tied to the degree-one isomorphism** `e₁ : V ≃ H¹(C)` (tex 3952–3962), through the
reindexing `r : ι₁ ≃ Fin N` of the degree-one basis: each `ι x`, read on `ι₁`, is a cycle and its
class is `e₁ x`. Definition. -/
structure IotaTied (C : FourCx K ι0 ι1 ι2 ι3) (e1 : V ≃ₗ[K] matH1 C) (r : ι1 ≃ Fin N)
    (iota : V →ₗ[K] (Fin N → K)) : Prop where
  /-- `ι x` is a cycle -/
  cycle : ∀ x, (iota x ∘ r) ∈ LinearMap.ker C.d1.mulVecLin
  /-- its class is `e₁ x` -/
  cls : ∀ x, (Submodule.Quotient.mk ⟨iota x ∘ r, cycle x⟩ : matH1 C) = e1 x

omit [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- **A tied `ι` is injective** (the field `hiota`). PROVED. -/
theorem IotaTied.injective {C : FourCx K ι0 ι1 ι2 ι3} {e1 : V ≃ₗ[K] matH1 C} {r : ι1 ≃ Fin N}
    {iota : V →ₗ[K] (Fin N → K)} (h : IotaTied C e1 r iota) : Function.Injective iota := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hc := h.cls x
  have h0 : (⟨iota x ∘ r, h.cycle x⟩ : LinearMap.ker C.d1.mulVecLin) = 0 := by
    ext a
    simp [hx]
  rw [h0, Submodule.Quotient.mk_zero] at hc
  exact e1.injective (hc.symm.trans e1.map_zero.symm)

omit [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- **Tied lifts exist** (non-vacuity of `IotaTied`): a linear section of the class map composed
with `e₁`. PROVED. -/
theorem exists_iotaTied (C : FourCx K ι0 ι1 ι2 ι3) (e1 : V ≃ₗ[K] matH1 C) (r : ι1 ≃ Fin N) :
    ∃ iota : V →ₗ[K] (Fin N → K), IotaTied C e1 r iota := by
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective
    (Submodule.mkQ ((LinearMap.range C.d0.mulVecLin).comap
      (LinearMap.ker C.d1.mulVecLin).subtype)) (Submodule.range_mkQ _)
  let lift : V →ₗ[K] (ι1 → K) := (LinearMap.ker C.d1.mulVecLin).subtype ∘ₗ σ ∘ₗ e1.toLinearMap
  let iota : V →ₗ[K] (Fin N → K) := (LinearMap.funLeft K K r.symm) ∘ₗ lift
  have hl : ∀ x, iota x ∘ r = lift x := by
    intro x
    funext a
    simp [iota, LinearMap.funLeft_apply]
  refine ⟨iota, fun x => ?_, fun x => ?_⟩
  · rw [hl]
    exact (σ (e1 x)).2
  · have hx : (⟨iota x ∘ r, by rw [hl]; exact (σ (e1 x)).2⟩ : LinearMap.ker C.d1.mulVecLin) =
        σ (e1 x) := by
      ext a
      exact congrFun (hl x) a
    rw [hx]
    exact LinearMap.congr_fun hσ (e1 x)

omit [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
/-- **The field `central` from its parts**, with the degree-one isomorphism `e₁` given as data
(tex 3952–3974). PROVED. -/
theorem centralKummerDims_of {C : FourCx K ι0 ι1 ι2 ι3}
    {K₀ : CochainComplex (ModuleCat.{0} K) ℤ}
    (dim0 : Module.finrank K (K₀.homology 0) = 0) (dim1 : Module.finrank K (K₀.homology 1) = 1)
    (dim2 : Module.finrank K (K₀.homology 2) = 1) (dim3 : Module.finrank K (K₀.homology 3) = 0)
    (e0 : K₀.homology 0 ≃ₗ[K] LinearMap.ker C.d0.mulVecLin) (e1 : K₀.homology 1 ≃ₗ[K] matH1 C)
    (e2 : K₀.homology 2 ≃ₗ[K] matH2 C) (e3 : K₀.homology 3 ≃ₗ[K] matH3 C) :
    CentralKummerDims C K₀ :=
  ⟨dim0, dim1, dim2, dim3, ⟨e0⟩, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩

end Tie

/-! ### The restated core from tied data -/

section Core

variable {ℓ : ℕ} {D : RCData ℓ} {Fam : Family} {hE : (Ecurve ℓ).IsElliptic} {K : Type} [Field K]
  [NumberField K] [DecidableEq K] {P : (curveOver ℓ K).toAffine.Point}

/-- **The restated base-zero core with `ι` tied to the degree-one isomorphism** (tex 3895–3986,
4330–4376). The chain fields and the Kummer data are those of `BaseZeroCoreChain`; the field
`central` is assembled from the dimensions and the isomorphisms, with the degree-one isomorphism
`e₁` as data; `ι` is tied to `e₁` and `hiota` is derived. Definition. -/
def BaseZeroCoreChain.ofTied {m0 m1 m2 : ℕ} (c : ℕ → ChainMat LamI m0 m1 m2)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n)
    (hprim : IsTExpansion ((fracChain c U).chainV (fracChain_holds c hU f n hs) 0) (D.uPrim Fam 0))
    (S : Set (HeightOneSpectrum (𝓞 K))) (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n))
    (hdiv : GlobalDivisionTowers S (curveOver ℓ K))
    (dim0 : Module.finrank ℚ_[2] ((kummerK0 hE K S hFull).homology 0) = 0)
    (dim1 : Module.finrank ℚ_[2] ((kummerK0 hE K S hFull).homology 1) = 1)
    (dim2 : Module.finrank ℚ_[2] ((kummerK0 hE K S hFull).homology 2) = 1)
    (dim3 : Module.finrank ℚ_[2] ((kummerK0 hE K S hFull).homology 3) = 0)
    (e0 : (kummerK0 hE K S hFull).homology 0 ≃ₗ[ℚ_[2]]
      LinearMap.ker (fourMap rhoT (baseCx c hU f n hs)).d0.mulVecLin)
    (e1 : (kummerK0 hE K S hFull).homology 1 ≃ₗ[ℚ_[2]] matH1 (fourMap rhoT (baseCx c hU f n hs)))
    (e2 : (kummerK0 hE K S hFull).homology 2 ≃ₗ[ℚ_[2]] matH2 (fourMap rhoT (baseCx c hU f n hs)))
    (e3 : (kummerK0 hE K S hFull).homology 3 ≃ₗ[ℚ_[2]] matH3 (fourMap rhoT (baseCx c hU f n hs)))
    (iota : kummerH1Q hE K S hFull →ₗ[ℚ_[2]] (Fin (baseRank m0 m1) → ℚ_[2]))
    (htie : IotaTied (fourMap rhoT (baseCx c hU f n hs)) e1 (Fintype.equivFin _) iota)
    (limit : InnerLimit45Base P (baseRank m0 m1) (centralCycle c U))
    (hkappa : ∀ Q, limit.kappa Q = iota (ratKummer hE K S hFull hdiv Q)) :
    BaseZeroCoreChain D Fam hE K P where
  m0 := m0
  m1 := m1
  m2 := m2
  c := c
  U := U
  hU := hU
  f := f
  n := n
  hs := hs
  hprim := hprim
  S := S
  hFull := hFull
  hdiv := hdiv
  central := centralKummerDims_of dim0 dim1 dim2 dim3 e0 e1 e2 e3
  iota := iota
  hiota := htie.injective
  limit := limit
  hkappa := hkappa

/-- **`z₀ = i(LmP)` in cohomology** (tex 3958–3962): for tied data, the central cycle `z̄`,
read on the degree-one basis, is a cycle of the central fibre, and its class is
`e₁(L μ · κ_K(P))`, with `κ_K` the genuine rational Kummer class and `L μ` the multiplier of the
retained boundary (4.5). PROVED. -/
theorem centralClass_eq {m0 m1 m2 : ℕ} {c : ℕ → ChainMat LamI m0 m1 m2} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} {f : FrobSeq LamI} {n : ℕ}
    {hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n}
    {S : Set (HeightOneSpectrum (𝓞 K))} {hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)}
    {hdiv : GlobalDivisionTowers S (curveOver ℓ K)}
    {e1 : (kummerK0 hE K S hFull).homology 1 ≃ₗ[ℚ_[2]] matH1 (fourMap rhoT (baseCx c hU f n hs))}
    {iota : kummerH1Q hE K S hFull →ₗ[ℚ_[2]] (Fin (baseRank m0 m1) → ℚ_[2])}
    (htie : IotaTied (fourMap rhoT (baseCx c hU f n hs)) e1 (Fintype.equivFin _) iota)
    (limit : InnerLimit45Base P (baseRank m0 m1) (centralCycle c U))
    (hkappa : ∀ Q, limit.kappa Q = iota (ratKummer hE K S hFull hdiv Q)) :
    ∃ hz : (centralCycle c U ∘ Fintype.equivFin _) ∈
        LinearMap.ker (fourMap rhoT (baseCx c hU f n hs)).d1.mulVecLin,
      (Submodule.Quotient.mk ⟨_, hz⟩ : matH1 (fourMap rhoT (baseCx c hU f n hs))) =
        e1 (((limit.L : ℚ_[2]) * (limit.mu : ℚ_[2])) • ratKummer hE K S hFull hdiv P) := by
  set y := ((limit.L : ℚ_[2]) * (limit.mu : ℚ_[2])) • ratKummer hE K S hFull hdiv P
  have hcc : centralCycle c U = iota y := by
    rw [limit.central, hkappa, map_smul]
    funext a
    simp [mul_assoc]
  refine ⟨by rw [hcc]; exact htie.cycle y, ?_⟩
  have h := htie.cls y
  convert h using 3
  rw [hcc]

end Core

end ZInQ.Contrib.OneProof.MsLemma88
