import ZInQKernel.Contrib.OneProof.MsEq35.Package
import ZInQKernel.Contrib.OneProof.Ms3Eq35.TLimit

/-!
# Residual `H⁰` and `H³` of the limit model, after inverting `t`

Manuscript `diophantine_zq.tex`: Lemma `ex:limits-kernel-detection` (tex 4767–4772: "To
eliminate residual invariants, use moving-prime inertia: its scalar difference is `t`, invertible
in `𝔽₂((t))`"), Lemma `ex:arith-conjugate-duality` (tex 2765–2777: `C_U(M_i) ≃
RHom(C_{U^⊥}(M_i^*(1)), R_i)[-3]`), Lemma `ex:limits-inner-limit` (tex 4391–4448) and the proof of
Proposition `ex:limits-uniform-lower-bound` (tex 4927–4934: "Over `Λ_{(t)}` cancel the
degree-zero and degree-three disks").

**Which fibre.** The residual claims `resH0`, `resH3` of the ring-instance package
(`ResLeftInv`, `ResRightInv` over the local ring `Λ_{(2)}`) are statements modulo the maximal
ideal `2 Λ_{(2)}`, whose residue field is `Frac(𝔽₂[[t]]) = 𝔽₂((t))`: `t` is a unit of `Λ_{(2)}`
(**`isUnit_X_lambdaTwo`**). They are therefore exactly the text's vanishing "after inverting
`t`", and are NOT the residual vanishing at a finite stage `A_s/𝔪 = 𝔽₂`, where `h⁰ = 2`.

**Their stage form.** At a finite stage `A_s` the text's two arguments give:
* `StageH0SplitT` (tex 4767–4772): `d⁰` of the genuine stage complex has a left inverse up to
  `t`: an `A_s`-linear `E` with `E ∘ d⁰ = t·1` (evaluation at moving-prime inertia, where the
  coefficient character is `(1 + t)^{ξ_s}` with `ξ_s` onto, so the scalar difference is `t`);
* `StageH3KilledT` (tex 2765–2777 with 4767–4772): `t` kills `H³` of the genuine stage complex
  (by duality `H³` is dual to `H⁰` of the conjugate dual complex, killed by `t` for the same
  reason).
These are recorded as statements (manuscript inputs).

PROVED here:
* `matIn_smul_id`, **`model_leftInvUpToT`**, **`model_rightInvUpToT`**: the stage statements pass
  to every retained finite free model (`p ∘ E ∘ i`, and lifts of `t`-preimages);
* **`resH0_of_stage`**, **`resH3_of_stage`**: on `U`-many stages they give `resH0`, `resH3` of
  the limit model over `Λ_{(2)}`, through the ultralimit (`ulim_leftInvUpToT`) and the inversion
  of `t` in `Λ_{(2)}`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Eq35

open Matrix Filter PowerSeries
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (Lambda ulimMat stageIdeal GRetract)
open ZInQ.Manuscript.RC.Rings (LambdaTwo)
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open scoped PowerSeries.WithPiTopology

/-! ### `t` at a stage and in `Λ_{(2)}` -/

/-- **The element `t` of the stage ring** `A_s = Λ/(2^s, t^s)`. Kind: definition. -/
abbrev tS (s : ℕ) : StageRing s := Ideal.Quotient.mk (stageIdeal s) (X : Lambda)

/-- `t ∉ (2)` in `Λ`. Kind: PROVED. -/
theorem X_not_mem_span_two : (X : Lambda) ∉ Ideal.span {(2 : Lambda)} := by
  intro h
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 h
  have e := congrArg (PowerSeries.coeff 1) hf
  rw [show (2 : Lambda) = PowerSeries.C (2 : ℤ_[2]) from (map_ofNat _ 2).symm,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_one_X] at e
  have h2 : IsUnit (2 : ℤ_[2]) := isUnit_iff_exists_inv'.2 ⟨_, e⟩
  have hn : ¬ IsUnit ((2 : ℕ) : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_p]
    norm_num
  exact hn (by exact_mod_cast h2)

/-- **`t` is a unit of `Λ_{(2)}`**: the residue field of `Λ_{(2)}` is `𝔽₂((t))`, where `t` is
invertible (tex 4767–4772). Kind: PROVED. -/
theorem isUnit_X_lambdaTwo : IsUnit (algebraMap Lambda LambdaTwo (X : Lambda)) :=
  (IsLocalization.AtPrime.isUnit_to_map_iff LambdaTwo (Ideal.span {(2 : Lambda)}) X).2
    X_not_mem_span_two

/-! ### The stage statements -/

section Stage

variable {s : ℕ}

/-- **Residual `H⁰` eliminated by moving-prime inertia, at a finite stage** (tex 4767–4772):
the differential `d⁰` of the genuine stage complex has a left inverse up to `t`. Kind: definition
(a statement; a manuscript input). -/
def StageH0SplitT (C : GCx (StageRing s)) : Prop :=
  ∃ E : C.X 1 →ₗ[StageRing s] C.X 0, E ∘ₗ C.d 0 1 (by norm_num) = tS s • LinearMap.id

/-- **`t` kills `H³` at a finite stage** (tex 2765–2777, 4767–4772): every degree-three cycle of
the genuine stage complex becomes a boundary after multiplication by `t`. Kind: definition
(a statement; a manuscript input). -/
def StageH3KilledT (C : GCx (StageRing s)) : Prop :=
  ∀ x : C.X 3, C.d 3 4 (by norm_num) x = 0 → ∃ w : C.X 2, tS s • x = C.d 2 3 (by norm_num) w

end Stage

/-! ### Transfer to a retained model -/

section Model

variable {A : Type} [CommRing A] {C : GCx A} {a : Fin 4 → ℕ}

/-- The matrix of `c • id` in one basis. Kind: PROVED. -/
theorem matIn_smul_id {V : Type} [AddCommGroup V] [Module A V] {ι : Type} [Fintype ι]
    [DecidableEq ι] (e : V ≃ₗ[A] (ι → A)) (c : A) :
    matIn e e (c • LinearMap.id) = c • (1 : Matrix ι ι A) := by
  have h : e.toLinearMap ∘ₗ (c • LinearMap.id) ∘ₗ e.symm.toLinearMap = c • LinearMap.id := by
    ext v i
    simp
  rw [matIn, h, map_smul, LinearMap.toMatrix'_id]

/-- **A left inverse up to `c` of `d⁰` passes to a retained model** (tex 4436–4440: transport by
`f ↦ p f i`). Kind: PROVED. -/
theorem model_leftInvUpToT
    (RM : RetainedModel C (Fin (a 0)) (Fin (a 1)) (Fin (a 2)) (Fin (a 3))) (c : A)
    (E : C.X 1 →ₗ[A] C.X 0) (hE : E ∘ₗ C.d 0 1 (by norm_num) = c • LinearMap.id) :
    ∃ B : Matrix (Fin (a 0)) (Fin (a 1)) A,
      B * (retainedFour RM 0 0).d0 = c • (1 : Matrix (Fin (a 0)) (Fin (a 0)) A) := by
  refine ⟨matIn RM.b.e1 RM.b.e0 (RM.R.p.f 0 0 rfl ∘ₗ E ∘ₗ RM.R.i.f 1 1 rfl), ?_⟩
  simp only [retainedFour]
  rw [matIn_comp]
  have h : (RM.R.p.f 0 0 rfl ∘ₗ E ∘ₗ RM.R.i.f 1 1 rfl) ∘ₗ RM.Y.d 0 1 (by norm_num) =
      c • LinearMap.id := by
    ext y
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, LinearMap.id_coe,
      id_eq]
    have hc := RM.R.i.comm 0 1 0 1 rfl (by norm_num) (by norm_num) rfl y
    rw [hc]
    have hE' := congrArg (fun f => f (RM.R.i.f 0 0 rfl y)) hE
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, LinearMap.id_coe,
      id_eq] at hE'
    rw [hE', map_smul, RM.R.p_i]
  rw [h, matIn_smul_id]

/-- **`t` killing `H³` passes to a retained model as a right inverse up to `c` of `d²`**
(tex 4391–4440): every element of the top term of the model is a cycle (the model vanishes in
degree four), its image is killed by `c` in cohomology, and projecting a preimage gives a column
of the right inverse. Kind: PROVED. -/
theorem model_rightInvUpToT
    (RM : RetainedModel C (Fin (a 0)) (Fin (a 1)) (Fin (a 2)) (Fin (a 3))) (c : A)
    (hC : ∀ x : C.X 3, C.d 3 4 (by norm_num) x = 0 → ∃ w : C.X 2,
      c • x = C.d 2 3 (by norm_num) w) :
    ∃ F : Matrix (Fin (a 2)) (Fin (a 3)) A,
      (retainedFour RM 0 0).d2 * F = c • (1 : Matrix (Fin (a 3)) (Fin (a 3)) A) := by
  have hcol : ∀ j : Fin (a 3), ∃ w : C.X 2,
      c • RM.R.i.f 3 3 rfl (RM.b.e3.symm (Pi.single j 1)) = C.d 2 3 (by norm_num) w := by
    intro j
    apply hC
    have hc := RM.R.i.comm 3 4 3 4 rfl (by norm_num) (by norm_num) rfl
      (RM.b.e3.symm (Pi.single j 1))
    rw [← hc, RM.b.hi (RM.Y.d 3 4 (by norm_num) _), map_zero]
  choose w hw using hcol
  refine ⟨Matrix.of fun i j => RM.b.e2 (RM.R.p.f 2 2 rfl (w j)) i, ?_⟩
  refine Matrix.ext fun i j => ?_
  have hcolj : (retainedFour RM 0 0).d2 *ᵥ (fun i => RM.b.e2 (RM.R.p.f 2 2 rfl (w j)) i) =
      c • Pi.single j 1 := by
    change matIn RM.b.e2 RM.b.e3 (RM.Y.d 2 3 (by norm_num)) *ᵥ RM.b.e2 (RM.R.p.f 2 2 rfl (w j))
      = _
    rw [matIn_mulVec]
    have hp := RM.R.p.comm 2 3 2 3 rfl (by norm_num) (by norm_num) rfl (w j)
    rw [← hp, ← hw j, map_smul, RM.R.p_i, map_smul, LinearEquiv.apply_symm_apply]
  have := congrFun hcolj i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [this, Pi.single_apply]

end Model

/-! ### Through the inner limit -/

section Limit

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {h k : ℤ}

/-- The image of a lifted matrix product in the stage ring. Kind: PROVED. -/
theorem mk_lift_mul_sub {s : ℕ} {m n : ℕ} (B : Matrix (Fin n) (Fin m) (StageRing s))
    (d : Matrix (Fin m) (Fin n) (StageRing s))
    (hB : B * d = tS s • (1 : Matrix (Fin n) (Fin n) (StageRing s))) :
    ∀ i j, (B.map (liftΛ s) * d.map (liftΛ s) - (X : Lambda) • (1 : Matrix (Fin n) (Fin n)
      Lambda)) i j ∈ stageIdeal s := by
  intro i j
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hA : (B.map (liftΛ s)).map (Ideal.Quotient.mk (stageIdeal s)) = B := by
    ext a b; simp [mk_liftΛ]
  have hB' : (d.map (liftΛ s)).map (Ideal.Quotient.mk (stageIdeal s)) = d := by
    ext a b; simp [mk_liftΛ]
  have e1 : Ideal.Quotient.mk (stageIdeal s) ((B.map (liftΛ s) * d.map (liftΛ s)) i j) =
      (B * d) i j := by
    rw [RingHom.map_matrix_mul, hA, hB']
  have e2 : Ideal.Quotient.mk (stageIdeal s) (((X : Lambda) • (1 : Matrix (Fin n) (Fin n) Lambda)) i j)
      = (tS s • (1 : Matrix (Fin n) (Fin n) (StageRing s))) i j := by
    by_cases hij : i = j <;> simp [hij]
  rw [Matrix.sub_apply, map_sub, e1, e2, hB, sub_self]

/-- The image of a lifted matrix product in the stage ring (right version). Kind: PROVED. -/
theorem mk_lift_mul_sub' {s : ℕ} {m n : ℕ} (d : Matrix (Fin m) (Fin n) (StageRing s))
    (F : Matrix (Fin n) (Fin m) (StageRing s))
    (hF : d * F = tS s • (1 : Matrix (Fin m) (Fin m) (StageRing s))) :
    ∀ i j, (d.map (liftΛ s) * F.map (liftΛ s) - (X : Lambda) • (1 : Matrix (Fin m) (Fin m)
      Lambda)) i j ∈ stageIdeal s := by
  intro i j
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hA : (d.map (liftΛ s)).map (Ideal.Quotient.mk (stageIdeal s)) = d := by
    ext a b; simp [mk_liftΛ]
  have hB' : (F.map (liftΛ s)).map (Ideal.Quotient.mk (stageIdeal s)) = F := by
    ext a b; simp [mk_liftΛ]
  have e1 : Ideal.Quotient.mk (stageIdeal s) ((d.map (liftΛ s) * F.map (liftΛ s)) i j) =
      (d * F) i j := by
    rw [RingHom.map_matrix_mul, hA, hB']
  have e2 : Ideal.Quotient.mk (stageIdeal s) (((X : Lambda) • (1 : Matrix (Fin m) (Fin m) Lambda)) i j)
      = (tS s • (1 : Matrix (Fin m) (Fin m) (StageRing s))) i j := by
    by_cases hij : i = j <;> simp [hij]
  rw [Matrix.sub_apply, map_sub, e1, e2, hF, sub_self]

variable (P : RIPresentation ℓ h k) (dec : ∀ s, DecidableEq (Places P.K (P.S₀ s)))
  (a : Fin 4 → ℕ) (G : Set ℕ)
  (RM : ∀ s, s ∈ G → letI := dec s
    RetainedModel (riCx P s) (Fin (a 0)) (Fin (a 1)) (Fin (a 2)) (Fin (a 3)))
  (x : ∀ s, s ∈ G → letI := dec s; ((riCx P s).X 1 : Type))
  (lam : ∀ s, s ∈ G → Fin (a 2) → StageRing s) (U : Ultrafilter ℕ)

/-- **Residual `H⁰ = 0` of the limit model over `Λ_{(2)}`** (tex 4767–4772, 4444–4448) from the
stage statement at `U`-many stages. Kind: PROVED. -/
theorem resH0_of_stage (hU : (U : Filter ℕ) ≤ cofinite) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (hH0 : ∀ᶠ s in (U : Filter ℕ), letI := dec s; StageH0SplitT (riCx P s)) :
    ResLeftInv ((limitModel (stageSeq P dec a G RM x lam) U).map
      (algebraMap Lambda LambdaTwo)).d0 := by
  classical
  have hB : ∀ s (hs : s ∈ G ∧ (letI := dec s; StageH0SplitT (riCx P s))),
      ∃ B : Matrix (Fin (a 0)) (Fin (a 1)) (StageRing s),
      B * (retainedFour (RM s hs.1) (x s hs.1) (lam s hs.1)).d0 = tS s • 1 := by
    intro s hs
    let _ := dec s
    obtain ⟨E, hE⟩ := hs.2
    exact model_leftInvUpToT (RM s hs.1) (tS s) E hE
  choose B hBspec using hB
  let Bl : ℕ → Matrix (Fin (a 0)) (Fin (a 1)) Lambda := fun s =>
    if hs : s ∈ G ∧ (letI := dec s; StageH0SplitT (riCx P s)) then (B s hs).map (liftΛ s) else 0
  have hlim := ulim_leftInvUpToT U hU (fun s => (stageSeq P dec a G RM x lam s).d0) Bl
    ((hG.and hH0).mono fun s hs => by
      simp only [Bl, stageSeq, hs, and_self, ↓reduceDIte]
      exact mk_lift_mul_sub _ _ (hBspec s hs))
  obtain ⟨L, hL⟩ := leftInv_of_upToT (algebraMap Lambda LambdaTwo) isUnit_X_lambdaTwo hlim
  refine ⟨L, fun i j => ?_⟩
  have e : L * ((limitModel (stageSeq P dec a G RM x lam) U).map
      (algebraMap Lambda LambdaTwo)).d0 = 1 := hL
  rw [e, sub_self]
  exact Ideal.zero_mem _

/-- **Residual `H³ = 0` of the limit model over `Λ_{(2)}`** (tex 2765–2777, 4767–4772,
4444–4448) from the stage statement at `U`-many stages. Kind: PROVED. -/
theorem resH3_of_stage (hU : (U : Filter ℕ) ≤ cofinite) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (hH3 : ∀ᶠ s in (U : Filter ℕ), letI := dec s; StageH3KilledT (riCx P s)) :
    ResRightInv ((limitModel (stageSeq P dec a G RM x lam) U).map
      (algebraMap Lambda LambdaTwo)).d2 := by
  classical
  have hF : ∀ s (hs : s ∈ G ∧ (letI := dec s; StageH3KilledT (riCx P s))),
      ∃ F : Matrix (Fin (a 2)) (Fin (a 3)) (StageRing s),
      (retainedFour (RM s hs.1) (x s hs.1) (lam s hs.1)).d2 * F = tS s • 1 := by
    intro s hs
    let _ := dec s
    exact model_rightInvUpToT (RM s hs.1) (tS s) hs.2
  choose F hFspec using hF
  let Fl : ℕ → Matrix (Fin (a 2)) (Fin (a 3)) Lambda := fun s =>
    if hs : s ∈ G ∧ (letI := dec s; StageH3KilledT (riCx P s)) then (F s hs).map (liftΛ s) else 0
  have hlim := ulim_rightInvUpToT U hU (fun s => (stageSeq P dec a G RM x lam s).d2) Fl
    ((hG.and hH3).mono fun s hs => by
      simp only [Fl, stageSeq, hs, and_self, ↓reduceDIte]
      exact mk_lift_mul_sub' _ _ (hFspec s hs))
  obtain ⟨Rt, hR⟩ := rightInv_of_upToT (algebraMap Lambda LambdaTwo) isUnit_X_lambdaTwo hlim
  refine ⟨Rt, fun i j => ?_⟩
  have e : ((limitModel (stageSeq P dec a G RM x lam) U).map
      (algebraMap Lambda LambdaTwo)).d2 * Rt = 1 := hR
  rw [e, sub_self]
  exact Ideal.zero_mem _

end Limit

end ZInQ.Contrib.OneProof.Ms3Eq35
