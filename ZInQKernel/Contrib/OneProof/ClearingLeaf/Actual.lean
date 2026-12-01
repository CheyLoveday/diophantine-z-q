import ZInQKernel.Contrib.OneProof.RC.Wiring.ClearingFull
import ZInQKernel.Contrib.OneProof.RC.Central.Correction
import ZInQKernel.Contrib.OneProof.ClearingLeaf.LambdaBlock

/-!
# The clearing leaf with its data bound to the actual objects

The leaf `ClearingInputsG3Q2` (`RC/Wiring/ClearingFull.lean`) existentially quantifies a number
field `K`, the local blocks `A_v`, the exponents `d_v`, the units `v_v`, the corrections `w_v`, the
cycle `z`, the functional `λ` and the correction `η`, and it is met by a degenerate model when the
corrected coordinates vanish (`clearingInputsG3Q2_of_zero`). `ClearingInputsG3Q2Actual` binds:

* `K = ℚ(√k)` for the final companion `k = D.kfin` (`finrank ℚ K = 2`, `α² = k`, `k` not a
  rational square);
* at every new place `v` a `Λ`-adic Frobenius `Φ_v ∈ M₂(Λ)` with `Φ_v ≡ (1 + t)^{ε_v} · I₂ (mod 2)`,
  the two new places over one prime of the family carrying opposite exponents (the conjugate graph
  places `w, w̄`); the local block of the model is `A_v = Φ_v − q_v` (after the identification of
  the block index with `Fin 2`), `d_v = 2`, `v_v = (1 + t)^{ε_v − 1}`, and `q_v` is the residue
  cardinality of the model; then `w_v` is forced (`ActualAt.w_eq`) and the reduction of `Φ_v`
  modulo `ρ` is the actual Frobenius on `M₀` (`ActualAt.frob_map_rho`);
* the correction `η = ∏_{q ∈ Q} (1 + v_q (1 + g_q))` with `g_q ∈ G` the inertia element of `q`
  (`sgnChar x g_q = (−1)^{λ_q(x)}`, `sgnChar_inertiaElt`), and the corrected coordinate
  factored as `ũ_x = η_x u_{rel,x}` with `u_{rel,x}` the Knudsen–Mumford coordinate of the
  pre-cancellation complex at `[z] ⊗ [λ]` where `Δ_x ≠ 0`.

`clearingInputsG3Q2_of_actual` projects to the leaf. Not bound here (remaining): the provenance of
`z`, `λ` (the actual cycle and the paired functional), of `v_q` (the scalar `l_q / e_q²`), of the
Galois comparison fields of `Identification3` (the family Selmer complex, the full-condition and
unramified support complexes, the tame models), the central Smith form and the budget.

**Classification.** Definitions; PROVED projections and consequences.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.ClearingLeaf

open Matrix NumberField IsDedekindDomain ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup evK sgnChar uK aug)
open ZInQ.Manuscript.RC.SelmerComplex (NewPlaces)

/-- **The inertia element `g_q ∈ G = 𝔽₂^b` of the prime `q`**: the vector dual to the linear form
`λ_q`, `(g_q)_i = λ_q(e_i)`. -/
def inertiaElt (F : Family) (q : ℕ) : SignGroup F.b :=
  Multiplicative.ofAdd fun i => F.lam q (fun j => if i = j then 1 else 0)

/-- **`x(g_q) = (−1)^{λ_q(x)}`** (PROVED). -/
theorem sgnChar_inertiaElt (F : Family) (q : ℕ) (x : Addr F.b) :
    sgnChar x (inertiaElt F q) = if F.lam q x = 0 then 1 else -1 := by
  simp only [sgnChar, inertiaElt, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [(F.lam q).pi_apply_eq_sum_univ x]
  simp [smul_eq_mul]

/-- **The universal correction of the family** `η = ∏_{q ∈ Q} (1 + v_q (1 + g_q)) ∈ 𝒪[G]`. -/
def etaOf (F : Family) (vq : ℕ → MonoidAlgebra OO (SignGroup F.b)) :
    MonoidAlgebra OO (SignGroup F.b) :=
  Central.eta F.Q vq fun q => MonoidAlgebra.of OO (SignGroup F.b) (inertiaElt F q)

/-- **The actual clearing data at one final family** (see the module docstring). -/
structure ActualAt {ℓ : ℕ} (D : RCData ℓ) (K : Type) [Field K] [NumberField K]
    (dK hK cE tK : ℕ) (F : Family) where
  S : Set (HeightOneSpectrum (𝓞 K))
  S' : Set (HeightOneSpectrum (𝓞 K))
  hS : S ⊆ S'
  [fN : Fintype (NewPlaces K S S')]
  [dN : DecidableEq (NewPlaces K S S')]
  /-- the full-condition identification with two conjugate new places over each prime -/
  M : Identification3Q2 K S S' hS F dK hK cE tK
  /-- the `Λ`-adic Frobenius matrices at the new places -/
  L : FrobeniusBlocks (NewPlaces K S S')
  /-- the block index is the rank-two index -/
  eι : M.ιn ≃ Fin 2
  /-- the local block is `Φ_v − q_v` -/
  hA : ∀ v, (M.A v).submatrix eι.symm eι.symm = L.A v
  hdq : ∀ v, M.dq v = L.dq v
  hv : ∀ v, M.v v = L.v v
  /-- the residue cardinality of the model is that of the Frobenius data -/
  hqq : ∀ v, M.qq v = L.qq v
  /-- the two new places over one prime are conjugate: opposite exponents -/
  hconj : ∀ v w, M.below v = M.below w → v ≠ w → L.ε w = -L.ε v
  /-- the cycle and the functional of the pre-cancellation complex -/
  z : (M.C.map (φO F.b)).D1 ⊕ (M.C.map (φO F.b)).N → MonoidAlgebra OO (SignGroup F.b)
  lam : (M.C.map (φO F.b)).D2 ⊕ (M.C.map (φO F.b)).N → MonoidAlgebra OO (SignGroup F.b)
  hz : (M.C.map (φO F.b)).toFour.d1 *ᵥ z = 0
  hlam : lam ᵥ* (M.C.map (φO F.b)).toFour.d1 = 0
  /-- the scalars `v_q` of the correction -/
  vq : ℕ → MonoidAlgebra OO (SignGroup F.b)
  /-- the relative coordinate `u_rel` -/
  urel : Addr F.b → FractionRing OO
  /-- `ũ = η u_rel` with the universal correction `η` -/
  hη : ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep D F e g →
    ∀ x, uK (e x) (g x) = evK (sgnChar x) (etaOf F vq) * urel x
  /-- `u_rel` is the Knudsen–Mumford coordinate of `[z] ⊗ [λ]` where `Δ_x ≠ 0` -/
  hrel : ∀ x : Addr F.b, evK (sgnChar x) M.toIdentification3.toIdentification.B.Δ ≠ 0 →
    urel x = kmCoord (Cev3 (M.C.map (φO F.b)) x).toFour (evK (sgnChar x) ∘ z)
      (evK (sgnChar x) ∘ lam) (hzev3 hz x) (hlamev3 hlam x)
      (σFull M.C.m0 M.C.m1 M.C.m2 M.C.N)

attribute [instance] ActualAt.fN ActualAt.dN

/-- **The clearing leaf with its data bound to the actual objects** (spec; see the module
docstring). -/
def ClearingInputsG3Q2Actual {ℓ : ℕ} (D : RCData ℓ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : K) (dK hK cE tK : ℕ),
    Module.finrank ℚ K = 2 ∧ α ^ 2 = (D.kfin : K) ∧ ¬ IsSquare (D.kfin : ℚ) ∧
    ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F → Nonempty (ActualAt D K dK hK cE tK F)

namespace ActualAt

variable {ℓ : ℕ} {D : RCData ℓ} {K : Type} [Field K] [NumberField K] {dK hK cE tK : ℕ}
  {F : Family} (X : ActualAt D K dK hK cE tK F)

/-- **The coordinate identification of the leaf** (PROVED: `ũ_x = η_x u_{rel,x}` and
`u_{rel,x} = kmCoord`). -/
theorem origCoordLink3 :
    OrigCoordLink3 D F X.M.toIdentification3 X.z X.lam X.hz X.hlam (etaOf F X.vq) := by
  intro e g hrep x hΔ
  rw [X.hη e g hrep x, X.hrel x hΔ]

/-- **The local determinant of the model** (PROVED):
`det A_v = t² · (1 + t)^{ε_v − 1} + 2 w_v`. -/
theorem det_A (v : NewPlaces K X.S X.S') :
    (X.M.A v).det = (PowerSeries.X : Lam) ^ 2 * ((uLam ^ (X.L.ε v - 1) : Lamˣ) : Lam) +
      2 * X.L.w v := by
  have h := congrArg Matrix.det (X.hA v)
  rw [Matrix.det_submatrix_equiv_self] at h
  rw [h]
  exact X.L.hdet v

/-- **The correction `w_v` of the model is forced** (PROVED). -/
theorem w_eq (v : NewPlaces K X.S X.S') : X.M.w v = X.L.w v := by
  refine X.L.w_unique v _ ?_
  have h := congrArg Matrix.det (X.hA v)
  rw [Matrix.det_submatrix_equiv_self] at h
  rw [← h, X.M.hdet v, X.hdq v, X.hv v]

/-- **The two conjugate places over one prime** (PROVED): the product of the two local
determinants is `≡ t⁴ / (1 + t)² (mod 2)`. -/
theorem det_pair (v w : NewPlaces K X.S X.S') (hb : X.M.below v = X.M.below w) (hvw : v ≠ w) :
    ∃ W : Lam, (X.M.A v).det * (X.M.A w).det =
      PowerSeries.X ^ 4 * ((uLam⁻¹ : Lamˣ) : Lam) ^ 2 + 2 * W := by
  have dv := congrArg Matrix.det (X.hA v)
  have dw := congrArg Matrix.det (X.hA w)
  rw [Matrix.det_submatrix_equiv_self] at dv dw
  rw [dv, dw]
  have hq : X.L.qq v = X.L.qq w := by
    rw [← X.hqq v, ← X.hqq w, X.M.hqq v, X.M.hqq w, hb]
  have hc := X.hconj v w hb hvw
  rcases X.L.hε v with h1 | h1
  · exact X.L.det_pair v w h1 (by rw [hc, h1]) hq
  · obtain ⟨W, hW⟩ := X.L.det_pair w v (by rw [hc, h1]; norm_num) h1 hq.symm
    exact ⟨W, by rw [mul_comm]; exact hW⟩

/-- **The reduction of the `Λ`-adic Frobenius modulo `ρ` is the actual Frobenius on `M₀`**
(PROVED from the model's `hA`). -/
theorem frob_map_rho (v : NewPlaces K X.S X.S') :
    (X.L.Φ v).map X.M.ρ =
      (LinearMap.toMatrix (X.M.bas v) (X.M.bas v) (X.M.Φq v)).submatrix X.eι.symm X.eι.symm := by
  have hΦ : X.L.Φ v = X.L.A v + ((X.L.qq v : ℕ) : Lam) • 1 := by
    unfold FrobeniusBlocks.A; abel
  have hAm := X.M.hA v
  rw [hΦ, ← X.hA v]
  ext i j
  have h := congrFun (congrFun hAm (X.eι.symm i)) (X.eι.symm j)
  simp only [Matrix.map_apply, map_sub, map_smul, LinearMap.toMatrix_id, Matrix.sub_apply,
    Matrix.smul_apply] at h
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    map_add, h, ← X.hqq v]
  by_cases hij : i = j
  · subst hij
    simp
  · have hij' : X.eι.symm i ≠ X.eι.symm j := fun e => hij (X.eι.symm.injective e)
    simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij']

end ActualAt

/-- **The leaf from its actual form** (PROVED: forget the bindings). -/
theorem clearingInputsG3Q2_of_actual {ℓ : ℕ} {D : RCData ℓ} (h : ClearingInputsG3Q2Actual D) :
    ClearingInputsG3Q2 D := by
  obtain ⟨K, _, _, _, dK, hK, cE, tK, -, -, -, hF⟩ := h
  refine ⟨K, inferInstance, inferInstance, dK, hK, cE, tK, fun Co Ce F hFam => ?_⟩
  obtain ⟨X⟩ := hF Co Ce F hFam
  exact ⟨X.S, X.S', X.hS, inferInstance, inferInstance, X.M, X.z, X.lam, X.hz, X.hlam,
    etaOf F X.vq, X.origCoordLink3⟩

/-- **`RCSteps.clearing` from the actual leaf and height-one regularity** (PROVED). -/
theorem clearingTarget_of_actual {ℓ : ℕ} (D : RCData ℓ) (h1 : HeightOneTarget D)
    (h : ClearingInputsG3Q2Actual D) : ClearingTarget D :=
  clearingTarget_of_G3Q2 D h1 (clearingInputsG3Q2_of_actual h)

/-- **The cancellation core with its local blocks filled by Frobenius data** (the fields `A`, `dq`,
`hd`, `v`, `w`, `hdet` from `FrobeniusBlocks`; the remaining fields are passed through). -/
def FrobeniusBlocks.toFullCore {Qn : Type} [Fintype Qn] [DecidableEq Qn] {b dK hK cE tK : ℕ}
    (L : FrobeniusBlocks Qn) (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (eN : C.N ≃ Fin 2 × Qn)
    (hB0 : (C.B.submatrix eN.symm eN.symm).map aug = Matrix.blockDiagonal L.A)
    (hT0 : C.T.map (augR b) = 0) (hY0 : C.Y.map (augR b) = 0)
    (s : (i : ℕ) → Fin (((C.map (augR b)).old hY0 hT0).mi i) → ℤ_[2])
    (s_ne : ∀ i j, s i j ≠ 0)
    (central_full :
      ((C.map (augR b)).old hY0 hT0).d0.map PowerSeries.constantCoeff =
          (smithForm C.m0 C.m1 C.m2 (s 0) (s 1) (s 2)).d0 ∧
        ((C.map (augR b)).old hY0 hT0).d1.map PowerSeries.constantCoeff =
          (smithForm C.m0 C.m1 C.m2 (s 0) (s 1) (s 2)).d1 ∧
        ((C.map (augR b)).old hY0 hT0).d2.map PowerSeries.constantCoeff =
          (smithForm C.m0 C.m1 C.m2 (s 0) (s 1) (s 2)).d2)
    (budget : BudgetInputsAt (((C.map (φO b)).cancel
      (isUnit_B_full L.A L.dq L.hd L.v L.w L.hdet C eN hB0)).toSmithBlocks
      (O := OO) ((C.map (augR b)).old hY0 hT0).Ai s s_ne (central_of_full _ s central_full))
      fr₀ dK hK cE tK) :
    FullCore Qn b dK hK cE tK where
  ιn := Fin 2
  A := L.A
  dq := L.dq
  hd := L.hd
  v := L.v
  w := L.w
  hdet := L.hdet
  C := C
  eN := eN
  hB0 := hB0
  hT0 := hT0
  hY0 := hY0
  s := s
  s_ne := s_ne
  central_full := central_full
  budget := budget

end ZInQ.Contrib.OneProof.ClearingLeaf
