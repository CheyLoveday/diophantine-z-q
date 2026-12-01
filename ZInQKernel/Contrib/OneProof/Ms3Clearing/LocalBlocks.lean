import ZInQKernel.Contrib.OneProof.Ms2Final.W8AppE

/-!
# The local blocks of the clearing core from the stage Frobenius matrices

Manuscript `diophantine_zq.tex`, Lemma 9.7 (tex 5208–5500): the block containing the local
quotients has `B₀ = A = diag(A_q)` (tex 5418–5422); `det A_q = t^{d_q} v_q + 2 w_q`, `d_q ≤ 4`,
`v_q` a power-series unit (tex 5426–5427); `A_q` is the direct sum of the two rank-two singular
differentials at the conjugate graph places, with Frobenius scalars `1 + t` and `(1 + t)⁻¹`
(tex 5455–5463); Lemma 9.1 (tex 4441–4451: matrix identities survive the ultralimit).

The support over which the stage Frobenius acts on the Tate module must contain the places where
`E[2^∞]` ramifies: the stage supports of the text contain the places above `2N` and the moving
prime (tex 2729–2741, 2836–2838). Here the support of the stage `i` is any `Ssup i` over which
`E[2^∞]` is rational; `ms3_fullSup` gives this, PROVED from `pkg2_full`, for
`Ssup i = S_{r_i} ∪ S₆` with `S₆` containing the places above `6ℓ`.

* `ms3Exp pos v` (definition): `ε_v = 1` at the orientation, `−1` at the conjugate.
* `ms3StageE` (definition): `(1 + t)^{ε_v} E_{v,i}` with `σ_v = I₂ + 2E_{v,i}` the stage
  Frobenius on `T₂E` (`stageErr`).
* **`ms3Blocks`** (definition): the Frobenius blocks whose `Φ_v` is the ultralimit of the stage
  matrices (`frobeniusBlocksOfLimit`); **`ms3Blocks_A`** (PROVED): its local block is the
  ultralimit of the stage blocks `(1 + t)^{ε_v} (I₂ + 2E_{v,i}) − q_v`, the right side of the
  field `hmodel`; **`ms3Blocks_det`** (PROVED): `det A_v = t² (1 + t)^{ε_v − 1} + 2w_v`.
* **`ms3Recore`** (definition): a cancellation core with the exponents, units and corrections of
  its local blocks replaced by those of the Frobenius blocks, given that its local blocks are the
  limit blocks; **`ms3Recore_hdq`**, **`ms3Recore_hv`**, **`ms3Recore_hmodel`** (PROVED): the
  fields `hdq`, `hv`, `hmodel` of the clearing data.
* **`ms3_fullSup`** (PROVED): `E[2^∞]` is rational over `S_{r_i} ∪ S₆`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Clearing

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Manuscript.RC.SelmerComplex (Gloc locMap NewPlaces)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Determinant (Lam)
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms2Final

/-- **`E[2^∞]` is rational over the moving support enlarged by the places above `6ℓ`**
(tex 2836–2838). Kind: PROVED (`pkg2_full`). -/
theorem ms3_fullSup {ℓ : ℕ} {K : Type} [Field K] [NumberField K] [(Ecurve ℓ).IsElliptic]
    (Sr S₆ : Set (HeightOneSpectrum (𝓞 K)))
    (h6 : ∀ v : HeightOneSpectrum (𝓞 K), ((6 * ℓ : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S₆) :
    HasFullTwoTorsion K (Sr ∪ S₆) ((Ecurve ℓ).baseChange K) :=
  pkg2_full _ (fun v hv => Or.inr (h6 v hv))

section Blocks

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
  (U : Ultrafilter ℕ) {N : Type} (Ssup : ℕ → Set (HeightOneSpectrum (𝓞 K)))
  (full : ∀ i, HasFullTwoTorsion K (Ssup i) ((Ecurve ℓ).baseChange K))
  (pl : N → HeightOneSpectrum (𝓞 K)) (pos : N → Bool) (φ : ∀ v, Gloc K (pl v))
  (qq : N → ℕ) (hq : ∀ v, Odd (qq v))

/-- The exponent `ε_v = ±1` (tex 5239–5247, 5456–5458). Kind: definition. -/
def ms3Exp (v : N) : ℤ := if pos v then 1 else -1

theorem ms3Exp_cases (v : N) : ms3Exp pos v = 1 ∨ ms3Exp pos v = -1 := by
  unfold ms3Exp
  cases pos v <;> simp

/-- **The stage error matrices** `(1 + t)^{ε_v} E_{v,i}`, with `σ_v = I₂ + 2E_{v,i}` the stage
Frobenius on `T₂E` over `G_{K, Ssup i}` (tex 5455–5463). Kind: definition. -/
def ms3StageE (i : ℕ) (v : N) : Matrix (Fin 2) (Fin 2) Lam :=
  ((uLam ^ ms3Exp pos v : Lamˣ) : Lam) • @stageErr K _ _ ((Ecurve ℓ).baseChange K) _ _ (full i)
    (locMap K (Ssup i) (pl v) (φ v)) (@fix2_ecurve ℓ _ K _ _ _ (full i) _)

/-- **The Frobenius blocks of the limit model** (tex 5394–5426, 5455–5463): `Φ_v` is the
ultralimit of `(1 + t)^{ε_v} • 1 + 2 • (1 + t)^{ε_v} E_{v,i}`. Kind: definition. -/
def ms3Blocks : FrobeniusBlocks N :=
  frobeniusBlocksOfLimit U (ms3Exp pos) (ms3Exp_cases pos) (ms3StageE Ssup full pl pos φ) qq hq

/-- **The local block is the ultralimit of the stage blocks** (tex 5418–5422, 4441–4451): the
right side of the field `hmodel` of the clearing data. Kind: PROVED. -/
theorem ms3Blocks_A (v : N) :
    (ms3Blocks U Ssup full pl pos φ qq hq).A v =
      ulimMat U (fun i => ((uLam ^ (if pos v then (1 : ℤ) else -1) : Lamˣ) : Lam) •
        ((1 : Matrix (Fin 2) (Fin 2) Lam) +
        (2 : Lam) • @stageErr K _ _ ((Ecurve ℓ).baseChange K) _ _ (full i)
          (locMap K (Ssup i) (pl v) (φ v)) (@fix2_ecurve ℓ _ K _ _ _ (full i) _)) -
        ((qq v : ℕ) : Lam) • 1) := by
  rw [ms3Blocks, frobeniusBlocksOfLimit_A]
  congr 1
  funext i
  simp only [ms3StageE, ms3Exp, smul_add, smul_comm (2 : Lam)]

/-- **The local determinant** (tex 5426–5427, 5455–5463): `det A_v = t² (1 + t)^{ε_v − 1} + 2w_v`.
Kind: PROVED (`FrobeniusBlocks.hdet`). -/
theorem ms3Blocks_det (v : N) :
    ((ms3Blocks U Ssup full pl pos φ qq hq).A v).det =
      (PowerSeries.X : Lam) ^ 2 * ((uLam ^ (ms3Exp pos v - 1) : Lamˣ) : Lam) +
        2 * (ms3Blocks U Ssup full pl pos φ qq hq).w v :=
  (ms3Blocks U Ssup full pl pos φ qq hq).hdet v

end Blocks

section Recore

variable {N : Type} [Fintype N] [DecidableEq N] {b dK hK cE tK : ℕ}

/-- **The cancellation core with the genuine local exponents, units and corrections**
(tex 5426–5427): `d_v = 2`, `v_v = (1 + t)^{ε_v − 1}`, `w_v` of the Frobenius blocks `L`, given
that the core's local blocks are those of `L` (after `eι`). The model `C`, its Smith data and
budget are those of `c`. Kind: definition. -/
def ms3Recore (c : FullCore N b dK hK cE tK) (eι : c.ιn ≃ Fin 2) (L : FrobeniusBlocks N)
    (hA : ∀ v, (c.A v).submatrix eι.symm eι.symm = L.A v) : FullCore N b dK hK cE tK :=
  { c with
    dq := fun v => L.dq v
    hd := L.hd
    v := fun v => L.v v
    w := fun v => L.w v
    hdet := fun v => by
      have h := L.hdet v
      rw [← hA v, Matrix.det_submatrix_equiv_self] at h
      exact h }

variable (c : FullCore N b dK hK cE tK) (eι : c.ιn ≃ Fin 2) (L : FrobeniusBlocks N)
  (hA : ∀ v, (c.A v).submatrix eι.symm eι.symm = L.A v)

/-- The model of the recored core is the original one (definitional). Kind: PROVED. -/
theorem ms3Recore_C : (ms3Recore c eι L hA).C = c.C := rfl

/-- The block index of the recored core is the original one (definitional). Kind: PROVED. -/
theorem ms3Recore_ιn : (ms3Recore c eι L hA).ιn = c.ιn := rfl

/-- **The field `hdq`**: `d_v = 2`. Kind: PROVED. -/
theorem ms3Recore_hdq (v : N) : (ms3Recore c eι L hA).dq v = 2 := rfl

/-- **The field `hv`**: `v_v = (1 + t)^{ε_v − 1}`. Kind: PROVED. -/
theorem ms3Recore_hv (v : N) : (ms3Recore c eι L hA).v v = uLam ^ (L.ε v - 1) := rfl

/-- **The field `hmodel`** for the recored core. Kind: PROVED (from `hA`). -/
theorem ms3Recore_hmodel (v : N) :
    ((ms3Recore c eι L hA).A v).submatrix eι.symm eι.symm = L.A v := hA v

end Recore

end ZInQ.Contrib.OneProof.Ms3Clearing
