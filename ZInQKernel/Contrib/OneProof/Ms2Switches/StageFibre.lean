import ZInQKernel.Contrib.OneProof.MsProp96.Start

/-!
# Fibre dimension of the cancelled stage, and homotopy invariance of the fibre `h⁰`, `h¹`

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity" (tex 4976–4993), and Lemma `ex:limits-inner-limit` (tex 4448–4450,
"retained homotopy inverses remain homotopy inverses").

The manuscript reads off `s = dim H¹(C ⊗ k)` from the fibre of the cancelled square block `D`.
For a cancellation datum `cd : CancelData C n` (the degree-zero and degree-three disks cancelled in
adapted bases, `d⁰ = [A₀; 0]`, `d¹ = [[0, 0], [0, D]]`, `d² = [A₃, 0]`) and a ring map `ρ : R → k`
to a field, the base changes `T₁`, `T₂` stay invertible over `k`, so the rank of `d¹ ⊗ k` is the
rank of `D ⊗ k`. Hence the fibre dimension of the cancelled stage is

  `dim ker (D ⊗ k) = dim ker (d¹ ⊗ k) − dim im (d⁰ ⊗ k) − dim ker (d⁰ ⊗ k) = h¹ − h⁰`

of the fibre `C ⊗ k`, written without natural subtraction.

* `finrank_ker_cancel_add` (PROVED): `dim ker (D ⊗ k) + h⁰ + b¹ = z¹` of the fibre, with
  `h⁰ = dim ker (d⁰ ⊗ k)`, `b¹ = dim im (d⁰ ⊗ k)`, `z¹ = dim ker (d¹ ⊗ k)`;
  `finrank_ker_cancel_transpose_add` (PROVED): the companion identity for degrees two and three,
  with the transposed matrices.
* `fiberDim_stageOf_add`, `fiberDim_actualStartStage_add` (PROVED): the same for the stage
  `stageOf …` of any cancellation datum, and for the actual start stage at a height-one prime with
  the residue map `resAt 𝔭` and the localized model `startCx A 𝔭`.
* `FourCxHtpyEquiv C C'` (data): matrix chain maps `f`, `g` and homotopies with
  `g f − 1 = d h + h d`, `f g − 1 = d' k + k d'` in every degree; `FourCxHtpyEquiv.map` (data):
  base change along a ring map; `FourCxHtpyEquiv.symm`.
* `FourCxHtpyEquiv.h0_eq`, `FourCxHtpyEquiv.h1_eq` (PROVED): over a field, `h⁰` and
  `h¹ = z¹ − b¹` are invariant; `FourCxHtpyEquiv.h0_eq_map`, `FourCxHtpyEquiv.h1_eq_map`
  (PROVED): the base change of a homotopy equivalence over any commutative ring to a field
  preserves the fibre `h⁰` and `h¹`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Switches

open Matrix Module
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.MsProp96

variable {k : Type*} [Field k]

/-! ### Rank-nullity for matrices, and the rank of a corner block -/

/-- **Rank-nullity for a matrix** over a field. Kind: PROVED. -/
theorem finrank_ker_add_rank {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n k) :
    finrank k (LinearMap.ker M.mulVecLin) + M.rank = Fintype.card n := by
  rw [Matrix.rank, add_comm, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

/-- **The rank of a corner block**: `rank [[0, 0], [0, D]] = rank D`. Kind: PROVED. -/
theorem rank_fromBlocks_zero_zero_zero {a b c c' : Type*} [Fintype a] [Fintype b] [Fintype c]
    [Fintype c'] (D : Matrix c c' k) :
    (fromBlocks 0 0 0 D : Matrix (a ⊕ c) (b ⊕ c') k).rank = D.rank := by
  classical
  let P : ((b ⊕ c') → k) →ₗ[k] (c' → k) := LinearMap.funLeft k k Sum.inr
  let J : (c → k) →ₗ[k] ((a ⊕ c) → k) :=
    (LinearEquiv.sumArrowLequivProdArrow a c k k).symm.toLinearMap ∘ₗ LinearMap.inr k _ _
  have hJ : Function.Injective J := by
    intro x y hxy
    funext i
    have := congrFun hxy (Sum.inr i)
    simpa [J, LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr] using this
  have hP : LinearMap.range P = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.funLeft_surjective_of_injective _ _ _ Sum.inr_injective)
  have hM : (fromBlocks 0 0 0 D : Matrix (a ⊕ c) (b ⊕ c') k).mulVecLin = J ∘ₗ D.mulVecLin ∘ₗ P := by
    apply LinearMap.ext; intro v
    ext (i | i) <;> simp [J, P, fromBlocks_mulVec, LinearMap.funLeft, Function.comp_def]
  rw [Matrix.rank, Matrix.rank, hM, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ hP]
  exact (Submodule.equivMapOfInjective J hJ _).finrank_eq.symm

/-! ### The fibre dimension of a cancellation -/

section Cancel

variable {R : Type*} [CommRing R] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  {C : FourCx R ι0 ι1 ι2 ι3} {n : ℕ}

omit [DecidableEq ι0] [DecidableEq ι3] in
/-- **Invertible base changes and a corner block preserve the rank**: if
`(T₂ d¹ T₁⁻¹)` is `[[0, 0], [0, D]]` after relabelling, then `rank d¹ = rank D`. Kind: PROVED. -/
theorem rank_eq_of_blocks (d1 : Matrix ι2 ι1 k) (T1 T1i : Matrix ι1 ι1 k)
    (T2 T2i : Matrix ι2 ι2 k) (h1 : T1 * T1i = 1) (h2 : T2 * T2i = 1) (e1 : ι1 ≃ ι0 ⊕ Fin n)
    (e2 : ι2 ≃ ι3 ⊕ Fin n) (D : Matrix (Fin n) (Fin n) k)
    (hb : (T2 * d1 * T1i).submatrix e2.symm e1.symm = fromBlocks 0 0 0 D) :
    d1.rank = D.rank := by
  rw [← rank_fromBlocks_zero_zero_zero (a := ι3) (b := ι0) D, ← hb, rank_submatrix,
    rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse h1),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse h2)]

/-- **Over a field, the rank of `d¹ ⊗ k` is the rank of `D ⊗ k`** for a cancellation datum.
Kind: PROVED. -/
theorem cancel_rank_d1_map (cd : CancelData C n) (ρ : R →+* k) :
    (C.d1.map ρ).rank = (cd.D.map ρ).rank := by
  refine rank_eq_of_blocks (C.d1.map ρ) (cd.T1.map ρ) (cd.T1i.map ρ) (cd.T2.map ρ)
    (cd.T2i.map ρ) ?_ ?_ cd.e1 cd.e2 _ ?_
  · rw [← Matrix.map_mul, cd.h1, Matrix.map_one _ ρ.map_zero ρ.map_one]
  · rw [← Matrix.map_mul, cd.h2, Matrix.map_one _ ρ.map_zero ρ.map_one]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.submatrix_map, cd.hb1]
    ext (i | i) (j | j) <;> simp

/-- **Fibre dimension of a cancellation** (tex 4983–4991): for a ring map `ρ : R → k` to a field,
`dim ker (D ⊗ k) + h⁰ + b¹ = z¹` of the fibre `C ⊗ k`, where `h⁰ = dim ker (d⁰ ⊗ k)`,
`b¹ = dim im (d⁰ ⊗ k)` and `z¹ = dim ker (d¹ ⊗ k)`; that is, `dim ker (D ⊗ k) = h¹ − h⁰`.
Kind: PROVED. -/
theorem finrank_ker_cancel_add (cd : CancelData C n) (ρ : R →+* k) :
    finrank k (LinearMap.ker (cd.D.map ρ).mulVecLin) +
        finrank k (LinearMap.ker (C.d0.map ρ).mulVecLin) +
        finrank k (LinearMap.range (C.d0.map ρ).mulVecLin) =
      finrank k (LinearMap.ker (C.d1.map ρ).mulVecLin) := by
  have a := finrank_ker_add_rank (cd.D.map ρ)
  have b : finrank k (LinearMap.ker (C.d0.map ρ).mulVecLin) +
      finrank k (LinearMap.range (C.d0.map ρ).mulVecLin) = Fintype.card ι0 :=
    finrank_ker_add_rank (C.d0.map ρ)
  have c := finrank_ker_add_rank (C.d1.map ρ)
  have r := cancel_rank_d1_map cd ρ
  have card : Fintype.card ι1 = Fintype.card ι0 + n := by
    rw [Fintype.card_congr cd.e1, Fintype.card_sum, Fintype.card_fin]
  rw [Fintype.card_fin] at a
  omega

/-- **The companion identity in degrees two and three**: with transposed matrices,
`dim ker (D ⊗ k)ᵀ + dim ker (d² ⊗ k)ᵀ + dim im (d² ⊗ k)ᵀ = dim ker (d¹ ⊗ k)ᵀ`; here
`dim ker (d² ⊗ k)ᵀ = h³` and `dim ker (d¹ ⊗ k)ᵀ − dim im (d² ⊗ k)ᵀ = h²` of the fibre.
Kind: PROVED. -/
theorem finrank_ker_cancel_transpose_add (cd : CancelData C n) (ρ : R →+* k) :
    finrank k (LinearMap.ker (cd.D.map ρ)ᵀ.mulVecLin) +
        finrank k (LinearMap.ker (C.d2.map ρ)ᵀ.mulVecLin) +
        finrank k (LinearMap.range (C.d2.map ρ)ᵀ.mulVecLin) =
      finrank k (LinearMap.ker (C.d1.map ρ)ᵀ.mulVecLin) := by
  have a := finrank_ker_add_rank (cd.D.map ρ)ᵀ
  have b : finrank k (LinearMap.ker (C.d2.map ρ)ᵀ.mulVecLin) +
      finrank k (LinearMap.range (C.d2.map ρ)ᵀ.mulVecLin) = Fintype.card ι3 :=
    finrank_ker_add_rank (C.d2.map ρ)ᵀ
  have c := finrank_ker_add_rank (C.d1.map ρ)ᵀ
  have r := cancel_rank_d1_map cd ρ
  rw [rank_transpose] at a c
  have card : Fintype.card ι2 = Fintype.card ι3 + n := by
    rw [Fintype.card_congr cd.e2, Fintype.card_sum, Fintype.card_fin]
  rw [Fintype.card_fin] at a
  omega

end Cancel

section Htpy

/-- **A comparison of subquotient dimensions**: if `f` maps `Z` into `Z'`, `B' ≤ Z'`, and every
`v ∈ Z` with `f v ∈ B'` lies in `B`, then `dim Z + dim B' ≤ dim Z' + dim B` (that is,
`dim Z − dim B ≤ dim Z' − dim B'` when `B ≤ Z`). Kind: PROVED. -/
theorem finrank_add_le_of_pull {V V' : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
    (f : V →ₗ[k] V') (Z B : Submodule k V) (Z' B' : Submodule k V') (hB' : B' ≤ Z')
    (hZ : Z.map f ≤ Z') (hpull : ∀ v ∈ Z, f v ∈ B' → v ∈ B) :
    finrank k Z + finrank k B' ≤ finrank k Z' + finrank k B := by
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq (Z.map f) B'
  have e2 : finrank k ↥(Z.map f ⊔ B') ≤ finrank k Z' := Submodule.finrank_mono (sup_le hZ hB')
  have e3 : finrank k ↥(Z.map f ⊓ B') ≤ finrank k (B.map f) := by
    apply Submodule.finrank_mono
    intro y hy
    rw [Submodule.mem_inf, Submodule.mem_map] at hy
    obtain ⟨⟨v, hv, rfl⟩, hb⟩ := hy
    exact Submodule.mem_map_of_mem (hpull v hv hb)
  have rZ := LinearMap.finrank_range_add_finrank_ker (f.domRestrict Z)
  have rB := LinearMap.finrank_range_add_finrank_ker (f.domRestrict B)
  rw [LinearMap.range_domRestrict] at rZ rB
  let φ : LinearMap.ker (f.domRestrict Z) →ₗ[k] B :=
    (Z.subtype ∘ₗ (LinearMap.ker (f.domRestrict Z)).subtype).codRestrict B (fun x => by
      have hx := x.2
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hx
      refine hpull _ x.1.2 ?_
      simp only [LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply]
      rw [hx]; exact B'.zero_mem)
  let ψ : LinearMap.ker (f.domRestrict Z) →ₗ[k] LinearMap.ker (f.domRestrict B) :=
    φ.codRestrict _ (fun x => by
      have hx := x.2
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hx
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
      exact hx)
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have := congrArg (fun t => ((t.1 : B) : V)) hxy
    simp only [ψ, φ, LinearMap.codRestrict_apply, LinearMap.coe_comp, Submodule.coe_subtype,
      Function.comp_apply] at this
    exact Subtype.ext (Subtype.ext this)
  have e4 := LinearMap.finrank_le_finrank_of_injective hψ
  omega

variable {R : Type*} [CommRing R]
  {ι0 ι1 ι2 ι3 κ0 κ1 κ2 κ3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [Fintype κ0] [Fintype κ1] [Fintype κ2] [Fintype κ3] [DecidableEq ι0] [DecidableEq ι1]
  [DecidableEq ι2] [DecidableEq ι3] [DecidableEq κ0] [DecidableEq κ1] [DecidableEq κ2]
  [DecidableEq κ3]

/-! ### Homotopy equivalences of four-term complexes -/

/-- **A matrix homotopy equivalence of four-term complexes** (tex 4448–4450): chain maps
`f : C → C'`, `g : C' → C` (matrices `fᵢ`, `gᵢ` acting on column vectors) and homotopies `h`, `k`
with `g f − 1 = d h + h d` on `C` and `f g − 1 = d' k + k d'` on `C'`, in every degree; `hᵢ` and
`kᵢ` go from degree `i` to degree `i − 1`. Kind: definition (data). -/
structure FourCxHtpyEquiv (C : FourCx R ι0 ι1 ι2 ι3) (C' : FourCx R κ0 κ1 κ2 κ3) where
  /-- the chain map `f` in degree zero -/
  f0 : Matrix κ0 ι0 R
  /-- `f` in degree one -/
  f1 : Matrix κ1 ι1 R
  /-- `f` in degree two -/
  f2 : Matrix κ2 ι2 R
  /-- `f` in degree three -/
  f3 : Matrix κ3 ι3 R
  /-- the chain map `g` in degree zero -/
  g0 : Matrix ι0 κ0 R
  /-- `g` in degree one -/
  g1 : Matrix ι1 κ1 R
  /-- `g` in degree two -/
  g2 : Matrix ι2 κ2 R
  /-- `g` in degree three -/
  g3 : Matrix ι3 κ3 R
  hf0 : C'.d0 * f0 = f1 * C.d0
  hf1 : C'.d1 * f1 = f2 * C.d1
  hf2 : C'.d2 * f2 = f3 * C.d2
  hg0 : C.d0 * g0 = g1 * C'.d0
  hg1 : C.d1 * g1 = g2 * C'.d1
  hg2 : C.d2 * g2 = g3 * C'.d2
  /-- the homotopy on `C` from degree one to degree zero -/
  h1 : Matrix ι0 ι1 R
  /-- the homotopy on `C` from degree two to degree one -/
  h2 : Matrix ι1 ι2 R
  /-- the homotopy on `C` from degree three to degree two -/
  h3 : Matrix ι2 ι3 R
  /-- the homotopy on `C'` from degree one to degree zero -/
  k1 : Matrix κ0 κ1 R
  /-- the homotopy on `C'` from degree two to degree one -/
  k2 : Matrix κ1 κ2 R
  /-- the homotopy on `C'` from degree three to degree two -/
  k3 : Matrix κ2 κ3 R
  hh0 : g0 * f0 - 1 = h1 * C.d0
  hh1 : g1 * f1 - 1 = C.d0 * h1 + h2 * C.d1
  hh2 : g2 * f2 - 1 = C.d1 * h2 + h3 * C.d2
  hh3 : g3 * f3 - 1 = C.d2 * h3
  hk0 : f0 * g0 - 1 = k1 * C'.d0
  hk1 : f1 * g1 - 1 = C'.d0 * k1 + k2 * C'.d1
  hk2 : f2 * g2 - 1 = C'.d1 * k2 + k3 * C'.d2
  hk3 : f3 * g3 - 1 = C'.d2 * k3

namespace FourCxHtpyEquiv

variable {C : FourCx R ι0 ι1 ι2 ι3} {C' : FourCx R κ0 κ1 κ2 κ3}

/-- **The inverse homotopy equivalence** (swap `f`, `g` and `h`, `k`). Kind: definition. -/
def symm (H : FourCxHtpyEquiv C C') : FourCxHtpyEquiv C' C where
  f0 := H.g0
  f1 := H.g1
  f2 := H.g2
  f3 := H.g3
  g0 := H.f0
  g1 := H.f1
  g2 := H.f2
  g3 := H.f3
  hf0 := H.hg0
  hf1 := H.hg1
  hf2 := H.hg2
  hg0 := H.hf0
  hg1 := H.hf1
  hg2 := H.hf2
  h1 := H.k1
  h2 := H.k2
  h3 := H.k3
  k1 := H.h1
  k2 := H.h2
  k3 := H.h3
  hh0 := H.hk0
  hh1 := H.hk1
  hh2 := H.hk2
  hh3 := H.hk3
  hk0 := H.hh0
  hk1 := H.hh1
  hk2 := H.hh2
  hk3 := H.hh3

/-- `(A − 1) ⊗ S = A ⊗ S − 1`. Kind: PROVED. -/
theorem map_sub_one {m : Type*} [Fintype m] [DecidableEq m] {S : Type*} [CommRing S]
    (φ : R →+* S) (A : Matrix m m R) : (A - 1).map φ = A.map φ - 1 := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- **Base change of a homotopy equivalence along a ring map** (tex 4448–4450): the images of the
chain maps and homotopies form a homotopy equivalence of the image complexes. Kind: definition. -/
def map {S : Type*} [CommRing S] (H : FourCxHtpyEquiv C C') (φ : R →+* S) :
    FourCxHtpyEquiv (fcMap C φ) (fcMap C' φ) where
  f0 := H.f0.map φ
  f1 := H.f1.map φ
  f2 := H.f2.map φ
  f3 := H.f3.map φ
  g0 := H.g0.map φ
  g1 := H.g1.map φ
  g2 := H.g2.map φ
  g3 := H.g3.map φ
  hf0 := by simp only [fcMap]; rw [← Matrix.map_mul, ← Matrix.map_mul, H.hf0]
  hf1 := by simp only [fcMap]; rw [← Matrix.map_mul, ← Matrix.map_mul, H.hf1]
  hf2 := by simp only [fcMap]; rw [← Matrix.map_mul, ← Matrix.map_mul, H.hf2]
  hg0 := by simp only [fcMap]; rw [← Matrix.map_mul, ← Matrix.map_mul, H.hg0]
  hg1 := by simp only [fcMap]; rw [← Matrix.map_mul, ← Matrix.map_mul, H.hg1]
  hg2 := by simp only [fcMap]; rw [← Matrix.map_mul, ← Matrix.map_mul, H.hg2]
  h1 := H.h1.map φ
  h2 := H.h2.map φ
  h3 := H.h3.map φ
  k1 := H.k1.map φ
  k2 := H.k2.map φ
  k3 := H.k3.map φ
  hh0 := by
    simp only [fcMap]; rw [← Matrix.map_mul, ← Matrix.map_mul, ← map_sub_one, H.hh0]
  hh1 := by
    simp only [fcMap]
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ),
      ← map_sub_one, H.hh1]
  hh2 := by
    simp only [fcMap]
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ),
      ← map_sub_one, H.hh2]
  hh3 := by
    simp only [fcMap]; rw [← Matrix.map_mul, ← Matrix.map_mul, ← map_sub_one, H.hh3]
  hk0 := by
    simp only [fcMap]; rw [← Matrix.map_mul, ← Matrix.map_mul, ← map_sub_one, H.hk0]
  hk1 := by
    simp only [fcMap]
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ),
      ← map_sub_one, H.hk1]
  hk2 := by
    simp only [fcMap]
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ),
      ← map_sub_one, H.hk2]
  hk3 := by
    simp only [fcMap]; rw [← Matrix.map_mul, ← Matrix.map_mul, ← map_sub_one, H.hk3]

end FourCxHtpyEquiv

end Htpy

section HtpyField

variable {ι0 ι1 ι2 ι3 κ0 κ1 κ2 κ3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [Fintype κ0] [Fintype κ1] [Fintype κ2] [Fintype κ3] [DecidableEq ι0] [DecidableEq ι1]
  [DecidableEq ι2] [DecidableEq ι3] [DecidableEq κ0] [DecidableEq κ1] [DecidableEq κ2]
  [DecidableEq κ3] {C : FourCx k ι0 ι1 ι2 ι3} {C' : FourCx k κ0 κ1 κ2 κ3}

namespace FourCxHtpyEquiv

/-- `h⁰(C) ≤ h⁰(C')` over a field. Kind: PROVED. -/
theorem h0_le (H : FourCxHtpyEquiv C C') :
    finrank k (LinearMap.ker C.d0.mulVecLin) ≤ finrank k (LinearMap.ker C'.d0.mulVecLin) := by
  have := finrank_add_le_of_pull H.f0.mulVecLin (LinearMap.ker C.d0.mulVecLin) ⊥
    (LinearMap.ker C'.d0.mulVecLin) ⊥ bot_le ?_ ?_
  · simpa using this
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hv
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, H.hf0,
      ← mulVec_mulVec, hv, mulVec_zero]
  · intro v hv hfv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    rw [Submodule.mem_bot, mulVecLin_apply] at hfv
    rw [Submodule.mem_bot]
    have e := congrArg (· *ᵥ v) H.hh0
    simp only [sub_mulVec, one_mulVec, ← mulVec_mulVec, hv, hfv, mulVec_zero] at e
    simpa using e

/-- **`h⁰ = dim ker d⁰` is a homotopy invariant** over a field. Kind: PROVED. -/
theorem h0_eq (H : FourCxHtpyEquiv C C') :
    finrank k (LinearMap.ker C.d0.mulVecLin) = finrank k (LinearMap.ker C'.d0.mulVecLin) :=
  le_antisymm H.h0_le H.symm.h0_le

/-- `z¹(C) + b¹(C') ≤ z¹(C') + b¹(C)` over a field. Kind: PROVED. -/
theorem h1_le (H : FourCxHtpyEquiv C C') :
    finrank k (LinearMap.ker C.d1.mulVecLin) + finrank k (LinearMap.range C'.d0.mulVecLin) ≤
      finrank k (LinearMap.ker C'.d1.mulVecLin) + finrank k (LinearMap.range C.d0.mulVecLin) := by
  refine finrank_add_le_of_pull H.f1.mulVecLin (LinearMap.ker C.d1.mulVecLin)
    (LinearMap.range C.d0.mulVecLin) (LinearMap.ker C'.d1.mulVecLin)
    (LinearMap.range C'.d0.mulVecLin) ?_ ?_ ?_
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, C'.d10, zero_mulVec]
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hv
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, H.hf1,
      ← mulVec_mulVec, hv, mulVec_zero]
  · intro v hv hfv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    obtain ⟨w, hw⟩ := hfv
    rw [mulVecLin_apply, mulVecLin_apply] at hw
    refine ⟨H.g0 *ᵥ w - H.h1 *ᵥ v, ?_⟩
    rw [mulVecLin_apply]
    have e := congrArg (· *ᵥ v) H.hh1
    simp only [sub_mulVec, add_mulVec, one_mulVec, ← mulVec_mulVec, hv, mulVec_zero,
      add_zero] at e
    rw [← hw, mulVec_mulVec (M := H.g1), ← H.hg0, ← mulVec_mulVec] at e
    rw [mulVec_sub]
    rw [sub_eq_iff_eq_add] at e ⊢
    rw [e]; abel

/-- **`h¹ = dim ker d¹ − dim im d⁰` is a homotopy invariant** over a field, written without
natural subtraction: `z¹(C) + b¹(C') = z¹(C') + b¹(C)`. Kind: PROVED. -/
theorem h1_eq (H : FourCxHtpyEquiv C C') :
    finrank k (LinearMap.ker C.d1.mulVecLin) + finrank k (LinearMap.range C'.d0.mulVecLin) =
      finrank k (LinearMap.ker C'.d1.mulVecLin) + finrank k (LinearMap.range C.d0.mulVecLin) :=
  le_antisymm H.h1_le (by have := H.symm.h1_le; omega)

end FourCxHtpyEquiv

end HtpyField

section HtpyMap

variable {R : Type*} [CommRing R]
  {ι0 ι1 ι2 ι3 κ0 κ1 κ2 κ3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [Fintype κ0] [Fintype κ1] [Fintype κ2] [Fintype κ3] [DecidableEq ι0] [DecidableEq ι1]
  [DecidableEq ι2] [DecidableEq ι3] [DecidableEq κ0] [DecidableEq κ1] [DecidableEq κ2]
  [DecidableEq κ3] {C : FourCx R ι0 ι1 ι2 ι3} {C' : FourCx R κ0 κ1 κ2 κ3}

namespace FourCxHtpyEquiv

/-- **Base change of a homotopy equivalence preserves the fibre `h⁰`** (tex 4448–4450): for a
ring map `ρ : R → k` to a field, `dim ker (d⁰ ⊗ k) = dim ker (d'⁰ ⊗ k)`. Kind: PROVED. -/
theorem h0_eq_map (H : FourCxHtpyEquiv C C') (ρ : R →+* k) :
    finrank k (LinearMap.ker (C.d0.map ρ).mulVecLin) =
      finrank k (LinearMap.ker (C'.d0.map ρ).mulVecLin) :=
  (H.map ρ).h0_eq

/-- **Base change of a homotopy equivalence preserves the fibre `h¹`** (tex 4448–4450): for a
ring map `ρ : R → k` to a field, `z¹ + b'¹ = z'¹ + b¹` of the two fibres. Kind: PROVED. -/
theorem h1_eq_map (H : FourCxHtpyEquiv C C') (ρ : R →+* k) :
    finrank k (LinearMap.ker (C.d1.map ρ).mulVecLin) +
        finrank k (LinearMap.range (C'.d0.map ρ).mulVecLin) =
      finrank k (LinearMap.ker (C'.d1.map ρ).mulVecLin) +
        finrank k (LinearMap.range (C.d0.map ρ).mulVecLin) :=
  (H.map ρ).h1_eq

end FourCxHtpyEquiv

end HtpyMap

/-! ### The fibre dimension of the cancelled stage -/

section Stage

open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage)

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0]
  [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2]
  [DecidableEq ι3]

omit [IsDomain R] in
/-- **The fibre dimension of the stage of a cancellation datum is `h¹ − h⁰` of the fibre**
(tex 4983–4991): for any ring map `ρ : R → k` to a field,
`fiberDim ρ + h⁰ + b¹ = z¹` with `h⁰ = dim ker (d⁰ ⊗ k)`, `b¹ = dim im (d⁰ ⊗ k)`,
`z¹ = dim ker (d¹ ⊗ k)`. Kind: PROVED. -/
theorem fiberDim_stageOf_add (ι : R →+* K) (hι : Function.Injective ι)
    {C : FourCx R ι0 ι1 ι2 ι3} {m : ℕ} (cd : CancelData C (m + 1)) (z : ι1 → R) (lam : ι2 → R)
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit))
    (h : Nonempty (Contraction ((fcMap C ι).aug (ι ∘ z) (ι ∘ lam) (fcMap_hz C ι hz)
      (fcMap_hlam C ι hlam)).toBased)) (ρ : R →+* k) :
    (stageOf ι hι cd z lam hz hlam σ h).fiberDim ρ +
        finrank k (LinearMap.ker (C.d0.map ρ).mulVecLin) +
        finrank k (LinearMap.range (C.d0.map ρ).mulVecLin) =
      finrank k (LinearMap.ker (C.d1.map ρ).mulVecLin) :=
  finrank_ker_cancel_add cd ρ

omit [IsDomain R] in
/-- The same, solved for the fibre dimension (natural subtraction is exact here). Kind: PROVED. -/
theorem fiberDim_stageOf_eq (ι : R →+* K) (hι : Function.Injective ι)
    {C : FourCx R ι0 ι1 ι2 ι3} {m : ℕ} (cd : CancelData C (m + 1)) (z : ι1 → R) (lam : ι2 → R)
    (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit))
    (h : Nonempty (Contraction ((fcMap C ι).aug (ι ∘ z) (ι ∘ lam) (fcMap_hz C ι hz)
      (fcMap_hlam C ι hlam)).toBased)) (ρ : R →+* k) :
    (stageOf ι hι cd z lam hz hlam σ h).fiberDim ρ =
      finrank k (LinearMap.ker (C.d1.map ρ).mulVecLin) -
        (finrank k (LinearMap.ker (C.d0.map ρ).mulVecLin) +
          finrank k (LinearMap.range (C.d0.map ρ).mulVecLin)) := by
  have := fiberDim_stageOf_add ι hι cd z lam hz hlam σ h ρ
  omega

end Stage

section Package

open NumberField
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central ZInQ.Manuscript.RC.Uniform
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage toFracAt)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  (A : AddressPackage C D F x Ψ U hU h28 hI) (P : Ideal Lambda) [P.IsPrime]

/-- **The fibre dimension of the actual start stage at a height-one prime is `h¹ − h⁰` of the
fibre of the localized model** (tex 4976–4993): with the residue map `resAt 𝔭`,
`fiberDim + h⁰ + b¹ = z¹` for the special fibre of `startCx A 𝔭`. Kind: PROVED. -/
theorem fiberDim_actualStartStage_add (hP : P.height = 1) (hne : A.uPrimG ≠ 0) :
    (actualStartStage A P hP hne).fiberDim (resAt P) +
        finrank (ResAt P) (LinearMap.ker ((startCx A P).d0.map (resAt P)).mulVecLin) +
        finrank (ResAt P) (LinearMap.range ((startCx A P).d0.map (resAt P)).mulVecLin) =
      finrank (ResAt P) (LinearMap.ker ((startCx A P).d1.map (resAt P)).mulVecLin) :=
  finrank_ker_cancel_add (startCancel A P hP hne).some (resAt P)

end Package

end ZInQ.Contrib.OneProof.Ms2Switches
