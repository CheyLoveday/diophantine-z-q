import ZInQKernel.Contrib.OneProof.Ms2Switches.SplitSwitch
import ZInQKernel.Contrib.CloudB3RC53.Torsion.KnudsenMumford

/-!
# The switch at the fibre: self-annihilating relaxed image and the sequences (5.5a)

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-derivative-switch` (tex 4883–4898), Proposition
`ex:limits-uniform-lower-bound` (tex 4942–4946, 4997–5002, 5060–5086).

Over a field `k` (the residue field `k(𝔭)` after the inner limit and localization), for a retained
split switch diagram `D` satisfying its identities:

* `relImg D`: the relaxed localization image `U = im(H¹(C_rel) → F ⊕ S)`;
* **`mem_relImg_iff`**: `U` is its own annihilator for the transported pairing `β`. The proof is the
  text's: localization's connecting map is its dual under the strict/relaxed duality, so its kernel
  is both `U` and `U^⊥` (tex 5067–5070). It uses only the retained duality, its homotopy inverse and
  the compatibility homotopy, which survive the limit (`SwData.holds_ulimD`);
* **`relImg_eq_finPlane`**: if `U` contains the finite plane, `U = F` (tex 4943–4945, 5000–5001);
* `exists_transpose_mulVec_of_orth`: over a field, a vector orthogonal to `ker M` lies in the range
  of `Mᵀ`;
* `finrank_ker_fromCols`, **`finrank_Z1F`**, **`finrank_Z1S`**: `dim Z¹(C_F) = dim Z¹(C_str) +
  dim(U ∩ F)` and `dim Z¹(C_S) = dim Z¹(C_str) + dim(U ∩ S)` (the sequences (5.5a));
  `finrank_B1F`, `finrank_B1S`: the degree-one boundaries are those of the strict complex;
* **`h1F_eq_h1S_add_two`**: if `F ≤ U`, then `h¹(C_F) = h¹(C_S) + 2` (tex 4945–4946, 5001–5002);
* `cxF`, `cxS`: the complexes `C_F`, `C_S` as four-term complexes of free modules over any
  commutative ring (degree zero, two, three strict; degree one `B¹ ⊕ F`, resp. `B¹ ⊕ S`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Switches

open Matrix Module

namespace SwData

/-! ### The complexes `C_F`, `C_S` -/

section Cx

variable {R : Type*} [CommRing R] {ι0 ι1 ι2 ι3 : Type*}

theorem e2_gF [Fintype ι2] (D : SwData R ι0 ι1 ι2 ι3) (h : D.e2 * D.g = 0) :
    D.e2 * D.gF = 0 := by
  have h' : fromCols (D.e2 * D.gF) (D.e2 * D.gS) = 0 := by rw [← mul_fromCols]; exact h
  ext a j
  have := congrFun (congrFun h' a) (Sum.inl j)
  simpa using this

theorem e2_gS [Fintype ι2] (D : SwData R ι0 ι1 ι2 ι3) (h : D.e2 * D.g = 0) :
    D.e2 * D.gS = 0 := by
  have h' : fromCols (D.e2 * D.gF) (D.e2 * D.gS) = 0 := by rw [← mul_fromCols]; exact h
  ext a j
  have := congrFun (congrFun h' a) (Sum.inr j)
  simpa using this

/-- **The complex `C_F`** (finite plane retained at the derivative prime): degrees `0, 2, 3` strict,
degree one `B¹ ⊕ F`, differentials `[e⁰; 0]`, `[e¹ | g_F]`, `e²` (tex 4866–4882).
Kind: definition. -/
def cxF [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι2]
    (D : SwData R ι0 ι1 ι2 ι3) (h : D.Holds) :
    ZInQ.Contrib.CloudB3RC53.Torsion.FourCx R ι0 (ι1 ⊕ Fin 2) ι2 ι3 where
  d0 := fromRows D.e0 0
  d1 := fromCols D.e1 D.gF
  d2 := D.e2
  d10 := by rw [fromCols_mul_fromRows, h.e10, Matrix.mul_zero, add_zero]
  d21 := by rw [mul_fromCols, h.e21, e2_gF D h.e2g, fromCols_zero]

/-- **The complex `C_S`** (singular plane retained at the derivative prime). Kind: definition. -/
def cxS [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι2]
    (D : SwData R ι0 ι1 ι2 ι3) (h : D.Holds) :
    ZInQ.Contrib.CloudB3RC53.Torsion.FourCx R ι0 (ι1 ⊕ Fin 2) ι2 ι3 where
  d0 := fromRows D.e0 0
  d1 := fromCols D.e1 D.gS
  d2 := D.e2
  d10 := by rw [fromCols_mul_fromRows, h.e10, Matrix.mul_zero, add_zero]
  d21 := by rw [mul_fromCols, h.e21, e2_gS D h.e2g, fromCols_zero]

end Cx

/-! ### Linear algebra over a field -/

section Field

variable {k : Type*} [Field k]

/-- **Over a field, a vector orthogonal to `ker M` lies in the range of `Mᵀ`.** Kind: PROVED. -/
theorem exists_transpose_mulVec_of_orth {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n k) (y : n → k) (hy : ∀ c, M *ᵥ c = 0 → y ⬝ᵥ c = 0) :
    ∃ φ : m → k, y = Mᵀ *ᵥ φ := by
  let ℓ : Module.Dual k (n → k) :=
    { toFun := fun c => y ⬝ᵥ c
      map_add' := fun a b => dotProduct_add y a b
      map_smul' := fun r c => by simp [dotProduct_smul] }
  have hmem : ℓ ∈ (LinearMap.ker M.mulVecLin).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro c hc
    exact hy c (by simpa using hc)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
  funext j
  have hj := congrArg (fun L : Module.Dual k (n → k) => L (Pi.single j 1)) hψ
  simp only [LinearMap.dualMap_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at hj
  have hℓ : ℓ (Pi.single j 1) = y j := by simp [ℓ]
  have hcol : M.col j = ∑ i, M i j • (Pi.single i (1 : k) : m → k) := by
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hℓ, ← hj, hcol, map_sum]
  simp only [map_smul, smul_eq_mul, mulVec, dotProduct, transpose_apply]

variable {ι0 ι1 ι2 ι3 : Type*} (D : SwData k ι0 ι1 ι2 ι3)

/-- The projection `B¹ ⊕ X → X` onto the local coordinates. Kind: definition. -/
abbrev projR {α β : Type*} : (α ⊕ β → k) →ₗ[k] (β → k) := LinearMap.funLeft k k Sum.inr

/-- **The relaxed localization image** `U = im(H¹(C_rel) → F ⊕ S)` (tex 5063–5065).
Kind: definition. -/
def relImg [Fintype ι1] [Fintype ι2] : Submodule k (Wd → k) :=
  (LinearMap.ker D.relD1.mulVecLin).map projR

/-- The finite plane `F ⊂ F ⊕ S`. Kind: definition. -/
def finPlane : Submodule k (Wd → k) := LinearMap.ker (LinearMap.funLeft k k (Sum.inr : Fin 2 → Wd))

/-- The singular plane `S ⊂ F ⊕ S`. Kind: definition. -/
def singPlane : Submodule k (Wd → k) := LinearMap.ker (LinearMap.funLeft k k (Sum.inl : Fin 2 → Wd))

theorem relD1_mulVec [Fintype ι1] (c : ι1 ⊕ Wd → k) :
    D.relD1 *ᵥ c = D.e1 *ᵥ (c ∘ Sum.inl) + D.g *ᵥ (c ∘ Sum.inr) := by
  rw [relD1, fromCols_mulVec]

theorem mem_relImg [Fintype ι1] [Fintype ι2] (w : Wd → k) :
    w ∈ D.relImg ↔ ∃ b : ι1 → k, D.e1 *ᵥ b + D.g *ᵥ w = 0 := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c ∘ Sum.inl, ?_⟩
    have hc' : D.relD1 *ᵥ c = 0 := hc
    rw [relD1_mulVec] at hc'
    exact hc'
  · rintro ⟨b, hb⟩
    refine ⟨Sum.elim b w, ?_, ?_⟩
    · show D.relD1 *ᵥ Sum.elim b w = 0
      rw [relD1_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact hb
    · rfl

/-- **The relaxed localization image is its own annihilator** for the transported pairing
(tex 4885–4887, 4893–4896, 5067–5071): `w ∈ U ↔ ∀ u ∈ U, β(w, u) = 0`. Kind: PROVED. -/
theorem mem_relImg_iff [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι1] [DecidableEq ι2]
    (h : D.Holds) (w : Wd → k) :
    w ∈ D.relImg ↔ ∀ u ∈ D.relImg, w ⬝ᵥ (D.β *ᵥ u) = 0 := by
  have hcompat : ∀ c : ι1 ⊕ Wd → k, D.relD1 *ᵥ c = 0 →
      (D.gᵀ * D.P2) *ᵥ c = D.β *ᵥ (c ∘ Sum.inr) := by
    intro c hc
    have e : (D.gᵀ * D.P2) *ᵥ c = (fromCols 0 D.β + D.Hc * D.relD1) *ᵥ c := by
      rw [sub_eq_zero.1 h.compat]
    rw [e, add_mulVec, ← mulVec_mulVec, hc, mulVec_zero, add_zero, fromCols_mulVec, zero_mulVec,
      zero_add]
  have hdual : ∀ c : ι1 ⊕ Wd → k, D.relD1 *ᵥ c = 0 → (D.e1ᵀ * D.P2) *ᵥ c = 0 := by
    intro c hc
    have e : (D.e1ᵀ * D.P2) *ᵥ c = (D.P1 * D.relD1) *ᵥ c := by
      rw [sub_eq_zero.1 h.dual1]
    rw [e, ← mulVec_mulVec, hc, mulVec_zero]
  have hdot : ∀ (A : Matrix ι2 ι1 k) (b : ι1 → k) (z : ι2 → k), (A *ᵥ b) ⬝ᵥ z = b ⬝ᵥ (Aᵀ *ᵥ z) := by
    intro A b z
    rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
  have hdotg : ∀ (w : Wd → k) (z : ι2 → k), w ⬝ᵥ (D.gᵀ *ᵥ z) = (D.g *ᵥ w) ⬝ᵥ z := by
    intro w z
    rw [dotProduct_mulVec, vecMul_transpose]
  constructor
  · intro hw u hu
    obtain ⟨b0, hb0⟩ := (D.mem_relImg w).1 hw
    obtain ⟨b, hb⟩ := (D.mem_relImg u).1 hu
    set c : ι1 ⊕ Wd → k := Sum.elim b u
    have hc : D.relD1 *ᵥ c = 0 := by
      rw [relD1_mulVec]; simpa [c] using hb
    have hu' : u = c ∘ Sum.inr := by simp [c]
    rw [hu', ← hcompat c hc, ← mulVec_mulVec, hdotg]
    have hg : D.g *ᵥ w = -(D.e1 *ᵥ b0) := eq_neg_of_add_eq_zero_right hb0
    rw [hg, neg_dotProduct, hdot, mulVec_mulVec, hdual c hc, dotProduct_zero, neg_zero]
  · intro hw
    set x : ι2 → k := D.g *ᵥ w
    -- `P²ᵀ x` vanishes on the relaxed cycles
    have horth : ∀ c, D.relD1 *ᵥ c = 0 → (D.P2ᵀ *ᵥ x) ⬝ᵥ c = 0 := by
      intro c hc
      have hmem : c ∘ Sum.inr ∈ D.relImg := ⟨c, by simpa using hc, rfl⟩
      have hx : x = D.g *ᵥ w := rfl
      rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm, hx, ← hdotg,
        mulVec_mulVec, hcompat c hc]
      exact hw _ hmem
    obtain ⟨φ, hφ⟩ := exists_transpose_mulVec_of_orth D.relD1 _ horth
    have hex : D.e2 *ᵥ x = 0 := by
      simp only [x]; rw [mulVec_mulVec, h.e2g, zero_mulVec]
    have ht : (D.Q2 * D.P2ᵀ - 1 - (D.e1 * D.h2 + D.h3 * D.e2)) *ᵥ x = 0 := by
      rw [h.htpy, zero_mulVec]
    have a1 : (D.Q2 * D.P2ᵀ) *ᵥ x = D.e1 *ᵥ (D.Q1 *ᵥ φ) := by
      rw [← mulVec_mulVec, hφ, mulVec_mulVec, ← sub_eq_zero.1 h.inv1, ← mulVec_mulVec]
    have a2 : (D.h3 * D.e2) *ᵥ x = 0 := by rw [← mulVec_mulVec, hex, mulVec_zero]
    have a3 : (D.e1 * D.h2) *ᵥ x = D.e1 *ᵥ (D.h2 *ᵥ x) := (mulVec_mulVec _ _ _).symm
    rw [sub_mulVec, sub_mulVec, one_mulVec, add_mulVec, a1, a2, a3, add_zero, sub_right_comm,
      sub_eq_zero] at ht
    -- `x = e¹ (Q¹ φ − h² x)`
    refine (D.mem_relImg w).2 ⟨-(D.Q1 *ᵥ φ - D.h2 *ᵥ x), ?_⟩
    rw [mulVec_neg, mulVec_sub, neg_add_eq_zero]
    exact ht

/-- **Rank-two detection forces `U = F`** (tex 4943–4945, 5000–5001): if the relaxed image contains
the finite plane, it equals it (the planes are isotropic and the cross pairing is perfect).
Kind: PROVED. -/
theorem relImg_eq_finPlane [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι1]
    [DecidableEq ι2] (h : D.Holds) (hF : finPlane ≤ D.relImg) : D.relImg = finPlane := by
  refine le_antisymm (fun w hw => ?_) hF
  have hw' := (D.mem_relImg_iff h w).1 hw
  have hv : ∀ f : Fin 2 → k, (w ∘ Sum.inr) ⬝ᵥ (D.bSF *ᵥ f) = 0 := by
    intro f
    have hu : (Sum.elim f 0 : Wd → k) ∈ D.relImg :=
      hF (by simp [finPlane, LinearMap.mem_ker]; rfl)
    have := hw' _ hu
    rw [β, fromBlocks_mulVec] at this
    simpa [dotProduct, Fintype.sum_sum_type] using this
  have hz : (w ∘ Sum.inr) ᵥ* D.bSF = 0 := by
    funext j
    have := hv (Pi.single j 1)
    rw [dotProduct_mulVec, dotProduct_single, mul_one] at this
    exact this
  have hcross : D.bSF * D.Yi = 1 := sub_eq_zero.1 h.cross
  have h0 : w ∘ Sum.inr = 0 := by
    rw [← vecMul_one (w ∘ Sum.inr), ← hcross, ← vecMul_vecMul, hz, zero_vecMul]
  change (LinearMap.funLeft k k (Sum.inr : Fin 2 → Wd)) w = 0
  exact h0

/-! ### The sequences (5.5a) -/

/-- **Cycles of an extension by a plane**: `dim ker [A | G] = dim ker A + dim (image of the cycles
in the plane)`. Kind: PROVED. -/
theorem finrank_ker_fromCols [Fintype ι1] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix ι2 ι1 k)
    (G : Matrix ι2 n k) :
    finrank k (LinearMap.ker (fromCols A G).mulVecLin) =
      finrank k (LinearMap.ker A.mulVecLin) +
        finrank k ((LinearMap.ker (fromCols A G).mulVecLin).map projR) := by
  set Z := LinearMap.ker (fromCols A G).mulVecLin
  let π : Z →ₗ[k] (n → k) := projR ∘ₗ Z.subtype
  have hπ : LinearMap.range π = Z.map projR := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  let ι : LinearMap.ker A.mulVecLin →ₗ[k] Z :=
    { toFun := fun b => ⟨Sum.elim b.1 0, by
        rw [LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec, Sum.elim_comp_inl,
          Sum.elim_comp_inr, mulVec_zero, add_zero]
        exact b.2⟩
      map_add' := fun a b => by ext (i | i) <;> simp
      map_smul' := fun r a => by ext (i | i) <;> simp }
  have hι : Function.Injective ι := by
    intro a b hab
    ext i
    have := congrArg (fun z : Z => z.1 (Sum.inl i)) hab
    simpa [ι] using this
  have hker : LinearMap.range ι = LinearMap.ker π := by
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      rw [LinearMap.mem_ker]
      funext j
      rfl
    · intro hz
      rw [LinearMap.mem_ker] at hz
      have hz2 : z.1 ∘ Sum.inr = 0 := hz
      have hzA : A *ᵥ (z.1 ∘ Sum.inl) = 0 := by
        have := z.2
        rw [LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec, hz2, mulVec_zero,
          add_zero] at this
        exact this
      refine ⟨⟨z.1 ∘ Sum.inl, by rw [LinearMap.mem_ker, mulVecLin_apply]; exact hzA⟩, ?_⟩
      ext (i | i)
      · rfl
      · exact (congrFun hz2 i).symm
  have h1 := LinearMap.finrank_range_add_finrank_ker π
  rw [hπ, ← hker, LinearMap.finrank_range_of_inj hι] at h1
  omega

/-- The image of the `C_F` cycles in `F`: `U ∩ F` (tex 5074–5075). Kind: definition. -/
def UF [Fintype ι1] : Submodule k (Fin 2 → k) :=
  (LinearMap.ker (fromCols D.e1 D.gF).mulVecLin).map projR

/-- The image of the `C_S` cycles in `S`: `U ∩ S` (tex 5076–5078). Kind: definition. -/
def US [Fintype ι1] : Submodule k (Fin 2 → k) :=
  (LinearMap.ker (fromCols D.e1 D.gS).mulVecLin).map projR

theorem mem_UF [Fintype ι1] [Fintype ι2] (f : Fin 2 → k) :
    f ∈ D.UF ↔ (Sum.elim f 0 : Wd → k) ∈ D.relImg := by
  rw [mem_relImg]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c ∘ Sum.inl, ?_⟩
    have hc' : fromCols D.e1 D.gF *ᵥ c = 0 := hc
    rw [fromCols_mulVec] at hc'
    show D.e1 *ᵥ (c ∘ Sum.inl) + D.g *ᵥ Sum.elim (c ∘ Sum.inr) 0 = 0
    rw [g, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero]
    exact hc'
  · rintro ⟨b, hb⟩
    refine ⟨Sum.elim b f, ?_, rfl⟩
    rw [g, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero] at hb
    show fromCols D.e1 D.gF *ᵥ Sum.elim b f = 0
    rw [fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact hb

theorem mem_US [Fintype ι1] [Fintype ι2] (f : Fin 2 → k) :
    f ∈ D.US ↔ (Sum.elim 0 f : Wd → k) ∈ D.relImg := by
  rw [mem_relImg]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c ∘ Sum.inl, ?_⟩
    have hc' : fromCols D.e1 D.gS *ᵥ c = 0 := hc
    rw [fromCols_mulVec] at hc'
    show D.e1 *ᵥ (c ∘ Sum.inl) + D.g *ᵥ Sum.elim 0 (c ∘ Sum.inr) = 0
    rw [g, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add]
    exact hc'
  · rintro ⟨b, hb⟩
    refine ⟨Sum.elim b f, ?_, rfl⟩
    rw [g, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add] at hb
    show fromCols D.e1 D.gS *ᵥ Sum.elim b f = 0
    rw [fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact hb

/-- **(5.5a) for `C_F`**: `dim Z¹(C_F) = dim Z¹(C_str) + dim (U ∩ F)`. Kind: PROVED. -/
theorem finrank_Z1F [Fintype ι1] :
    finrank k (LinearMap.ker (fromCols D.e1 D.gF).mulVecLin) =
      finrank k (LinearMap.ker D.e1.mulVecLin) + finrank k D.UF :=
  finrank_ker_fromCols D.e1 D.gF

/-- **(5.5a) for `C_S`**: `dim Z¹(C_S) = dim Z¹(C_str) + dim (U ∩ S)`. Kind: PROVED. -/
theorem finrank_Z1S [Fintype ι1] :
    finrank k (LinearMap.ker (fromCols D.e1 D.gS).mulVecLin) =
      finrank k (LinearMap.ker D.e1.mulVecLin) + finrank k D.US :=
  finrank_ker_fromCols D.e1 D.gS

/-- The degree-one boundaries of `C_F` and `C_S` are those of the strict complex. Kind: PROVED. -/
theorem finrank_range_fromRows [Fintype ι0] (A : Matrix ι1 ι0 k) :
    finrank k (LinearMap.range (fromRows A (0 : Matrix (Fin 2) ι0 k)).mulVecLin) =
      finrank k (LinearMap.range A.mulVecLin) := by
  let e : (ι1 → k) →ₗ[k] (ι1 ⊕ Fin 2 → k) :=
    { toFun := fun b => Sum.elim b 0
      map_add' := fun a b => by ext (i | i) <;> simp
      map_smul' := fun r a => by ext (i | i) <;> simp }
  have he : Function.Injective e := by
    intro a b hab
    funext i
    have := congrFun hab (Sum.inl i)
    simpa [e] using this
  have hr : LinearMap.range (fromRows A (0 : Matrix (Fin 2) ι0 k)).mulVecLin =
      (LinearMap.range A.mulVecLin).map e := by
    rw [← LinearMap.range_comp]
    congr 1
    apply LinearMap.ext
    intro v
    ext (i | i) <;> simp [e, fromRows_mulVec]
  rw [hr]
  exact (Submodule.equivMapOfInjective e he _).finrank_eq.symm

/-- The degree-one cohomology dimension of `C_F` at the fibre. Kind: definition. -/
def h1F [Fintype ι0] [Fintype ι1] : ℕ := finrank k (LinearMap.ker (fromCols D.e1 D.gF).mulVecLin) -
  finrank k (LinearMap.range (fromRows D.e0 (0 : Matrix (Fin 2) ι0 k)).mulVecLin)

/-- The degree-one cohomology dimension of `C_S` at the fibre. Kind: definition. -/
def h1S [Fintype ι0] [Fintype ι1] : ℕ := finrank k (LinearMap.ker (fromCols D.e1 D.gS).mulVecLin) -
  finrank k (LinearMap.range (fromRows D.e0 (0 : Matrix (Fin 2) ι0 k)).mulVecLin)

/-- **The nonquadratic switch lowers `h¹` by two** (tex 4942–4946, 4997–5002): if the relaxed image
contains the finite plane, then `U ∩ F = F`, `U ∩ S = 0`, and `h¹(C_F) = h¹(C_S) + 2`; the strict
boundaries `B¹` lie in the strict cycles, so the subtraction is exact. Kind: PROVED. -/
theorem h1F_eq_h1S_add_two [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι1]
    [DecidableEq ι2] (h : D.Holds) (hF : finPlane ≤ D.relImg) :
    D.UF = ⊤ ∧ D.US = ⊥ ∧ D.h1F = D.h1S + 2 := by
  have hU := D.relImg_eq_finPlane h hF
  have hUF : D.UF = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [mem_UF, hU]
    simp [finPlane, LinearMap.mem_ker]; rfl
  have hUS : D.US = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [mem_US, hU] at hf
    rw [Submodule.mem_bot]
    funext j
    have := congrFun
      (show (LinearMap.funLeft k k (Sum.inr : Fin 2 → Wd)) (Sum.elim 0 f) = 0 from hf) j
    simpa using this
  refine ⟨hUF, hUS, ?_⟩
  have hB : LinearMap.range D.e0.mulVecLin ≤ LinearMap.ker D.e1.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h.e10, zero_mulVec]
  have hle := Submodule.finrank_mono hB
  unfold h1F h1S
  rw [finrank_Z1F, finrank_Z1S, finrank_range_fromRows, hUF, hUS, finrank_top, finrank_bot,
    finrank_fin_fun]
  omega

end Field

end SwData

end ZInQ.Contrib.OneProof.Ms2Switches
