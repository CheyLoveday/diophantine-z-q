import ZInQKernel.Contrib.OneProof.HRankV1.CompletionEmbedding
import ZInQKernel.Contrib.OneProof.HRankV1.LocalMult
import ZInQKernel.Contrib.OneProof.CarayolRefoldStatement
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.NumberField

/-!
# `CarayolAbstract` from `carayolThmAFrob`, through the row's statement module

The argument of HRankV1's `carayolAbstract_holds`, importing the row `CarayolRefold.CarayolThmAFrob`
from its statement module only.

`carayolAbstract_holds` proves the package statement `CarayolAbstract` (a Carayol representation
of a weight-two newform `g` of trivial character over `K' = ℚ_ℓ(ιL(α_n))`, read in `ℚ̄_ℓ`) from
the row `CarayolRefold.CarayolThmAFrob` (a representation over the completion `K_{f,λ}` of the
coefficient field at a place `λ ∣ ℓ`).

Route, for `g`, `ℓ`, embeddings `ιC : ℚ̄ → ℂ`, `ιL : ℚ̄ → ℚ̄_ℓ` and `ιC(α_n) = a_n(g)`:

1. the coefficient field `K_f = ℚ(a_n(g))` is Tau Ceti's `CoefficientField g`
   (`coeffField_eq_coefficientField`; `a_0 = 0`), so it is a number field (Tau Ceti's
   `numberField_CoefficientField`, weight `2`): this is the row's instance argument;
2. `τ = ιL ∘ ιC⁻¹ : K_f → ℚ̄_ℓ` sends `a_n(g)` to `ιL(α_n)`; the place
   `λ = {x ∈ 𝓞_{K_f} : ‖τ x‖ < 1}` contains `ℓ`, and `τ` extends to a continuous embedding
   `e : K_{f,λ} → ℚ̄_ℓ` whose image is the closure of `τ(K_f)` (package L6);
3. that image is exactly `K' = Kprime ⊥ ιL α`: it lies in the complete field `ℚ_ℓ(τ(K_f))`, which
   lies in `K'`; conversely it is a field containing `ℚ_ℓ` (density of `ℚ`) and every `ιL(α_n)`;
4. `ρ' = e ∘ ρ` has entries in `K'`; irreducibility over `K_{f,λ}` becomes irreducibility over
   `K' = e(K_{f,λ})`; the inertia and Frobenius-trace clauses transport along `e`; the local
   conductor is unchanged, because the dimension of a space of fixed vectors of `2 × 2` matrices
   does not change under an embedding of the coefficient field (package L7,
   `LocalMult.localCond_map_eq`).

The row's determinant clause is not used. The file also gives `isIntegral_of_eq_coeffN`: an
algebraic `a` with `ιC(a) = a_n(g)` is an algebraic integer (Tau Ceti's
`Newform.isIntegral_qExpansion_coeff`, along the injective `ιC`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.StrongNewform

open ZInQ.Manuscript.PoleS12.HRankV1

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane NumberField IsDedekindDomain Module

namespace CarayolAsm

/-! ## Extension of scalars of a `2`-dimensional representation -/

section MapGL

variable {G : Type*} [Monoid G]

/-- `ψ` read through a ring map `φ` on the matrix entries. -/
abbrev mapGL {k k' : Type*} [CommRing k] [CommRing k'] (φ : k →+* k') (ψ : G →* GL (Fin 2) k) :
    G →* GL (Fin 2) k' :=
  (Units.map (φ.mapMatrix : Matrix (Fin 2) (Fin 2) k →+*
    Matrix (Fin 2) (Fin 2) k').toMonoidHom).comp ψ

end MapGL

/-- `ψ : G_ℚ → GL₂(A)` with entries extended along a continuous `φ : A → ℚ̄_ℓ`. -/
def mapRep {ℓ : ℕ} [Fact ℓ.Prime] {A : Type*} [CommRing A] [TopologicalSpace A]
    (φ : A →+* PadicAlgCl ℓ) (hφ : Continuous φ) (ψ : GQ →* GL (Fin 2) A) (hψ : Continuous ψ) :
    GaloisRep ℓ 2 where
  toHom := mapGL φ ψ
  continuous_toHom := (Units.continuous_map (continuous_id.matrix_map hφ)).comp hψ

theorem mapRep_mat {ℓ : ℕ} [Fact ℓ.Prime] {A : Type*} [CommRing A] [TopologicalSpace A]
    (φ : A →+* PadicAlgCl ℓ) (hφ : Continuous φ) (ψ : GQ →* GL (Fin 2) A) (hψ : Continuous ψ)
    (σ : GQ) : (mapRep φ hφ ψ hψ).mat σ = (ψ σ : Matrix (Fin 2) (Fin 2) A).map φ :=
  rfl

/-! ## Irreducibility over the image of the coefficient field -/

/-- Irreducibility over `A` gives irreducibility over a subfield `L` of `B` with `φ(A) = L`:
a common eigenvector with entries in `L` pulls back to `A²`, and its line would be stable. -/
theorem irreducible_map {A B : Type*} [Field A] [Field B] (φ : A →+* B) (L : Subfield B)
    (hφL : ∀ x, φ x ∈ L) (hL : ∀ y ∈ L, ∃ x, φ x = y) (ψ : GQ →* GL (Fin 2) A)
    (hirr : ∀ W : Submodule A (Fin 2 → A),
      (∀ σ : GQ, ∀ v ∈ W, (ψ σ : Matrix (Fin 2) (Fin 2) A).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (w : Fin 2 → B) (hw : w ≠ 0) (hwL : ∀ i, w i ∈ L) :
    ∃ σ : GQ, ∀ c : B, ((ψ σ : Matrix (Fin 2) (Fin 2) A).map φ).mulVec w ≠ c • w := by
  by_contra hcon
  push Not at hcon
  choose w₀ hw₀ using fun i => hL (w i) (hwL i)
  have hw₀' : φ ∘ w₀ = w := funext hw₀
  have hw₀ne : w₀ ≠ 0 := by
    intro h
    apply hw
    rw [← hw₀', h]
    funext i
    simp
  obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hstab : ∀ σ : GQ, ∃ c₀ : A, (ψ σ : Matrix (Fin 2) (Fin 2) A).mulVec w₀ = c₀ • w₀ := by
    intro σ
    obtain ⟨c, hc⟩ := hcon σ
    have hcL : c ∈ L := by
      have h1 : ((ψ σ : Matrix (Fin 2) (Fin 2) A).map φ).mulVec w i₀ = c * w i₀ := by
        rw [hc]
        rfl
      have h2 : ((ψ σ : Matrix (Fin 2) (Fin 2) A).map φ).mulVec w i₀ ∈ L := by
        rw [← hw₀', ← RingHom.map_mulVec]
        exact hφL _
      have h3 : c = ((ψ σ : Matrix (Fin 2) (Fin 2) A).map φ).mulVec w i₀ / w i₀ := by
        rw [h1]
        field_simp
      rw [h3]
      exact div_mem h2 (hwL i₀)
    obtain ⟨c₀, rfl⟩ := hL c hcL
    refine ⟨c₀, funext fun i => φ.injective ?_⟩
    rw [RingHom.map_mulVec, hw₀', hc]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    rw [← hw₀ i]
  have hW : ∀ σ : GQ, ∀ v ∈ (A ∙ w₀), (ψ σ : Matrix (Fin 2) (Fin 2) A).mulVec v ∈ (A ∙ w₀) := by
    intro σ v hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨c₀, hc₀⟩ := hstab σ
    rw [Matrix.mulVec_smul, hc₀, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨a * c₀, rfl⟩
  rcases hirr _ hW with h | h
  · apply hw₀ne
    have : w₀ ∈ (A ∙ w₀) := Submodule.mem_span_singleton_self w₀
    rw [h] at this
    exact (Submodule.mem_bot A).mp this
  · have h1 := finrank_span_singleton (K := A) hw₀ne
    rw [h, finrank_top, Module.finrank_fin_fun] at h1
    omega

/-- `ℚ_ℓ` lies in the closure of the image of a field of characteristic zero in `ℚ̄_ℓ`
(density of `ℚ` in `ℚ_ℓ`). -/
theorem algebraMap_mem_closure_range {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [Field K] [CharZero K]
    (τ : K →+* PadicAlgCl ℓ) (c : ℚ_[ℓ]) :
    algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c ∈ closure (Set.range τ) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr⟩ := Padic.rat_dense ℓ c hε
  refine ⟨τ (r : K), ⟨(r : K), rfl⟩, ?_⟩
  rw [map_ratCast, dist_eq_norm, ← map_ratCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) r, ← map_sub,
    PadicAlgCl.norm_extends]
  exact hr

/-! ## The coefficient field of a newform -/

section CoeffField

variable {M : ℕ} [NeZero M]

/-- The coefficient field of the row (`ℚ(a_n(g) : n ≥ 0)`) is Tau Ceti's coefficient field
(`ℚ(a_n(g) : n ≥ 1)`): `a_0(g) = 0`. -/
theorem coeffField_eq_coefficientField (g : Newform M 2) :
    DSCoeffExt.coeffField (g.toCuspForm : CF M 2) = TauCeti.CoefficientField g := by
  apply le_antisymm
  · show IntermediateField.adjoin ℚ _ ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : (qExpansion 1 g.toCuspForm).coeff 0 = 0 :=
        CuspFormClass.qExpansion_coeff_zero g.toCuspForm one_pos
          (TauCeti.one_mem_strictPeriods_Gamma1_map M)
      show (qExpansion 1 g.toCuspForm).coeff 0 ∈ TauCeti.CoefficientField g
      rw [h0]
      exact zero_mem _
    · exact TauCeti.coeff_mem_CoefficientField g ⟨n, hn⟩
  · rw [TauCeti.CoefficientField_le_iff]
    intro n
    exact DSCoeffExt.coeff_mem_coeffField _ (n : ℕ)

/-- **The row's instance argument.** The coefficient field of a newform of weight two is a
number field (Tau Ceti's `numberField_CoefficientField`). -/
theorem numberField_coeffField (g : Newform M 2) :
    NumberField (DSCoeffExt.coeffField (g.toCuspForm : CF M 2)) := by
  rw [coeffField_eq_coefficientField g]
  exact TauCeti.numberField_CoefficientField g le_rfl

/-- **Integrality adapter.** If `ιC(a) = a_n(g)` for a newform `g` of weight two, then `a` is an
algebraic integer: `a_n(g)` is one (Tau Ceti), and `ιC` is injective. -/
theorem isIntegral_of_eq_coeffN (g : Newform M 2) (ιC : Qbar →ₐ[ℚ] ℂ) {a : Qbar} {n : ℕ}
    (ha : ιC a = coeffN g n) : IsIntegral ℤ a := by
  have h : IsIntegral ℤ (coeffN g n) := g.isIntegral_qExpansion_coeff (by norm_num) n
  rw [← ha] at h
  exact (isIntegral_algHom_iff ιC.toRingHom.toIntAlgHom ιC.toRingHom.injective).mp h

variable (ιC : Qbar →ₐ[ℚ] ℂ) {ℓ : ℕ} [Fact ℓ.Prime] (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ)

/-- `τ = ιL ∘ ιC⁻¹` sends `a_n(g)` to `ιL(α_n)`. -/
theorem emb_coeffN (g : Newform M 2)
    [NumberField (DSCoeffExt.coeffField (g.toCuspForm : CF M 2))] {α : ℕ → Qbar}
    (hα : ∀ n, ιC (α n) = coeffN g n) (n : ℕ) :
    DSCoeffExt.emb ιC (DSCoeffExt.coeffField (g.toCuspForm : CF M 2)) ιL
      ⟨coeffN g n, DSCoeffExt.coeff_mem_coeffField _ n⟩ = ιL (α n) := by
  rw [DSCoeffExt.emb_apply,
    DSCoeffExt.pre_eq ιC _ (x := ⟨coeffN g n, DSCoeffExt.coeff_mem_coeffField _ n⟩) (hα n)]

/-- `τ(K_f) ⊆ K' = Kprime ⊥ ιL α`: the preimage of `K'` is a subfield of `K_f` containing the
generators `a_n(g)`. -/
theorem emb_mem_Kprime (g : Newform M 2)
    [NumberField (DSCoeffExt.coeffField (g.toCuspForm : CF M 2))] {α : ℕ → Qbar}
    (hα : ∀ n, ιC (α n) = coeffN g n) (x : DSCoeffExt.coeffField (g.toCuspForm : CF M 2)) :
    DSCoeffExt.emb ιC (DSCoeffExt.coeffField (g.toCuspForm : CF M 2)) ιL x ∈ Kprime ⊥ ιL α := by
  let K := DSCoeffExt.coeffField (g.toCuspForm : CF M 2)
  let τ : K →+* PadicAlgCl ℓ := DSCoeffExt.emb ιC K ιL
  let S : IntermediateField ℚ K := ((Kprime ⊥ ιL α).toSubfield.comap τ).toIntermediateField
    (fun q => by
      rw [Subfield.mem_comap, eq_ratCast (algebraMap ℚ K) q, map_ratCast]
      exact SubfieldClass.ratCast_mem _ q)
  have hle : K ≤ S.map K.val := by
    show IntermediateField.adjoin ℚ _ ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_map]
    refine ⟨⟨coeffN g n, DSCoeffExt.coeff_mem_coeffField _ n⟩, ?_, rfl⟩
    exact (congrArg (· ∈ Kprime ⊥ ιL α) (emb_coeffN ιC ιL g hα n)).mpr
      (IntermediateField.subset_adjoin _ _ (Or.inr ⟨n, rfl⟩))
  have h1 := hle x.2
  rw [IntermediateField.mem_map] at h1
  obtain ⟨y, hy, hyx⟩ := h1
  have hxy : y = x := Subtype.ext hyx
  rw [← hxy]
  exact hy

end CoeffField

end CarayolAsm

open CarayolAsm in
/-- **`CarayolAbstract` holds**, from the row `carayolThmAFrob`. The row's representation over
the completion `K_{f,λ}` of the coefficient field at `λ = {‖τ x‖ < 1}` (`τ = ιL ∘ ιC⁻¹`), read in
`ℚ̄_ℓ` through the continuous embedding of package L6, is a Carayol representation over
`K' = Kprime ⊥ ιL α`, which is the image of `K_{f,λ}`. -/
theorem carayolAbstract_holds (hCar : CarayolRefold.CarayolThmAFrob) : CarayolAbstract := by
  intro M _ g ℓ _ ιC ιL α β _ hα _
  have hNF : NumberField (DSCoeffExt.coeffField (g.toCuspForm : CF M 2)) :=
    numberField_coeffField g
  let K := DSCoeffExt.coeffField (g.toCuspForm : CF M 2)
  let τ : K →+* PadicAlgCl ℓ := DSCoeffExt.emb ιC K ιL
  obtain ⟨ρ, hρc, hirr, hatt, hcond⟩ :=
    hCar M g ℓ (L6.embPlace τ) (L6.natCast_mem_embIdeal τ)
  -- the image of `K_{f,λ}` is `K'`
  have hcoe : ∀ x : K, L6.emb τ (algebraMap K ((L6.embPlace τ).adicCompletion K) x) = τ x :=
    fun x => L6.emb_coe τ x
  have hInto : ∀ z, L6.emb τ z ∈ Kprime ⊥ ιL α := by
    have htgt : L6.target τ ≤ Kprime ⊥ ιL α := by
      show IntermediateField.adjoin ℚ_[ℓ] {τ (L6.gen K)} ≤ _
      rw [IntermediateField.adjoin_simple_le_iff]
      exact emb_mem_Kprime ιC ιL g hα (L6.gen K)
    have hcl : IsClosed (L6.target τ : Set (PadicAlgCl ℓ)) := by
      have := L6.completeSpace_target τ
      exact (completeSpace_coe_iff_isComplete.mp this).isClosed
    intro z
    have h1 : L6.emb τ z ∈ closure (Set.range τ) := by
      rw [← L6.range_emb τ]
      exact ⟨z, rfl⟩
    have h2 : closure (Set.range τ) ⊆ L6.target τ :=
      closure_minimal (fun _ ⟨y, hy⟩ => hy ▸ L6.mem_target τ y) hcl
    exact htgt (h2 h1)
  have hOnto : ∀ y ∈ Kprime ⊥ ιL α, ∃ z, L6.emb τ z = y := by
    have hQ : ∀ c : ℚ_[ℓ], algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c ∈ (L6.emb τ).fieldRange := by
      intro c
      rw [RingHom.mem_fieldRange]
      have h := algebraMap_mem_closure_range τ c
      rw [← L6.range_emb τ] at h
      exact h
    let T : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := (L6.emb τ).fieldRange.toIntermediateField hQ
    have hle : Kprime ⊥ ιL α ≤ T := by
      show IntermediateField.adjoin ℚ_[ℓ] _ ≤ _
      rw [IntermediateField.adjoin_le_iff]
      rintro y (hy | ⟨n, rfl⟩)
      · rw [SetLike.mem_coe, IntermediateField.mem_bot] at hy
        obtain ⟨c, rfl⟩ := hy
        exact hQ c
      · show ιL (α n) ∈ (L6.emb τ).fieldRange
        rw [RingHom.mem_fieldRange]
        refine ⟨algebraMap K ((L6.embPlace τ).adicCompletion K)
          ⟨coeffN g n, DSCoeffExt.coeff_mem_coeffField _ n⟩, ?_⟩
        exact (hcoe _).trans (emb_coeffN ιC ιL g hα n)
    intro y hy
    have h := hle hy
    exact RingHom.mem_fieldRange.mp h
  refine ⟨mapRep (L6.emb τ) (L6.continuous_emb τ) ρ hρc, ?_⟩
  unfold IsCarayolRep
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- entries in `K'`
    intro σ i j
    rw [mapRep_mat, Matrix.map_apply]
    exact hInto _
  · -- irreducible over `K'`
    intro w hw hwL
    obtain ⟨σ, hσ⟩ := irreducible_map (L6.emb τ) (Kprime ⊥ ιL α).toSubfield hInto hOnto ρ hirr
      w hw hwL
    exact ⟨σ, fun c => by rw [mapRep_mat]; exact hσ c⟩
  · -- unramified at `p ∤ Mℓ`, trace `ιL(α_p)` at Frobenius
    intro p hp hpN
    obtain ⟨hun, htr⟩ := hatt p hp hpN
    refine ⟨?_, fun v σ hv hσ => ?_⟩
    · intro v hv σ hσ
      show Units.map _ (ρ ((σ : v.decompositionSubgroup ℚ) : GQ)) = 1
      rw [hun v hv σ hσ, map_one]
    · rw [mapRep_mat, Matrix.trace_fin_two, Matrix.map_apply, Matrix.map_apply, ← map_add,
        ← Matrix.trace_fin_two, (htr v σ hv hσ).1]
      exact (hcoe _).trans (emb_coeffN ιC ιL g hα p)
  · -- local conductor `v_p(M)` at `p ≠ ℓ` (package L7: `localCond` is unchanged by `e`)
    intro p _ hpℓ
    exact (LocalMult.localCond_map_eq (L6.emb τ) (ρ.comp (decomp p))
      ((mapRep (L6.emb τ) (L6.continuous_emb τ) ρ hρc).restrictLocal p) (fun _ => rfl)).trans
      (hcond p hpℓ)

end ZInQ.Manuscript.RC.Even.StrongNewform
