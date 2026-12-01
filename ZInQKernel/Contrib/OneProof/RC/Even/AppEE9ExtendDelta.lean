import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9ConeCmp

/-! # Connecting maps and the extension of cochain complexes from `ℕ` to `ℤ`

For a short exact sequence `S` of `ℕ`-indexed cochain complexes of abelian groups, the connecting
map of its extension to `ℤ` (`extendSC S`, short exact by `shortExact_extend`) agrees with the
connecting map of `S` under `extendHomologyIso` (`extend_δ_comm`, no sign).
-/

noncomputable section

open CategoryTheory Limits

namespace ZInQ.Manuscript.RC.Even.AppE

/-- The embedding `ℕ → ℤ` of cochain shapes. -/
abbrev eN := (ComplexShape.embeddingUpNat)

theorem iCycles_injective_mod {ι : Type} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{0} ℤ) c)
    (i : ι) : Function.Injective (K.iCycles i) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- `X'_n ≅ X_n` for the extension. -/
abbrev xI (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) : (K.extend eN).X (n : ℤ) ≅ K.X n :=
  K.extendXIso eN (i' := (n : ℤ)) (i := n) rfl

theorem extend_d_apply (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) (x : K.X n) :
    (K.extend eN).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ((xI K n).inv x) = (xI K (n + 1)).inv (K.d n (n + 1) x) := by
  rw [HomologicalComplex.extend_d_eq K eN (i' := (n : ℤ)) (j' := ((n + 1 : ℕ) : ℤ)) (i := n) (j := n + 1)
    rfl rfl]
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, Iso.inv_hom_id_apply]

theorem extendMap_f_apply {K L : CochainComplex (ModuleCat.{0} ℤ) ℕ} (φ : K ⟶ L) (n : ℕ) (x : K.X n) :
    (HomologicalComplex.extendMap φ eN).f (n : ℤ) ((xI K n).inv x) = (xI L n).inv (φ.f n x) := by
  rw [HomologicalComplex.extendMap_f φ eN (i := n) (i' := (n : ℤ)) rfl]
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, Iso.inv_hom_id_apply]


theorem extendCyclesIso_inv_cyclesMk (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) (x : K.X n)
    (hx : K.d n (n + 1) x = 0) :
    (K.extendCyclesIso eN (j := n) (j' := (n : ℤ)) rfl).inv (K.cyclesMk x (n + 1) (by simp) hx) =
      (K.extend eN).cyclesMk ((xI K n).inv x) ((n + 1 : ℕ) : ℤ) (by simp)
        (by
          change (K.extend eN).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ((xI K n).inv x) = 0
          rw [extend_d_apply, hx, map_zero]) := by
  apply iCycles_injective_mod
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.extendCyclesIso_inv_iCycles K eN (j := n) (j' := (n : ℤ)) rfl)
    (K.cyclesMk x (n + 1) (by simp) hx)
  simp only [ConcreteCategory.comp_apply] at h
  have e2 : K.iCycles n (K.cyclesMk x (n + 1) (by simp) hx) = x :=
    HomologicalComplex.i_cyclesMk K x (n + 1) (by simp) hx
  rw [h, e2]
  exact (HomologicalComplex.i_cyclesMk (K.extend eN) ((xI K n).inv x) ((n + 1 : ℕ) : ℤ) (by simp)
    (by
      change (K.extend eN).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ((xI K n).inv x) = 0
      rw [extend_d_apply, hx, map_zero])).symm


theorem extendHomologyIso_hom_π_inv (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (w : K.cycles n) :
    (K.extendHomologyIso eN (j := n) (j' := (n : ℤ)) rfl).hom
      ((K.extend eN).homologyπ (n : ℤ) ((K.extendCyclesIso eN (j := n) (j' := (n : ℤ)) rfl).inv w)) =
      K.homologyπ n w := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_extendHomologyIso_hom K eN (j := n) (j' := (n : ℤ)) rfl)
    ((K.extendCyclesIso eN (j := n) (j' := (n : ℤ)) rfl).inv w)
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at h
  exact h

theorem extend_δ_comm {S : ShortComplex (CochainComplex (ModuleCat.{0} ℤ) ℕ)} (hS : S.ShortExact)
    (n : ℕ) :
    (shortExact_extend hS).δ (n : ℤ) ((n + 1 : ℕ) : ℤ) (by simp) ≫
        (S.X₁.extendHomologyIso eN (j := n + 1) (j' := ((n + 1 : ℕ) : ℤ)) rfl).hom =
      (S.X₃.extendHomologyIso eN (j := n) (j' := (n : ℤ)) rfl).hom ≫ hS.δ n (n + 1) (by simp) := by
  apply (cancel_epi ((S.X₃.extend eN).homologyπ (n : ℤ))).1
  apply (cancel_epi (S.X₃.extendCyclesIso eN (j := n) (j' := (n : ℤ)) rfl).inv).1
  ext z
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
  erw [extendHomologyIso_hom_π_inv]
  set x₃ := S.X₃.iCycles n z with hx₃def
  have hx₃ : S.X₃.d n (n + 1) x₃ = 0 := by
    rw [hx₃def, ← ConcreteCategory.comp_apply, HomologicalComplex.iCycles_d]
    simp
  have hz : z = S.X₃.cyclesMk x₃ (n + 1) (by simp) hx₃ := by
    apply iCycles_injective_mod
    exact (HomologicalComplex.i_cyclesMk S.X₃ x₃ (n + 1) (by simp) hx₃).symm
  have hSn := hS.map_of_exact (HomologicalComplex.eval _ (ComplexShape.up ℕ) n)
  have hSn1 := hS.map_of_exact (HomologicalComplex.eval _ (ComplexShape.up ℕ) (n + 1))
  have hepi : Function.Surjective (S.g.f n) :=
    (ModuleCat.epi_iff_surjective _).1 hSn.epi_g
  obtain ⟨x₂, hx₂⟩ := hepi x₃
  have hex := (ShortComplex.moduleCat_exact_iff _).1 hSn1.exact
  have hgd : S.g.f (n + 1) (S.X₂.d n (n + 1) x₂) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← S.g.comm, ConcreteCategory.comp_apply, hx₂, hx₃]
  obtain ⟨x₁, hx₁⟩ := hex _ hgd
  have hx₁' : S.f.f (n + 1) x₁ = S.X₂.d n (n + 1) x₂ := hx₁
  have hx₁d : S.X₁.d (n + 1) (n + 1 + 1) x₁ = 0 := by
    apply (ModuleCat.mono_iff_injective (S.f.f (n + 1 + 1))).1
      (hS.map_of_exact (HomologicalComplex.eval _ (ComplexShape.up ℕ) (n + 1 + 1))).mono_f
    rw [map_zero, ← ConcreteCategory.comp_apply, ← S.f.comm, ConcreteCategory.comp_apply]
    change S.X₂.d (n + 1) (n + 1 + 1) (S.f.f (n + 1) x₁) = 0
    rw [hx₁', ← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
    simp
  have hN := hS.δ_apply n (n + 1) (by simp) x₃ hx₃ x₂ hx₂ x₁ hx₁' (n + 1 + 1) (by simp)
  have hx₃' : (S.X₃.extend eN).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ((xI S.X₃ n).inv x₃) = 0 := by
    rw [extend_d_apply, hx₃, map_zero]
  have hx₂' : (HomologicalComplex.extendMap S.g eN).f (n : ℤ) ((xI S.X₂ n).inv x₂) =
      (xI S.X₃ n).inv x₃ := by
    rw [extendMap_f_apply, hx₂]
  have hx₁'' : (HomologicalComplex.extendMap S.f eN).f ((n + 1 : ℕ) : ℤ) ((xI S.X₁ (n + 1)).inv x₁) =
      (S.X₂.extend eN).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ((xI S.X₂ n).inv x₂) := by
    rw [extendMap_f_apply, extend_d_apply, hx₁']
  have hZ := (shortExact_extend hS).δ_apply (n : ℤ) ((n + 1 : ℕ) : ℤ) (by simp)
    ((xI S.X₃ n).inv x₃) hx₃' ((xI S.X₂ n).inv x₂) hx₂' ((xI S.X₁ (n + 1)).inv x₁) hx₁''
    ((n + 1 + 1 : ℕ) : ℤ) (by simp)
  have hc₃ := extendCyclesIso_inv_cyclesMk S.X₃ n x₃ hx₃
  have hc₁ := extendCyclesIso_inv_cyclesMk S.X₁ (n + 1) x₁ hx₁d
  rw [hz]
  erw [hc₃, hZ, ← hc₁, extendHomologyIso_hom_π_inv]
  exact hN.symm

/-- `extend_δ_comm` with the target index written `n + 1` in `ℤ`. -/
theorem extend_δ_comm' {S : ShortComplex (CochainComplex (ModuleCat.{0} ℤ) ℕ)} (hS : S.ShortExact)
    (n : ℕ) :
    (shortExact_extend hS).δ (n : ℤ) ((n : ℤ) + 1) rfl ≫
        (S.X₁.extendHomologyIso eN (j := n + 1) (j' := (n : ℤ) + 1) rfl).hom =
      (S.X₃.extendHomologyIso eN (j := n) (j' := (n : ℤ)) rfl).hom ≫ hS.δ n (n + 1) (by simp) :=
  extend_δ_comm hS n

end ZInQ.Manuscript.RC.Even.AppE
