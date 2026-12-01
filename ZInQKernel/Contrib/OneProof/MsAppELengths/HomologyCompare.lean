import Mathlib

/-!
# Comparing the cohomology of an `ℕ`-indexed complex with that of a `ℤ`-indexed one

Manuscript App. E, tex 7734–7741 uses the long exact sequence of the positive cone, a short exact
sequence of `ℤ`-indexed cochain complexes whose outer terms are (shifts of) the `ℕ`-indexed
complexes of continuous cochains. This file gives the comparison isomorphisms
`K.homology n ≅ C.homology (e.f n)` for an `ℕ`-indexed complex `K` identified with the restriction
of a `ℤ`-indexed complex `C` along an embedding `e` of complex shapes, with explicit formulas on
cycles. Kinds: definitions and PROVED.
-/

namespace ZInQ.Manuscript.MsAppELengths

open CategoryTheory Limits HomologicalComplex

section Compare

variable {K : CochainComplex (ModuleCat.{0} ℤ) ℕ} {C : CochainComplex (ModuleCat.{0} ℤ) ℤ}
  (e : ComplexShape.Embedding (ComplexShape.up ℕ) (ComplexShape.up ℤ)) [e.IsRelIff]
  (Ψ : K ≅ C.restriction e)

/-- The comparison in positive degree `m + 1`. -/
noncomputable def homIsoSucc (m : ℕ) (hp : (ComplexShape.up ℤ).prev (e.f (m + 1)) = e.f m)
    (hn : (ComplexShape.up ℤ).next (e.f (m + 1)) = e.f (m + 2)) :
    K.homology (m + 1) ≅ C.homology (e.f (m + 1)) :=
  homologyMapIso Ψ (m + 1) ≪≫
    C.restrictionHomologyIso e m (m + 1) (m + 2) (by simp) (by simp) rfl rfl rfl hp hn

theorem homIsoSucc_π (m : ℕ) (hp : (ComplexShape.up ℤ).prev (e.f (m + 1)) = e.f m)
    (hn : (ComplexShape.up ℤ).next (e.f (m + 1)) = e.f (m + 2)) (c : K.cycles (m + 1)) :
    (homIsoSucc e Ψ m hp hn).hom.hom ((K.homologyπ (m + 1)).hom c) =
      (C.homologyπ (e.f (m + 1))).hom
        ((C.restrictionCyclesIso e (m + 1) (m + 2) (by simp) rfl rfl hn).hom.hom
          ((cyclesMap Ψ.hom (m + 1)).hom c)) := by
  have h : K.homologyπ (m + 1) ≫ (homIsoSucc e Ψ m hp hn).hom =
      cyclesMap Ψ.hom (m + 1) ≫
        (C.restrictionCyclesIso e (m + 1) (m + 2) (by simp) rfl rfl hn).hom ≫
          C.homologyπ (e.f (m + 1)) := by
    simp only [homIsoSucc, Iso.trans_hom, homologyMapIso_hom]
    rw [homologyπ_naturality_assoc, homologyπ_restrictionHomologyIso_hom]
  have := congrArg (fun f => ModuleCat.Hom.hom f c) h
  simpa using this

/-- The comparison in degree `0`, when the incoming differential of `C` vanishes. -/
noncomputable def homIsoZero (hn : (ComplexShape.up ℤ).next (e.f 0) = e.f 1)
    (hz : C.d ((ComplexShape.up ℤ).prev (e.f 0)) (e.f 0) = 0) :
    K.homology 0 ≅ C.homology (e.f 0) :=
  (K.isoHomologyπ 0 0 (by simp) (by simp)).symm ≪≫
    cyclesMapIso Ψ 0 ≪≫ C.restrictionCyclesIso e 0 1 (by simp) rfl rfl hn ≪≫
      C.isoHomologyπ _ (e.f 0) rfl hz

theorem homIsoZero_π (hn : (ComplexShape.up ℤ).next (e.f 0) = e.f 1)
    (hz : C.d ((ComplexShape.up ℤ).prev (e.f 0)) (e.f 0) = 0) (c : K.cycles 0) :
    (homIsoZero e Ψ hn hz).hom.hom ((K.homologyπ 0).hom c) =
      (C.homologyπ (e.f 0)).hom
        ((C.restrictionCyclesIso e 0 1 (by simp) rfl rfl hn).hom.hom
          ((cyclesMap Ψ.hom 0).hom c)) := by
  have h : K.homologyπ 0 ≫ (homIsoZero e Ψ hn hz).hom =
      cyclesMap Ψ.hom 0 ≫ (C.restrictionCyclesIso e 0 1 (by simp) rfl rfl hn).hom ≫
        C.homologyπ (e.f 0) := by
    simp only [homIsoZero, Iso.trans_hom, Iso.symm_hom, cyclesMapIso_hom, isoHomologyπ_hom]
    rw [isoHomologyπ_hom_inv_id_assoc]
  have := congrArg (fun f => ModuleCat.Hom.hom f c) h
  simpa using this

theorem restrictionCyclesIso_i {j k : ℕ} (hk : (ComplexShape.up ℕ).next j = k)
    (hk'' : (ComplexShape.up ℤ).next (e.f j) = e.f k) (c : (C.restriction e).cycles j) :
    (C.iCycles (e.f j)).hom ((C.restrictionCyclesIso e j k hk rfl rfl hk'').hom.hom c) =
      ((C.restriction e).iCycles j).hom c := by
  have h := C.restrictionCyclesIso_hom_iCycles e j k hk rfl rfl hk''
  have := congrArg (fun f => ModuleCat.Hom.hom f c) h
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
  rw [this]
  rfl

theorem cyclesMap_i_apply {K L : CochainComplex (ModuleCat.{0} ℤ) ℕ} (φ : K ⟶ L) (n : ℕ)
    (c : K.cycles n) :
    (L.iCycles n).hom ((cyclesMap φ n).hom c) = (φ.f n).hom ((K.iCycles n).hom c) := by
  have h := cyclesMap_i φ n
  have := congrArg (fun f => ModuleCat.Hom.hom f c) h
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
  exact this

/-- Elementwise form of `homIsoSucc`. -/
theorem homIsoSucc_exists (m : ℕ) (hp : (ComplexShape.up ℤ).prev (e.f (m + 1)) = e.f m)
    (hn : (ComplexShape.up ℤ).next (e.f (m + 1)) = e.f (m + 2)) (c : K.cycles (m + 1)) :
    ∃ c' : C.cycles (e.f (m + 1)),
      (C.iCycles (e.f (m + 1))).hom c' = (Ψ.hom.f (m + 1)).hom ((K.iCycles (m + 1)).hom c) ∧
      (homIsoSucc e Ψ m hp hn).hom.hom ((K.homologyπ (m + 1)).hom c) =
        (C.homologyπ (e.f (m + 1))).hom c' :=
  ⟨_, (restrictionCyclesIso_i e (by simp) hn _).trans (cyclesMap_i_apply Ψ.hom (m + 1) c),
    homIsoSucc_π e Ψ m hp hn c⟩

/-- Elementwise form of `homIsoZero`. -/
theorem homIsoZero_exists (hn : (ComplexShape.up ℤ).next (e.f 0) = e.f 1)
    (hz : C.d ((ComplexShape.up ℤ).prev (e.f 0)) (e.f 0) = 0) (c : K.cycles 0) :
    ∃ c' : C.cycles (e.f 0),
      (C.iCycles (e.f 0)).hom c' = (Ψ.hom.f 0).hom ((K.iCycles 0).hom c) ∧
      (homIsoZero e Ψ hn hz).hom.hom ((K.homologyπ 0).hom c) = (C.homologyπ (e.f 0)).hom c' :=
  ⟨_, (restrictionCyclesIso_i e (by simp) hn _).trans (cyclesMap_i_apply Ψ.hom 0 c),
    homIsoZero_π e Ψ hn hz c⟩

end Compare

end ZInQ.Manuscript.MsAppELengths
