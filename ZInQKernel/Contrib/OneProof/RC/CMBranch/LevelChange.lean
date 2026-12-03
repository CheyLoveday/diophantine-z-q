import ZInQKernel.Contrib.OneProof.RC.CMBranch.Sections
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_ModularCurve_modularFunctionField_eq_full

/-! Change of level: level-`N` functions are level-`M` functions for `N ∣ M`, and the Galois-point
lemma for a level-`N` section inside a level-`M` family. -/

noncomputable section

open Filter Topology Function UpperHalfPlane Polynomial Matrix ModularCurve IntermediateField
open scoped MatrixGroups
open ZInQ.Manuscript.RC.ModFnField ZInQ.Manuscript.RC.ModFnClassify

namespace ZInQ.Manuscript.RC.CMBranch

theorem mff_le_of_dvd {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M) :
    modularFunctionField N ≤ modularFunctionField M := by
  rw [modularFunctionField_eq_full N, modularFunctionField_eq_full M]
  exact full_degeneracy_le h

theorem mem_gamma0_of_dvd {N M : ℕ} (h : N ∣ M) {σ : SL(2, ℤ)}
    (hσ : σ ∈ CongruenceSubgroup.Gamma0 M) : σ ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hσ ⊢
  exact (Int.natCast_dvd_natCast.mpr h).trans hσ

/-- A level-`N` function as a level-`M` function, `N ∣ M`. -/
def LevelFn.lift {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M) (a : LevelFn N) : LevelFn M where
  g := a.g
  s := a.s
  analytic := a.analytic
  invariant := fun σ hσ τ => a.invariant σ (mem_gamma0_of_dvd h hσ) τ
  growth := a.growth
  realizes := a.realizes
  mem := mff_le_of_dvd h a.mem

/-- A level-`N` section together with level-`M` functions forms a level-`M` family with a common
denominator. -/
theorem exists_secFamily_of_dvd {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M) (r : ChartSections N)
    {m : ℕ} (Φ : Fin m → LevelFn M) :
    ∃ F : SecFamily M m, (∀ τ : ℍ, X0Branch.finitePointEval N τ r = F.g 0 τ) ∧
      ∀ k : Fin m, F.g k.succ = (Φ k).g := by
  obtain ⟨F₀, hF₀, -⟩ := exists_secFamily N r (Fin.elim0 : Fin 0 → LevelFn N)
  refine ⟨{ g := Fin.cons (F₀.g 0) fun k => (Φ k).g
            analytic := fun k => Fin.cases (F₀.analytic 0) (fun k => (Φ k).analytic) k
            invariant := fun k => Fin.cases (fun σ hσ τ => F₀.invariant 0 σ (mem_gamma0_of_dvd h hσ) τ)
              (fun k => (Φ k).invariant) k
            den := F₀.den
            den_ne := F₀.den_ne
            num := Fin.cons ((F₀.num 0).lift h) fun k => LevelFn.polyJMul F₀.den (Φ k)
            num_eq := fun k => Fin.cases (F₀.num_eq 0) (fun k z _ => rfl) k }, hF₀, fun k => rfl⟩

/-- **Galois-point lemma for a level-`N` section in a level-`M` family**, `N ∣ M`: the translate also
moves `j(Mτ)`. -/
theorem galois_point_section_of_dvd {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M)
    (r : ChartSections N) {m : ℕ} (Φ : Fin m → LevelFn M) (τ : ℍ) (K : IntermediateField ℚ ℂ)
    (hjK : X0Model.analyticJ τ ∈ K)
    (hr : ∀ γ : SL(2, ℤ), X0Branch.finitePointEval N (γ • τ) r ∈ K)
    (hΦ : ∀ (k : Fin m) (γ : SL(2, ℤ)), (Φ k).g (γ • τ : ℍ) ∈ K)
    (hjM : ∀ γ : SL(2, ℤ), jNFunction M (γ • τ : ℍ) ∈ K)
    (σ : K ≃ₐ[ℚ] K) (hσ : σ ⟨X0Model.analyticJ τ, hjK⟩ = ⟨X0Model.analyticJ τ, hjK⟩) :
    ∃ γ : SL(2, ℤ),
      ((σ ⟨X0Branch.finitePointEval N τ r, by simpa using hr 1⟩ : K) : ℂ) =
        X0Branch.finitePointEval N (γ • τ) r ∧
      (∀ k, ((σ ⟨(Φ k).g τ, by simpa using hΦ k 1⟩ : K) : ℂ) = (Φ k).g (γ • τ : ℍ)) ∧
      ((σ ⟨jNFunction M τ, by simpa using hjM 1⟩ : K) : ℂ) = jNFunction M (γ • τ : ℍ) := by
  obtain ⟨F, hF0, hFs⟩ := exists_secFamily_of_dvd h r Φ
  have hval : ∀ (k : Fin (m + 1)) (γ : SL(2, ℤ)), F.g k (γ • τ : ℍ) ∈ K := by
    intro k γ
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [← hF0]
      exact hr γ
    · rw [hFs]
      exact hΦ k γ
  obtain ⟨γ, hγ, hγM⟩ := galois_point F τ K hjK hval hjM σ hσ
  refine ⟨γ, ?_, fun k => ?_, hγM⟩
  · have e0 : (⟨X0Branch.finitePointEval N τ r, by simpa using hr 1⟩ : K) =
        ⟨F.g 0 τ, by simpa using hval 0 1⟩ := Subtype.ext (hF0 τ)
    rw [e0, hγ 0, ← hF0]
  · have ek : (⟨(Φ k).g τ, by simpa using hΦ k 1⟩ : K) =
        ⟨F.g k.succ τ, by simpa using hval k.succ 1⟩ :=
      Subtype.ext (congrFun (hFs k) (τ : ℂ)).symm
    rw [ek, hγ k.succ, hFs]

end ZInQ.Manuscript.RC.CMBranch
