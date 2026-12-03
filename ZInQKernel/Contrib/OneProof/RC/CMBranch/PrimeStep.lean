import ZInQKernel.Contrib.OneProof.RC.CMBranch.LevelChange
import ZInQKernel.Contrib.OneProof.RC.CMBranch.Algebraicity
import ZInQKernel.Contrib.OneProof.RC.CMBranch.GaloisHull
import ZInQKernel.Contrib.OneProof.RC.CMBranch.Separation
import ZInQKernel.Contrib.OneProof.RC.CMBranch.GoodPrimes
import ZInQKernel.Contrib.OneProof.RC.CMBranch.HeegnerValues
import ZInQKernel.Contrib.OneProof.RC.CMBranch.HeegnerClauses
import ZInQKernel.Contrib.OneProof.RC.CMBranch.Primitivity

/-! The prime step: for a good prime `ℓ`, the finite-chart section values at a Heegner point of
conductor `c` lie in every finite-dimensional subfield of `ℂ` containing `j(τ)` and the singular
moduli of the order of conductor `c ℓ`. -/

noncomputable section

open UpperHalfPlane Polynomial IntermediateField
open scoped MatrixGroups
open ZInQ.Manuscript.RC.ModFnField ZInQ.Manuscript.RC.ModFnClassify ZInQ.Contrib.CloudB3RC53.CST

namespace ZInQ.Manuscript.RC.CMBranch

/-- The value at a translate depends only on the coset. -/
theorem value_translate_eq_out {M : ℕ} {g : ℂ → ℂ} (hi : LevelInvariant M g) (τ : ℍ)
    (γ : SL(2, ℤ)) :
    g (γ • τ : ℍ) = g (Quotient.out (Quotient.mk'' γ : LevelCosets M) • τ : ℍ) := by
  have h := orbitValue_eq_out hi (Quotient.mk'' γ : LevelCosets M) τ
  exact h

/-- **Prime step.** -/
theorem values_mem_of_prime (N : ℕ) [NeZero N] {K : Type} [Field K] [NumberField K]
    (hk : Module.finrank ℚ K = 2) (hc : NumberField.IsTotallyComplex K) (κ : K →+* ℂ)
    {c ℓ : ℕ} [NeZero c] [NeZero ℓ] [NeZero (c * ℓ)] [NeZero (N * ℓ)] [hℓf : Fact ℓ.Prime]
    {A B C : ℤ} (hd : NumberField.discr K * c ^ 2 < 0)
    (hdN : IsCoprime (NumberField.discr K * c ^ 2) N)
    (hform : IsHeegnerForm N (NumberField.discr K * c ^ 2) A B C)
    (hprim : (Int.gcd (Int.gcd A B) C) = 1) (hℓ2 : ℓ ≠ 2)
    (hns : ∀ x : ZMod ℓ, x ^ 2 ≠ ((NumberField.discr K * c ^ 2 : ℤ) : ZMod ℓ))
    (hbig : 2 * N * A.natAbs < ℓ) (hℓA : ¬ (ℓ : ℤ) ∣ A) (hℓN : ¬ (ℓ : ℤ) ∣ N)
    (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    (hsing : ∀ I, CMField2.singularModulus (conductorOrder K (c * ℓ)) hk hc κ I ∈ F)
    (hj : X0Model.analyticJ (cmPoint A B (NumberField.discr K * c ^ 2)) ∈ F)
    (r : ChartSections N) :
    X0Branch.finitePointEval N (cmPoint A B (NumberField.discr K * c ^ 2)) r ∈ F := by
  classical
  set τ := cmPoint A B (NumberField.discr K * c ^ 2) with hτ
  obtain ⟨hA, -, hdisc⟩ := isHeegnerForm_clauses hform
  have hroot := cmPoint_root hA hd hdisc
  -- the scaled values lie in `F`
  obtain ⟨⟨J₁, hJ₁⟩, ⟨J₂, hJ₂⟩⟩ := scaled_values hk hc κ hℓf.out hd hdN hform hℓA hℓN
  have hj1 : X0Model.analyticJ (X0Model.dilate ℓ τ) ∈ F := hJ₁ ▸ hsing J₁
  have hj2 : X0Model.analyticJ (X0Model.dilate (N * ℓ) τ) ∈ F := hJ₂ ▸ hsing J₂
  -- the family at level `N ℓ`
  have hNM : N ∣ N * ℓ := dvd_mul_right N ℓ
  have hℓM : ℓ ∣ N * ℓ := dvd_mul_left ℓ N
  let Φ : Fin 1 → LevelFn (N * ℓ) := fun _ => (LevelFn.jN ℓ).lift hℓM
  obtain ⟨SF, hSF0, hSFs⟩ := exists_secFamily_of_dvd hNM r Φ
  have hjint : IsIntegral ℚ (X0Model.analyticJ τ) :=
    (Algebra.IsIntegral.isIntegral (⟨_, hj⟩ : F)).map (IsScalarTower.toAlgHom ℚ F ℂ)
  have halg := SF.isIntegral_values τ hjint
  -- a finite Galois hull containing every value at every translate
  let _ := Fintype.ofFinite (LevelCosets (N * ℓ))
  let V₀ : Finset ℂ := Finset.univ.image
    (fun c : LevelCosets (N * ℓ) => SF.g 0 (Quotient.out c • τ : ℍ))
  let V₁ : Finset ℂ := Finset.univ.image
    (fun c : LevelCosets (N * ℓ) => SF.g 1 (Quotient.out c • τ : ℍ))
  let V₂ : Finset ℂ := Finset.univ.image
    (fun c : LevelCosets (N * ℓ) => jNFunction (N * ℓ) (Quotient.out c • τ : ℍ))
  let V : Finset ℂ := insert (X0Model.analyticJ τ) (V₀ ∪ V₁ ∪ V₂)
  have hV : ∀ v ∈ V, IsIntegral ℚ v := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hjint
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hv
        exact (halg _).1 0
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hv
        exact (halg _).1 1
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hv
      exact (halg _).2
  obtain ⟨L, hLfin, hLgal, hFL, hVL⟩ := exists_galois_hull F V hV
  have hjL : X0Model.analyticJ τ ∈ L := hVL _ (Finset.mem_insert_self _ _)
  have hg0 (γ : SL(2, ℤ)) : SF.g 0 (γ • τ : ℍ) ∈ L := by
    rw [value_translate_eq_out (SF.invariant 0) τ γ]
    exact hVL _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  have hg1 (γ : SL(2, ℤ)) : SF.g 1 (γ • τ : ℍ) ∈ L := by
    rw [value_translate_eq_out (SF.invariant 1) τ γ]
    exact hVL _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  have hgM (γ : SL(2, ℤ)) : jNFunction (N * ℓ) (γ • τ : ℍ) ∈ L := by
    rw [value_translate_eq_out (jNFunction_invariant (N * ℓ)) τ γ]
    exact hVL _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hr (γ : SL(2, ℤ)) : X0Branch.finitePointEval N (γ • τ) r ∈ L := by
    rw [hSF0]
    exact hg0 γ
  have hΦ (k : Fin 1) (γ : SL(2, ℤ)) : (Φ k).g (γ • τ : ℍ) ∈ L := by
    rw [← hSFs k, Fin.fin_one_eq_zero k]
    exact hg1 γ
  have hy : X0Branch.finitePointEval N τ r ∈ L := by
    simpa using hr 1
  refine mem_of_forall_fixed hFL hy fun σ hσF => ?_
  have hσj : σ ⟨_, hjL⟩ = ⟨_, hjL⟩ := hσF _ hj
  obtain ⟨γ, h1, h2, h3⟩ := galois_point_section_of_dvd hNM r Φ τ L hjL hr hΦ hgM σ hσj
  -- the two scaled `j`-values are fixed
  have hΦτ : (Φ 0).g τ ∈ F := by
    simpa [Φ, LevelFn.lift, LevelFn.jN, jNFunction, X0Model.analyticJN] using hj1
  have hjMτ : jNFunction (N * ℓ) τ ∈ F := by
    simpa [jNFunction, X0Model.analyticJN] using hj2
  have e2 : (Φ 0).g (γ • τ : ℍ) = (Φ 0).g τ := by
    rw [← h2 0]
    exact congrArg Subtype.val (hσF _ hΦτ)
  have e3 : jNFunction (N * ℓ) (γ • τ : ℍ) = jNFunction (N * ℓ) τ := by
    rw [← h3]
    exact congrArg Subtype.val (hσF _ hjMτ)
  have e2' : X0Model.analyticJ (X0Model.dilate ℓ τ) =
      X0Model.analyticJ (X0Model.dilate ℓ (γ • τ)) := by
    simp only [Φ, LevelFn.lift, LevelFn.jN, jNFunction, X0Model.analyticJN,
      UpperHalfPlane.ofComplex_apply] at e2
    exact e2.symm
  have e3' : X0Model.analyticJ (X0Model.dilate (N * ℓ) τ) =
      X0Model.analyticJ (X0Model.dilate (N * ℓ) (γ • τ)) := by
    simp only [jNFunction, X0Model.analyticJN, UpperHalfPlane.ofComplex_apply] at e3
    exact e3.symm
  obtain ⟨γ₂, hγ₂⟩ := (X0Model2.analyticJ_eq_iff _ _).mp e2'
  obtain ⟨γ₃, hγ₃⟩ := (X0Model2.analyticJ_eq_iff _ _).mp e3'
  -- separation of fibre-mates
  have hns' : ∀ x : ZMod ℓ, x ^ 2 ≠ ((B ^ 2 - 4 * A * C : ℤ) : ZMod ℓ) := by
    rw [hdisc]
    exact hns
  have hE := not_dvd_of_large (N := N) (hdisc ▸ hd) hbig
  obtain ⟨δ, hδ, hδτ⟩ := mem_gamma0_orbit_of_two_levels hℓ2 hA.ne' hprim hroot hns' hE γ γ₂ γ₃
    hγ₂.symm hγ₃.symm
  apply Subtype.ext
  calc ((σ ⟨_, hy⟩ : L) : ℂ) = X0Branch.finitePointEval N (γ • τ) r := h1
    _ = X0Branch.finitePointEval N (δ • τ) r := by rw [hδτ]
    _ = X0Branch.finitePointEval N τ r := by
      rw [X0Branch.finitePointEval_eq N _ _ (X0Model2.complexPoint_smul N δ hδ τ)]

end ZInQ.Manuscript.RC.CMBranch
