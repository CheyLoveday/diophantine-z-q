import ZInQKernel.Contrib.OneProof.Ms7Mx.CarayolE.LocalGlobal

/-!
# The ramified-line clause for `rhoL`

`BridgeB.RamLineClause f ℓ lam ρ` asks, at every prime `p ≠ ℓ` with `p ∥ N` at which the nebentypus
`χ` of `f` is ramified, that at every place `v` above `p` the representation `ρ` restricted to the
decomposition group `D_v` be diagonal in a suitable basis, with first character unramified and
equal to `a_p` on arithmetic Frobenius elements (`BridgeB.RamLineAt`).

For `ρ = rhoL` (the Darmon–Diamond–Taylor representation `ddtRep` read in `K_{f,λ}`) this file
derives the clause from two inputs:
* `DDTThm31ae` (e), second sentence (Darmon–Diamond–Taylor, Thm 3.1 (e)): when `p ∥ N` and `p`
  divides the conductor of the nebentypus, the local representation `ρ ∘ decomp_p` is conjugate,
  over `ℚ_ℓ(ι(a_n))`, to `diag(χ_loc⁻¹ ε ψ(·), χ_loc)` with `χ_loc` unramified and
  `χ_loc(Frob_p) = a_p`;
* the printed row `LocalGlobalDecomp p` (decomposition groups above `p` are conjugates of the image
  of `G_{ℚ_p}`, compatibly with inertia and Frobenius).

## Main results

* `dvd_conductor_of_ramified` (PROVED): a nebentypus nontrivial on the units `≡ 1 mod N/p` has
  conductor divisible by `p`.
* `ddtRep_split` (PROVED): DDT (e), ramified case, for `ddtRep`.
* `exists_GL_pull`, `map_pullRep` (PROVED): matrices with entries in `j(K_λ)` come from `K_λ`.
* `ramLineAt_rhoL`, `ramLineClause_rhoL` (PROVED from the two inputs).
* `carayolThmAJointDetE_of_ddt`, `carayolThmAJointDet_of_ddt` (PROVED): the Phase 1 assembly with
  the ramified-line hypothesis discharged.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CarayolE

open PkgI4 IsDedekindDomain NumberField
open ZInQ.Contrib.OneProof.Ms7Mx.E25
open ZInQ.Manuscript.PoleS12.HRankTwist.Local (DDTThm31ae IsLocalArithFrob)

attribute [local instance] algL finiteDimensional_adicCompletion

/-! ## The conductor of a nebentypus ramified at `p` -/

section Conductor

variable {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)

/-- **A nebentypus nontrivial on the units `≡ 1 mod N/p` has conductor divisible by `p`**
(PROVED). -/
theorem dvd_conductor_of_ramified {p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (hu : ∃ u : (ZMod N)ˣ, ((u : ZMod N).cast : ZMod (N / p)) = 1 ∧ f.χ u ≠ 1) :
    p ∣ f.dirichletLift.conductor := by
  by_contra hnd
  obtain ⟨u, hu1, huχ⟩ := hu
  have hdvd : N / p ∣ N := Nat.div_dvd_of_dvd hpN
  have hcop : f.dirichletLift.conductor.Coprime p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm
  have hcd : f.dirichletLift.conductor ∣ N / p := by
    have h1 : f.dirichletLift.conductor ∣ p * (N / p) := by
      rw [Nat.mul_div_cancel' hpN]
      exact DirichletCharacter.conductor_dvd_level _
    exact hcop.dvd_of_dvd_mul_left h1
  have hft : f.dirichletLift.FactorsThrough (N / p) :=
    DirichletCharacter.FactorsThrough.mono _ (DirichletCharacter.factorsThrough_conductor _) hcd
      hdvd
  have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd).1 hft
  have hu' : u ∈ (ZMod.unitsMap hdvd).ker := by
    rw [MonoidHom.mem_ker]
    exact Units.ext hu1
  have h2 := hker hu'
  rw [MonoidHom.mem_ker] at h2
  apply huχ
  rw [← HeckeRing.GL2.Newform.dirichletLift_equivToUnitHom f]
  exact h2

end Conductor

/-! ## Matrices with entries in `j(K_λ)` -/

section Pull

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
  (lam : HeightOneSpectrum (𝓞 K)) [lam.asIdeal.LiesOver (vQ ℓ).asIdeal]

/-- **A matrix of `GL₂(ℚ̄_ℓ)` with entries in `j(K_λ)` comes from `GL₂(K_λ)`** (PROVED). -/
theorem exists_GL_pull (g : GL (Fin 2) (PadicAlgCl ℓ))
    (hg : ∀ i j : Fin 2, ∃ y, embL ℓ lam y = (g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i j) :
    ∃ gL : GL (Fin 2) (lam.adicCompletion K),
      Matrix.GeneralLinearGroup.map (embL ℓ lam).toRingHom gL = g := by
  let M : Matrix (Fin 2) (Fin 2) (lam.adicCompletion K) :=
    (g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).map (embInv ℓ lam)
  have hMg : M.map (embL ℓ lam) = (g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := by
    ext i j
    exact embL_embInv ℓ lam (hg i j)
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 : (embL ℓ lam).toRingHom M.det = ((embL ℓ lam).toRingHom.mapMatrix M).det :=
      RingHom.map_det _ _
    rw [h0, map_zero] at h1
    have h2 : ((embL ℓ lam).toRingHom.mapMatrix M) = (g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) :=
      hMg
    rw [h2] at h1
    exact (Matrix.GeneralLinearGroup.det g).ne_zero (by
      rw [Matrix.GeneralLinearGroup.val_det_apply]
      exact h1.symm)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_⟩
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  exact congrFun (congrFun hMg i) j

/-- `j(j⁻¹ ∘ ρ) = ρ` on `GL₂` (PROVED). -/
theorem map_pullRep (ρ : GaloisRep ℓ 2) (hρ : EntriesIn lam ρ) (σ : GQ) :
    Matrix.GeneralLinearGroup.map (embL ℓ lam).toRingHom (pullRep ρ hρ σ) = ρ.toHom σ := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, pullRep_val]
  exact embL_embInv ℓ lam (hρ σ i j)

end Pull

/-! ## The swap matrix -/

section Swap

variable {R : Type*} [CommRing R]

/-- The swap matrix `!![0, 1; 1, 0]`. -/
def swapGL : GL (Fin 2) R :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem swapGL_inv : (swapGL : GL (Fin 2) R)⁻¹ = swapGL := by
  rw [inv_eq_iff_mul_eq_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapGL, Matrix.mul_apply, Fin.sum_univ_two]

theorem map_swapGL {S : Type*} [CommRing S] (φ : R →+* S) :
    Matrix.GeneralLinearGroup.map φ (swapGL : GL (Fin 2) R) = swapGL := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp [swapGL]

theorem swap_diag (d c : R) :
    !![0, 1; 1, 0] * !![d, 0; 0, c] * !![0, 1; 1, 0] = !![c, 0; 0, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end Swap

/-! ## DDT (e) for `ddtRep`, and the ramified-line clause -/

section Line

variable {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
  [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))]
  (ℓ : ℕ) [Fact ℓ.Prime]
  (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))))
  [lam.asIdeal.LiesOver (vQ ℓ).asIdeal]

/-- **DDT (e), ramified nebentypus, for `ddtRep`** (PROVED from `DDTThm31ae`): an unramified local
character `χ` with `χ(Frob_p) = ι(α_p)` and a matrix `g` with entries in `ℚ_ℓ(ι(α_n))` such that
`g (ddtRep ∘ decomp_p) g⁻¹` is upper-left-free diagonal with lower-right entry `χ`. -/
theorem ddtRep_split (hD : DDTThm31ae) (p : ℕ) [Fact p.Prime] (hpℓ : p ≠ ℓ) (hpN : p ∣ N)
    (hpN2 : ¬ p ^ 2 ∣ N) (hcond : p ∣ f.dirichletLift.conductor) :
    ∃ (χ : GQp p →* (PadicAlgCl ℓ)ˣ) (g : GL (Fin 2) (PadicAlgCl ℓ)),
      (∀ σ ∈ LadicCond.inertiaSet, χ σ = 1) ∧
      (∀ σ : GQp p, IsLocalArithFrob p σ →
        ((χ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = iotaL f ℓ lam (alpha f p)) ∧
      (∀ i j : Fin 2, (g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i j ∈
        IntermediateField.adjoin ℚ_[ℓ] (((⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) :
          Set (PadicAlgCl ℓ)) ∪ Set.range fun n => iotaL f ℓ lam (alpha f n))) ∧
      ∀ σ : GQp p, ∃ d : PadicAlgCl ℓ,
        ((g * (ddtRep f ℓ lam hD).toHom (decomp p σ) * g⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) :
          Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
            !![d, 0; 0, ((χ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)] := by
  obtain ⟨⟨χ, hcont, hχI, hχF⟩, hall⟩ :=
    (hD N f ℓ iotaC (iotaL f ℓ lam) (alpha f) (beta f) (iotaC_alpha f) (iotaC_beta f) ⊥
      inferInstance).choose_spec.2.2 p hpℓ hpN hpN2
  obtain ⟨g, hgE, hg⟩ := (hall χ hcont hχI hχF).2 hcond (natCard_rootsOfUnity_qbar N)
  exact ⟨χ, g, hχI, hχF, hgE, fun σ => ⟨_, hg σ⟩⟩

/-- `ℚ_ℓ(ι(α_n)) ⊆ j(K_λ)` (PROVED; the argument of `ddtRep_entriesIn`). -/
theorem adjoin_le_fieldRange :
    IntermediateField.adjoin ℚ_[ℓ]
      (((⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) : Set (PadicAlgCl ℓ)) ∪
        Set.range fun n => iotaL f ℓ lam (alpha f n)) ≤ (embL ℓ lam).fieldRange := by
  rw [IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨n, rfl⟩)
  · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact ⟨algebraMap _ _ r, (embL ℓ lam).commutes r⟩
  · exact ⟨_, (iotaL_pre f ℓ lam _).symm⟩

/-- `ι(α_p) = j(a_p)` (PROVED). -/
theorem iotaL_alpha_eq_apAt (p : ℕ) :
    iotaL f ℓ lam (alpha f p) =
      embL ℓ lam (ZInQ.Manuscript.RC.EvenDensity.BridgeB.apAt f lam p) :=
  iotaL_pre f ℓ lam _

/-- **The ramified line at `p` for `rhoL`** (PROVED from `DDTThm31ae` and `LocalGlobalDecomp p`). -/
theorem ramLineAt_rhoL (hD : DDTThm31ae) (p : ℕ) [Fact p.Prime] (hLG : LocalGlobalDecomp p)
    (hpℓ : p ≠ ℓ) (hpN : p ∣ N) (hpN2 : ¬ p ^ 2 ∣ N) (hcond : p ∣ f.dirichletLift.conductor) :
    ZInQ.Manuscript.RC.EvenDensity.BridgeB.RamLineAt (rhoL f ℓ lam hD) p
      (ZInQ.Manuscript.RC.EvenDensity.BridgeB.apAt f lam p) := by
  obtain ⟨χ, g, hχI, hχF, hgE, hsplit⟩ := ddtRep_split f ℓ lam hD p hpℓ hpN hpN2 hcond
  obtain ⟨gL, hgL⟩ := exists_GL_pull lam g
    (fun i j => AlgHom.mem_fieldRange.1 (adjoin_le_fieldRange f ℓ lam (hgE i j)))
  intro v hv
  obtain ⟨g₀, hg₀⟩ := hLG v hv
  obtain ⟨b, hb⟩ : ∃ b : GL (Fin 2)
      (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))),
      b = swapGL * gL * (rhoL f ℓ lam hD g₀)⁻¹ := ⟨_, rfl⟩
  have hjρ : ∀ x : GQ, Matrix.GeneralLinearGroup.map (embL ℓ lam).toRingHom
      (rhoL f ℓ lam hD x) = (ddtRep f ℓ lam hD).toHom x := fun x =>
    map_pullRep lam (ddtRep f ℓ lam hD) (ddtRep_entriesIn f ℓ lam hD) x
  have hsw : Matrix.GeneralLinearGroup.map (embL ℓ lam).toRingHom
      (swapGL : GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))) =
        swapGL :=
    map_swapGL _
  -- the image of `b ρ(σ) b⁻¹` under `j`, for `σ = g₀ decomp_p(σ_loc) g₀⁻¹`
  have key : ∀ (σ : GQ) (σloc : GQp p), decomp p σloc = g₀⁻¹ * σ * g₀ →
      ∃ d : PadicAlgCl ℓ, ((Matrix.GeneralLinearGroup.map (embL ℓ lam).toRingHom
        (b * rhoL f ℓ lam hD σ * b⁻¹) : GL (Fin 2) (PadicAlgCl ℓ)) :
          Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
        !![((χ σloc : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ), 0; 0, d] := by
    intro σ σloc h
    have hσ : σ = g₀ * decomp p σloc * g₀⁻¹ := by rw [h]; group
    have hgrp : Matrix.GeneralLinearGroup.map (embL ℓ lam).toRingHom
        (b * rhoL f ℓ lam hD σ * b⁻¹) =
          swapGL * (g * (ddtRep f ℓ lam hD).toHom (decomp p σloc) * g⁻¹) * swapGL := by
      rw [hσ, hb]
      simp only [map_mul, map_inv, hjρ, hgL, hsw, mul_inv_rev, inv_inv, swapGL_inv]
      group
    obtain ⟨d, hd⟩ := hsplit σloc
    refine ⟨d, ?_⟩
    rw [hgrp, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hd]
    exact swap_diag d _
  refine ⟨b, fun σ => ((b * rhoL f ℓ lam hD σ * b⁻¹ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _) 0 0,
    fun σ => ((b * rhoL f ℓ lam hD σ * b⁻¹ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) _) 1 1,
    ?_, ?_, ?_⟩
  · -- diagonal on `D_v`
    intro σ
    obtain ⟨σloc, hdec, -, -⟩ := hg₀ σ σ.2
    obtain ⟨d, hk⟩ := key σ σloc hdec
    have hoff : ∀ i j : Fin 2,
        (!![((χ σloc : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ), 0; 0, d] : Matrix (Fin 2) (Fin 2)
          (PadicAlgCl ℓ)) i j = 0 →
        ((b * rhoL f ℓ lam hD σ * b⁻¹ : GL (Fin 2)
          (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))) :
            Matrix (Fin 2) (Fin 2)
              (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))) i j = 0 := by
      intro i j hij
      apply embL_injective ℓ lam
      have h1 := congrFun (congrFun hk i) j
      rw [Matrix.GeneralLinearGroup.map_apply] at h1
      rw [map_zero]
      exact h1.trans hij
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact (Matrix.diagonal_apply_eq _ _).symm
    · rw [Matrix.diagonal_apply_ne _ (by decide)]
      exact hoff 0 1 rfl
    · rw [Matrix.diagonal_apply_ne _ (by decide)]
      exact hoff 1 0 rfl
    · exact (Matrix.diagonal_apply_eq _ _).symm
  · -- the first character is unramified
    intro σ hσ
    obtain ⟨σloc, hdec, hI, -⟩ := hg₀ σ σ.2
    have hχ1 : χ σloc = 1 := hχI σloc (hI σ.2 hσ)
    obtain ⟨d, hk⟩ := key σ σloc hdec
    have h1 := congrFun (congrFun hk 0) 0
    rw [Matrix.GeneralLinearGroup.map_apply] at h1
    apply embL_injective ℓ lam
    rw [map_one]
    refine h1.trans ?_
    show ((χ σloc : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = 1
    rw [hχ1, Units.val_one]
  · -- the first character is `a_p` on arithmetic Frobenius elements
    intro σ hσ
    obtain ⟨σloc, hdec, -, hF⟩ := hg₀ σ hσ.1
    have hχF' := hχF σloc (hF hσ)
    obtain ⟨d, hk⟩ := key σ σloc hdec
    have h1 := congrFun (congrFun hk 0) 0
    rw [Matrix.GeneralLinearGroup.map_apply] at h1
    apply embL_injective ℓ lam
    rw [← iotaL_alpha_eq_apAt f ℓ lam p, ← hχF']
    exact h1

/-- **The ramified-line clause for `rhoL`** (PROVED from `DDTThm31ae` and `LocalGlobalDecomp`). -/
theorem ramLineClause_rhoL (hD : DDTThm31ae)
    (hLG : ∀ (p : ℕ) [Fact p.Prime], LocalGlobalDecomp p) :
    ZInQ.Manuscript.RC.EvenDensity.BridgeB.RamLineClause f ℓ lam (rhoL f ℓ lam hD) := by
  intro p hp hpℓ hpN hpN2 hu
  have : Fact p.Prime := ⟨hp⟩
  exact ramLineAt_rhoL f ℓ lam hD p (hLG p) hpℓ hpN hpN2 (dvd_conductor_of_ramified f hp hpN hu)

end Line

/-! ## The assembly without the ramified-line hypothesis -/

/-- **`Ms7E14.CarayolThmAJointDetE` from `DDTThm31ae` and `LocalGlobalDecomp`** (PROVED). -/
theorem carayolThmAJointDetE_of_ddt (hD : DDTThm31ae)
    (hLG : ∀ (p : ℕ) [Fact p.Prime], LocalGlobalDecomp p) :
    ZInQ.Contrib.OneProof.Ms7E14.CarayolThmAJointDetE :=
  carayolThmAJointDetE_of_ddt_of_ramLine hD fun _ _ f _ ℓ _ lam _ =>
    ramLineClause_rhoL f ℓ lam hD hLG

/-- **`BridgeB.CarayolThmAJointDet` from `DDTThm31ae` and `LocalGlobalDecomp`** (PROVED). -/
theorem carayolThmAJointDet_of_ddt (hD : DDTThm31ae)
    (hLG : ∀ (p : ℕ) [Fact p.Prime], LocalGlobalDecomp p) :
    ZInQ.Manuscript.RC.EvenDensity.BridgeB.CarayolThmAJointDet :=
  carayolThmAJointDet_of_ddt_of_ramLine hD fun _ _ f _ ℓ _ lam _ =>
    ramLineClause_rhoL f ℓ lam hD hLG

end ZInQ.Contrib.OneProof.Ms7Mx.CarayolE
