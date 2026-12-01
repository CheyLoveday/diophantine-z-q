import ZInQKernel.Contrib.OneProof.MsAppELengths.PosLES

/-!
# Naturality of the positive-cone sequence in the coefficients

Manuscript App. E, tex 7404–7426 and 7734–7741: the sequences of the positive cone at the finite
precisions `2^i` are compatible with the reduction maps, so that they can be passed to the limit.
For an equivariant map `f : M → M'` of finite discrete modules, the maps `gH`, `rH`, `iH` of
`PosLES.lean` commute with the maps induced by `f` on `H^q(C⁺)` (`posMap`), on
`H^q(G_{ℚ,S}, -)` and on `H^q(ℝ, -)`. Kinds: PROVED.
-/

open CategoryTheory Limits HomologicalComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.AppEK1
open NumberField IsDedekindDomain

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

section Elementwise

variable {ι : Type} {c : ComplexShape ι} {C D : HomologicalComplex (ModuleCat.{0} ℤ) c}

theorem homologyMap_π_apply (ψ : C ⟶ D) (i : ι) (x : C.cycles i) :
    (homologyMap ψ i).hom ((C.homologyπ i).hom x) = (D.homologyπ i).hom ((cyclesMap ψ i).hom x) := by
  have := congrArg (fun f => ModuleCat.Hom.hom f x) (homologyπ_naturality ψ i)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
  exact this

theorem iCycles_cyclesMap_apply (ψ : C ⟶ D) (i : ι) (x : C.cycles i) :
    (D.iCycles i).hom ((cyclesMap ψ i).hom x) = (ψ.f i).hom ((C.iCycles i).hom x) := by
  have := congrArg (fun f => ModuleCat.Hom.hom f x) (cyclesMap_i ψ i)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
  exact this

theorem π_eq_of_iCycles_eq (i : ι) (x y : C.cycles i)
    (h : (C.iCycles i).hom x = (C.iCycles i).hom y) :
    (C.homologyπ i).hom x = (C.homologyπ i).hom y := by
  rw [(ModuleCat.mono_iff_injective (C.iCycles i)).1 inferInstance h]

end Elementwise

section Natural

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))
  {M : Type} [AddCommGroup M] [DistribMulAction (GKS ℚ S) M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (GKS ℚ S) M]
  {M' : Type} [AddCommGroup M'] [DistribMulAction (GKS ℚ S) M'] [TopologicalSpace M']
  [DiscreteTopology M'] [ContinuousAdd M'] [ContinuousSMul (GKS ℚ S) M']
  (f : M →ₗ[ℤ] M') (hf : ∀ (g : GKS ℚ S) (m : M), f (g • m) = g • f m)

/-- **`globHomIso` is natural.** PROVED. -/
theorem globHomIso_natural (q : ℕ) (h : (KG S M).homology q) :
    (globHomIso S M' q).hom.hom ((homologyMap (posGlobalMap f hf) q).hom h) =
      (homologyMap (GHom.toCC (natHom (posGlobalMap f hf))) q).hom
        ((globHomIso S M q).hom.hom h) := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((KG S M).homologyπ q)).1 inferInstance h
  obtain ⟨c₃, hc₃i, hc₃⟩ := globHomIso_exists S M q c
  rw [homologyMap_π_apply]
  obtain ⟨c₃', hc₃i', hc₃'⟩ := globHomIso_exists S M' q ((cyclesMap (posGlobalMap f hf) q).hom c)
  rw [hc₃', hc₃, homologyMap_π_apply]
  apply π_eq_of_iCycles_eq
  rw [hc₃i', iCycles_cyclesMap_apply, iCycles_cyclesMap_apply, hc₃i]
  rfl

theorem posSES_g_natural :
    GHom.toCC (posMap f hf) ≫ (posSES ℤ S M').g =
      (posSES ℤ S M).g ≫ GHom.toCC (natHom (posGlobalMap f hf)) := by
  ext i x
  rfl

/-- **`gH` is natural**: `H^q(C⁺(M)) → H^q(G_{ℚ,S}, M)` commutes with `f`. PROVED. -/
theorem gH_natural (q : ℕ) (x : (X2 S M).homology q) :
    gH S M' q ((homologyMap (GHom.toCC (posMap f hf)) q).hom x) =
      (homologyMap (posGlobalMap f hf) q).hom (gH S M q x) := by
  apply iso_hom_injective (globHomIso S M' q)
  have hc : (homologyMap (posSES ℤ S M').g q).hom ((homologyMap (GHom.toCC (posMap f hf)) q).hom x) =
      (homologyMap (GHom.toCC (natHom (posGlobalMap f hf))) q).hom
        ((homologyMap (posSES ℤ S M).g q).hom x) := by
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((X2 S M).homologyπ q)).1 inferInstance x
    erw [homologyMap_π_apply, homologyMap_π_apply, homologyMap_π_apply, homologyMap_π_apply]
    apply π_eq_of_iCycles_eq
    erw [iCycles_cyclesMap_apply, iCycles_cyclesMap_apply, iCycles_cyclesMap_apply,
      iCycles_cyclesMap_apply]
    rfl
  refine (iso_inv_hom_apply _ _).trans ?_
  refine Eq.trans ?_ (globHomIso_natural S f hf q _).symm
  refine Eq.trans ?_ (congrArg _ (iso_inv_hom_apply (globHomIso S M q) _)).symm
  exact hc

/-- **`rH` is natural** (restriction to the real place commutes with `f`). PROVED. -/
theorem rH_natural (q : ℕ) (h : (KG S M).homology q) :
    rH S M' q ((homologyMap (posGlobalMap f hf) q).hom h) =
      (homologyMap (posRealMap f hf) q).hom (rH S M q h) := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((KG S M).homologyπ q)).1 inferInstance h
  change (homologyMap (resCochains (k := ℤ) (M := M') (realLocMap S)) q).hom _ =
    (homologyMap (posRealMap f hf) q).hom
      ((homologyMap (resCochains (k := ℤ) (M := M) (realLocMap S)) q).hom _)
  erw [homologyMap_π_apply, homologyMap_π_apply, homologyMap_π_apply, homologyMap_π_apply]
  apply π_eq_of_iCycles_eq
  erw [iCycles_cyclesMap_apply, iCycles_cyclesMap_apply, iCycles_cyclesMap_apply,
    iCycles_cyclesMap_apply]
  rfl

theorem natF_castNat {K L : CochainComplex (ModuleCat.{0} ℤ) ℕ} (φ : K ⟶ L) {a b : ℤ}
    (h : a = b) (y : natX K a) : natF φ b (castNat K h y) = castNat L h (natF φ a y) := by
  subst h; rfl

theorem posMap_incl_locRealAdd (q : ℕ) (y : (KR S M).X q) :
    ((GHom.toCC (posMap f hf)).f ((q : ℤ) + 1)).hom (((posSES ℤ S M).f.f ((q : ℤ) + 1)).hom
      ((locRealAdd S M q).symm y)) =
    ((posSES ℤ S M').f.f ((q : ℤ) + 1)).hom
      ((locRealAdd S M' q).symm (((posRealMap f hf).f q).hom y)) := by
  refine Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (funext fun v => ?_))
  · change natF (posGlobalMap f hf) ((q : ℤ) + 1) 0 = 0
    exact map_zero _
  change natF (posRealMap f hf) ((q : ℤ) + 1 - 1) (((-1 : ℤ) ^ q) •
      castNat (KR S M) (a := (q : ℤ)) (b := (q : ℤ) + 1 - 1) (by omega) y) =
    ((-1 : ℤ) ^ q) • castNat (KR S M') (a := (q : ℤ)) (b := (q : ℤ) + 1 - 1) (by omega)
      (natF (posRealMap f hf) q y)
  have := natF_castNat (posRealMap f hf) (a := (q : ℤ)) (b := (q : ℤ) + 1 - 1) (by omega)
    (show natX (KR S M) (q : ℤ) from y)
  exact (map_zsmul _ _ _).trans (congrArg _ this)

/-- **`iH` is natural**: `H^q(ℝ, M) → H^{q+1}(C⁺(M))` commutes with `f`. PROVED. -/
theorem iH_natural (q : ℕ) (h : (KR S M).homology q) :
    iH S M' q ((homologyMap (posRealMap f hf) q).hom h) =
      (homologyMap (GHom.toCC (posMap f hf)) ((q : ℤ) + 1)).hom (iH S M q h) := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((KR S M).homologyπ q)).1 inferInstance h
  obtain ⟨c₁, hc₁i, hc₁⟩ := realHomIso_exists S M q c
  obtain ⟨c₁', hc₁i', hc₁'⟩ := realHomIso_exists S M' q ((cyclesMap (posRealMap f hf) q).hom c)
  change (homologyMap (posSES ℤ S M').f ((q : ℤ) + 1)).hom ((realHomIso S M' q).hom.hom
      ((homologyMap (posRealMap f hf) q).hom (((KR S M).homologyπ q).hom c))) =
    (homologyMap (GHom.toCC (posMap f hf)) ((q : ℤ) + 1)).hom
      ((homologyMap (posSES ℤ S M).f ((q : ℤ) + 1)).hom
        ((realHomIso S M q).hom.hom (((KR S M).homologyπ q).hom c)))
  erw [homologyMap_π_apply (posRealMap f hf)]
  erw [hc₁', hc₁]
  erw [homologyMap_π_apply, homologyMap_π_apply, homologyMap_π_apply]
  apply π_eq_of_iCycles_eq
  erw [iCycles_cyclesMap_apply, iCycles_cyclesMap_apply, iCycles_cyclesMap_apply]
  erw [hc₁i', hc₁i, iCycles_cyclesMap_apply]
  exact (posMap_incl_locRealAdd S f hf q _).symm

end Natural

end ZInQ.Manuscript.MsAppELengths
