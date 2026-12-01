import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Geometric

/-! # Compatible roots: the twists vanish and the two localisations agree

Notation as in `KatoEtaleKatoR1Geometric`. The embeddings `ι_n = katoGTEmb n : K_n ⟶ ℚ̄` are the
compatible embeddings `katoCREmb n` (`ι_{n+1} ∘ e_n = ι_n`), the re-normalising elements are
`katoKOC n = 1`, and the primitive roots of `L'_n` are `ζ_L = j(ι_n(ζ_{2^{n+2}}))` for the fixed
`j = katoLEEmb : ℚ̄ ⟶ Ω₂`. Hence:

* `katoR1C_gtEmb_compat`: `ι_{n+1} (e_n x) = ι_n x`;
* `katoR1C_twist_eq_one`: `katoKOLATwist n = 1`; `katoR1C_koc_eq_one`: `katoKOC n = 1`;
* `katoR1C_lc_emb`: the two embeddings `K_n ⟶ Ω₂`, through `L'_n` (`katoLCKnHom`) and through `ℚ̄`,
  are equal;
* `katoR1C_tau_eq_one`: `katoR1Tau n = 1`; `katoR1C_gtau_eq_one`: `τ'_n = katoR1GTau n = 1`;
* `katoR1GCompat_holds`: the family `τ'` is compatible, so `katoR1GLoc` is defined unconditionally;
* `katoR1C_level_eq`, `katoR1C_locGen_eq`: the level maps and the localisation map of
  `katoR1LocGen` are Kato's geometric ones;
* `katoR1LocTate_eq_GLoc`: `katoR1LocTate = katoR1GLoc … katoR1GCompat_holds`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCPadicAlgebraR katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn katoLCPadicFiniteIndex
  katoLCLnEtale katoKLSpecMapEtale

section Twists

variable (n : ℕ)

/-- **The global embeddings are compatible**: `ι_{n+1} ∘ e_n = ι_n`. -/
theorem katoR1C_gtEmb_compat (x : Kn n) : katoGTEmb (n + 1) (katoTowEmb n x) = katoGTEmb n x :=
  katoCREmb_compat n x

/-- **The twist between consecutive embeddings is trivial.** -/
theorem katoR1C_twist_eq_one : katoKOLATwist n = 1 :=
  katoKOLATwist_eq_one n (katoR1C_gtEmb_compat n)

/-- **The re-normalising elements are trivial.** -/
theorem katoR1C_koc_eq_one : katoKOC n = 1 :=
  rfl

/-- **The two embeddings `K_n ⟶ Ω₂` agree**: through `L'_n` and through `ℚ̄`. -/
theorem katoR1C_lc_emb (y : Kn n) :
    algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n y) =
      algebraMap katoGTOmega katoLCOmega2 (algebraMap (Kn n) katoGTOmega y) := by
  have key : RingHom.toRatAlgHom ((algebraMap (katoLCLn n) katoLCOmega2).comp
      (katoLCKnHom n).toRingHom) = RingHom.toRatAlgHom ((algebraMap katoGTOmega katoLCOmega2).comp
      (algebraMap (Kn n) katoGTOmega)) := by
    apply ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    change algebraMap (katoLCLn n) katoLCOmega2
        (katoLCKnHom n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))) =
      katoLEEmb (katoGTEmb n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)))
    rw [katoLCKnHom_zeta]
    exact katoLCZetaRaw_val n
  exact AlgHom.congr_fun key y

/-- **The translation of the R1 sheaf identity is trivial.** -/
theorem katoR1C_tau_eq_one : katoR1Tau n = 1 := by
  have h : (katoR1Tau n)⁻¹ = 1 := by
    ext y
    apply ((algebraMap katoGTOmega katoLCOmega2).comp (algebraMap (Kn n) katoGTOmega)).injective
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgEquiv.one_apply, katoR1Tau_spec,
      katoR1C_lc_emb]
  exact inv_eq_one.mp h

/-- **`τ'_n = 1`.** -/
theorem katoR1C_gtau_eq_one : katoR1GTau n = 1 := by
  rw [katoR1GTau, katoR1C_koc_eq_one, katoR1C_tau_eq_one, inv_one, one_mul]

/-- **The family `τ'` is compatible.** -/
theorem katoR1GCompat_holds : katoR1GCompat := fun n => by
  rw [katoR1C_gtau_eq_one, katoR1C_gtau_eq_one, map_one]

end Twists

section Levels

universe u v

/-- `katoKODblLin` only depends on the family of level maps. -/
theorem katoR1C_dblLin_congr {H H' : ℕ → ℕ → Type u} [∀ n m, AddCommGroup (H n m)]
    [∀ n m, AddCommGroup (H' n m)] {tn : ∀ n m, H (n + 1) m →+ H n m}
    {tm : ∀ n m, H n (m + 1) →+ H n m} {Λ : Type v} [Ring Λ]
    {ψ : ∀ n m, Λ →+* AddMonoid.End (H n m)} {tn' : ∀ n m, H' (n + 1) m →+ H' n m}
    {tm' : ∀ n m, H' n (m + 1) →+ H' n m} {ψ' : ∀ n m, Λ →+* AddMonoid.End (H' n m)}
    (h : KatoKOCompat tn tm ψ) (h' : KatoKOCompat tn' tm' ψ') {f g : ∀ n m, H n m →+ H' n m}
    (hf : KatoKOIsHom (tn := tn) (tm := tm) (ψ := ψ) (tn' := tn') (tm' := tm') (ψ' := ψ') f)
    (hg : KatoKOIsHom (tn := tn) (tm := tm) (ψ := ψ) (tn' := tn') (tm' := tm') (ψ' := ψ') g)
    (hfg : f = g) : katoKODblLin h h' f hf = katoKODblLin h h' g hg := by
  subst hfg
  rfl

variable (M : ℕ) [NeZero M] (q : ℕ) (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))

/-- **The level maps are Kato's geometric restrictions.** -/
theorem katoR1C_level_eq (n m : ℕ) : katoR1Level M q A n m = katoR1GLevel M q A n m := by
  have h := katoR1G_level_eq M q A n m
  rw [katoR1C_gtau_eq_one, katoR1_actK_one, Category.comp_id] at h
  change (katoR1LevelHom M q A n m).hom = (katoR1GeoLevelHom M q A n m).hom
  rw [h]

variable {A} (t : ∀ m, A (m + 1) ⟶ A m) (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- **`katoR1LocGen` is Kato's geometric localisation `katoR1GLocGen`.** -/
theorem katoR1C_locGen_eq (h : katoR1GCompat) :
    katoR1LocGen M q t hA = katoR1GLocGen M q t hA h :=
  katoR1C_dblLin_congr _ _ _ _ (funext fun n => funext fun m => katoR1C_level_eq M q A n m)

end Levels

section Tate

open ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- **`katoR1LocTate` is Kato's geometric localisation**: literally
`katoR1LocTate = katoR1GLoc … katoR1GCompat_holds`. -/
theorem katoR1LocTate_eq_GLoc (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) :
    katoR1LocTate M E χ hχ hc = katoR1GLoc M E χ hχ hc katoR1GCompat_holds := by
  rw [katoR1LocTate, katoR1GLoc]
  congr 1
  exact katoR1C_locGen_eq M 2 (concτA E χ hχ) (katoGL_concA_tors E χ hχ) katoR1GCompat_holds

end Tate

end ZInQ.Manuscript.RC.KatoSupport
