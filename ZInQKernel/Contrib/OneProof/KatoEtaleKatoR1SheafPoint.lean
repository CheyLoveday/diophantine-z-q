import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Local
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1GermIso

/-! # The point identity of R1

Notation: `Y = Spec ℤ[1/2]`, `Y_n = Spec 𝓞_{K_n}[1/2]`, `π : Y_n ⟶ Y`, `U = Spec ℤ[1/(2M)]`,
`j : U ⟶ Y`, `η : Spec ℚ ⟶ U`, `g : Spec ℚ₂ ⟶ Y`, `ε' : Spec L'_n ⟶ Spec ℚ₂`,
`ι : Spec Ω₂ ⟶ Spec ℚ̄`, `W' = π_! π^* W`.

* `katoR1SP_pt_ext`: `ℚ̄`-points of `(W' ×_Y U) ×_U Spec ℚ` agree once their components in
  `W` and in `Y_n` agree after `ι`.
* `katoR1SP_germPt`: the point of `katoR1GP_germ` lies over the given `Ω₂`-point in `W`.
* `katoR1SP_fbcPt_fst`, `katoR1SP_fbcPt_snd`: components of the image of `(w₁, x̄')` under the
  base change isomorphisms of the square `Spec L'_n = Y_n ×_Y Spec ℚ₂`.
* `katoR1SP_left_fst`, `katoR1SP_left_snd`, `katoR1SP_rightPt_fst`, `katoR1SP_rightPt_snd`:
  components of the two sides of the point identity.
* `katoR1SP_rho`: the choice of `τ`, comparing the two embeddings `K_n ⟶ Ω₂`.
* `katoR1S_point`: the point identity.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCPadicAlgebraR katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn katoLCPadicFiniteIndex
  katoLCLnEtale katoKLSpecMapEtale

section Field

variable (n : ℕ)

/-- The two embeddings `K_n ⟶ Ω₂` (through `ℚ̄`, and through `L'_n`) differ by an element of
`G_n`. -/
theorem katoR1SP_emb : ∃ δ : katoTowG n, ∀ y : Kn n,
    algebraMap katoGTOmega katoLCOmega2 (algebraMap (Kn n) katoGTOmega (δ y)) =
      algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n y) := by
  set ζ := IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n) with hζdef
  have hζ := IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)
  set e₁ : Kn n →+* katoLCOmega2 :=
    (algebraMap katoGTOmega katoLCOmega2).comp (algebraMap (Kn n) katoGTOmega) with he₁
  set e₂ : Kn n →+* katoLCOmega2 :=
    (algebraMap (katoLCLn n) katoLCOmega2).comp (katoLCKnHom n).toRingHom with he₂
  have hp₁ : IsPrimitiveRoot (e₁ ζ) (2 ^ (n + 2)) := hζ.map_of_injective e₁.injective
  have hp₂ : IsPrimitiveRoot (e₂ ζ) (2 ^ (n + 2)) := hζ.map_of_injective e₂.injective
  obtain ⟨k, -, hk⟩ := hp₁.eq_pow_of_pow_eq_one hp₂.pow_eq_one
  have hμ : IsPrimitiveRoot (ζ ^ k) (2 ^ (n + 2)) := by
    refine IsPrimitiveRoot.of_map_of_injective (f := e₁) ?_ e₁.injective
    rw [map_pow, hk]
    exact hp₂
  have hirr := Polynomial.cyclotomic.irreducible_rat (n := 2 ^ (n + 2)) (by positivity)
  refine ⟨IsCyclotomicExtension.fromZetaAut hμ hirr, fun y => ?_⟩
  have key : (RingHom.toRatAlgHom e₁).comp
      (IsCyclotomicExtension.fromZetaAut hμ hirr : Kn n ≃ₐ[ℚ] Kn n).toAlgHom =
        RingHom.toRatAlgHom e₂ := by
    apply (hζ.powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    change e₁ (IsCyclotomicExtension.fromZetaAut hμ hirr ζ) = e₂ ζ
    rw [IsCyclotomicExtension.fromZetaAut_spec, map_pow, hk]
  exact AlgHom.congr_fun key y

/-- **The choice of `τ`.** For `ρ_x = ι(σ'_x) σ_{τx}⁻¹` the embedding `ρ_x ∘ (K_n ⟶ ℚ̄)` followed
by `ℚ̄ ⟶ Ω₂` is `K_n ⟶ L'_n ⟶ Ω₂`. -/
theorem katoR1SP_rho : ∃ τ : katoTowG n, ∀ (x : katoTowG n) (y : Kn n),
    algebraMap katoGTOmega katoLCOmega2
      ((katoLCIota (Function.surjInv (katoLCQ2_surjective n) x) *
        (Function.surjInv (katoGBQ_surjective n) (τ * x))⁻¹) (algebraMap (Kn n) katoGTOmega y)) =
      algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n y) := by
  obtain ⟨δ, hδ⟩ := katoR1SP_emb n
  refine ⟨δ⁻¹, fun x y => ?_⟩
  generalize hσdef : Function.surjInv (katoGBQ_surjective n) (δ⁻¹ * x) = σ
  have hσ : katoGBQ n σ = δ⁻¹ * x := hσdef ▸ Function.surjInv_eq (katoGBQ_surjective n) _
  have hs : katoLCQ2 n (Function.surjInv (katoLCQ2_surjective n) x) = x :=
    Function.surjInv_eq (katoLCQ2_surjective n) x
  have h1 : σ⁻¹ (algebraMap (Kn n) katoGTOmega y) =
      algebraMap (Kn n) katoGTOmega ((σ⁻¹).restrictNormal (Kn n) y) :=
    (AlgEquiv.restrictNormal_commutes σ⁻¹ (Kn n) y).symm
  have h1' : (σ⁻¹).restrictNormal (Kn n) = (δ⁻¹ * x)⁻¹ := by
    rw [← hσ, ← map_inv]
    rfl
  have h2 : ∀ z, katoLCIota (Function.surjInv (katoLCQ2_surjective n) x)
      (algebraMap (Kn n) katoGTOmega z) = algebraMap (Kn n) katoGTOmega (x z) := by
    intro z
    have h := (AlgEquiv.restrictNormal_commutes
      (katoLCIota (Function.surjInv (katoLCQ2_surjective n) x)) (Kn n) z).symm
    refine h.trans ?_
    change algebraMap (Kn n) katoGTOmega
      (katoGBQ n (katoLCIota (Function.surjInv (katoLCQ2_surjective n) x)) z) = _
    rw [katoLCQ2_eq_comp, hs]
  have h3 : x * (δ⁻¹ * x)⁻¹ = δ := by
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  rw [AlgEquiv.mul_apply, h1, h1', h2, ← AlgEquiv.mul_apply, h3]
  exact hδ y

end Field
section Generic

/-- `eqToHom` between base change functors over equal maps preserves the first projection. -/
theorem katoR1SP_eqToHom_fst {X Y : Scheme.{0}} {f f' : X ⟶ Y} (h : f = f')
    (e : etaleBaseChange f = etaleBaseChange f') (W : Y.Etale) :
    ((eqToHom e).app W).left ≫ pullback.fst W.hom f' = pullback.fst W.hom f := by
  subst h
  rw [eqToHom_refl]
  exact Category.id_comp _

/-- `eqToHom` between base change functors over equal maps preserves the second projection. -/
theorem katoR1SP_eqToHom_snd {X Y : Scheme.{0}} {f f' : X ⟶ Y} (h : f = f')
    (e : etaleBaseChange f = etaleBaseChange f') (W : Y.Etale) :
    ((eqToHom e).app W).left ≫ pullback.snd W.hom f' = pullback.snd W.hom f := by
  subst h
  rw [eqToHom_refl]
  exact Category.id_comp _

/-- `ι ≫ Spec (ι(s)) = Spec s ≫ ι` for `s ∈ Gal(Ω₂/ℚ₂)`. -/
theorem katoR1SP_iota (s : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫
        (galOver (katoLCIota s)).left =
      (galOver s).left ≫ Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) := by
  rw [galOver_left, galOver_left, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext y
  exact katoLCIota_apply s y

variable {Y U : Scheme.{0}}

/-- **The germ point lies over `w`**: after `ι`, the `W`-component of
`u = κ ∘ katoGPFibIso'⁻¹ (ψ ∘ w)` is the `W`-component of `w`. -/
theorem katoR1SP_germPt
    (j : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) U Y)
    (η : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ)) U)
    (ηY : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ)) Y)
    (hη : η ≫ j = ηY)
    (g : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ_[2])) Y)
    (hg' : katoGPEps ≫ ηY = g) (W : Y.Etale)
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange g).obj W)) :
    Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫
      katoGBCFst η ((point ℚ katoGTOmega).fiber.map
          (katoR1BCCongr hη W ≫ (etaleBaseChangeComp η j).hom.app W)
          (katoGPFibIso'.inv.app ((etaleBaseChange ηY).obj W)
            ((point ℚ_[2] katoLCOmega2).fiber.map
              (katoR1BCCongr hg' W ≫ (etaleBaseChangeComp katoGPEps ηY).hom.app W) w))) ≫
        pullback.fst W.hom j = katoGBCFst g w := by
  subst hη
  subst hg'
  have e1 : katoR1BCCongr (rfl : η ≫ j = η ≫ j) W = 𝟙 _ := eqToHom_refl _ _
  have e2 : katoR1BCCongr (rfl : katoGPEps ≫ η ≫ j = katoGPEps ≫ η ≫ j) W = 𝟙 _ :=
    eqToHom_refl _ _
  rw [e1, e2, Category.id_comp, Category.id_comp]
  have h4 := Iso.inv_hom_id_app_apply katoGPFibIso' ((etaleBaseChange (η ≫ j)).obj W)
    ((point ℚ_[2] katoLCOmega2).fiber.map ((etaleBaseChangeComp katoGPEps (η ≫ j)).hom.app W) w)
  have h5 := katoGPFibIso'_hom_app_left ((etaleBaseChange (η ≫ j)).obj W)
    (katoGPFibIso'.inv.app ((etaleBaseChange (η ≫ j)).obj W)
      ((point ℚ_[2] katoLCOmega2).fiber.map ((etaleBaseChangeComp katoGPEps (η ≫ j)).hom.app W) w))
  rw [h4] at h5
  have h6 := (congrArg (· ≫ pullback.fst ((etaleBaseChange (η ≫ j)).obj W).hom katoGPEps) h5).trans
    (pullback.lift_fst _ _ _)
  have h7 := katoGBC_bcComp_hom_fst_fst η j W
  have h8 := katoGBC_bcComp_hom_fst_fst katoGPEps (η ≫ j) W
  unfold katoGBCFst
  set q := (point ℚ_[2] katoLCOmega2).fiber.map
    ((etaleBaseChangeComp katoGPEps (η ≫ j)).hom.app W) w with hq
  set v := katoGPFibIso'.inv.app ((etaleBaseChange (η ≫ j)).obj W) q with hv
  set ι := Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) with hι
  calc ι ≫ (((v.left ≫ ((etaleBaseChangeComp η j).hom.app W).left) ≫
        pullback.fst (pullback.snd W.hom j) η) ≫ pullback.fst W.hom j)
      = ι ≫ (v.left ≫ (((etaleBaseChangeComp η j).hom.app W).left ≫
        pullback.fst (pullback.snd W.hom j) η ≫ pullback.fst W.hom j)) :=
        congrArg (ι ≫ ·) ((Category.assoc _ _ _).trans (Category.assoc _ _ _))
    _ = ι ≫ (v.left ≫ pullback.fst W.hom (η ≫ j)) := congrArg (fun k => ι ≫ v.left ≫ k) h7
    _ = (ι ≫ v.left) ≫ pullback.fst W.hom (η ≫ j) := (Category.assoc _ _ _).symm
    _ = (q.left ≫ pullback.fst ((etaleBaseChange (η ≫ j)).obj W).hom katoGPEps) ≫
        pullback.fst W.hom (η ≫ j) := congrArg (· ≫ pullback.fst W.hom (η ≫ j)) h6.symm
    _ = w.left ≫ (((etaleBaseChangeComp katoGPEps (η ≫ j)).hom.app W).left ≫
        pullback.fst (pullback.snd W.hom (η ≫ j)) katoGPEps ≫ pullback.fst W.hom (η ≫ j)) :=
        Category.assoc _ _ _
    _ = w.left ≫ pullback.fst W.hom (katoGPEps ≫ η ≫ j) := congrArg (fun k => w.left ≫ k) h8

/-- `katoGBCFst` of a translate, for a map `g` out of `Spec ℚ₂`. -/
theorem katoR1SP_fst_smul
    (g : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ_[2])) Y)
    (W : Y.Etale) (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange g).obj W)) :
    katoGBCFst g ((galAction ℚ_[2] katoLCOmega2).smul σ w) = (galOver σ).left ≫ katoGBCFst g w :=
  Category.assoc _ _ _

theorem katoR1SP_aux1 {S A B C D E F G H : Scheme.{0}} (L : S ⟶ A) (i : A ⟶ B) (e : B ⟶ C)
    (c : C ⟶ D) (R : D ⟶ E) (pE : E ⟶ F) (pD : D ⟶ F) (pF : F ⟶ G) (pC : C ⟶ G) (pB : B ⟶ G)
    (qA : A ⟶ H) (q' : H ⟶ G) (w : S ⟶ H) (hR : R ≫ pE = pD) (h1 : c ≫ pD ≫ pF = pC)
    (h2 : e ≫ pC = pB) (h3 : i ≫ pB = qA ≫ q') (h4 : L ≫ qA = w) :
    ((L ≫ ((i ≫ (e ≫ c)) ≫ R)) ≫ pE) ≫ pF = w ≫ q' := by
  simp only [Category.assoc]
  rw [reassoc_of% hR, h1, h2, h3, reassoc_of% h4]

theorem katoR1SP_aux2 {S A B C D E F G H : Scheme.{0}} (L : S ⟶ A) (i : A ⟶ B) (e : B ⟶ C)
    (c : C ⟶ D) (R : D ⟶ E) (pE : E ⟶ F) (pD : D ⟶ F) (pF : F ⟶ G) (sC : C ⟶ H) (g' : H ⟶ G)
    (sB : B ⟶ H) (sA : A ⟶ H) (gp : S ⟶ H) (hR : R ≫ pE = pD) (h1 : c ≫ pD ≫ pF = sC ≫ g')
    (h2 : e ≫ sC = sB) (h3 : i ≫ sB = sA) (h4 : L ≫ sA = gp) :
    ((L ≫ ((i ≫ (e ≫ c)) ≫ R)) ≫ pE) ≫ pF = gp ≫ g' := by
  simp only [Category.assoc]
  rw [reassoc_of% hR, h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4]

variable (n : ℕ) {Yn : Scheme.{0}}

/-- `W`-component of the image of `(w₁, x̄')` under the base change isomorphisms of the square
`Spec L'_n = Y_n ×_Y Spec ℚ₂`. -/
theorem katoR1SP_fbcPt_fst
    (π : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) Yn Y) [Etale π]
    (g : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ_[2])) Y)
    (g' : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory))
        (Spec (CommRingCat.of (katoLCLn n))) Yn)
    (hsq : katoLCEps ℚ_[2] (katoLCLn n) ≫ g = g' ≫ π)
    (hfl : IsPullback (katoLCEps ℚ_[2] (katoLCLn n)) g' g π) (W : Y.Etale)
    (w₁ : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange g).obj W)) :
    katoGBCFst g ((point ℚ_[2] katoLCOmega2).fiber.map
          ((etalePostcompose (katoLCEps ℚ_[2] (katoLCLn n))).map
              ((etaleBaseChangeSquareIso π g (katoLCEps ℚ_[2] (katoLCLn n)) _
                hsq).hom.app W) ≫
            (etaleR1BaseChangePostcomposeIso g π (katoLCEps ℚ_[2] (katoLCLn n)) _
              hfl).hom.app ((etaleBaseChange π).obj W))
          (etaleFRι _ (katoGBCLift (K' := katoLCLn n) ((etaleBaseChange g).obj W) w₁))) ≫
      pullback.fst W.hom π = katoGBCFst g w₁ :=
  katoR1SP_aux1 _ _ _ _ _ _ _ _ _ _ _ _ _
    (IsPullback.isoPullback_hom_fst (etaleR1_isPullback_paste g π
      (katoLCEps ℚ_[2] (katoLCLn n)) g' hfl (pullback.snd W.hom π)))
    (katoGBC_bcComp_hom_fst_fst g' π W) (katoR1SP_eqToHom_fst hsq (congrArg etaleBaseChange hsq) W)
    (katoGBC_bcComp_inv_fst (katoLCEps ℚ_[2] (katoLCLn n)) g W) (pullback.lift_fst _ _ _)

/-- `Y_n`-component of the image of `(w₁, x̄')`: the point `x̄' ≫ g'`. -/
theorem katoR1SP_fbcPt_snd
    (π : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) Yn Y) [Etale π]
    (g : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ_[2])) Y)
    (g' : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory))
        (Spec (CommRingCat.of (katoLCLn n))) Yn)
    (hsq : katoLCEps ℚ_[2] (katoLCLn n) ≫ g = g' ≫ π)
    (hfl : IsPullback (katoLCEps ℚ_[2] (katoLCLn n)) g' g π) (W : Y.Etale)
    (w₁ : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange g).obj W)) :
    katoGBCFst g ((point ℚ_[2] katoLCOmega2).fiber.map
          ((etalePostcompose (katoLCEps ℚ_[2] (katoLCLn n))).map
              ((etaleBaseChangeSquareIso π g (katoLCEps ℚ_[2] (katoLCLn n)) _
                hsq).hom.app W) ≫
            (etaleR1BaseChangePostcomposeIso g π (katoLCEps ℚ_[2] (katoLCLn n)) _
              hfl).hom.app ((etaleBaseChange π).obj W))
          (etaleFRι _ (katoGBCLift (K' := katoLCLn n) ((etaleBaseChange g).obj W) w₁))) ≫
      pullback.snd W.hom π = geomPt (katoLCLn n) katoLCOmega2 ≫ g' :=
  katoR1SP_aux2 _ _ _ _ _ _ _ _ _ _ _ _ _
    (IsPullback.isoPullback_hom_fst (etaleR1_isPullback_paste g π
      (katoLCEps ℚ_[2] (katoLCLn n)) g' hfl (pullback.snd W.hom π)))
    (katoGBC_bcComp_hom_fst_snd g' π W) (katoR1SP_eqToHom_snd hsq (congrArg etaleBaseChange hsq) W)
    (katoGBC_bcComp_inv_snd (katoLCEps ℚ_[2] (katoLCLn n)) g W) (pullback.lift_snd _ _ _)

/-- `ℚ̄`-points of `(W' ×_Y U) ×_U Spec ℚ`, `W' = π_! π^* W`, are determined by their components
in `W` and in `Y_n`, after `ι`. -/
theorem katoR1SP_pt_ext
    (j : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) U Y)
    (η : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ)) U)
    (π : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) Yn Y) [Etale π] (W : Y.Etale)
    (p q : Fib ℚ katoGTOmega ((etaleBaseChange η).obj ((etaleBaseChange j).obj
      ((etalePostcompose π).obj ((etaleBaseChange π).obj W)))))
    (h1 : Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ katoGBCFst η p ≫
        pullback.fst ((etalePostcompose π).obj ((etaleBaseChange π).obj W)).hom j ≫
          pullback.fst W.hom π =
      Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ katoGBCFst η q ≫
        pullback.fst ((etalePostcompose π).obj ((etaleBaseChange π).obj W)).hom j ≫
          pullback.fst W.hom π)
    (h2 : Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ katoGBCFst η p ≫
        pullback.fst ((etalePostcompose π).obj ((etaleBaseChange π).obj W)).hom j ≫
          pullback.snd W.hom π =
      Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ katoGBCFst η q ≫
        pullback.fst ((etalePostcompose π).obj ((etaleBaseChange π).obj W)).hom j ≫
          pullback.snd W.hom π) :
    p = q := by
  apply Over.OverMorphism.ext
  apply katoGP_spec_cancel
  refine pullback.hom_ext ?_ (katoGP_toSpecQ_ext _ _)
  refine pullback.hom_ext ?_ ?_
  · refine pullback.hom_ext ?_ ?_
    · simp only [katoGBCFst] at h1 ⊢
      exact h1
    · simp only [katoGBCFst] at h2 ⊢
      exact h2
  · have hp := katoGBCFst_cond η p
    have hq := katoGBCFst_cond η q
    simp only [katoGBCFst] at hp hq ⊢
    exact (congrArg (Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ ·)
      hp).trans (congrArg (Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ ·)
      hq).symm

end Generic

section Assembly

theorem katoR1SP_aux3 {S A B C D E : Scheme.{0}} (B0 : S ⟶ A) (a : S ⟶ S) (b : S ⟶ A)
    (k : S ⟶ B) (P : B ⟶ A) (X : A ⟶ C) (Y : C ⟶ D) (f' : B ⟶ E) (fW : E ⟶ D) (s : S ⟶ S)
    (cu : S ⟶ E) (ha : B0 = a ≫ b) (hb : b = k ≫ P) (h1 : P ≫ X ≫ Y = f' ≫ fW)
    (h2 : k ≫ f' = s ≫ cu) : B0 ≫ X ≫ Y = a ≫ s ≫ cu ≫ fW := by
  rw [ha, hb, Category.assoc, Category.assoc, h1, ← Category.assoc k, h2, Category.assoc]

theorem katoR1SP_aux4 {S A B C D Un Kn : Scheme.{0}} (B0 : S ⟶ A) (a : S ⟶ S) (b : S ⟶ A)
    (k : S ⟶ B) (P : B ⟶ A) (X : A ⟶ C) (Y' : C ⟶ D) (f'' : B ⟶ Un) (jn : Un ⟶ D)
    (gp : S ⟶ Kn) (ηn : Kn ⟶ Un) (ha : B0 = a ≫ b) (hb : b = k ≫ P)
    (h1 : P ≫ X ≫ Y' = f'' ≫ jn) (h2 : k ≫ f'' = gp ≫ ηn) :
    B0 ≫ X ≫ Y' = a ≫ gp ≫ ηn ≫ jn := by
  rw [ha, hb, Category.assoc, Category.assoc, h1, ← Category.assoc k, h2, Category.assoc]

theorem katoR1SP_aux5 {T S A C D : Scheme.{0}} (ι : T ⟶ S) (c : S ⟶ A) (f : A ⟶ C) (k : C ⟶ D)
    (d : T ⟶ C) (hA : ι ≫ c ≫ f = d) : ι ≫ c ≫ f ≫ k = d ≫ k := by
  rw [← hA]
  simp only [Category.assoc]

theorem katoR1SP_aux6 {T S A C D E : Scheme.{0}} (ι : T ⟶ S) (B0 : S ⟶ A) (X : A ⟶ C)
    (Y : C ⟶ D) (a b t : S ⟶ S) (c : S ⟶ E) (f : E ⟶ D) (s' : T ⟶ T) (d : T ⟶ D)
    (hC : B0 ≫ X ≫ Y = a ≫ b ≫ c ≫ f) (hab : a ≫ b = t) (hι : ι ≫ t = s' ≫ ι)
    (hA : ι ≫ c ≫ f = d) : ι ≫ B0 ≫ X ≫ Y = s' ≫ d := by
  rw [hC, ← Category.assoc a, hab, ← Category.assoc, hι, Category.assoc, hA]

theorem katoR1SP_aux7 {T S A C D : Scheme.{0}} (ι : T ⟶ S) (B0 : S ⟶ A) (X : A ⟶ C)
    (Y : C ⟶ D) (e : S ⟶ D) (r : T ⟶ D) (hC : B0 ≫ X ≫ Y = e) (hD : ι ≫ e = r) :
    ι ≫ B0 ≫ X ≫ Y = r := by
  rw [hC, hD]

variable (n : ℕ)

/-- `𝓞_{K_n}[1/2] ⟶ L'_n`, through `Θ`. -/
theorem katoR1SP_gprime :
    (katoLCThetaIso n).hom ≫ Spec.map (CommRingCat.ofHom (@algebraMap
      (Localization.Away (2 : 𝓞 (Kn n))) (katoLCPadicA n) _ _ Algebra.TensorProduct.rightAlgebra)) =
      Spec.map (CommRingCat.ofHom (katoLCLocHom n)) := by
  rw [katoLCThetaIso_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun b => katoLCPadicRingHom_right n b

variable (M : ℕ) [NeZero M]

/-- The `Y_n`-components of the two sides, at ring level. -/
theorem katoR1SP_ring (ρ : katoGTOmega ≃ₐ[ℚ] katoGTOmega)
    (hρ : ∀ y : Kn n, algebraMap katoGTOmega katoLCOmega2 (ρ (algebraMap (Kn n) katoGTOmega y)) =
      algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n y))
    (g' : Spec (CommRingCat.of (katoLCLn n)) ⟶ katoTowYn n)
    (hg' : g' = Spec.map (CommRingCat.ofHom (katoLCLocHom n))) :
    Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ (galOver ρ).left ≫
        geomPt (Kn n) katoGTOmega ≫ katoGTEtaN n M ≫ katoFullOpen (Kn n) M =
      geomPt (katoLCLn n) katoLCOmega2 ≫ g' := by
  subst hg'
  rw [galOver_left, katoGTEtaN, k16GenericPoint, katoFullOpen]
  unfold geomPt
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 (Kn n)))
  refine RingHom.ext fun b => ?_
  simp only [RingHom.comp_apply, katoFullRingMap_algebraMap, IsLocalization.Away.lift,
    IsLocalization.lift_eq, katoLCLocHom, katoLCIntHom]
  exact hρ _

end Assembly

section Point

variable (M : ℕ) [NeZero M] (n : ℕ)

/-- `W`-component of the left point: `ι ∘ u_L` lies over `σ'_x • w`. -/
theorem katoR1SP_left_fst (W : katoTowY.Etale)
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange katoGPg).obj W)) (x : katoTowG n) :
    Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ katoGBCFst (katoGTEtaQ M) (
((point ℚ katoGTOmega).fiber.map
        (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
            (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
              (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)) ≫
          (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
            (katoFullOpen ℚ M)).hom.app ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))
        (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr katoGP_g_eq.symm ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)) ≫
              (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W))) ((point ℚ_[2] katoLCOmega2).fiber.map
          ((etalePostcompose (katoLCEps ℚ_[2] (katoLCLn n))).map
              ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
                (katoLCPadic_isPullback n).w.symm).hom.app W) ≫
            (etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _
              (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W))
          (etaleFRι _ (katoGBCLift (K' := katoLCLn n) ((etaleBaseChange katoGPg).obj W)
            ((galAction ℚ_[2] katoLCOmega2).smul (Function.surjInv (katoLCQ2_surjective n) x) w)))))))) ≫
      pullback.fst ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)).hom (katoFullOpen ℚ M) ≫ pullback.fst W.hom (katoTowPi n) =
    (galOver (Function.surjInv (katoLCQ2_surjective n) x)).left ≫ katoGBCFst katoGPg w :=
  (katoR1SP_aux5 _ _ _ _ _ (katoR1SP_germPt (Y := katoTowY) (U := katoTowU M)
        (katoFullOpen ℚ M) (katoGTEtaQ M) katoGPEtaY (katoGP_etaQ_comp M) katoGPg
        katoGP_g_eq.symm ((etalePostcompose (katoTowPi n)).obj
          ((etaleBaseChange (katoTowPi n)).obj W)) _)).trans
      ((katoR1SP_fbcPt_fst (Y := katoTowY) (Yn := katoTowYn n) n (katoTowPi n) katoGPg _
        (katoLCPadic_isPullback n).w.symm (katoLCPadic_isPullback n).flip W _).trans
      (katoR1SP_fst_smul (Y := katoTowY) katoGPg W _ w))

/-- `Y_n`-component of the left point: `x̄' ≫ (Spec L'_n ⟶ Y_n)`. -/
theorem katoR1SP_left_snd (W : katoTowY.Etale)
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange katoGPg).obj W)) (x : katoTowG n) :
    Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ katoGBCFst (katoGTEtaQ M) (
((point ℚ katoGTOmega).fiber.map
        (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
            (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
              (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)) ≫
          (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
            (katoFullOpen ℚ M)).hom.app ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))
        (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr katoGP_g_eq.symm ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)) ≫
              (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W))) ((point ℚ_[2] katoLCOmega2).fiber.map
          ((etalePostcompose (katoLCEps ℚ_[2] (katoLCLn n))).map
              ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
                (katoLCPadic_isPullback n).w.symm).hom.app W) ≫
            (etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _
              (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W))
          (etaleFRι _ (katoGBCLift (K' := katoLCLn n) ((etaleBaseChange katoGPg).obj W)
            ((galAction ℚ_[2] katoLCOmega2).smul (Function.surjInv (katoLCQ2_surjective n) x) w)))))))) ≫
      pullback.fst ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)).hom (katoFullOpen ℚ M) ≫ pullback.snd W.hom (katoTowPi n) =
    geomPt (katoLCLn n) katoLCOmega2 ≫ Spec.map (CommRingCat.ofHom (katoLCLocHom n)) :=
  (katoR1SP_aux5 _ _ _ _ _ (katoR1SP_germPt (Y := katoTowY) (U := katoTowU M)
        (katoFullOpen ℚ M) (katoGTEtaQ M) katoGPEtaY (katoGP_etaQ_comp M) katoGPg
        katoGP_g_eq.symm ((etalePostcompose (katoTowPi n)).obj
          ((etaleBaseChange (katoTowPi n)).obj W)) _)).trans
      ((katoR1SP_fbcPt_snd (Y := katoTowY) (Yn := katoTowYn n) n (katoTowPi n) katoGPg _
        (katoLCPadic_isPullback n).w.symm (katoLCPadic_isPullback n).flip W _).trans
      (congrArg (geomPt (katoLCLn n) katoLCOmega2 ≫ ·) (katoR1SP_gprime n)))


/-- `W`-component of the right point. -/
theorem katoR1SP_rightPt_fst (τ : katoTowG n) (W : katoTowY.Etale)
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange katoGPg).obj W)) (x : katoTowG n) :
    Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ katoGBCFst (katoGTEtaQ M) (
(galAction ℚ katoGTOmega).smul (X := Opposite.unop ((@etaleBaseChange (Spec (@CommRingCat.of ℚ (@Field.toCommRing ℚ Rat.instField))) (katoTowU M) (katoGTEtaQ M)).op.obj ((etaleBaseChange (katoFullOpen ℚ M)).op.obj ((etalePostcompose (katoTowPi n)).op.obj ((etaleBaseChange (katoTowPi n)).op.obj (op W)))))) (katoLCIota (Function.surjInv (katoLCQ2_surjective n) x) *
        (Function.surjInv (katoGBQ_surjective n) (τ * x))⁻¹) ((point ℚ katoGTOmega).fiber.map ((etaleBaseChange (katoGTEtaQ M)).map ((katoLCGPsi n M).hom.app W))
        (katoGBCIndPt n M ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W) ((point ℚ katoGTOmega).fiber.map
        (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
            (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
              (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) (W) ≫
          (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
            (katoFullOpen ℚ M)).hom.app (W))
        (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj (W))
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr katoGP_g_eq.symm (W) ≫
              (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app (W)) w))) (Function.surjInv (katoGBQ_surjective n) (τ * x))))) ≫
      pullback.fst ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)).hom (katoFullOpen ℚ M) ≫ pullback.fst W.hom (katoTowPi n) =
    (galOver (Function.surjInv (katoLCQ2_surjective n) x)).left ≫ katoGBCFst katoGPg w :=
  katoR1SP_aux6 _ _ _ _ _ _ _ _ _ _ _
    (katoR1SP_aux3 _ _ _ _ _ _ _ _ _ _ _ (katoGBCFst_smul _ _ _) (katoGBCFst_map _ _ _)
      (katoLCGPsi_fst_fst n M W)
      (katoGBCIndPt_fst n M ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W) _ _))
    ((congrArg Over.Hom.left (galOver_mul _ _)).symm.trans
      (congrArg (fun k => (galOver k).left) (inv_mul_cancel_right _ _)))
    (katoR1SP_iota _) (katoR1SP_germPt (Y := katoTowY) (U := katoTowU M)
        (katoFullOpen ℚ M) (katoGTEtaQ M) katoGPEtaY (katoGP_etaQ_comp M) katoGPg
        katoGP_g_eq.symm W w)

/-- `Y_n`-component of the right point, for `τ` as in `katoR1SP_rho`. -/
theorem katoR1SP_rightPt_snd (τ : katoTowG n) (W : katoTowY.Etale)
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange katoGPg).obj W)) (x : katoTowG n)
    (hτ : ∀ y : Kn n, algebraMap katoGTOmega katoLCOmega2
      ((katoLCIota (Function.surjInv (katoLCQ2_surjective n) x) *
        (Function.surjInv (katoGBQ_surjective n) (τ * x))⁻¹) (algebraMap (Kn n) katoGTOmega y)) =
      algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n y)) :
    Spec.map (CommRingCat.ofHom (algebraMap katoGTOmega katoLCOmega2)) ≫ katoGBCFst (katoGTEtaQ M) (
(galAction ℚ katoGTOmega).smul (X := Opposite.unop ((@etaleBaseChange (Spec (@CommRingCat.of ℚ (@Field.toCommRing ℚ Rat.instField))) (katoTowU M) (katoGTEtaQ M)).op.obj ((etaleBaseChange (katoFullOpen ℚ M)).op.obj ((etalePostcompose (katoTowPi n)).op.obj ((etaleBaseChange (katoTowPi n)).op.obj (op W)))))) (katoLCIota (Function.surjInv (katoLCQ2_surjective n) x) *
        (Function.surjInv (katoGBQ_surjective n) (τ * x))⁻¹) ((point ℚ katoGTOmega).fiber.map ((etaleBaseChange (katoGTEtaQ M)).map ((katoLCGPsi n M).hom.app W))
        (katoGBCIndPt n M ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W) ((point ℚ katoGTOmega).fiber.map
        (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
            (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
              (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) (W) ≫
          (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
            (katoFullOpen ℚ M)).hom.app (W))
        (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj (W))
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr katoGP_g_eq.symm (W) ≫
              (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app (W)) w))) (Function.surjInv (katoGBQ_surjective n) (τ * x))))) ≫
      pullback.fst ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)).hom (katoFullOpen ℚ M) ≫ pullback.snd W.hom (katoTowPi n) =
    geomPt (katoLCLn n) katoLCOmega2 ≫ Spec.map (CommRingCat.ofHom (katoLCLocHom n)) :=
  katoR1SP_aux7 _ _ _ _ _ _
    (katoR1SP_aux4 _ _ _ _ _ _ _ _ _ _ _ (katoGBCFst_smul _ _ _) (katoGBCFst_map _ _ _)
      (katoLCGPsi_fst_snd n M W)
      (katoGBCIndPt_snd n M ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W) _ _))
    (katoR1SP_ring n M _ hτ _ rfl)

/-- **The point identity.** -/
theorem katoR1S_point : ∃ τ : katoTowG n, ∀ (W : katoTowY.Etale)
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange katoGPg).obj W)) (x : katoTowG n),
    ((point ℚ katoGTOmega).fiber.map
        (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
            (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
              (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)) ≫
          (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
            (katoFullOpen ℚ M)).hom.app ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))
        (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr katoGP_g_eq.symm ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)) ≫
              (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W))) ((point ℚ_[2] katoLCOmega2).fiber.map
          ((etalePostcompose (katoLCEps ℚ_[2] (katoLCLn n))).map
              ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
                (katoLCPadic_isPullback n).w.symm).hom.app W) ≫
            (etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _
              (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W))
          (etaleFRι _ (katoGBCLift (K' := katoLCLn n) ((etaleBaseChange katoGPg).obj W)
            ((galAction ℚ_[2] katoLCOmega2).smul (Function.surjInv (katoLCQ2_surjective n) x) w))))))) =
      (galAction ℚ katoGTOmega).smul (X := Opposite.unop ((@etaleBaseChange (Spec (@CommRingCat.of ℚ (@Field.toCommRing ℚ Rat.instField))) (katoTowU M) (katoGTEtaQ M)).op.obj ((etaleBaseChange (katoFullOpen ℚ M)).op.obj ((etalePostcompose (katoTowPi n)).op.obj ((etaleBaseChange (katoTowPi n)).op.obj (op W)))))) (katoLCIota (Function.surjInv (katoLCQ2_surjective n) x) *
        (Function.surjInv (katoGBQ_surjective n) (τ * x))⁻¹) ((point ℚ katoGTOmega).fiber.map ((etaleBaseChange (katoGTEtaQ M)).map ((katoLCGPsi n M).hom.app W))
        (katoGBCIndPt n M ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W) ((point ℚ katoGTOmega).fiber.map
        (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
            (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
              (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) (W) ≫
          (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
            (katoFullOpen ℚ M)).hom.app (W))
        (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj (W))
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr katoGP_g_eq.symm (W) ≫
              (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app (W)) w))) (Function.surjInv (katoGBQ_surjective n) (τ * x)))) := by
  obtain ⟨τ, hτ⟩ := katoR1SP_rho n
  exact ⟨τ, fun W w x => katoR1SP_pt_ext (Y := katoTowY) (U := katoTowU M) (Yn := katoTowYn n)
    (katoFullOpen ℚ M) (katoGTEtaQ M) (katoTowPi n) W _ _
    ((katoR1SP_left_fst M n W w x).trans (katoR1SP_rightPt_fst M n τ W w x).symm)
    ((katoR1SP_left_snd M n W w x).trans (katoR1SP_rightPt_snd M n τ W w x (hτ x)).symm)⟩

end Point

end ZInQ.Manuscript.RC.KatoSupport

