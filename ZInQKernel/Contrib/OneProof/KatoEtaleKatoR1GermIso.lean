import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Germ

/-! # The germ formula for `katoGPIso`

Notation as in `KatoEtaleGenericPointAt2`: `Y = Spec ℤ[1/2]`, `U = Spec ℤ[1/(2M)]`,
`j : U ⟶ Y`, `η : Spec ℚ ⟶ U`, `η_Y = η ≫ j`, `g : Spec ℚ₂ ⟶ Y`, `ε : Spec ℚ₂ ⟶ Spec ℚ`,
`g = ε ≫ η_Y`, `θ = katoGPTheta`, `Ñ = E_ℚ^{-1} N`, so that `galoisSheaf η ℚ̄ N = η_* Ñ`.

For an étale `Y`-scheme `W`, a section `a` of `j_* η_* Ñ` over `W` and an `Ω₂`-point `w` of
`W ×_Y Spec ℚ₂`, put
* `ψ : W ×_Y Spec ℚ₂ ⟶ (W ×_Y Spec ℚ) ×_ℚ Spec ℚ₂` (transport along `g = ε ≫ η_Y`, then the
  composition isomorphism of base changes),
* `κ : W ×_Y Spec ℚ ⟶ (W ×_Y U) ×_U Spec ℚ` (transport along `η ≫ j = η_Y`, then the
  composition isomorphism of base changes),
* `u = κ ∘ katoGPFibIso'⁻¹ (ψ ∘ w)`, a `ℚ̄`-point of `(W ×_Y U) ×_U Spec ℚ`.

* `katoR1GPG_sheaf_germ` (sheaf level): the germ at `w` of the image of the unit of `a` under
  any map `φ : g^* j_* η_* G ⟶ ε^* G` whose adjoint is the one of `katoGPGlobalStep`
  (`katoR1GP_globalStep_unit`) is `θ` of the germ of `a` at `u`.
* `katoR1GPG_germ`: for any isomorphism `Ψ` of the shape of `katoGPIso` whose component at `N`
  splits as `E₂(φ) ≫ katoGPFieldIso` (`katoR1GP_iso_app`), `Ψ` sends the germ at `w` of the unit
  image of `a` to `a(u)`.
* `katoR1GP_germ` **(germ formula for `katoGPIso`)**: the instance `Ψ = katoGPIso M`.

Both auxiliary statements are stated for an arbitrary base `Y`, open `U` and maps `j, η, η_Y, g`
(with the identities `η ≫ j = η_Y`, `g = ε ≫ η_Y` as hypotheses), and are instantiated once
with explicit arguments. In the instance, the point `u` is written with the base `katoTowY`
given explicitly, so that it is syntactically the point of the generic statement. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleGenericStalk

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable katoLCPadicAlgebraR

section Generic

variable {Y U : Scheme.{0}}

/-- Germ of the adjoint of a `katoGPGlobalStep`-shaped map, generic in the base and the open:
`[φ(unit a)]_w = θ [a]_u`. -/
theorem katoR1GPG_sheaf_germ
    (j : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) U Y)
    (η : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ)) U)
    (ηY : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ)) Y)
    (hη : η ≫ j = ηY)
    (g : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ_[2])) Y)
    (hg : g = katoGPEps ≫ ηY) (hg' : katoGPEps ≫ ηY = g)
    (DC : etaleDirectImage η AddCommGrpCat.{0} ⋙ etaleDirectImage j AddCommGrpCat.{0} ≅
      etaleDirectImage ηY AddCommGrpCat.{0})
    (hDC : DC = etaleDirectImageComp η j AddCommGrpCat.{0} ≪≫
      eqToIso (congrArg (fun f => etaleDirectImage f AddCommGrpCat.{0}) hη))
    (G : Sheaf (Spec (CommRingCat.of ℚ)).smallEtaleTopology AddCommGrpCat.{0})
    (φ : (etaleInverseImage g).obj ((etaleDirectImage j AddCommGrpCat.{0}).obj
      ((etaleDirectImage η AddCommGrpCat.{0}).obj G)) ⟶ (etaleInverseImage katoGPEps).obj G)
    (hφ : (etaleInverseImageAdjunction g).unit.app ((etaleDirectImage j AddCommGrpCat.{0}).obj
        ((etaleDirectImage η AddCommGrpCat.{0}).obj G)) ≫
        (etaleDirectImage g AddCommGrpCat.{0}).map φ =
      DC.hom.app G ≫
        (etaleDirectImage ηY AddCommGrpCat.{0}).map
          ((etaleInverseImageAdjunction katoGPEps).unit.app G) ≫
        (etaleDirectImageComp katoGPEps ηY AddCommGrpCat.{0}).hom.app
          ((etaleInverseImage katoGPEps).obj G) ≫
        (eqToIso (congrArg (fun k => etaleDirectImage k AddCommGrpCat.{0}) hg)).inv.app
          ((etaleInverseImage katoGPEps).obj G))
    (W : Y.Etale)
    (a : ((etaleDirectImage j AddCommGrpCat.{0}).obj
      ((etaleDirectImage η AddCommGrpCat.{0}).obj G)).obj.obj (op W))
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange g).obj W)) :
    ((point ℚ_[2] katoLCOmega2).toPresheafFiber ((etaleBaseChange g).obj W) w
        ((etaleInverseImage katoGPEps).obj G).obj).hom
      ((φ.hom.app (op ((etaleBaseChange g).obj W))).hom
        ((((etaleInverseImageAdjunction g).unit.app ((etaleDirectImage j AddCommGrpCat.{0}).obj
          ((etaleDirectImage η AddCommGrpCat.{0}).obj G))).hom.app (op W)).hom a)) =
    (katoGPTheta.hom.app G).hom (((point ℚ katoGTOmega).toPresheafFiber
        ((etaleBaseChange η).obj ((etaleBaseChange j).obj W))
        ((point ℚ katoGTOmega).fiber.map
          (katoR1BCCongr hη W ≫ (etaleBaseChangeComp η j).hom.app W)
          (katoGPFibIso'.inv.app ((etaleBaseChange ηY).obj W)
            ((point ℚ_[2] katoLCOmega2).fiber.map
              (katoR1BCCongr hg' W ≫ (etaleBaseChangeComp katoGPEps ηY).hom.app W) w)))
        G.obj).hom a) := by
  subst hDC
  subst hη
  subst hg
  simp only [eqToIso_refl, Iso.trans_refl, Iso.refl_inv, NatTrans.id_app, Category.comp_id] at hφ
  have e1 : katoR1BCCongr (rfl : η ≫ j = η ≫ j) W = 𝟙 _ := eqToHom_refl _ _
  have e2 : katoR1BCCongr (rfl : katoGPEps ≫ η ≫ j = katoGPEps ≫ η ≫ j) W = 𝟙 _ :=
    eqToHom_refl _ _
  rw [e1, e2, Category.id_comp, Category.id_comp]
  have h1 := congrArg (fun f => (f.hom.app (op W)).hom a) hφ
  beta_reduce at h1
  have h2 := (point ℚ_[2] katoLCOmega2).toPresheafFiber_w_apply
    ((etaleBaseChangeComp katoGPEps (η ≫ j)).hom.app W) w ((etaleInverseImage katoGPEps).obj G).obj
    ((((etaleInverseImageAdjunction katoGPEps).unit.app G).hom.app
      (op ((etaleBaseChange (η ≫ j)).obj W))).hom
      ((G.obj.map ((etaleBaseChangeComp η j).hom.app W).op).hom a))
  have h3 := congrArg (fun f => AddCommGrpCat.Hom.hom f
      ((G.obj.map ((etaleBaseChangeComp η j).hom.app W).op).hom a))
    (katoGPTheta_germ G ((etaleBaseChange (η ≫ j)).obj W)
      (katoGPFibIso'.inv.app ((etaleBaseChange (η ≫ j)).obj W)
        ((point ℚ_[2] katoLCOmega2).fiber.map
          ((etaleBaseChangeComp katoGPEps (η ≫ j)).hom.app W) w)))
  beta_reduce at h3
  have h4 := Iso.inv_hom_id_app_apply katoGPFibIso' ((etaleBaseChange (η ≫ j)).obj W)
    ((point ℚ_[2] katoLCOmega2).fiber.map ((etaleBaseChangeComp katoGPEps (η ≫ j)).hom.app W) w)
  have h5 := (point ℚ katoGTOmega).toPresheafFiber_w_apply
    ((etaleBaseChangeComp η j).hom.app W)
    (katoGPFibIso'.inv.app ((etaleBaseChange (η ≫ j)).obj W)
        ((point ℚ_[2] katoLCOmega2).fiber.map
          ((etaleBaseChangeComp katoGPEps (η ≫ j)).hom.app W) w)) G.obj a
  refine (congrArg (fun x => ((point ℚ_[2] katoLCOmega2).toPresheafFiber
    ((etaleBaseChange (katoGPEps ≫ η ≫ j)).obj W) w
    ((etaleInverseImage katoGPEps).obj G).obj).hom x) h1).trans (h2.trans ?_)
  refine (congrArg (fun t => ((point ℚ_[2] katoLCOmega2).toPresheafFiber
    ((etaleBaseChange katoGPEps).obj ((etaleBaseChange (η ≫ j)).obj W)) t
    ((etaleInverseImage katoGPEps).obj G).obj).hom
    ((((etaleInverseImageAdjunction katoGPEps).unit.app G).hom.app
      (op ((etaleBaseChange (η ≫ j)).obj W))).hom
      ((G.obj.map ((etaleBaseChangeComp η j).hom.app W).op).hom a))) h4).symm.trans ?_
  refine h3.symm.trans ?_
  exact congrArg (fun x => (katoGPTheta.hom.app G).hom x) h5


/-- Germ formula for a `katoGPIso`-shaped isomorphism, generic in the base and the open:
`Ψ [unit a]_w = a(u)`. -/
theorem katoR1GPG_germ
    (j : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) U Y)
    (η : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ)) U)
    (ηY : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ)) Y)
    (hη : η ≫ j = ηY)
    (g : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0}
      (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) (Spec (CommRingCat.of ℚ_[2])) Y)
    (hg : g = katoGPEps ≫ ηY) (hg' : katoGPEps ≫ ηY = g)
    (DC : etaleDirectImage η AddCommGrpCat.{0} ⋙ etaleDirectImage j AddCommGrpCat.{0} ≅
      etaleDirectImage ηY AddCommGrpCat.{0})
    (hDC : DC = etaleDirectImageComp η j AddCommGrpCat.{0} ≪≫
      eqToIso (congrArg (fun f => etaleDirectImage f AddCommGrpCat.{0}) hη))
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (φ : (etaleInverseImage g).obj ((etaleDirectImage j AddCommGrpCat.{0}).obj
      ((etaleDirectImage η AddCommGrpCat.{0}).obj ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N))) ⟶
        (etaleInverseImage katoGPEps).obj ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N))
    (hφ : (etaleInverseImageAdjunction g).unit.app ((etaleDirectImage j AddCommGrpCat.{0}).obj
        ((etaleDirectImage η AddCommGrpCat.{0}).obj ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N))) ≫
        (etaleDirectImage g AddCommGrpCat.{0}).map φ =
      DC.hom.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N) ≫
        (etaleDirectImage ηY AddCommGrpCat.{0}).map
          ((etaleInverseImageAdjunction katoGPEps).unit.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N)) ≫
        (etaleDirectImageComp katoGPEps ηY AddCommGrpCat.{0}).hom.app
          ((etaleInverseImage katoGPEps).obj ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N)) ≫
        (eqToIso (congrArg (fun k => etaleDirectImage k AddCommGrpCat.{0}) hg)).inv.app
          ((etaleInverseImage katoGPEps).obj ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N)))
    (Ψ : galoisSheaf η katoGTOmega ⋙ etaleDirectImage j AddCommGrpCat.{0} ⋙
        etaleInverseImage g ⋙ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor ≅
      galCoindRes katoLCIota katoLCIota_continuous)
    (hΨ : Ψ.hom.app N = (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map φ ≫
      katoGPFieldIso.hom.app N)
    (W : Y.Etale)
    (a : ((etaleDirectImage j AddCommGrpCat.{0}).obj
      ((galoisSheaf η katoGTOmega).obj N)).obj.obj (op W))
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange g).obj W)) :
    (Ψ.hom.app N).hom.hom.hom (((point ℚ_[2] katoLCOmega2).toPresheafFiber ((etaleBaseChange g).obj W) w
        ((etaleInverseImage g).obj ((etaleDirectImage j AddCommGrpCat.{0}).obj
          ((galoisSheaf η katoGTOmega).obj N))).obj).hom
      ((((etaleInverseImageAdjunction g).unit.app ((etaleDirectImage j AddCommGrpCat.{0}).obj
        ((galoisSheaf η katoGTOmega).obj N))).hom.app (op W)).hom a)) =
    (a : (galAction ℚ katoGTOmega).equivariantMaps N.obj
      ((etaleBaseChange η).obj ((etaleBaseChange j).obj W))).1
      ((point ℚ katoGTOmega).fiber.map (katoR1BCCongr hη W ≫ (etaleBaseChangeComp η j).hom.app W)
        (katoGPFibIso'.inv.app ((etaleBaseChange ηY).obj W)
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr hg' W ≫ (etaleBaseChangeComp katoGPEps ηY).hom.app W) w))) := by
  rw [hΨ]
  have hs := katoR1GPG_sheaf_germ j η ηY hη g hg hg' DC hDC
    ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N) φ hφ W a w
  have hn := (point ℚ_[2] katoLCOmega2).toPresheafFiber_naturality_apply φ.hom
    ((etaleBaseChange g).obj W) w
    ((((etaleInverseImageAdjunction g).unit.app ((etaleDirectImage j AddCommGrpCat.{0}).obj
        ((galoisSheaf η katoGTOmega).obj N))).hom.app (op W)).hom a)
  have hF := congrArg (fun f => f.hom.hom.hom ((katoGPTheta.hom.app
      ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N)).hom
      (((point ℚ katoGTOmega).toPresheafFiber
        ((etaleBaseChange η).obj ((etaleBaseChange j).obj W))
        ((point ℚ katoGTOmega).fiber.map
          (katoR1BCCongr hη W ≫ (etaleBaseChangeComp η j).hom.app W)
          (katoGPFibIso'.inv.app ((etaleBaseChange ηY).obj W)
            ((point ℚ_[2] katoLCOmega2).fiber.map
              (katoR1BCCongr hg' W ≫ (etaleBaseChangeComp katoGPEps ηY).hom.app W) w)))
        ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N).obj).hom a)))
    (katoR1GP_fieldIso_app N)
  have hθ := Iso.hom_inv_id_app_apply katoGPTheta ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N)
    (((point ℚ katoGTOmega).toPresheafFiber
        ((etaleBaseChange η).obj ((etaleBaseChange j).obj W))
        ((point ℚ katoGTOmega).fiber.map
          (katoR1BCCongr hη W ≫ (etaleBaseChangeComp η j).hom.app W)
          (katoGPFibIso'.inv.app ((etaleBaseChange ηY).obj W)
            ((point ℚ_[2] katoLCOmega2).fiber.map
              (katoR1BCCongr hg' W ≫ (etaleBaseChangeComp katoGPEps ηY).hom.app W) w)))
        ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N).obj).hom a)
  have hc := (galAction ℚ katoGTOmega).counitHom_apply N.obj
    ((etaleBaseChange η).obj ((etaleBaseChange j).obj W))
    ((point ℚ katoGTOmega).fiber.map
          (katoR1BCCongr hη W ≫ (etaleBaseChangeComp η j).hom.app W)
          (katoGPFibIso'.inv.app ((etaleBaseChange ηY).obj W)
            ((point ℚ_[2] katoLCOmega2).fiber.map
              (katoR1BCCongr hg' W ≫ (etaleBaseChangeComp katoGPEps ηY).hom.app W) w))) a
  refine (congrArg (fun x => (katoGPFieldIso.hom.app N).hom.hom.hom x) (hn.trans hs)).trans ?_
  refine hF.trans ?_
  refine (congrArg (fun x => ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app N).hom.hom.hom x)
    hθ).trans ?_
  exact hc

end Generic



section Instance

variable (M : ℕ) [NeZero M]

/-- **Germ formula for `katoGPIso`.** The stalk map at `Spec Ω₂ ⟶ Spec ℚ₂` of
`katoGPIso` sends the germ at `w` of the unit image of a section `a` of `j_* Ñ` over `W` to the
value of `a` (a `Gal(ℚ̄/ℚ)`-equivariant map on `ℚ̄`-points) at
`u = κ ∘ katoGPFibIso'⁻¹ (ψ ∘ w)`. -/
theorem katoR1GP_germ (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (W : katoTowY.Etale)
    (a : ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)).obj.obj (op W))
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange katoGPg).obj W)) :
    ((katoGPIso M).hom.app N).hom.hom.hom (((point ℚ_[2] katoLCOmega2).toPresheafFiber
        ((etaleBaseChange katoGPg).obj W) w ((etaleInverseImage katoGPg).obj
          ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).obj).hom
          ((((etaleInverseImageAdjunction katoGPg).unit.app _).hom.app (op W)).hom a)) =
      (a : (galAction ℚ katoGTOmega).equivariantMaps N.obj
        ((etaleBaseChange (katoGTEtaQ M)).obj
          ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W))).1
        ((point ℚ katoGTOmega).fiber.map
          (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
              (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
                (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) W ≫
            (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
              (katoFullOpen ℚ M)).hom.app W)
          (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj W)
            ((point ℚ_[2] katoLCOmega2).fiber.map
              (katoR1BCCongr katoGP_g_eq.symm W ≫
                (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app W) w))) :=
  katoR1GPG_germ (Y := katoTowY) (U := katoTowU M) (katoFullOpen ℚ M) (katoGTEtaQ M) katoGPEtaY
    (katoGP_etaQ_comp M) katoGPg katoGP_g_eq katoGP_g_eq.symm (katoGPDirectComp M)
    (katoR1GP_directComp_eq M) N
    ((katoGPGlobalStep M).hom.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N))
    (katoR1GP_globalStep_unit M ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N))
    (katoGPIso M) (katoR1GP_iso_app M N) W a w

end Instance

end ZInQ.Manuscript.RC.KatoSupport
