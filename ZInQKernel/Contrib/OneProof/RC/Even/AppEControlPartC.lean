import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep5V2
import ZInQKernel.Contrib.OneProof.EtaleGaloisLocRUBridge
import ZInQKernel.Contrib.OneProof.EtaleGaloisLocRUPrimeLocRes2
import ZInQKernel.Contrib.OneProof.K16KatoLvl0Dy

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): part (c) of `hTr` reduced to two DERIVABLE rows (v2)

The control step's local class `locAdd (yD)` (built with the Ext-side restriction `katoRUExt`, the local
comparison `etaleGaloisLocCq` and the six-term `Ext` bridge) is identified, layer by layer, with the image of
the native level-`0` class of the constituent (lane (b)'s `katoLvl0Layer … (Z.z D′)`, i.e. the layers of
`Zl.zlocLvlAt D′ hodd`, through Kato's `Φ` for the level-`4D′` character and `katoDyE`), under exactly two named
hypotheses, both DERIVABLE-NOT-YET-PROVED:

* `EtaleGaloisRUCompat` (the étale–Galois lane's L*: `katoRUSheafH = katoRUExt`);
* `KatoRUBetaThetaAgree` (the étale–Galois lane's sheaf identity `β ≫ θ_X = katoGPSheafIso.hom`).

So the zloc TRANSCRIPTION of part (c) is REPLACED by these two DERIVABLE rows (not removed), and `hTr` reduces
to the dual-exponential identification (e) on the native class.

Chain at layer `m` (all PROVED here or cited by name):
`locLevel` = `galoisExtEquiv ∘ inflTransport ∘ etaleGaloisLocCqEquiv⁻¹ ∘ katoRUExt` (cp16);
L*; `katoRUSheafH_apply` / `katoRUPrime_link` (bridge (a)); `etaleGaloisLocCq_theta`;
`etaleGaloisLocSheafTheta_eq_thetaX` (bridge (b)); naturality of `R_U′` (`katoRUPrime_natural`, PROVED here);
`katoSpecialize_apply`, `katoKOE_apply`; `katoRUPrime_globalNat_katoLocRes2` (under `KatoRUBetaThetaAgree`);
`katoLocDesc_locGen`; lane (b)'s `katoZDDyNat_loc_lvl0`.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  etaleGaloisE2_additive

section RUPrime

variable (M : ℕ) [NeZero M]

/-- **Naturality of `θ_X`** (PROVED). -/
theorem etaleGaloisLocThetaX_natural {X X' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (f : X ⟶ X') :
    (etaleInverseImage (katoRUg M)).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map f) ≫
        (etaleGaloisLocThetaX M X').hom =
      (etaleGaloisLocThetaX M X).hom ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map (katoLCResDecomp.map f) := by
  have hψ : (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map
        ((etaleInverseImage (katoRUg M)).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map f)) ≫
          (etaleGaloisLocPsi M).hom.app X' =
        (etaleGaloisLocPsi M).hom.app X ≫ katoLCResDecomp.map f :=
    (etaleGaloisLocPsi M).hom.naturality f
  have hu : (etaleInverseImage (katoRUg M)).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map f) ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).unit.app _ =
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).unit.app _ ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map
          ((etaleInverseImage (katoRUg M)).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map f))) :=
    (etaleSheafEquiv ℚ_[2] katoLCOmega2).unit.naturality _
  change _ ≫ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).unit.app _ ≫
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((etaleGaloisLocPsi M).hom.app X')) =
    ((etaleSheafEquiv ℚ_[2] katoLCOmega2).unit.app _ ≫
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((etaleGaloisLocPsi M).hom.app X)) ≫ _
  rw [← Category.assoc, hu, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hψ]

/-- **Naturality of `R_U′`** (PROVED, from the naturality of `katoRU` and of `θ_X`). -/
theorem katoRUPrime_natural (q : ℕ) {X X' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (f : X ⟶ X') :
    (katoK16HqU ℚ M q).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map f) ≫ katoRUPrime M q X' =
      katoRUPrime M q X ≫
        (katoFieldTerm q).map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map (katoLCResDecomp.map f)) := by
  change _ ≫ ((katoRU M q).app _ ≫ (katoFieldTerm q).map (etaleGaloisLocThetaX M X').hom) =
    ((katoRU M q).app _ ≫ (katoFieldTerm q).map (etaleGaloisLocThetaX M X).hom) ≫ _
  rw [← Category.assoc, (katoRU M q).naturality, Category.assoc, Category.assoc]
  congr 1
  change (katoFieldTerm q).map ((etaleInverseImage (katoRUg M)).map
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map f)) ≫ _ = _
  rw [← Functor.map_comp, ← Functor.map_comp, etaleGaloisLocThetaX_natural]

/-- `R_U′` on elements, naturality (PROVED). -/
theorem katoRUPrime_natural_apply (q : ℕ) {X X' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (f : X ⟶ X') (y : (katoK16HqU ℚ M q).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj X)) :
    (katoRUPrime M q X').hom (((katoK16HqU ℚ M q).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map f)).hom y) =
      ((katoFieldTerm q).map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
        (katoLCResDecomp.map f))).hom ((katoRUPrime M q X).hom y) :=
  congrArg (fun φ => φ.hom y) (katoRUPrime_natural M q f)

/-- **The field-level comparison as an isomorphism** (a definition):
`H^q(G₂, A) ≃ H^q(Spec ℚ₂, Ã)`, `y ↦ etaleCohomologyEquiv⁻¹ (y ∘ mk₀(counit⁻¹))`. -/
def fieldCqEquiv (A : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) (q : ℕ) :
    Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) A q ≃+
      Sheaf.H ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj A) q :=
  (etaleGaloisExtIsoRight ((etaleSheafEquiv ℚ_[2] katoLCOmega2).counitIso.app A).symm q).trans
    (etaleCohomologyEquiv ℚ_[2] katoLCOmega2 _ q).symm

/-- `fieldCqEquiv` is the field-level comparison `etaleGaloisFieldCq` (by definition). -/
theorem fieldCqEquiv_apply (A : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) (q : ℕ)
    (y : Ext (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) A q) :
    fieldCqEquiv A q y = etaleGaloisFieldCq A q y :=
  rfl

/-- Bridge (a) at `F_N`, in the `k16SModuleSheaf` spelling of the sheaf (PROVED, as `katoRUPrime_link`). -/
theorem katoRUPrime_link_k16 (N : DiscreteModCat (GS (k16S M))) (q : ℕ)
    (u : (katoK16HqU ℚ M q).obj ((k16SModuleSheaf M).obj N)) :
    etaleHqEquivSheafH (AlgebraicGeometry.Spec (CommRingCat.of ℚ_[2])) q
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoLCResDecomp.obj ((k16Infl M).obj N)))
        ((katoRUPrime M q ((k16Infl M).obj N)).hom u) =
      Sheaf.H.map (etaleGaloisLocThetaX M ((k16Infl M).obj N)).hom q
        (katoRUSheafH M q ((k16SModuleSheaf M).obj N) (katoK16HqU_equiv_sheafH M q _ u)) := by
  rw [katoRUSheafH_apply]
  exact etaleHqEquivSheafH_natural (AlgebraicGeometry.Spec (CommRingCat.of ℚ_[2])) q
    (etaleGaloisLocThetaX M ((k16Infl M).obj N)).hom (((katoRU M q).app ((k16SModuleSheaf M).obj N)).hom u)

/-- **The local comparison of an `R_U`-image, in terms of `R_U′`** (PROVED, given L* at the sheaf): for
`u ∈ H^q(U, F_N)`, `etaleGaloisLocCq⁻¹ (katoRUExt (link_U u))` is the field-level preimage of `R_U′ u`
(transported along the inflation isomorphism). -/
theorem locCqEquiv_symm_katoRUExt (N : DiscreteModCat (GS (k16S M))) (q : ℕ)
    (hR : EtaleGaloisRUCompat M q ((k16SModuleSheaf M).obj N))
    (u : (katoK16HqU ℚ M q).obj ((k16SModuleSheaf M).obj N)) :
    (etaleGaloisLocCqEquiv M N q).symm
        (katoRUExt M q _ (katoK16HqU_equiv_sheafH M q _ u)) =
      (fieldCqEquiv ((etaleGaloisLocRes M).obj N) q).symm
        (Sheaf.H.map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
          ((etaleGaloisLocInflIso M).hom.app N)) q
          (etaleHqEquivSheafH (AlgebraicGeometry.Spec (CommRingCat.of ℚ_[2])) q
            ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoLCResDecomp.obj ((k16Infl M).obj N)))
            ((katoRUPrime M q ((k16Infl M).obj N)).hom u))) := by
  apply (fieldCqEquiv ((etaleGaloisLocRes M).obj N) q).injective
  rw [AddEquiv.apply_symm_apply, fieldCqEquiv_apply, ← etaleGaloisLocCq_theta, ← etaleGaloisLocCqEquiv_apply,
    AddEquiv.apply_symm_apply, ← hR, etaleGaloisLocSheafTheta_eq_thetaX]
  exact (Sheaf.H.map_comp_apply (etaleGaloisLocThetaX M ((k16Infl M).obj N)).hom
    ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((etaleGaloisLocInflIso M).hom.app N))
    (katoRUSheafH M q ((k16SModuleSheaf M).obj N) (katoK16HqU_equiv_sheafH M q _ u))).trans
    (congrArg (Sheaf.H.map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
      ((etaleGaloisLocInflIso M).hom.app N)) q) (katoRUPrime_link_k16 M N q u).symm)

end RUPrime

section Kato

variable (M : ℕ) [NeZero M] {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
  (t : ∀ m, A (m + 1) ⟶ A m) (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- **`R_U′` of a specialized class is the descended local class of its localization** (PROVED, given
`KatoRUBetaThetaAgree` at the coefficient). -/
theorem katoRUPrime_specialize (x : katoNAHMod M 1 t hA) (m : ℕ)
    (hβθ : KatoRUBetaThetaAgree M (A m)) :
    (katoRUPrime M 1 (A m)).hom ((katoSpecialize M t hA x).1 m) =
      katoLocDesc 1 A m (((katoR1LocGen M 1 t hA x : katoKLHMod 1 (katoR1u A t) (katoR1B_tors hA)) :
        katoKLH 1 (katoR1B A) (katoR1u A t)).1 0 m) := by
  rw [katoLocDesc_locGen M 1 hA x m, katoSpecialize_apply, katoSpLevel_apply, katoKOE_apply]
  have h := congrArg (fun φ => φ.hom (katoGlobDesc M 1 m ((x : katoKOH M 1 A t).1 0 m)))
    (katoRUPrime_globalNat_katoLocRes2 M 1 (A m) hβθ)
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
  exact h

end Kato

section Level

attribute [local instance] hasExt_gp2 hasExt_galQ2

variable (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (M : ℕ) [NeZero M]
  (hM : MilneEC2Prop81C (ellE ℓ h) (k16S M)) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ k16S M)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S M → padicValRat p (ellE ℓ h).Δ = 0)
  (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
  (hE : EtaleGaloisExactE M)
  (hB : ∀ n, EtaleGaloisCqBij M hE (towerCq (k16S M) (ellE ℓ h) n) 1)
  (invv : ∀ v : placesS (k16S M),
    Ext.{0} (trivialZDisc (GvS (k16S M) v)) ((pullbackDisc (φvS (k16S M) v)).obj (μS (k16S M))) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS (k16S M)))
    ((pullbackDisc (subgroupIncl (HrealS (k16S M)))).obj (μS (k16S M))) 2 →+ Λ₂)
  (h1 : (gsDataS (k16S M) invv invR).FiniteCohGS) (hloc : (gsDataS (k16S M) invv invR).FiniteCohLocal)
  (hπ : etaleGaloisLocPi M = locMap (k16S M) 2)

/-- Unfolding `locAddAt` (by definition). -/
theorem locAddAt_eq (y : ↥(katoSpLim M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)))) :
    locAddAt ℓ h M hM W hW h2 hgood s hs hs0 hE hB invv invR h1 hloc hπ y =
      locLim ℓ h M hM W hW h2 hgood hE hB invv invR h1 hloc hπ
        (hqUToSheafH ℓ h M (katoK16HqU_equiv_sheafH M 1) (fun f x => katoK16HqU_equiv_sheafH_natural M 1 f x)
          (katoSpLimToHqU ℓ h M hM W hW h2 hgood s hs hs0 y)) :=
  rfl

/-- The layers of `locLim` (by definition). -/
theorem locLim_val (w : ↥(sheafHLimGen M (N := towerCq (k16S M) (ellE ℓ h)) (towerUCq (k16S M) (ellE ℓ h))))
    (m : ℕ) :
    (locLim ℓ h M hM W hW h2 hgood hE hB invv invR h1 hloc hπ w).1 m =
      locLevel M (ellE ℓ h) invv invR hloc h2 hπ m (w.1 m) :=
  rfl

omit [(ellE ℓ h).IsElliptic] in
/-- The layers of `hqUToSheafH` (by definition). -/
theorem hqUToSheafH_val (z : ↥(hqUTowerLim ℓ h M)) (m : ℕ) :
    (hqUToSheafH ℓ h M (katoK16HqU_equiv_sheafH M 1)
      (fun f x => katoK16HqU_equiv_sheafH_natural M 1 f x) z).1 m =
      katoK16HqU_equiv_sheafH M 1 _ (z.1 m) :=
  rfl

/-- The layers of `katoSpLimToHqU` (by definition). -/
theorem katoSpLimToHqU_val
    (y : ↥(katoSpLim M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)))) (m : ℕ) :
    (katoSpLimToHqU ℓ h M hM W hW h2 hgood s hs hs0 y).1 m =
      coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m (y.1 m) :=
  rfl

/-- **The six-term image at layer `m` of a local class** `ν ∈ H¹(ℚ₂, (Kato's coefficient at layer m)~)` (a
definition): the coefficient transport (`coeffInflIsoInfl`), the inflation isomorphism, the field-level comparison
`fieldCqEquiv⁻¹`, the decomposition transport and the `Ext` bridge at `G₂` — the maps of `locLevel` after `R_U`. -/
def natLevel (m : ℕ)
    (ν : (katoKLHq 1).obj (katoLCResDecomp.obj
      (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) m))) :
    (sysLoc (k16S M) (ellE ℓ h) invv invR hloc (placeTwo _ h2)).X m :=
  (@galoisExtEquiv ℚ_[2] _ katoLCOmega2 _ _ _ _ hasExt_galQ2 (locObjQ2 M (ellE ℓ h) h2 m) 1)
    (inflTransport (etaleGaloisLocPi_continuous M) (φvS (k16S M) (placeTwo _ h2)).continuous hπ
      (towerCq (k16S M) (ellE ℓ h) m) 1
      ((fieldCqEquiv ((etaleGaloisLocRes M).obj (towerCq (k16S M) (ellE ℓ h) m)) 1).symm
        (Sheaf.H.map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
          ((etaleGaloisLocInflIso M).hom.app (towerCq (k16S M) (ellE ℓ h) m))) 1
          (etaleHqEquivSheafH (AlgebraicGeometry.Spec (CommRingCat.of ℚ_[2])) 1
            ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj
              (katoLCResDecomp.obj ((k16Infl M).obj (towerCq (k16S M) (ellE ℓ h) m))))
            (((katoFieldTerm 1).map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
              (katoLCResDecomp.map ((coeffInflIsoInfl ℓ h (k16S M) hM W hW h2 hgood s hs hs0 m).hom :
                concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) m ⟶
                  (k16Infl M).obj (towerCq (k16S M) (ellE ℓ h) m))))).hom ν)))))

/-- **Part (c) at layer `m`** (PROVED, given L* at the layer's sheaf and `KatoRUBetaThetaAgree` at the layer's
coefficient): the local comparison of the specialization of `x` is the six-term image of the descended local class
of the localization of `x`. -/
theorem locAddAt_level
    (x : katoNAHMod M 1 (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
      (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))) (m : ℕ)
    (hRUC : EtaleGaloisRUCompat M 1 ((k16SModuleSheaf M).obj (towerCq (k16S M) (ellE ℓ h) m)))
    (hβθ : KatoRUBetaThetaAgree M (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) m)) :
    (locAddAt ℓ h M hM W hW h2 hgood s hs hs0 hE hB invv invR h1 hloc hπ
        (katoSpecialize M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
          (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) x)).1 m =
      natLevel ℓ h M hM W hW h2 hgood s hs hs0 invv invR hloc hπ m
        (katoLocDesc 1 (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) m
          (((katoR1LocGen M 1 (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
            (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) x :
              katoKLHMod 1 (katoR1u (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
                (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)))
                (katoR1B_tors (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0)
                  (isOpen_ker_quadChar s hs hs0)))) :
              katoKLH 1 (katoR1B (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)))
                (katoR1u (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
                  (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)))).1 0 m)) := by
  have hu := locCqEquiv_symm_katoRUExt M (towerCq (k16S M) (ellE ℓ h) m) 1 hRUC
    (coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m
      ((katoSpecialize M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
        (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) x).1 m))
  have hn := katoRUPrime_natural_apply M 1 (X' := (k16Infl M).obj (towerCq (k16S M) (ellE ℓ h) m))
    ((coeffInflIsoInfl ℓ h (k16S M) hM W hW h2 hgood s hs hs0 m).hom :
      concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) m ⟶
        (k16Infl M).obj (towerCq (k16S M) (ellE ℓ h) m))
    ((katoSpecialize M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
      (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) x).1 m)
  have hk := katoRUPrime_specialize M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
    (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) x m hβθ
  have hc : coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m
      ((katoSpecialize M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
        (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) x).1 m) =
      ((katoK16HqU ℚ M 1).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((coeffInflIsoInfl ℓ h (k16S M) hM W hW h2 hgood s hs hs0 m).hom :
          concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) m ⟶
            (k16Infl M).obj (towerCq (k16S M) (ellE ℓ h) m)))).hom
        ((katoSpecialize M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
          (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) x).1 m) :=
    rfl
  rw [locAddAt_eq, locLim_val, hqUToSheafH_val, katoSpLimToHqU_val]
  change (@galoisExtEquiv ℚ_[2] _ katoLCOmega2 _ _ _ _ hasExt_galQ2 (locObjQ2 M (ellE ℓ h) h2 m) 1)
      (inflTransport (etaleGaloisLocPi_continuous M) (φvS (k16S M) (placeTwo _ h2)).continuous hπ
        (towerCq (k16S M) (ellE ℓ h) m) 1
        ((etaleGaloisLocCqEquiv M (towerCq (k16S M) (ellE ℓ h) m) 1).symm
          (katoRUExt M 1 ((k16SModuleSheaf M).obj (towerCq (k16S M) (ellE ℓ h) m))
            (katoK16HqU_equiv_sheafH M 1 ((k16SModuleSheaf M).obj (towerCq (k16S M) (ellE ℓ h) m))
              (coeffHqU ℓ h M hM W hW h2 hgood s hs hs0 m
                ((katoSpecialize M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
                  (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0)
                    (isOpen_ker_quadChar s hs hs0)) x).1 m)))))) = _
  rw [hu, hc, hn, hk]
  unfold natLevel
  congr

end Level

section Of

attribute [local instance] hasExt_gp2 hasExt_galQ2

variable (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (M : ℕ) [NeZero M]

/-- `natLevel` at a place set `S = prime(2M)` (a definition: transported along `hS`). -/
def natLevelOf (S : Finset ℕ) (hS : k16S M = S) (hM : MilneEC2Prop81C (ellE ℓ h) S)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (ellE ℓ h).Δ = 0)
    (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (hloc : (gsDataS S invv invR).FiniteCohLocal)
    (hπ : etaleGaloisLocPi M = locMap (k16S M) 2) (m : ℕ)
    (ν : (katoKLHq 1).obj (katoLCResDecomp.obj
      (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) m))) :
    (sysLoc S (ellE ℓ h) invv invR hloc (placeTwo S h2)).X m := by
  subst hS
  exact natLevel ℓ h M hM W hW h2 hgood s hs hs0 invv invR hloc hπ m ν

/-- **Part (c) at layer `m`, at a place set `S = prime(2M)`** (PROVED: `locAddAt_level` transported along `hS`). -/
theorem locCmpOf_level (S : Finset ℕ) (hS : k16S M = S) (hM : MilneEC2Prop81C (ellE ℓ h) S)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (ellE ℓ h).Δ = 0)
    (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
    (hE : EtaleGaloisExactE M)
    (hB : ∀ n, EtaleGaloisCqBij M hE (towerCq (k16S M) (ellE ℓ h) n) 1)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (h1 : (gsDataS S invv invR).FiniteCohGS) (hloc : (gsDataS S invv invR).FiniteCohLocal)
    (hπ : etaleGaloisLocPi M = locMap (k16S M) 2)
    (x : katoNAHMod M 1 (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
      (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))) (m : ℕ)
    (hRUC : EtaleGaloisRUCompat M 1 ((k16SModuleSheaf M).obj (towerCq (k16S M) (ellE ℓ h) m)))
    (hβθ : KatoRUBetaThetaAgree M (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) m)) :
    (locCmpOf ℓ h M S hS hM W hW h2 hgood s hs hs0 hE hB invv invR h1 hloc hπ
        (katoSpecialize M (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
          (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) x)).1 m =
      natLevelOf ℓ h M S hS hM W hW h2 hgood s hs hs0 invv invR hloc hπ m
        (katoLocDesc 1 (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) m
          (((katoR1LocGen M 1 (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
            (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)) x :
              katoKLHMod 1 (katoR1u (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
                (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)))
                (katoR1B_tors (katoGL_concA_tors (Ecurve ℓ) (quadChar s hs hs0)
                  (isOpen_ker_quadChar s hs hs0)))) :
              katoKLH 1 (katoR1B (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)))
                (katoR1u (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0))
                  (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0)))).1 0 m)) := by
  subst hS
  exact locAddAt_level ℓ h M hM W hW h2 hgood s hs hs0 hE hB invv invR h1 hloc hπ x m hRUC hβθ

end Of

section Control

attribute [local instance] hasExt_gp2 hasExt_galQ2

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
  {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
  [(ellE ℓ (fam.h x)).IsElliptic]
  {invv : ∀ v : placesS (famS N fam x),
    Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
  {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
    ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
  {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
  {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
  {C : CentralLengthGalois}
  {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}

/-- **The dyadic part of the control character factors through `(ℤ/4)ˣ`** (PROVED: `ψ₂ = 1` or `ψ₂ = χ₋₄`,
`ctrlCharPsi2_eq_one_or`, and `χ₋₄ = χ₄ ∘ (ℤ/8)ˣ → (ℤ/4)ˣ` by definition): the scope condition of lane (b)'s
`katoZDDyNat_loc_lvl0`. -/
theorem ctrlψ₂_factor (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
    ∃ ψ₄ : (ZMod 4)ˣ →* ℤˣ, ctrlψ₂ P = ψ₄.comp (ZMod.unitsMap (by norm_num : 4 ∣ 8)) := by
  rcases ctrlCharPsi2_eq_one_or P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x) with h1' | h2'
  · exact ⟨1, h1'.trans (MonoidHom.one_comp _).symm⟩
  · exact ⟨ZMod.χ₄.toUnitHom, h2'⟩

/-- The odd level `d = |h|` of the control character is odd (PROVED). -/
theorem ctrlD_odd (P : EllKatoCore K fam x invv invR h1 hloc C eM) : Odd ((ctrlD P : ℕ+) : ℕ) :=
  ctrlCharOddLevel_odd (fam.sqfree x).ne_zero (fam.odd x)

/-- **The native local class at layer `m`** (a definition): Kato's `Φ` for the level-`4d` character applied to
layer `m` of the native level-`0` class `P.Zl.zlocLvlAt d hodd` (`katoLvl0Layer … (P.Z.z d) m`, see
`KatoZetaDataLoc.zlocLvlAt_eq`), followed by `H¹(Res_ι katoDyE)` (lane (b)'s right side of `katoZDDyNat_loc_lvl0`). -/
def nativeLayer (P : EllKatoCore K fam x invv invR h1 hloc C eM) (ψ₄ : (ZMod 4)ˣ →* ℤˣ)
    (hψ₂ : ctrlψ₂ P = ψ₄.comp (ZMod.unitsMap (by norm_num : 4 ∣ 8))) (m : ℕ) :
    (katoKLHq 1).obj (katoLCResDecomp.obj (concA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) m)) :=
  ((katoKLHq 1).map (katoLCResDecomp.map (katoDyE (ctrlχ P) (ctrlχ_isOpen P) m).hom)).hom
    ((katoChiPartLvl0 P.Z (ctrlχ P) (ctrlχ_isOpen P) (ctrlD P) (ctrlD_odd P) ψ₄ (ctrlψ P)
      (katoCrtChar_spec _ (ctrlD P) (katoToPNat'_four (ctrlD P)) (ctrlD_odd P) ψ₄ (ctrlψ P) (ctrlψ₂ P) hψ₂
        (ctrlχo P) (ctrlχ P)
        (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
        (ctrlyD.ctrl_hfac' P)) m).hom
      (katoLvl0Layer P.Z.L (ctrlD P) (Nat.toPNat' (4 * ((ctrlD P : ℕ+) : ℕ))) (katoToPNat'_four (ctrlD P))
        (ctrlD_odd P) (P.Z.z (ctrlD P)) m))

/-- **The six-term image of the native class at layer `m`** (a definition): `natLevelOf` of `nativeLayer`. -/
def nativeSix (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (ψ₄ : (ZMod 4)ˣ →* ℤˣ) (hψ₂ : ctrlψ₂ P = ψ₄.comp (ZMod.unitsMap (by norm_num : 4 ∣ 8))) (m : ℕ) :
    (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).X m :=
  natLevelOf ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
    (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) invv invR hloc
    (etaleGaloisLocPi_eq_locMap K.Mk) m (nativeLayer P ψ₄ hψ₂ m)

/-- **Part (c) at a constituent** (PROVED, given the two DERIVABLE rows at every layer): the layers of the control
step's local class `locAdd (yD)` are the six-term images of the native class. -/
theorem locAddCtrlV2_level (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hRUC : ∀ m, EtaleGaloisRUCompat K.Mk 1
      ((k16SModuleSheaf K.Mk).obj (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) m)))
    (hβθ : ∀ m, KatoRUBetaThetaAgree K.Mk (concA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) m))
    (ψ₄ : (ZMod 4)ˣ →* ℤˣ) (hψ₂ : ctrlψ₂ P = ψ₄.comp (ZMod.unitsMap (by norm_num : 4 ∣ 8))) (m : ℕ) :
    (locAddCtrlV2 P hMk hE hB (ctrlyD P)).1 m = nativeSix P hMk ψ₄ hψ₂ m :=
  (locCmpOf_level ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
    (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) hE hB invv invR h1 hloc
    (etaleGaloisLocPi_eq_locMap K.Mk)
    (katoZDDyNat P.Z (ctrlχo P) (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x)
      (fam.odd x)) (ctrlψ₂ P) (ctrlχ P) (ctrlχ_isOpen P) (ctrlyD.ctrl_hfac' P) (ctrlD P) (ctrlψ P)
      (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x)))
    m (hRUC m) (hβθ m)).trans
    (congrArg (natLevelOf ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
      (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
      (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
      (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) invv invR hloc
      (etaleGaloisLocPi_eq_locMap K.Mk) m)
      (katoZDDyNat_loc_lvl0 P.Z (ctrlχo P) (ctrlCharChiOdd_isOpen_ker P.D P.s P.hs (fam.h x) P.hs2
        (fam.sqfree x) (fam.odd x)) (ctrlψ₂ P) (ctrlχ P) (ctrlχ_isOpen P) (ctrlyD.ctrl_hfac' P) (ctrlD P)
        (ctrlD_odd P) (ctrlψ P) (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
        ψ₄ hψ₂ m))

open Classical in
/-- **The `(ℤ/4)ˣ`-character of the dyadic part** (a definition): `1` if `ψ₂ = 1`, else `χ₄`. -/
noncomputable def ctrlψ₄ (P : EllKatoCore K fam x invv invR h1 hloc C eM) : (ZMod 4)ˣ →* ℤˣ :=
  if ctrlψ₂ P = 1 then 1 else ZMod.χ₄.toUnitHom

/-- `ψ₂ = ψ₄ ∘ ((ℤ/8)ˣ → (ℤ/4)ˣ)` (PROVED; lane (b)'s scope condition `hψ₂`). -/
theorem ctrlψ₂_eq (P : EllKatoCore K fam x invv invR h1 hloc C eM) :
    ctrlψ₂ P = (ctrlψ₄ P).comp (ZMod.unitsMap (by norm_num : 4 ∣ 8)) := by
  unfold ctrlψ₄
  split_ifs with h
  · exact h.trans (MonoidHom.one_comp _).symm
  · rcases ctrlCharPsi2_eq_one_or P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x) with h1' | h2'
    · exact absurd h1' h
    · exact h2'

/-- **(e), the dual-exponential identification on the native class** (TRANSCRIPTION; a Prop): the six-term dual
exponential of the six-term image of the native class (the element whose layers are `nativeSix`) is `2^{c_E} κ`. -/
def NativeExpStarIdentification (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) : Prop :=
  ∀ Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L,
    (∀ m, Ξ.1 m = nativeSix P hMk (ctrlψ₄ P) (ctrlψ₂_eq P) m) →
      ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM Ξ = P.κ

/-- **`hTr` from (e) and the two DERIVABLE rows** (PROVED): part (c) of `hTr` is discharged. -/
theorem hTr_of_native (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hRUC : ∀ m, EtaleGaloisRUCompat K.Mk 1
      ((k16SModuleSheaf K.Mk).obj (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) m)))
    (hβθ : ∀ m, KatoRUBetaThetaAgree K.Mk (concA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) m))
    (he : NativeExpStarIdentification P hMk) :
    ((2 : ℚ_[2]) ^ cE)⁻¹ * ellDexp K fam x invv invR hloc P.hM
      (locAddCtrlV2 P hMk hE hB (ctrlyD P)) = P.κ :=
  he _ (locAddCtrlV2_level P hMk hE hB hRUC hβθ (ctrlψ₄ P) (ctrlψ₂_eq P))

/-- **The cp11 constituent with part (c) discharged** (a definition): inputs `hMk` (PROVED at the shared level
under `hMk0`, `hN6`), `hE` (OPEN), `hB` (PRINTED + TRANSCRIPTION), the two DERIVABLE rows `hRUC`
(`EtaleGaloisRUCompat`) and `hβθ` (`KatoRUBetaThetaAgree`), the (e) TRANSCRIPTION `he` on the native class, and the
K3 / normalization data of cp12c. -/
def ellKatoConstituentOfCmpV2c (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hRUC : ∀ m, EtaleGaloisRUCompat K.Mk 1
      ((k16SModuleSheaf K.Mk).obj (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) m)))
    (hβθ : ∀ m, KatoRUBetaThetaAgree K.Mk (concA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) m))
    (he : NativeExpStarIdentification P hMk)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    EllKatoConstituent K fam x invv invR h1 hloc C eM :=
  ellKatoConstituentOfCmpV2 P hMk hE hB (hTr_of_native P hMk hE hB hRUC hβθ he) hP hK5 FE hFE h2R

/-- The constructed constituent is the V2 one (by definition). -/
theorem ellKatoConstituentOfCmpV2c_eq (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x) (hE : EtaleGaloisExactE K.Mk)
    (hB : ∀ n, EtaleGaloisCqBij K.Mk hE (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) n) 1)
    (hRUC : ∀ m, EtaleGaloisRUCompat K.Mk 1
      ((k16SModuleSheaf K.Mk).obj (towerCq (k16S K.Mk) (ellE ℓ (fam.h x)) m)))
    (hβθ : ∀ m, KatoRUBetaThetaAgree K.Mk (concA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) m))
    (he : NativeExpStarIdentification P hMk)
    (hP : KatoNorm812c P.Z) {e : ℕ} (hK5 : K5Shape K.W.N (familyF fam) e P.Z.c P.Z.ds)
    (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0) (h2R : ∀ w : C.HR1, (2 : ℤ_[2]) • w = 0) :
    ellKatoConstituentOfCmpV2c P hMk hE hB hRUC hβθ he hP hK5 FE hFE h2R =
      ellKatoConstituentOfCmpV2 P hMk hE hB (hTr_of_native P hMk hE hB hRUC hβθ he) hP hK5 FE hFE h2R :=
  rfl

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
