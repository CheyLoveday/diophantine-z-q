import ZInQKernel.Contrib.OneProof.RC.Even.AppELocH2LambdaPoly
import ZInQKernel.Contrib.OneProof.RC.Even.AppELocalQuadType

/-!
# Appendix E, cone clause 2: comparing local limits of twists with the same type at 2

For two characters `χ, χ'` that agree on the decomposition group `G₂` (through `katoLCIota`), and
any levels `M, M'`. All PROVED; no cited row is used in this file.
* `katoIkTransfer`, `katoIkTransfer_comp`, `katoIkTransfer_translate`, `katoIkTransfer_trans` — the
  level coefficients `I_k = Res_{G₂} Coind_{Γ_k}(A_k)` for `χ` and `χ'` are identified by the
  identity on points, compatibly with translations and transitions;
* `contH2Map_comp_apply`, `contH2Map_id_apply` — functoriality of `H²`;
* `katoLevelTransfer` (with `_injective`, `_cycGamma`, `_trans`, `_aeval`) — injective levelwise
  maps of the terms of the local limits, commuting with `γ`, the transitions and every polynomial
  in `T = γ − 1` over `ℤ_[2]`;
* `katoLocLim_kill_transfer`, `katoLocLim_kill_transfer_iwasawa` — any `2^N R(T)` killing the local
  limit for `(M', χ')` kills the local limit for `(M, χ)`;
* `familyChar_katoLCIota_eq`, `katoLocLim_kill_transfer_of_locQuadType` — two members of binary
  families whose integers have the same local quadratic type at `2` have characters agreeing on
  `G₂`, so killing transfers between their local limits.

P2 consumes the cited row NSWDualQ2 only; it does not use hSixW's LocalDualityH2 / invv at v = 2,
and asserts no compatibility between NSWDualQ2's isomorphism and the inv ∘ cup pairing.
-/

namespace ZInQ.Manuscript.RC.Even.LocDual

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.KatoGaloisCoinduction
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Manuscript.RC.IwasawaLimit

section Coefficients

attribute [local instance] katoGLTop katoGLDiscrete

variable (E : WeierstrassCurve ℚ) (χ χ' : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (Gal(Qb/ℚ)))) (hχ' : IsOpen (χ'.ker : Set (Gal(Qb/ℚ))))

/-- The identity on points, between the twists by `χ` and by `χ'` (definition). -/
noncomputable def twistTransfer (n : ℕ) : ellTorsionTwist E Qb n χ →+ ellTorsionTwist E Qb n χ' :=
  (ellTorsionTwistEquiv E Qb n χ').toAddMonoidHom.comp
    (ellTorsionTwistEquiv E Qb n χ).symm.toAddMonoidHom

theorem twistTransfer_pt (n : ℕ) (P : ellTorsionTwist E Qb n χ) :
    (twistTransfer E χ χ' n P).pt = P.pt := rfl

/-- **The identity on points is `G₂`-equivariant when `χ, χ'` agree on `G₂`** (PROVED). -/
theorem twistTransfer_smul
    (hloc : ∀ g : Gal(katoLCOmega2/ℚ_[2]), χ (katoLCIota g) = χ' (katoLCIota g)) (n : ℕ)
    (g : Gal(katoLCOmega2/ℚ_[2])) (P : ellTorsionTwist E Qb n χ) :
    twistTransfer E χ χ' n ((katoLCIota g : Gal(Qb/ℚ)) • P) =
      (katoLCIota g : Gal(Qb/ℚ)) • twistTransfer E χ χ' n P := by
  apply ellTorsionTwist.ext
  rw [twistTransfer_pt, coe_smul_ellTorsionTwist, coe_smul_ellTorsionTwist, twistTransfer_pt, hloc]

/-- Post-composition with `twistTransfer` on `Γ_k → A_k` (definition). -/
noncomputable def twistCoindTransfer (k : ℕ) :
    (CycGroup k → ellTorsionTwist E Qb k χ) →+ (CycGroup k → ellTorsionTwist E Qb k χ') :=
  AddMonoidHom.compLeft (twistTransfer E χ χ' k) (CycGroup k)

theorem twistCoindTransfer_apply (k : ℕ) (f : CycGroup k → ellTorsionTwist E Qb k χ) (x : CycGroup k) :
    twistCoindTransfer E χ χ' k f x = twistTransfer E χ χ' k (f x) := rfl

/-- **The identity on points, as a morphism `I_k(χ) ⟶ I_k(χ')` of discrete `G₂`-modules**
(definition; equivariance PROVED from `twistTransfer_smul` and the coinduced action). -/
noncomputable def katoIkTransfer
    (hloc : ∀ g : Gal(katoLCOmega2/ℚ_[2]), χ (katoLCIota g) = χ' (katoLCIota g)) (k : ℕ) :
    katoIk E χ hχ k ⟶ katoIk E χ' hχ' k :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (twistCoindTransfer E χ χ' k)
      comm := fun g => by
        ext f
        funext x
        change twistTransfer E χ χ' k (AddCommGrpCat.Hom.hom
            ((galCoindTensorObj (katoGLq k) (concA E χ hχ k).obj).ρ (katoLCIota g)).asHom f x) =
          AddCommGrpCat.Hom.hom
            ((galCoindTensorObj (katoGLq k) (concA E χ' hχ' k).obj).ρ (katoLCIota g)).asHom
            (twistCoindTransfer E χ χ' k f) x
        have h1 := galCoindTensorObj_rho_apply (katoGLq k) (concA E χ hχ k).obj (katoLCIota g) f x
        have h2 := galCoindTensorObj_rho_apply (katoGLq k) (concA E χ' hχ' k).obj (katoLCIota g)
          (twistCoindTransfer E χ χ' k f) x
        refine (congrArg (twistTransfer E χ χ' k) h1).trans (Eq.trans ?_ h2.symm)
        exact twistTransfer_smul E χ χ' hloc k g _ }

/-- **The transfer back is a left inverse** (PROVED). -/
theorem katoIkTransfer_comp
    (hloc : ∀ g : Gal(katoLCOmega2/ℚ_[2]), χ (katoLCIota g) = χ' (katoLCIota g)) (k : ℕ) :
    katoIkTransfer E χ χ' hχ hχ' hloc k ≫
        katoIkTransfer E χ' χ hχ' hχ (fun g => (hloc g).symm) k = 𝟙 _ := by
  ext f
  funext x
  rfl

/-- **The transfer commutes with the translations** (PROVED). -/
theorem katoIkTransfer_translate
    (hloc : ∀ g : Gal(katoLCOmega2/ℚ_[2]), χ (katoLCIota g) = χ' (katoLCIota g)) (k : ℕ)
    (γ : CycGroup k) :
    katoIkTranslate E χ hχ k γ ≫ katoIkTransfer E χ χ' hχ hχ' hloc k =
      katoIkTransfer E χ χ' hχ hχ' hloc k ≫ katoIkTranslate E χ' hχ' k γ := by
  ext f
  funext x
  have h1 := galCoindTensorTranslate_app_apply (katoGLq k) (katoGLq_continuous k) γ
    (concA E χ hχ k) f
  have h2 := galCoindTensorTranslate_app_apply (katoGLq k) (katoGLq_continuous k) γ
    (concA E χ' hχ' k) (twistCoindTransfer E χ χ' k f)
  change twistCoindTransfer E χ χ' k (AddCommGrpCat.Hom.hom
      ((galCoindTensorTranslate (katoGLq k) (katoGLq_continuous k) γ).app (concA E χ hχ k)).hom.hom f) x =
    AddCommGrpCat.Hom.hom
      ((galCoindTensorTranslate (katoGLq k) (katoGLq_continuous k) γ).app (concA E χ' hχ' k)).hom.hom
      (twistCoindTransfer E χ χ' k f) x
  exact (congrArg (fun F => twistCoindTransfer E χ χ' k F x) h1).trans (congrFun h2 x).symm

/-- **The transfer commutes with the transitions** (PROVED: `katoGLTrans_apply` is a fibre sum of
the coefficient transitions, which are `P ↦ 2 P` on points for every twist). -/
theorem katoIkTransfer_trans
    (hloc : ∀ g : Gal(katoLCOmega2/ℚ_[2]), χ (katoLCIota g) = χ' (katoLCIota g)) (k : ℕ) :
    katoLCResDecomp.map (katoGLTrans (concA E χ hχ) (concτA E χ hχ) k) ≫
        katoIkTransfer E χ χ' hχ hχ' hloc k =
      katoIkTransfer E χ χ' hχ hχ' hloc (k + 1) ≫
        katoLCResDecomp.map (katoGLTrans (concA E χ' hχ') (concτA E χ' hχ') k) := by
  ext f
  funext y
  have h1 := katoGLTrans_apply (concA E χ hχ) (concτA E χ hχ) k f y
  have h2 := katoGLTrans_apply (concA E χ' hχ') (concτA E χ' hχ') k
    (twistCoindTransfer E χ χ' (k + 1) f) y
  change twistTransfer E χ χ' k (AddCommGrpCat.Hom.hom
      (katoGLTrans (concA E χ hχ) (concτA E χ hχ) k).hom.hom f y) =
    AddCommGrpCat.Hom.hom (katoGLTrans (concA E χ' hχ') (concτA E χ' hχ') k).hom.hom
      (twistCoindTransfer E χ χ' (k + 1) f) y
  refine (congrArg (twistTransfer E χ χ' k) h1).trans (Eq.trans ?_ h2.symm)
  refine (AddMonoidHom.map_finsum (twistTransfer E χ χ' k) (Set.toFinite _)).trans
    (finsum_congr (fun x => ?_))
  refine (apply_ite (twistTransfer E χ χ' k) _ _ _).trans ?_
  exact if_congr Iff.rfl (ellTorsionTwist.ext rfl) (map_zero _)

end Coefficients

section Functoriality

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `H²` is functorial: composition (PROVED: `ContinuousCohomology.map_comp`). -/
theorem contH2Map_comp_apply {A B C : DiscMod G} (f : A ⟶ B) (g : B ⟶ C) (x : contH2 G A) :
    contH2Map G (f ≫ g) x = contH2Map G g (contH2Map G f x) := by
  have hφ : ContinuousMonoidHom.id G = (ContinuousMonoidHom.id G).comp (ContinuousMonoidHom.id G) :=
    ContinuousMonoidHom.ext (fun _ => rfl)
  have e1 := TauCeti.ContinuousCohomology.map_congr_of_hom_apply hφ ((discModToTopRep G).map (f ≫ g))
    ((TopRep.resFunctor (ContinuousMonoidHom.id G : G →* G)).map ((discModToTopRep G).map f) ≫
      (discModToTopRep G).map g) (fun _ => rfl) 2
  have e2 := ContinuousCohomology.map_comp (X := (discModToTopRep G).obj A)
    (Y := (discModToTopRep G).obj B) (Z := (discModToTopRep G).obj C)
    (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G)
    ((discModToTopRep G).map f) ((discModToTopRep G).map g) 2
  exact ConcreteCategory.congr_hom (e1.trans e2) x

/-- `H²` is functorial: identities (PROVED: `ContinuousCohomology.map_id`). -/
theorem contH2Map_id_apply {A : DiscMod G} (x : contH2 G A) : contH2Map G (𝟙 A) x = x := by
  have e1 := TauCeti.ContinuousCohomology.map_congr_of_hom_apply (X := (discModToTopRep G).obj A)
    (Y := (discModToTopRep G).obj A) (φ := ContinuousMonoidHom.id G) (ψ := ContinuousMonoidHom.id G)
    rfl ((discModToTopRep G).map (𝟙 A)) (𝟙 ((discModToTopRep G).obj A)) (fun _ => rfl) 2
  have e2 := ContinuousCohomology.map_id ((discModToTopRep G).obj A) 2
  exact ConcreteCategory.congr_hom (e1.trans e2) x

end Functoriality

section GenericTransfer

/-- **Additive maps commuting with `γ` and with `ℤ_[2]` commute with every polynomial in
`T = γ − 1`** (PROVED: induction on the polynomial). -/
theorem aeval_smul_transfer {A B : Type} [AddCommGroup A] [Module cycIwasawaRing A]
    [AddCommGroup B] [Module cycIwasawaRing B] (g : A →+ B)
    (hγ : ∀ t, g (cycGamma • t) = cycGamma • g t)
    (hC : ∀ (a : ℤ_[2]) (t : A), g (algebraMap ℤ_[2] cycIwasawaRing a • t) =
      algebraMap ℤ_[2] cycIwasawaRing a • g t) (Q : Polynomial ℤ_[2]) (t : A) :
    g (Polynomial.aeval (cycGamma - 1) Q • t) = Polynomial.aeval (cycGamma - 1) Q • g t := by
  revert t
  refine Polynomial.induction_on Q (fun a t => ?_) (fun p q hp hq t => ?_) (fun n a h t => ?_)
  · rw [Polynomial.aeval_C]
    exact hC a t
  · rw [map_add, add_smul, add_smul, map_add, hp, hq]
  · have hrw : Polynomial.aeval (cycGamma - 1) (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        Polynomial.aeval (cycGamma - 1) (Polynomial.C a * Polynomial.X ^ n) * (cycGamma - 1) := by
      rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    rw [hrw, mul_smul, mul_smul, h, sub_smul, sub_smul, one_smul, one_smul, map_sub, hγ]


end GenericTransfer

section Levels

attribute [local instance] katoGLTop katoGLDiscrete

variable (M M' : ℕ) [NeZero M] [NeZero M'] (E : WeierstrassCurve ℚ)
  (χ χ' : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set (Gal(Qb/ℚ)))) (hχ' : IsOpen (χ'.ker : Set (Gal(Qb/ℚ))))
  (hloc : ∀ g : Gal(katoLCOmega2/ℚ_[2]), χ (katoLCIota g) = χ' (katoLCIota g))

/-- `H²(G₂, ·)` of the transfer and of the transfer back compose to the identity (PROVED). -/
theorem locH2Map_katoIkTransfer_comp (k : ℕ) (z : locH2 (katoIk E χ hχ k)) :
    locH2Map (katoIkTransfer E χ' χ hχ' hχ (fun g => (hloc g).symm) k)
      (locH2Map (katoIkTransfer E χ χ' hχ hχ' hloc k) z) = z :=
  (contH2Map_comp_apply _ _ _ z).symm.trans
    ((congrArg (fun F => contH2Map _ F z) (katoIkTransfer_comp E χ χ' hχ hχ' hloc k)).trans
      (contH2Map_id_apply _ z))

/-- The comparison `Term_k ≃+ H²(G₂, I_k)` on the `Λ`-level spelling (definition). -/
noncomputable def katoLamCont (M : ℕ) [NeZero M] (χ : Gal(Qb/ℚ) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (Gal(Qb/ℚ)))) (k : ℕ) :
    katoLamTerm M E χ hχ k ≃+ locH2 (katoIk E χ hχ k) :=
  katoLocTermCont M E χ hχ k

theorem katoLamCont_apply (M : ℕ) [NeZero M] (χ : Gal(Qb/ℚ) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (Gal(Qb/ℚ)))) (k : ℕ) (t : katoLamTerm M E χ hχ k) :
    katoLamCont E M χ hχ k t = katoLocTermCont M E χ hχ k t := rfl

/-- **The levelwise transfer of the terms of the local limits** (definition:
`cont'⁻¹ ∘ H²(transfer) ∘ cont`). -/
noncomputable def katoLevelTransfer (k : ℕ) :
    katoLamTerm M E χ hχ k →+ katoLamTerm M' E χ' hχ' k where
  toFun t := (katoLamCont E M' χ' hχ' k).symm
    (locH2Map (katoIkTransfer E χ χ' hχ hχ' hloc k) (katoLamCont E M χ hχ k t))
  map_zero' := by simp only [map_zero]
  map_add' a b := by simp only [map_add]

theorem katoLevelTransfer_apply (k : ℕ) (t : katoLamTerm M E χ hχ k) :
    katoLevelTransfer M M' E χ χ' hχ hχ' hloc k t = (katoLamCont E M' χ' hχ' k).symm
      (locH2Map (katoIkTransfer E χ χ' hχ hχ' hloc k) (katoLamCont E M χ hχ k t)) := rfl

theorem katoLamCont_levelTransfer (k : ℕ) (t : katoLamTerm M E χ hχ k) :
    katoLamCont E M' χ' hχ' k (katoLevelTransfer M M' E χ χ' hχ hχ' hloc k t) =
      locH2Map (katoIkTransfer E χ χ' hχ hχ' hloc k) (katoLamCont E M χ hχ k t) :=
  (congrArg (katoLamCont E M' χ' hχ' k) (katoLevelTransfer_apply M M' E χ χ' hχ hχ' hloc k t)).trans
    ((katoLamCont E M' χ' hχ' k).apply_symm_apply _)

theorem katoLocTermCont_levelTransfer (k : ℕ) (t : katoLamTerm M E χ hχ k) :
    katoLocTermCont M' E χ' hχ' k (katoLevelTransfer M M' E χ χ' hχ hχ' hloc k t) =
      locH2Map (katoIkTransfer E χ χ' hχ hχ' hloc k) (katoLocTermCont M E χ hχ k t) :=
  ((katoLamCont_apply E M' χ' hχ' k _).symm.trans
    (katoLamCont_levelTransfer M M' E χ χ' hχ hχ' hloc k t)).trans
    (congrArg _ (katoLamCont_apply E M χ hχ k t))

/-- **The levelwise transfer is injective** (PROVED: the transfer back is a left inverse on `H²`). -/
theorem katoLevelTransfer_injective (k : ℕ) :
    Function.Injective (katoLevelTransfer M M' E χ χ' hχ hχ' hloc k) := by
  intro t t' h
  have h1 := ((katoLamCont_levelTransfer M M' E χ χ' hχ hχ' hloc k t).symm.trans
    (congrArg (katoLamCont E M' χ' hχ' k) h)).trans
    (katoLamCont_levelTransfer M M' E χ χ' hχ hχ' hloc k t')
  have h2 := ((locH2Map_katoIkTransfer_comp E χ χ' hχ hχ' hloc k _).symm.trans
    (congrArg (locH2Map (katoIkTransfer E χ' χ hχ' hχ (fun g => (hloc g).symm) k)) h1)).trans
    (locH2Map_katoIkTransfer_comp E χ χ' hχ hχ' hloc k _)
  exact (katoLamCont E M χ hχ k).injective h2

/-- **The levelwise transfer commutes with the generator `γ`** (PROVED: `γ` acts by the sheaf map of
a translation, which corresponds to the translation of `I_k`, and the transfer commutes with
translations). -/
theorem katoLevelTransfer_cycGamma (k : ℕ) (t : katoLamTerm M E χ hχ k) :
    katoLevelTransfer M M' E χ χ' hχ hχ' hloc k (cycGamma • t) =
      cycGamma • katoLevelTransfer M M' E χ χ' hχ hχ' hloc k t := by
  apply (katoLocTermCont M' E χ' hχ' k).injective
  have hγ := katoLamTerm_cycGamma_smul M E χ hχ k t
  have hγ' := katoLamTerm_cycGamma_smul M' E χ' hχ' k (katoLevelTransfer M M' E χ χ' hχ hχ' hloc k t)
  have ha := katoLocTermCont_act M E χ hχ k (cycGenerator k)⁻¹ t
  have ha' := katoLocTermCont_act M' E χ' hχ' k (cycGenerator k)⁻¹
    (katoLevelTransfer M M' E χ χ' hχ hχ' hloc k t)
  calc katoLocTermCont M' E χ' hχ' k (katoLevelTransfer M M' E χ χ' hχ hχ' hloc k (cycGamma • t))
      = locH2Map (katoIkTransfer E χ χ' hχ hχ' hloc k) (katoLocTermCont M E χ hχ k (cycGamma • t)) :=
        katoLocTermCont_levelTransfer M M' E χ χ' hχ hχ' hloc k _
    _ = locH2Map (katoIkTransfer E χ χ' hχ hχ' hloc k)
          (locH2Map (katoIkTranslate E χ hχ k (cycGenerator k)⁻¹) (katoLocTermCont M E χ hχ k t)) :=
        congrArg _ ((congrArg (katoLocTermCont M E χ hχ k) hγ).trans ha)
    _ = locH2Map (katoIkTranslate E χ' hχ' k (cycGenerator k)⁻¹)
          (locH2Map (katoIkTransfer E χ χ' hχ hχ' hloc k) (katoLocTermCont M E χ hχ k t)) :=
        (contH2Map_comp_apply _ _ _ _).symm.trans
          ((congrArg (fun F => contH2Map _ F (katoLocTermCont M E χ hχ k t))
            (katoIkTransfer_translate E χ χ' hχ hχ' hloc k (cycGenerator k)⁻¹)).trans
            (contH2Map_comp_apply _ _ _ _))
    _ = locH2Map (katoIkTranslate E χ' hχ' k (cycGenerator k)⁻¹)
          (katoLocTermCont M' E χ' hχ' k (katoLevelTransfer M M' E χ χ' hχ hχ' hloc k t)) :=
        congrArg _ (katoLocTermCont_levelTransfer M M' E χ χ' hχ hχ' hloc k t).symm
    _ = katoLocTermCont M' E χ' hχ' k
          (cycGamma • katoLevelTransfer M M' E χ χ' hχ hχ' hloc k t) :=
        ha'.symm.trans (congrArg (katoLocTermCont M' E χ' hχ' k) hγ'.symm)

/-- **The levelwise transfer commutes with the transitions** (PROVED: `katoLocTermCont_trans` on
both sides and `katoIkTransfer_trans`). -/
theorem katoLevelTransfer_trans (n : ℕ) (t : katoLamTerm M E χ hχ (n + 1)) :
    katoLevelTransfer M M' E χ χ' hχ hχ' hloc n (katoLamTrans M E χ hχ n t) =
      katoLamTrans M' E χ' hχ' n (katoLevelTransfer M M' E χ χ' hχ hχ' hloc (n + 1) t) := by
  apply (katoLocTermCont M' E χ' hχ' n).injective
  have e : katoLamTrans M E χ hχ n t = AddCommGrpCat.Hom.hom ((katoGPLocTerm M ((2 : ℕ) : ℤ)).map
      ((katoDCSheaf M).map (katoGLTrans (concA E χ hχ) (concτA E χ hχ) n))) t :=
    lamTrans_apply _ (katoGL_hc M E χ hχ) n t
  have e' : katoLamTrans M' E χ' hχ' n (katoLevelTransfer M M' E χ χ' hχ hχ' hloc (n + 1) t) =
      AddCommGrpCat.Hom.hom ((katoGPLocTerm M' ((2 : ℕ) : ℤ)).map
        ((katoDCSheaf M').map (katoGLTrans (concA E χ' hχ') (concτA E χ' hχ') n)))
        (katoLevelTransfer M M' E χ χ' hχ hχ' hloc (n + 1) t) :=
    lamTrans_apply _ (katoGL_hc M' E χ' hχ') n _
  have ht := katoLocTermCont_trans M E χ hχ n t
  have ht' := katoLocTermCont_trans M' E χ' hχ' n (katoLevelTransfer M M' E χ χ' hχ hχ' hloc (n + 1) t)
  calc katoLocTermCont M' E χ' hχ' n
        (katoLevelTransfer M M' E χ χ' hχ hχ' hloc n (katoLamTrans M E χ hχ n t))
      = locH2Map (katoIkTransfer E χ χ' hχ hχ' hloc n)
          (katoLocTermCont M E χ hχ n (katoLamTrans M E χ hχ n t)) :=
        katoLocTermCont_levelTransfer M M' E χ χ' hχ hχ' hloc n _
    _ = locH2Map (katoIkTransfer E χ χ' hχ hχ' hloc n)
          (locH2Map (katoLCResDecomp.map (katoGLTrans (concA E χ hχ) (concτA E χ hχ) n))
            (katoLocTermCont M E χ hχ (n + 1) t)) :=
        congrArg _ ((congrArg (katoLocTermCont M E χ hχ n) e).trans ht)
    _ = locH2Map (katoLCResDecomp.map (katoGLTrans (concA E χ' hχ') (concτA E χ' hχ') n))
          (locH2Map (katoIkTransfer E χ χ' hχ hχ' hloc (n + 1)) (katoLocTermCont M E χ hχ (n + 1) t)) :=
        (contH2Map_comp_apply _ _ _ _).symm.trans
          ((congrArg (fun F => contH2Map _ F (katoLocTermCont M E χ hχ (n + 1) t))
            (katoIkTransfer_trans E χ χ' hχ hχ' hloc n)).trans (contH2Map_comp_apply _ _ _ _))
    _ = locH2Map (katoLCResDecomp.map (katoGLTrans (concA E χ' hχ') (concτA E χ' hχ') n))
          (katoLocTermCont M' E χ' hχ' (n + 1) (katoLevelTransfer M M' E χ χ' hχ hχ' hloc (n + 1) t)) :=
        congrArg _ (katoLocTermCont_levelTransfer M M' E χ χ' hχ hχ' hloc (n + 1) t).symm
    _ = katoLocTermCont M' E χ' hχ' n
          (katoLamTrans M' E χ' hχ' n (katoLevelTransfer M M' E χ χ' hχ hχ' hloc (n + 1) t)) :=
        ht'.symm.trans (congrArg (katoLocTermCont M' E χ' hχ' n) e'.symm)

/-- **The levelwise transfer commutes with every polynomial in `T = γ − 1` over `ℤ_[2]`** (PROVED:
constants act through `ZMod 2^k`; `aeval_smul_transfer`). -/
theorem katoLevelTransfer_aeval (k : ℕ) (Q : Polynomial ℤ_[2]) (t : katoLamTerm M E χ hχ k) :
    katoLevelTransfer M M' E χ χ' hχ hχ' hloc k (Polynomial.aeval (cycGamma - 1) Q • t) =
      Polynomial.aeval (cycGamma - 1) Q • katoLevelTransfer M M' E χ χ' hχ hχ' hloc k t :=
  aeval_smul_transfer (katoLevelTransfer M M' E χ χ' hχ hχ' hloc k)
    (katoLevelTransfer_cycGamma M M' E χ χ' hχ hχ' hloc k)
    (fun a t => (congrArg (katoLevelTransfer M M' E χ χ' hχ hχ' hloc k)
      (katoLamTerm_algebraMap_smul M E χ hχ k a t)).trans
      ((map_nsmul (katoLevelTransfer M M' E χ χ' hχ hχ' hloc k) _ t).trans
        (katoLamTerm_algebraMap_smul M' E χ' hχ' k a _).symm)) Q t

include hloc in
/-- **Killing transfers along the comparison** (PROVED): if a polynomial in `T` kills the local
limit for `(M', χ')`, it kills the local limit for `(M, χ)`. -/
theorem katoLocLim_kill_transfer (Q : Polynomial ℤ_[2])
    (hkill : ∀ m : katoGPLocLimTarget M' E χ' hχ' 2, Polynomial.aeval (cycGamma - 1) Q • m = 0) :
    ∀ m : katoGPLocLimTarget M E χ hχ 2, Polynomial.aeval (cycGamma - 1) Q • m = 0 := by
  intro m
  have hm := (mem_katoLocLim_iff M E χ hχ m.1).1 m.2
  let m' : katoGPLocLimTarget M' E χ' hχ' 2 :=
    ⟨fun k => katoLevelTransfer M M' E χ χ' hχ hχ' hloc k (m.1 k),
      (mem_katoLocLim_iff M' E χ' hχ' _).2 (fun n =>
        (katoLevelTransfer_trans M M' E χ χ' hχ hχ' hloc n (m.1 (n + 1))).symm.trans
          (congrArg (katoLevelTransfer M M' E χ χ' hχ hχ' hloc n) (hm n)))⟩
  have h0 := hkill m'
  apply Subtype.ext
  funext k
  have hk : Polynomial.aeval (cycGamma - 1) Q • katoLevelTransfer M M' E χ χ' hχ hχ' hloc k (m.1 k) = 0 :=
    congrArg (fun z : katoGPLocLimTarget M' E χ' hχ' 2 => z.1 k) h0
  have h1a := katoLevelTransfer_aeval M M' E χ χ' hχ hχ' hloc k Q (m.1 k)
  have h1b := h1a.trans hk
  have hz : katoLevelTransfer M M' E χ χ' hχ hχ' hloc k 0 = 0 := by simp only [map_zero]
  have h3 := h1b.trans hz.symm
  have h2 := katoLevelTransfer_injective M M' E χ χ' hχ hχ' hloc k h3
  exact h2

include hloc in
/-- **Killing by `2^N R(T)` transfers along the comparison** (PROVED). -/
theorem katoLocLim_kill_transfer_iwasawa (R : Polynomial ℤ_[2]) (N : ℕ)
    (hkill : ∀ m : katoGPLocLimTarget M' E χ' hχ' 2, (ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv
      ((2 : PowerSeries ℤ_[2]) ^ N * (R : PowerSeries ℤ_[2]))) • m = 0) :
    ∀ m : katoGPLocLimTarget M E χ hχ 2, (ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv
      ((2 : PowerSeries ℤ_[2]) ^ N * (R : PowerSeries ℤ_[2]))) • m = 0 := by
  have h2 : ((Polynomial.C ((2 : ℤ_[2]) ^ N) * R : Polynomial ℤ_[2]) : PowerSeries ℤ_[2]) =
      (2 : PowerSeries ℤ_[2]) ^ N * (R : PowerSeries ℤ_[2]) := by
    rw [Polynomial.coe_mul, Polynomial.coe_C, map_pow, map_ofNat]
  have hr : ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv
      ((2 : PowerSeries ℤ_[2]) ^ N * (R : PowerSeries ℤ_[2])) =
      Polynomial.aeval (cycGamma - 1) (Polynomial.C ((2 : ℤ_[2]) ^ N) * R) := by
    rw [← h2, iwasawaAlgEquiv_coe_polynomial]
  rw [hr] at hkill ⊢
  exact katoLocLim_kill_transfer M M' E χ χ' hχ hχ' hloc _ hkill

end Levels

section LocalType

open ZInQ.Manuscript.RC.Even.LocQuad

/-- A member of a binary family is a nonzero integer (PROVED: it is odd). -/
theorem binaryFamily_h_ne_zero {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    fam.h x ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := fam.odd x
  omega

/-- **Members of binary families with the same local quadratic type at `2` have characters
agreeing on `G₂`** (PROVED: `quadChar_loc_eq_of_isSquare` along `katoLEEmb`, with
`katoLEEmb_katoLCIota`). -/
theorem familyChar_katoLCIota_eq {N N' : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (fam' : BinaryFamily N') (x' : Fin fam'.b → ZMod 2)
    (h : locQuadType 2 (fam.h x) (binaryFamily_h_ne_zero fam x) =
      locQuadType 2 (fam'.h x') (binaryFamily_h_ne_zero fam' x'))
    (g : Gal(katoLCOmega2/ℚ_[2])) :
    familyChar Qb fam x (katoLCIota g) = familyChar Qb fam' x' (katoLCIota g) := by
  have hsq := (locQuadType_eq_iff 2 _ _).1 h
  have hsq' : IsSquare ((((fam.h x : ℚ) : ℚ_[2])) * (((fam'.h x' : ℚ) : ℚ_[2]))) := by
    rw [Rat.cast_intCast, Rat.cast_intCast]
    exact hsq
  exact quadChar_loc_eq_of_isSquare (p := 2) (Qbar := Qb) (L := katoLCOmega2)
    katoLEEmb.toRingHom g (katoLCIota g) (fun y => katoLEEmb_katoLCIota g y)
    (fun r => (katoLEEmb.commutes r).trans ((eq_ratCast _ r).trans (map_ratCast _ r).symm))
    (familySqrt_sq Qb fam x) (familySqrt_sq Qb fam' x') (familySqrt_ne_zero Qb fam x)
    (familySqrt_ne_zero Qb fam' x') hsq'

end LocalType

section Families

attribute [local instance] katoGLTop katoGLDiscrete katoK16EllM_neZero

open ZInQ.Manuscript.RC.Even.LocQuad ZInQ.Contrib.CloudB3RC53

/-- **(E1) Killing by `2^N R(T)` transfers between members of binary families with the same local
quadratic type at `2`** (PROVED: `familyChar_katoLCIota_eq` and
`katoLocLim_kill_transfer_iwasawa`). -/
theorem katoLocLim_kill_transfer_of_locQuadType (ℓ : ℕ) [NeZero ℓ] {N N' : ℕ}
    (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (fam' : BinaryFamily N') (x' : Fin fam'.b → ZMod 2)
    (hχ : IsOpen ((familyChar Qb fam x).ker : Set (Gal(Qb/ℚ))))
    (hχ' : IsOpen ((familyChar Qb fam' x').ker : Set (Gal(Qb/ℚ))))
    (h : locQuadType 2 (fam.h x) (binaryFamily_h_ne_zero fam x) =
      locQuadType 2 (fam'.h x') (binaryFamily_h_ne_zero fam' x'))
    (R : Polynomial ℤ_[2]) (N₀ : ℕ)
    (hkill : ∀ m : katoGPLocLimTarget (ellFamilyM ℓ fam') (Ecurve ℓ) (familyChar Qb fam' x') hχ' 2,
      (ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv
        ((2 : PowerSeries ℤ_[2]) ^ N₀ * (R : PowerSeries ℤ_[2]))) • m = 0) :
    ∀ m : katoGPLocLimTarget (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) hχ 2,
      (ZInQ.Manuscript.RC.K16Shapiro.iwasawaAlgEquiv
        ((2 : PowerSeries ℤ_[2]) ^ N₀ * (R : PowerSeries ℤ_[2]))) • m = 0 :=
  katoLocLim_kill_transfer_iwasawa (ellFamilyM ℓ fam) (ellFamilyM ℓ fam') (Ecurve ℓ) _ _ hχ hχ'
    (familyChar_katoLCIota_eq fam x fam' x' h) R N₀ hkill

end Families

end ZInQ.Manuscript.RC.Even.LocDual
