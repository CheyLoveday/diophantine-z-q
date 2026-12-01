import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlPartC
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalCont

/-!
# App E control step: the six-term layers of the native class as Kato's discrete classes (S1)

For the local comparison at `2`, this file identifies the six-term image of a Kato local class at layer `n`
with the `Ext¹` class over `G₂ = Gal(ℚ̄₂/ℚ₂)` of that local class, pushed along one explicit coefficient map.
Everything is in Mathlib's `Ext` at the level type of `sysΩ2` (`Ext¹(ℤ, torsMod (E^h) n)` over `Gp 2`); no `ext1Equiv`
is applied, and there is no extra scalar (the index `2^idx` sits inside Kato's `Φ = katoPhiLat … katoLatIdx`).

* `inflEqIso` (a definition), `inflTransport_eq_comp`, `inflEqIso_naturality`, `inflEqIso_hom_apply`: the
  transport of an inflated `Ext` along `π₁ = π₂` is composition with the identification of the two inflations.
* `galoisExtEquiv_comp_mk₀`, `galoisExt_inflTransport_comp`, `ext_comp_mk₀_comp_mk₀`, `comp_paste4` (PROVED).
* `natCoeffLocal n : Res(concA E_ℓ χ n) ⟶ torsMod (E^h) n` (a definition): the coefficient transport
  `coeffInflIsoInfl` restricted to `G₂`, the inflation isomorphism `etaleGaloisLocInflIso`, the transport along
  `etaleGaloisLocPi = locMap` and the torsion comparison `torsCompare` (`E^h[2ⁿ](K_S) → E^h[2ⁿ](ℚ̄₂)`); all along the
  single embedding `qbarEmb (Ωp 2) : ℚ̄ → ℚ̄₂` of the étale–Galois comparison.
* `natCoeffLocalIso` (a definition) with `natCoeffLocalIso_hom`, `isIso_natCoeffLocal`; `natCoeffLocal_trans`
  (Kato's twisted tower against `torsU`); **`natCoeffLocal_apply`**: on points, the scaling `(x, y) ↦ (s²x, s³y)` in
  `ℚ̄`, then `Point.map (qbarEmb (Ωp 2))` (all PROVED).
* **`compareLevel_natLevel`** (PROVED): for a local class `ν` of `Res(concA … n)` (étale form, `katoKLHq 1`),
  `compareLevel n (natLevel n ν) = galoisExtEquiv ((katoKLHqExtEquiv 1 _ ν).comp (mk₀ (natCoeffLocal n)))`;
  `natCoeffLocalOf`, `compareLevel_natLevelOf`, `natCoeffLocalOf_apply`: the same at `S = prime(2M)` (along `hS`).
* At a constituent (`√h = ctrlCharEmb (4|h|) P.s`, the shared level `K.Mk`): `ctrlCoeffLocal` (a definition),
  `ctrlCoeffLocal_apply`, **`compareLocal_nativeSix`** (PROVED: the `n`-th level of `compareLocal Ξ` for `Ξ` with
  layers `nativeSix P hMk (ctrlψ₄ P) _` is the class of `nativeLayer P _ _ n` pushed along `ctrlCoeffLocal n`), and
  `ctrlPhiCoeff` (a definition: the coefficient morphism of `katoChiPartLvl0`) with
  **`compareLocal_nativeSix_induced`** (PROVED: the class of Kato's induced layer `w_n = katoLvl0Layer … (P.Z.z d) n`
  pushed along `C_n = Φ_n ≫ Res(katoDyE n) ≫ ctrlCoeffLocal n`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  etaleGaloisE2_additive

section Transport

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]
  {H : Type} [Group H] [TopologicalSpace H]

/-- The identification of the inflations along `π₁ = π₂` (a definition). -/
def inflEqIso {π₁ π₂ : Gal(Ω/K) →* H} (c₁ : Continuous π₁) (c₂ : Continuous π₂) (hπ : π₁ = π₂)
    (N : DiscreteModCat H) : (inflation π₁ c₁).obj N ≅ (inflation π₂ c₂).obj N := by
  subst hπ
  exact Iso.refl _

/-- **The transport of an inflated `Ext` is composition with `inflEqIso`** (PROVED). -/
theorem inflTransport_eq_comp {π₁ π₂ : Gal(Ω/K) →* H} (c₁ : Continuous π₁) (c₂ : Continuous π₂)
    (hπ : π₁ = π₂) (N : DiscreteModCat H) (q : ℕ)
    (y : Ext (trivialZ Gal(Ω/K)) ((inflation π₁ c₁).obj N) q) :
    inflTransport c₁ c₂ hπ N q y = y.comp (Ext.mk₀ (inflEqIso c₁ c₂ hπ N).hom) (add_zero q) := by
  subst hπ
  exact (Ext.comp_mk₀_id y).symm

omit [IsSepClosed Ω] [Algebra.IsSeparable K Ω] in
/-- **`inflEqIso` is natural** (PROVED). -/
theorem inflEqIso_naturality {π₁ π₂ : Gal(Ω/K) →* H} (c₁ : Continuous π₁) (c₂ : Continuous π₂)
    (hπ : π₁ = π₂) {N N' : DiscreteModCat H} (f : N ⟶ N') :
    (inflation π₁ c₁).map f ≫ (inflEqIso c₁ c₂ hπ N').hom =
      (inflEqIso c₁ c₂ hπ N).hom ≫ (inflation π₂ c₂).map f := by
  subst hπ
  exact (Category.comp_id _).trans (Category.id_comp _).symm

omit [IsSepClosed Ω] [Algebra.IsSeparable K Ω] in
/-- `inflEqIso` is the identity on points (PROVED). -/
theorem inflEqIso_hom_apply {π₁ π₂ : Gal(Ω/K) →* H} (c₁ : Continuous π₁) (c₂ : Continuous π₂)
    (hπ : π₁ = π₂) (N : DiscreteModCat H) (x : N.obj.V) :
    ((inflEqIso c₁ c₂ hπ N).hom.hom.hom x : N.obj.V) = x := by
  subst hπ
  rfl

end Transport

section FieldCq

/-- `fieldCqEquiv⁻¹` after the sheaf comparison is `katoKLHqExtEquiv` (PROVED, by definition). -/
theorem fieldCqEquiv_symm_sheafH (A : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) (q : ℕ)
    (x : (katoKLHq q).obj A) :
    (fieldCqEquiv A q).symm (katoKLHqSheafHEquiv q A x) = katoKLHqExtEquiv q A x :=
  rfl

end FieldCq

/-- Two successive degree-`0` compositions (PROVED). -/
theorem ext_comp_mk₀_comp_mk₀ {C : Type*} [Category C] [Abelian C] [HasExt C] {X Y Z T : C} {n : ℕ}
    (x : Ext X Y n) (f : Y ⟶ Z) (g : Z ⟶ T) :
    (x.comp (Ext.mk₀ f) (add_zero n)).comp (Ext.mk₀ g) (add_zero n) = x.comp (Ext.mk₀ (f ≫ g)) (add_zero n) := by
  rw [Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega), Ext.mk₀_comp_mk₀]

/-- Pasting four commutative squares (PROVED). -/
theorem comp_paste4 {C : Type*} [Category C] {X₀ X₁ Y₀ Y₁ Z₀ Z₁ U₀ U₁ V₀ V₁ : C}
    (t₀ : X₁ ⟶ X₀) (a₀ : X₀ ⟶ Y₀) (a₁ : X₁ ⟶ Y₁) (t₁ : Y₁ ⟶ Y₀) (b₀ : Y₀ ⟶ Z₀) (b₁ : Y₁ ⟶ Z₁)
    (t₂ : Z₁ ⟶ Z₀) (c₀ : Z₀ ⟶ U₀) (c₁ : Z₁ ⟶ U₁) (t₃ : U₁ ⟶ U₀) (d₀ : U₀ ⟶ V₀) (d₁ : U₁ ⟶ V₁)
    (t₄ : V₁ ⟶ V₀) (h₁ : t₀ ≫ a₀ = a₁ ≫ t₁) (h₂ : t₁ ≫ b₀ = b₁ ≫ t₂) (h₃ : t₂ ≫ c₀ = c₁ ≫ t₃)
    (h₄ : t₃ ≫ d₀ = d₁ ≫ t₄) :
    t₀ ≫ a₀ ≫ b₀ ≫ c₀ ≫ d₀ = (a₁ ≫ b₁ ≫ c₁ ≫ d₁) ≫ t₄ := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]

section GaloisExt

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]
  [HasExt (DiscMod (Ω ≃ₐ[K] Ω))]

/-- **`galoisExtEquiv` is natural in the coefficients** (PROVED: `Adjunction.extEquiv_naturality_right₀`). -/
theorem galoisExtEquiv_comp_mk₀ {M M' : DiscMod (Ω ≃ₐ[K] Ω)} (f : M ⟶ M') (n : ℕ)
    (e : Ext (trivialZ (Ω ≃ₐ[K] Ω)) ((toFieldDiscreteGMod K Ω).functor.obj M) n) :
    galoisExtEquiv K Ω M' n (e.comp (Ext.mk₀ ((toFieldDiscreteGMod K Ω).functor.map f)) (add_zero n)) =
      (galoisExtEquiv K Ω M n e).comp (Ext.mk₀ f) (add_zero n) :=
  (toFieldDiscreteGMod K Ω).toAdjunction.extEquiv_naturality_right₀ e _

/-- **The local transport chain** (PROVED): `galoisExtEquiv` after `inflTransport`, followed by a coefficient map
`t`, is `galoisExtEquiv` of the class pushed along `inflEqIso ≫ t`. -/
theorem galoisExt_inflTransport_comp {H : Type} [Group H] [TopologicalSpace H] {π₁ π₂ : Gal(Ω/K) →* H}
    (c₁ : Continuous π₁) (c₂ : Continuous π₂) (hπ : π₁ = π₂) (N : DiscreteModCat H)
    {T : DiscMod (Ω ≃ₐ[K] Ω)} (t : ((inflation π₂ c₂).obj N : DiscMod (Ω ≃ₐ[K] Ω)) ⟶ T)
    (w : Ext (trivialZ Gal(Ω/K)) ((inflation π₁ c₁).obj N) 1) :
    (galoisExtEquiv K Ω ((inflation π₂ c₂).obj N) 1 (inflTransport c₁ c₂ hπ N 1 w)).comp
        (Ext.mk₀ t) (add_zero 1) =
      galoisExtEquiv K Ω T 1 (w.comp (Ext.mk₀ ((inflEqIso c₁ c₂ hπ N).hom ≫
        (toFieldDiscreteGMod K Ω).functor.map t)) (add_zero 1)) := by
  rw [inflTransport_eq_comp]
  exact (galoisExtEquiv_comp_mk₀ K Ω (M := ((inflation π₂ c₂).obj N : DiscMod (Ω ≃ₐ[K] Ω))) t 1
    (w.comp (Ext.mk₀ (inflEqIso c₁ c₂ hπ N).hom) (add_zero 1))).symm.trans
    (congrArg (galoisExtEquiv K Ω T 1) (ext_comp_mk₀_comp_mk₀ _ _ _))

end GaloisExt


section Level

attribute [local instance] hasExt_gp2 hasExt_galQ2

variable (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (M : ℕ) [NeZero M]
  (hM : MilneEC2Prop81C (ellE ℓ h) (k16S M)) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ k16S M)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S M → padicValRat p (ellE ℓ h).Δ = 0)
  (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
  (invv : ∀ v : placesS (k16S M),
    Ext.{0} (trivialZDisc (GvS (k16S M) v)) ((pullbackDisc (φvS (k16S M) v)).obj (μS (k16S M))) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS (k16S M)))
    ((pullbackDisc (subgroupIncl (HrealS (k16S M)))).obj (μS (k16S M))) 2 →+ Λ₂)
  (hloc : (gsDataS (k16S M) invv invR).FiniteCohLocal)
  (hπ : etaleGaloisLocPi M = locMap (k16S M) 2)

/-- **The coefficient map at layer `n`** (a definition): Kato's twisted layer restricted to `G₂`, through the
coefficient transport, the inflation isomorphism, the transport along `etaleGaloisLocPi = locMap` and the torsion
comparison, to the `n`-th torsion module of `E^h` over `ℚ̄₂`. -/
def natCoeffLocal (n : ℕ) :
    katoLCResDecomp.obj (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n) ⟶
      (toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.obj
        (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) :=
  katoLCResDecomp.map ((coeffInflIsoInfl ℓ h (k16S M) hM W hW h2 hgood s hs hs0 n).hom :
      concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n ⟶
        (k16Infl M).obj (towerCq (k16S M) (ellE ℓ h) n)) ≫
    (etaleGaloisLocInflIso M).hom.app (towerCq (k16S M) (ellE ℓ h) n) ≫
    (inflEqIso (etaleGaloisLocPi_continuous M) (φvS (k16S M) (placeTwo _ h2)).continuous hπ
      (towerCq (k16S M) (ellE ℓ h) n)).hom ≫
    (toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.map
      (torsCompare (k16S M) (ellE ℓ h) (MonoidHom.id (GvS (k16S M) (placeTwo _ h2)))
        (isOpen_stab_finite (k16S M) (placeTwo _ h2)) (φvS (k16S M) (placeTwo _ h2)) (fun _ => rfl) n)

-- The `rfl` that unfolds `natLevel` nests deeper than the default 512; 550 is the measured minimum (525 fails).
set_option maxRecDepth 550 in
omit [NeZero M] in
/-- **The six-term image of a Kato local class at layer `n`, compared to `ℚ̄₂`** (PROVED):
`compareLevel n (natLevel n ν) = galoisExtEquiv ((katoKLHqExtEquiv 1 _ ν) ∘ mk₀ (natCoeffLocal n))`. -/
theorem compareLevel_natLevel (n : ℕ)
    (ν : (katoKLHq 1).obj (katoLCResDecomp.obj
      (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n))) :
    compareLevel (k16S M) (ellE ℓ h) invv invR hloc h2 n
        (natLevel ℓ h M hM W hW h2 hgood s hs hs0 invv invR hloc hπ n ν) =
      galoisExtEquiv ℚ_[2] katoLCOmega2 (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1
        ((katoKLHqExtEquiv 1 _ ν).comp
          (Ext.mk₀ (natCoeffLocal ℓ h M hM W hW h2 hgood s hs hs0 hπ n)) (add_zero 1)) := by
  set a := katoLCResDecomp.map ((coeffInflIsoInfl ℓ h (k16S M) hM W hW h2 hgood s hs hs0 n).hom :
      concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n ⟶
        (k16Infl M).obj (towerCq (k16S M) (ellE ℓ h) n)) with ha
  set b := (etaleGaloisLocInflIso M).hom.app (towerCq (k16S M) (ellE ℓ h) n) with hb
  have hin : (fieldCqEquiv ((etaleGaloisLocRes M).obj (towerCq (k16S M) (ellE ℓ h) n)) 1).symm
      (Sheaf.H.map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map b) 1
        (katoKLHqSheafHEquiv 1 _ (((katoKLHq 1).map a).hom ν))) =
      katoKLHqExtEquiv 1 _ (((katoKLHq 1).map b).hom (((katoKLHq 1).map a).hom ν)) := by
    rw [← katoKLHqSheafHEquiv_natural]
    rfl
  have h2' : katoKLHqExtEquiv 1 _ (((katoKLHq 1).map b).hom (((katoKLHq 1).map a).hom ν)) =
      (katoKLHqExtEquiv 1 _ ν).comp (Ext.mk₀ (a ≫ b)) (add_zero 1) := by
    rw [katoKLHqExtEquiv_natural, katoKLHqExtEquiv_natural,
      Ext.comp_assoc _ _ _ (add_zero 1) (add_zero 0) (by omega), Ext.mk₀_comp_mk₀]
  have h1 : natLevel ℓ h M hM W hW h2 hgood s hs hs0 invv invR hloc hπ n ν =
      galoisExtEquiv ℚ_[2] katoLCOmega2 (locObjQ2 M (ellE ℓ h) h2 n) 1
        (inflTransport (etaleGaloisLocPi_continuous M) (φvS (k16S M) (placeTwo _ h2)).continuous hπ
          (towerCq (k16S M) (ellE ℓ h) n) 1
          ((katoKLHqExtEquiv 1 _ ν).comp (Ext.mk₀ (a ≫ b)) (add_zero 1))) := by
    rw [← h2', ← hin]
    rfl
  rw [h1]
  refine (galoisExt_inflTransport_comp ℚ_[2] katoLCOmega2 (etaleGaloisLocPi_continuous M)
    (φvS (k16S M) (placeTwo _ h2)).continuous hπ (towerCq (k16S M) (ellE ℓ h) n)
    (torsCompare (k16S M) (ellE ℓ h) (MonoidHom.id (GvS (k16S M) (placeTwo _ h2)))
      (isOpen_stab_finite (k16S M) (placeTwo _ h2)) (φvS (k16S M) (placeTwo _ h2)) (fun _ => rfl) n)
    ((katoKLHqExtEquiv 1 _ ν).comp (Ext.mk₀ (a ≫ b)) (add_zero 1))).trans ?_
  exact congrArg (galoisExtEquiv ℚ_[2] katoLCOmega2
    (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1)
    ((ext_comp_mk₀_comp_mk₀ _ _ _).trans (congrArg (fun f => (katoKLHqExtEquiv 1 _ ν).comp (Ext.mk₀ f)
      (add_zero 1)) (Category.assoc _ _ _)))

/-- **`natCoeffLocal` as an isomorphism** (a definition: the coefficient transport, the inflation isomorphism, the
transport and `towerIso` (the Milne hypotheses)). -/
def natCoeffLocalIso (n : ℕ) :
    katoLCResDecomp.obj (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n) ≅
      (toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.obj
        (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) :=
  katoLCResDecomp.mapIso (coeffInflIsoInfl ℓ h (k16S M) hM W hW h2 hgood s hs hs0 n) ≪≫
    (etaleGaloisLocInflIso M).app (towerCq (k16S M) (ellE ℓ h) n) ≪≫
    inflEqIso (etaleGaloisLocPi_continuous M) (φvS (k16S M) (placeTwo _ h2)).continuous hπ
      (towerCq (k16S M) (ellE ℓ h) n) ≪≫
    (toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.mapIso
      (towerIso (k16S M) (ellE ℓ h) (MonoidHom.id (GvS (k16S M) (placeTwo _ h2)))
        (isOpen_stab_finite (k16S M) (placeTwo _ h2)) (φvS (k16S M) (placeTwo _ h2)) (fun _ => rfl) hM W hW h2
        hgood n)

omit [NeZero M] in
/-- **`natCoeffLocal` is the isomorphism `natCoeffLocalIso`** (PROVED: `towerIso_hom`). -/
theorem natCoeffLocalIso_hom (n : ℕ) :
    (natCoeffLocalIso ℓ h M hM W hW h2 hgood s hs hs0 hπ n).hom =
      natCoeffLocal ℓ h M hM W hW h2 hgood s hs hs0 hπ n := by
  have ht := towerIso_hom (k16S M) (ellE ℓ h) (MonoidHom.id (GvS (k16S M) (placeTwo _ h2)))
    (isOpen_stab_finite (k16S M) (placeTwo _ h2)) (φvS (k16S M) (placeTwo _ h2)) (fun _ => rfl) hM W hW h2
    hgood n
  exact congrArg (fun f => katoLCResDecomp.map (coeffInflIsoInfl ℓ h (k16S M) hM W hW h2 hgood s hs hs0 n).hom ≫
    (etaleGaloisLocInflIso M).hom.app (towerCq (k16S M) (ellE ℓ h) n) ≫
    (inflEqIso (etaleGaloisLocPi_continuous M) (φvS (k16S M) (placeTwo _ h2)).continuous hπ
      (towerCq (k16S M) (ellE ℓ h) n)).hom ≫ (toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.map f) ht

omit [NeZero M] in
/-- **`natCoeffLocal` is an isomorphism** (PROVED). -/
theorem isIso_natCoeffLocal (n : ℕ) : IsIso (natCoeffLocal ℓ h M hM W hW h2 hgood s hs hs0 hπ n) :=
  natCoeffLocalIso_hom ℓ h M hM W hW h2 hgood s hs hs0 hπ n ▸ Iso.isIso_hom _

omit [NeZero M] in
/-- **`natCoeffLocal` commutes with the transitions** (PROVED): Kato's twisted tower on one side, the
torsion tower `torsU` on the other. -/
theorem natCoeffLocal_trans (n : ℕ) :
    katoLCResDecomp.map (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n) ≫
        natCoeffLocal ℓ h M hM W hW h2 hgood s hs hs0 hπ n =
      natCoeffLocal ℓ h M hM W hW h2 hgood s hs hs0 hπ (n + 1) ≫
        (toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.map
          (torsU (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) := by
  have h1 : katoLCResDecomp.map (concτA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n) ≫
      katoLCResDecomp.map (coeffInflIsoInfl ℓ h (k16S M) hM W hW h2 hgood s hs hs0 n).hom =
      katoLCResDecomp.map (coeffInflIsoInfl ℓ h (k16S M) hM W hW h2 hgood s hs hs0 (n + 1)).hom ≫
        katoLCResDecomp.map ((inflation (resKS (k16S M)) (continuous_resKS (k16S M))).map
          (towerU (k16S M) (ellE ℓ h) n)) := by
    exact ((katoLCResDecomp.map_comp _ _).symm.trans (congrArg katoLCResDecomp.map
      (coeffInflIsoInfl_trans ℓ h (k16S M) hM W hW h2 hgood s hs hs0 n))).trans (katoLCResDecomp.map_comp _ _)
  have h2' := (etaleGaloisLocInflIso M).hom.naturality (towerU (k16S M) (ellE ℓ h) n)
  have h3 := inflEqIso_naturality (etaleGaloisLocPi_continuous M) (φvS (k16S M) (placeTwo _ h2)).continuous hπ
    (towerU (k16S M) (ellE ℓ h) n)
  have h4 := torsCompare_towerU (k16S M) (ellE ℓ h) (MonoidHom.id (GvS (k16S M) (placeTwo _ h2)))
    (isOpen_stab_finite (k16S M) (placeTwo _ h2)) (φvS (k16S M) (placeTwo _ h2)) (fun _ => rfl) n
  exact comp_paste4 _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2' h3 h4

attribute [local instance] omegaDecEq in
attribute [local instance high] ksDecEq in
omit [NeZero M] in
/-- **`natCoeffLocal` on points** (PROVED): the scaling `(x, y) ↦ (s²x, s³y)` in `ℚ̄`, then the base change along
`qbarEmb (Ωp 2)`. -/
theorem natCoeffLocal_apply (n : ℕ) (P : ellTorsionTwist (Ecurve ℓ) Qb n (quadChar s hs hs0)) :
    Subtype.val (p := fun z => z ∈ ellTorsion (ellE ℓ h) (Ωp 2) n)
        ((natCoeffLocal ℓ h M hM W hW h2 hgood s hs hs0 hπ n).hom.hom.hom P) =
      WeierstrassCurve.Affine.Point.map (W' := ellE ℓ h) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0)
          ((P.pt : ellTorsion (Ecurve ℓ) Qb n) : ellPoints (Ecurve ℓ) Qb)) := by
  have e1 := ksPtMap_coeffInflIso_hom_apply ℓ h (k16S M) hM W hW h2 hgood s hs hs0 n P
  have e2 := inflEqIso_hom_apply (etaleGaloisLocPi_continuous M) (φvS (k16S M) (placeTwo _ h2)).continuous hπ
    (towerCq (k16S M) (ellE ℓ h) n) (coeffLevelEquiv ℓ h (k16S M) hM W hW h2 hgood s hs hs0 n P)
  have e3 : Subtype.val (p := fun z => z ∈ ellTorsion (ellE ℓ h) (Ωp 2) n)
      ((natCoeffLocal ℓ h M hM W hW h2 hgood s hs hs0 hπ n).hom.hom.hom P) =
      WeierstrassCurve.Affine.Point.map (W' := ellE ℓ h) (ksToΩ (k16S M) (Ω := Ωp 2))
        ((coeffLevelEquiv ℓ h (k16S M) hM W hW h2 hgood s hs hs0 n P : ellTorsion (ellE ℓ h) (KS (k16S M)) n) :
          ellPoints (ellE ℓ h) (KS (k16S M))) :=
    congrArg (fun y => ((torsCompareHom (k16S M) (ellE ℓ h) (Ω := Ωp 2) n y : ellTorsion (ellE ℓ h) (Ωp 2) n) :
      ellPoints (ellE ℓ h) (Ωp 2))) e2
  refine e3.trans ?_
  refine (WeierstrassCurve.Affine.Point.map_map (W' := ellE ℓ h) (KS (k16S M)).val (qbarEmb (Ωp 2)) _).symm.trans ?_
  exact congrArg (WeierstrassCurve.Affine.Point.map (W' := ellE ℓ h) (qbarEmb (Ωp 2))) e1

end Level

section Of

attribute [local instance] hasExt_gp2 hasExt_galQ2

variable (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (M : ℕ) [NeZero M]

/-- `natCoeffLocal` at a place set `S = prime(2M)` (a definition: transported along `hS`). -/
def natCoeffLocalOf (S : Finset ℕ) (hS : k16S M = S) (hM : MilneEC2Prop81C (ellE ℓ h) S)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (ellE ℓ h).Δ = 0)
    (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
    (hπ : etaleGaloisLocPi M = locMap (k16S M) 2) (n : ℕ) :
    katoLCResDecomp.obj (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n) ⟶
      (toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.obj
        (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) := by
  subst hS
  exact natCoeffLocal ℓ h M hM W hW h2 hgood s hs hs0 hπ n

omit [NeZero M] in
/-- **`compareLevel_natLevel` at a place set `S = prime(2M)`** (PROVED: transported along `hS`). -/
theorem compareLevel_natLevelOf (S : Finset ℕ) (hS : k16S M = S) (hM : MilneEC2Prop81C (ellE ℓ h) S)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (ellE ℓ h).Δ = 0)
    (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
    (invv : ∀ v : placesS S,
      Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
    (invR : Ext.{0} (trivialZDisc (HrealS S))
      ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
    (hloc : (gsDataS S invv invR).FiniteCohLocal)
    (hπ : etaleGaloisLocPi M = locMap (k16S M) 2) (n : ℕ)
    (ν : (katoKLHq 1).obj (katoLCResDecomp.obj
      (concA (Ecurve ℓ) (quadChar s hs hs0) (isOpen_ker_quadChar s hs hs0) n))) :
    compareLevel S (ellE ℓ h) invv invR hloc h2 n
        (natLevelOf ℓ h M S hS hM W hW h2 hgood s hs hs0 invv invR hloc hπ n ν) =
      galoisExtEquiv ℚ_[2] katoLCOmega2 (torsMod (ellE ℓ h) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1
        ((katoKLHqExtEquiv 1 _ ν).comp
          (Ext.mk₀ (natCoeffLocalOf ℓ h M S hS hM W hW h2 hgood s hs hs0 hπ n)) (add_zero 1)) := by
  subst hS
  exact compareLevel_natLevel ℓ h M hM W hW h2 hgood s hs hs0 invv invR hloc hπ n ν

attribute [local instance] omegaDecEq in
attribute [local instance high] ksDecEq in
omit [NeZero M] in
/-- **`natCoeffLocalOf` on points** (PROVED: `natCoeffLocal_apply`, transported along `hS`). -/
theorem natCoeffLocalOf_apply (S : Finset ℕ) (hS : k16S M = S) (hM : MilneEC2Prop81C (ellE ℓ h) S)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (ellE ℓ h).Δ = 0)
    (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
    (hπ : etaleGaloisLocPi M = locMap (k16S M) 2) (n : ℕ)
    (P : ellTorsionTwist (Ecurve ℓ) Qb n (quadChar s hs hs0)) :
    Subtype.val (p := fun z => z ∈ ellTorsion (ellE ℓ h) (Ωp 2) n)
        ((natCoeffLocalOf ℓ h M S hS hM W hW h2 hgood s hs hs0 hπ n).hom.hom.hom P) =
      WeierstrassCurve.Affine.Point.map (W' := ellE ℓ h) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) s hs hs0)
          ((P.pt : ellTorsion (Ecurve ℓ) Qb n) : ellPoints (Ecurve ℓ) Qb)) := by
  subst hS
  exact natCoeffLocal_apply ℓ h M hM W hW h2 hgood s hs hs0 hπ n P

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

/-- **The coefficient map of a constituent at layer `n`** (a definition): `natCoeffLocalOf` at the
constituent's data (`√h = ctrlCharEmb (4|h|) P.s`, the shared level `K.Mk`). -/
def ctrlCoeffLocal (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (n : ℕ) :
    katoLCResDecomp.obj (concA (Ecurve ℓ) (ctrlχ P) (ctrlχ_isOpen P) n) ⟶
      (toFieldDiscreteGMod ℚ_[2] katoLCOmega2).functor.obj
        (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) :=
  natCoeffLocalOf ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
    (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) (etaleGaloisLocPi_eq_locMap K.Mk) n

/-- **The six-term layers of the native class, compared to `ℚ̄₂`** (PROVED): for a local class `Ξ` whose layers
are `nativeSix P hMk (ctrlψ₄ P) _`, the `n`-th level of `compareLocal Ξ` is the class of `nativeLayer P _ _ n`
pushed along `ctrlCoeffLocal P hMk n`. -/
theorem compareLocal_nativeSix (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x)
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L)
    (hΞ : ∀ n, Ξ.1 n = nativeSix P hMk (ctrlψ₄ P) (ctrlψ₂_eq P) n) (n : ℕ) :
    (compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) P.hM
        (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
        (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x))) hfin Ξ).1 n =
      galoisExtEquiv ℚ_[2] katoLCOmega2 (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1
        ((katoKLHqExtEquiv 1 _ (nativeLayer P (ctrlψ₄ P) (ctrlψ₂_eq P) n)).comp
          (Ext.mk₀ (ctrlCoeffLocal P hMk n)) (add_zero 1)) := by
  change compareLevel (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
    (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) n (Ξ.1 n) = _
  rw [hΞ n]
  exact compareLevel_natLevelOf ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
    (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) invv invR hloc
    (etaleGaloisLocPi_eq_locMap K.Mk) n (nativeLayer P (ctrlψ₄ P) (ctrlψ₂_eq P) n)

attribute [local instance] omegaDecEq in
attribute [local instance high] ksDecEq in
/-- **`ctrlCoeffLocal` on points** (PROVED): the scaling by `√h = ctrlCharEmb (4|h|) P.s` in `ℚ̄`, then the base
change along `qbarEmb (Ωp 2)`. -/
theorem ctrlCoeffLocal_apply (P : EllKatoCore K fam x invv invR h1 hloc C eM) (hMk : k16S K.Mk = famS N fam x)
    (n : ℕ) (Q : ellTorsionTwist (Ecurve ℓ) Qb n (quadChar (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2)
      (ctrlCharEmb_ne_zero P.hs))) :
    Subtype.val (p := fun z => z ∈ ellTorsion (ellE ℓ (fam.h x)) (Ωp 2) n)
        ((ctrlCoeffLocal P hMk n).hom.hom.hom Q) =
      WeierstrassCurve.Affine.Point.map (W' := ellE ℓ (fam.h x)) (qbarEmb (Ωp 2))
        (appEBdScale (qtwistScaleData (Ecurve ℓ) (ecurve_a₁ ℓ) (ecurve_a₃ ℓ) (ctrlCharEmb P.D P.s)
          (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs))
          ((Q.pt : ellTorsion (Ecurve ℓ) Qb n) : ellPoints (Ecurve ℓ) Qb)) :=
  natCoeffLocalOf_apply ℓ (fam.h x) K.Mk (famS N fam x) hMk P.hM (ecurveTwistZ ℓ (fam.h x))
    (ecurveTwistZ_map ℓ (fam.h x)) (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x)))
    (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x)))
    (ctrlCharEmb P.D P.s) (ctrlCharEmb_sq P.hs2) (ctrlCharEmb_ne_zero P.hs) (etaleGaloisLocPi_eq_locMap K.Mk) n Q

/-- **Kato's coefficient `Φ` of the constituent at layer `n`** (a definition): the coefficient morphism of
`katoChiPartLvl0` at the constituent's characters (`katoPhiLat` at `katoLatIdx`, lane (b)'s `ψ_N`). -/
def ctrlPhiCoeff (P : EllKatoCore K fam x invv invR h1 hloc C eM) (n : ℕ) :=
  katoLCResDecomp.map (katoNATAHom (katoShapCont _ (katoL1Cont P.Z.L))
    (katoRTTwistRep_cont (ctrlχ P) (ctrlχ_isOpen P))
    (katoPhiLat_equivariant P.Z.L (katoLatIdx P.Z.L) (katoLatIdx_spec P.Z.L) _ (ctrlχ P)
      (katoCrtChar_spec _ (ctrlD P) (katoToPNat'_four (ctrlD P)) (ctrlD_odd P) (ctrlψ₄ P) (ctrlψ P) (ctrlψ₂ P)
        (ctrlψ₂_eq P) (ctrlχo P) (ctrlχ P)
        (ctrlCharChiOdd_apply P.D P.s P.hs (fam.h x) P.hs2 (fam.sqfree x) (fam.odd x))
        (ctrlyD.ctrl_hfac' P))) n)

/-- **The induced-layer form** (PROVED): the `n`-th level of `compareLocal Ξ` is the class of Kato's induced layer
`w_n = katoLvl0Layer … (P.Z.z d) n` pushed along `C_n = Φ_n ≫ Res(katoDyE n) ≫ ctrlCoeffLocal n`. -/
theorem compareLocal_nativeSix_induced (P : EllKatoCore K fam x invv invR h1 hloc C eM)
    (hMk : k16S K.Mk = famS N fam x)
    (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
      (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
    (Ξ : (sysLoc (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
      (placeTwo _ (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))))).L)
    (hΞ : ∀ n, Ξ.1 n = nativeSix P hMk (ctrlψ₄ P) (ctrlψ₂_eq P) n) (n : ℕ) :
    (compareLocal (famS N fam x) (ellE ℓ (fam.h x)) invv invR hloc
        (two_mem_ellS hNp.ne_zero (fam.h x) (unusedPrimes fam.support (fam.h x))) P.hM
        (ecurveTwistZ ℓ (fam.h x)) (ecurveTwistZ_map ℓ (fam.h x))
        (hgood_ell hℓ hNp (fam.sqfree x).ne_zero (unusedPrimes fam.support (fam.h x))) hfin Ξ).1 n =
      galoisExtEquiv ℚ_[2] katoLCOmega2 (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1
        ((katoKLHqExtEquiv 1 _ (katoLvl0Layer P.Z.L (ctrlD P) (Nat.toPNat' (4 * ((ctrlD P : ℕ+) : ℕ)))
          (katoToPNat'_four (ctrlD P)) (ctrlD_odd P) (P.Z.z (ctrlD P)) n)).comp
          (Ext.mk₀ (ctrlPhiCoeff P n ≫ katoLCResDecomp.map (katoDyE (ctrlχ P) (ctrlχ_isOpen P) n).hom ≫
            ctrlCoeffLocal P hMk n)) (add_zero 1)) := by
  have e1 : katoKLHqExtEquiv 1 _ (nativeLayer P (ctrlψ₄ P) (ctrlψ₂_eq P) n) =
      ((katoKLHqExtEquiv 1 _ (katoLvl0Layer P.Z.L (ctrlD P) (Nat.toPNat' (4 * ((ctrlD P : ℕ+) : ℕ)))
          (katoToPNat'_four (ctrlD P)) (ctrlD_odd P) (P.Z.z (ctrlD P)) n)).comp
          (Ext.mk₀ (ctrlPhiCoeff P n)) (add_zero 1)).comp
        (Ext.mk₀ (katoLCResDecomp.map (katoDyE (ctrlχ P) (ctrlχ_isOpen P) n).hom)) (add_zero 1) := by
    unfold nativeLayer katoChiPartLvl0
    rw [katoKLHqExtEquiv_natural, katoKLHqExtEquiv_natural]
    rfl
  refine (compareLocal_nativeSix P hMk hfin Ξ hΞ n).trans ?_
  refine congrArg (galoisExtEquiv ℚ_[2] katoLCOmega2
    (torsMod (ellE ℓ (fam.h x)) (MonoidHom.id (Gp 2)) isOpenStab2 n) 1) ?_
  rw [e1, ext_comp_mk₀_comp_mk₀, ext_comp_mk₀_comp_mk₀]

end Control

end ZInQ.Manuscript.RC.Even.ExpStar
