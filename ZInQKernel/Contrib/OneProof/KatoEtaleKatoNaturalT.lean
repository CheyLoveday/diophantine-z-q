import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNatural
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLiterature
import ZInQKernel.Contrib.OneProof.K16CoeffConcrete

/-! # Kato's §12.2 statements with the objects built from `T`

Source: K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
(2004), §12.2, p. 220 (verbatim): "12.2. Let T be a finitely generated ℤ_p-module endowed with a
continuous action of Gal(ℚ̄/ℚ) which is unramified at almost all prime numbers. We denote for
q ∈ ℤ 𝐇^q(T) = lim←_n H^q(ℤ[ζ_{p^n}, 1/p], T) where H^q is the étale cohomology as in 8.2, and the
inverse limit is taken with respect to trace maps. The following are known: (12.2.1) 𝐇^q(T) = 0 if
q ≠ 1, 2 and 𝐇¹(T) and 𝐇²(T) are finitely generated ℤ_p[[G_∞]]-modules. (12.2.2) For any prime
ideal 𝔮 of ℤ_p[[G_∞]] of height 0 (so ℤ_p[[G_∞]]_𝔮 is a field), dim(𝐇¹(T)_𝔮) − dim(𝐇²(T)_𝔮) =
rank_{ℤ_p}(T⁻) where T^± is the part of T on which the complex conjugation acts by ±1. ([Ta2, Thm.
2.2], [Pe3, §1.3])." … "On the other hand, for a finitely generated ℤ_p-module T endowed with a
continuous action of Gal(ℚ̄_p/ℚ_p), let 𝐇^q_loc(T) = lim←_n H^q(ℚ_p(ζ_{p^n}), T). Then the following
are known: (12.2.3) 𝐇^q_loc(T) = 0 if q ≠ 1, 2, 𝐇¹_loc(T) and 𝐇²_loc(T) are finitely generated
ℤ_p[[G_∞]]-modules, and dim(𝐇¹_loc(T)_𝔮) = rank_{ℤ_p}(T), dim(𝐇²_loc(T)_𝔮) = 0 for any prime ideal
𝔮 of ℤ_p[[G_∞]] of height 0."

§8.2, pp. 180–181: `H^q(R, 𝔄) := H^q(R, j_*(𝔄))`, `j : Spec K → Spec R`; `H^q(R, T) = lim←_n H^q(R, T/p^n)`.
§12.1, p. 219: `G_n = Gal(ℚ(ζ_{p^n})/ℚ)`, `G_∞ = lim← G_n`, `O_L[[G_∞]] = lim← O_L[G_n] = O_L[Δ][[T]]`.

The conclusions `Kato1221`, `Kato1222`, `Kato1223` and `KatoH2Torsion` of `KatoEtaleKatoLiterature`
are used unchanged; here the objects they are applied to are built from `T`:

* `katoNATLevel T ρ m = T ⧸ 2^m T` with the action of `ρ` (`katoNATLevelAction`), discrete by
  `KatoContinuous` (`katoNATLevel_isOpen`); `katoNATA`, `katoNATτ`: the tower `(T/2^m T)_m` of
  discrete `Gal(Ω/ℚ)`-modules with the reductions.
* `katoNATH M T ρ hc q = lim_n lim_m H^q(Y_n, j_{n*} π_n^{-1} galoisSheaf (T/2^m T))` with Kato's
  natural action (`katoNAHMod`), a `KatoLam`-module.
* `KatoNAProp1221 M T ρ`, `KatoNAProp1222 M T ρ c` (the rank is `finrank_{ℤ₂} ker(1 + ρ c)`,
  `T⁻ = ker(1 + ρ c)`, for `c` a complex conjugation), `KatoNAProp1223 Ω₂ T ρ Hloc` (the local
  object `𝐇^q_loc(T)` is a parameter; the rank is `finrank_{ℤ₂} T`).

Faithfulness notes. Here `Ω = katoGTOmega = AlgebraicClosure ℚ`. Our `H^q(Y_n, j_{n*} -)` uses
`j_n : Spec 𝓞_{K_n}[1/2M] → Spec 𝓞_{K_n}[1/2]` (sheaves on `U = Spec ℤ[1/2M]`), not the generic point
`Spec K_n` of §8.2; the two agree for `T` unramified outside `2M`, which is not formalized here. The
limit is over `n` (corestrictions) and `m` (coefficients `T/2^m`).

Transport along towers: `katoNAHModIsoOfTower` (isomorphic coefficient towers give isomorphic
natural global objects), `katoNA_kato1221_of_equiv`, `katoNA_kato1222_of_equiv`,
`katoNA_h2Torsion_of_equiv` (the conclusions transfer along `KatoLam`-linear isomorphisms). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped Pointwise

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.K16CoeffSheaf

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Transfer

variable {H H' : ℕ → Type} [∀ q, AddCommGroup (H q)] [∀ q, Module KatoLam (H q)]
  [∀ q, AddCommGroup (H' q)] [∀ q, Module KatoLam (H' q)]

/-- `katoLitDim` is invariant under `KatoLam`-linear isomorphisms. -/
theorem katoNA_litDim_eq (𝔮 : Ideal KatoLam) [𝔮.IsPrime] {N N' : Type} [AddCommGroup N]
    [Module KatoLam N] [AddCommGroup N'] [Module KatoLam N'] (e : N ≃ₗ[KatoLam] N') :
    katoLitDim 𝔮 N = katoLitDim 𝔮 N' :=
  ((IsLocalizedModule.iso 𝔮.primeCompl
    ((LocalizedModule.mkLinearMap 𝔮.primeCompl N') ∘ₗ e.toLinearMap)).extendScalarsOfIsLocalization
      𝔮.primeCompl (Localization.AtPrime 𝔮)).finrank_eq

/-- (12.2.1)'s conclusion transfers along `KatoLam`-linear isomorphisms. -/
theorem katoNA_kato1221_of_equiv (e : ∀ q, H q ≃ₗ[KatoLam] H' q) (h : Kato1221 H) : Kato1221 H' where
  vanish q h1 h2 := haveI := h.vanish q h1 h2; (e q).symm.injective.subsingleton
  fg_one := have := h.fg_one; Module.Finite.equiv (e 1)
  fg_two := have := h.fg_two; Module.Finite.equiv (e 2)

/-- (12.2.2)'s conclusion transfers along `KatoLam`-linear isomorphisms. -/
theorem katoNA_kato1222_of_equiv (e : ∀ q, H q ≃ₗ[KatoLam] H' q) {r : ℕ} (h : Kato1222 H r) :
    Kato1222 H' r where
  euler 𝔮 _ h0 := by
    rw [← katoNA_litDim_eq 𝔮 (e 1), ← katoNA_litDim_eq 𝔮 (e 2)]
    exact h.euler 𝔮 h0

/-- `KatoH2Torsion` transfers along `KatoLam`-linear isomorphisms. -/
theorem katoNA_h2Torsion_of_equiv (e : ∀ q, H q ≃ₗ[KatoLam] H' q) (h : KatoH2Torsion H) :
    KatoH2Torsion H' :=
  katoLit_torsion_of_equiv KatoLam (e 2) h

end Transfer

variable (M : ℕ) [NeZero M] (q : ℕ)

section Tower

variable {A A' : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} {t : ∀ m, A (m + 1) ⟶ A m}
  {t' : ∀ m, A' (m + 1) ⟶ A' m}

/-- Kato's corestriction is natural in the coefficient module. -/
theorem katoNA_cor_naturality (n : ℕ) {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (a : N ⟶ N') :
    katoKOKatoMap M q (n + 1) ((katoKOSheaf M).map a) ≫ katoKOCor M q n ((katoKOSheaf M).obj N') =
      katoKOCor M q n ((katoKOSheaf M).obj N) ≫ katoKOKatoMap M q n ((katoKOSheaf M).map a) := by
  rw [← cancel_mono (katoKOPsiIso M q n N').hom]
  simp only [Category.assoc]
  rw [katoKOPsiIso_cor, katoKOPsiIso_naturality, ← Category.assoc, katoKOPsiIso_naturality,
    ← Category.assoc (katoKOCor M q n ((katoKOSheaf M).obj N)), katoKOPsiIso_cor]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [(katoKOBProj n).naturality a]

/-- The Galois action on Kato's level is natural in the coefficient sheaf. -/
theorem katoNA_actK_naturality (n : ℕ) (δ : katoTowG n) {F F' : EtaleAb (katoTowU M)} (a : F ⟶ F') :
    katoKOKatoMap M q n a ≫ katoKOActK M q n δ F' = katoKOActK M q n δ F ≫ katoKOKatoMap M q n a := by
  have h1 := katoKOPhi_naturality M q n a
  have h2 : (katoK16HqY ℚ M q).map ((etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).map
      ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).map a)) ≫
        (katoKOPhi M q n F').inv = (katoKOPhi M q n F).inv ≫ katoKOKatoMap M q n a := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h3 := etaleGalSheafAct_naturality (katoTowCoverFull n M) δ a
  rw [katoKOActK, katoKOActK, ← Category.assoc, h1, Category.assoc, ← Functor.map_comp_assoc, h3,
    Functor.map_comp, Category.assoc, h2]
  simp only [Category.assoc]

variable (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)
  (hA' : ∀ m (x : (A' m).obj.V), (2 ^ m : ℕ) • x = 0)
  (e : ∀ m, A m ≅ A' m) (he : ∀ m, (e (m + 1)).hom ≫ t' m = t m ≫ (e m).hom)

/-- The levelwise isomorphisms induced by an isomorphism of coefficient towers. -/
def katoNATowerLevelEquiv (n m : ℕ) : katoKOLevel M q A n m ≃+ katoKOLevel M q A' n m :=
  ((katoK16HqY (Kn n) M q).mapIso ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).mapIso
    ((katoKOSheaf M).mapIso (e m)))).addCommGroupIsoToAddEquiv

theorem katoNATowerLevelEquiv_apply (n m : ℕ) (x : katoKOLevel M q A n m) :
    katoNATowerLevelEquiv M q e n m x = (katoKOKatoMap M q n ((katoKOSheaf M).map (e m).hom)).hom x :=
  rfl

include he in
/-- The levelwise isomorphisms intertwine transitions and the natural actions. -/
theorem katoNATowerLevelEquiv_isHom :
    KatoKOIsHom (tn := katoKOTn M q A) (tm := katoKOTm M q A t) (ψ := katoNAKatoPsi M q hA)
      (tn' := katoKOTn M q A') (tm' := katoKOTm M q A' t') (ψ' := katoNAKatoPsi M q hA')
      fun n m => (katoNATowerLevelEquiv M q e n m).toAddMonoidHom where
  fst n m x := by
    have h := congrArg (fun f => f.hom x) (katoNA_cor_naturality M q n (e m).hom)
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
    exact h
  snd n m x := by
    have h := congrArg (fun f => (katoKOKatoMap M q n ((katoKOSheaf M).map f)).hom x) (he m)
    simp only [Functor.map_comp, katoKOKatoMap, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
      Function.comp_apply] at h
    exact h
  act n m l x := by
    change (katoNATowerLevelEquiv M q e n m) (katoKOLevelAct m (katoKOLevel_torsion M q hA n m)
        (katoNAKatoG M q A n m) (katoKOTheta n m l) x) =
      katoKOLevelAct m (katoKOLevel_torsion M q hA' n m) (katoNAKatoG M q A' n m)
        (katoKOTheta n m l) ((katoNATowerLevelEquiv M q e n m) x)
    refine katoKOLevelAct_compat m (katoKOLevel_torsion M q hA n m)
      (katoKOLevel_torsion M q hA' n m) (katoNAKatoG M q A n m) (katoNAKatoG M q A' n m)
      (katoNATowerLevelEquiv M q e n m).toAddMonoidHom (MonoidHom.id _) dvd_rfl (RingHom.id _)
      (fun γ r => ?_) (fun γ y => ?_) _ x
    · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
      congr 1
      exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
        (Subsingleton.elim (RingHom.id _) _)
    · have h := congrArg (fun f => f.hom y)
        (katoNA_actK_naturality M q n ((deltaCChi n).symm γ)⁻¹ ((katoKOSheaf M).map (e m).hom))
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
      exact h.symm

/-- **Isomorphic coefficient towers give isomorphic natural global objects** (as `Λ`-modules). -/
def katoNAHModIsoOfTower : katoNAHMod M q t hA ≅ katoNAHMod M q t' hA' :=
  katoKODblIso _ _ (katoNATowerLevelEquiv M q e) (katoNATowerLevelEquiv_isHom M q hA hA' e he)

/-- The same isomorphism, `KatoLam`-linear through `katoFullEquiv`. -/
def katoNAHModLamEquivOfTower :
    @LinearEquiv KatoLam KatoLam _ _ (RingHom.id KatoLam) (RingHom.id KatoLam) _ _
      (katoNAHMod M q t hA) (katoNAHMod M q t' hA') _ _ (katoNAHModuleLam M q t hA)
      (katoNAHModuleLam M q t' hA') :=
  letI := katoNAHModuleLam M q t hA
  letI := katoNAHModuleLam M q t' hA'
  { toAddEquiv := (katoNAHModIsoOfTower M q hA hA' e he).toLinearEquiv.toAddEquiv
    map_smul' := fun r x => (katoNAHModIsoOfTower M q hA hA' e he).hom.hom.map_smul
      (katoFullEquiv r) x }

end Tower

section FromT

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))

/-- `2^m T`. -/
abbrev katoNATPow (m : ℕ) : Submodule ℤ_[2] T := (2 : ℤ_[2]) ^ m • (⊤ : Submodule ℤ_[2] T)

/-- `T/2^m T`, carrying the action induced by `ρ` (a type synonym of `T ⧸ 2^m T`). -/
def katoNATLevel (_ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (m : ℕ) : Type :=
  T ⧸ katoNATPow T m

/-- The additive group of `T/2^m T`. -/
instance katoNATLevelAddCommGroup (m : ℕ) : AddCommGroup (katoNATLevel T ρ m) :=
  inferInstanceAs (AddCommGroup (T ⧸ katoNATPow T m))

/-- The class of `t ∈ T` in `T/2^m T`. -/
def katoNATMk (m : ℕ) (t : T) : katoNATLevel T ρ m := Submodule.Quotient.mk t

theorem katoNATMk_surjective (m : ℕ) : Function.Surjective (katoNATMk T ρ m) :=
  Submodule.Quotient.mk_surjective _

theorem katoNATMk_add (m : ℕ) (t t' : T) :
    katoNATMk T ρ m (t + t') = katoNATMk T ρ m t + katoNATMk T ρ m t' :=
  rfl

theorem katoNATMk_eq_iff (m : ℕ) (t t' : T) :
    katoNATMk T ρ m t = katoNATMk T ρ m t' ↔ ∃ u : T, t - t' = (2 ^ m : ℤ_[2]) • u := by
  change Submodule.Quotient.mk t = Submodule.Quotient.mk t' ↔ _
  rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨u, _, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, Submodule.mem_top, hu.symm⟩⟩

theorem katoNATPow_le (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (m : ℕ) :
    katoNATPow T m ≤ (katoNATPow T m).comap (ρ σ) := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [Submodule.mem_comap, map_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- `ρ σ` on `T/2^m T`. -/
def katoNATLevelMap (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (m : ℕ) :
    katoNATLevel T ρ m →+ katoNATLevel T ρ m :=
  ((katoNATPow T m).mapQ (katoNATPow T m) (ρ σ) (katoNATPow_le T ρ σ m)).toAddMonoidHom

theorem katoNATLevelMap_mk (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (m : ℕ) (t : T) :
    katoNATLevelMap T ρ σ m (katoNATMk T ρ m t) = katoNATMk T ρ m (ρ σ t) :=
  rfl

/-- **The action of `Gal(Ω/ℚ)` on `T/2^m T`** induced by `ρ`. -/
instance katoNATLevelAction (m : ℕ) :
    DistribMulAction (katoGTOmega ≃ₐ[ℚ] katoGTOmega) (katoNATLevel T ρ m) where
  smul σ x := katoNATLevelMap T ρ σ m x
  one_smul x := by
    obtain ⟨t, rfl⟩ := katoNATMk_surjective T ρ m x
    change katoNATLevelMap T ρ 1 m (katoNATMk T ρ m t) = _
    rw [katoNATLevelMap_mk, map_one, Module.End.one_apply]
  mul_smul σ τ x := by
    obtain ⟨t, rfl⟩ := katoNATMk_surjective T ρ m x
    change katoNATLevelMap T ρ (σ * τ) m (katoNATMk T ρ m t) =
      katoNATLevelMap T ρ σ m (katoNATLevelMap T ρ τ m (katoNATMk T ρ m t))
    rw [katoNATLevelMap_mk, katoNATLevelMap_mk, katoNATLevelMap_mk, map_mul, Module.End.mul_apply]
  smul_zero σ := map_zero (katoNATLevelMap T ρ σ m)
  smul_add σ x y := map_add (katoNATLevelMap T ρ σ m) x y

theorem katoNATLevel_smul_mk (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) (m : ℕ) (t : T) :
    σ • katoNATMk T ρ m t = katoNATMk T ρ m (ρ σ t) :=
  rfl

/-- **Discreteness from Kato's continuity**: stabilizers in `T/2^m T` are open. -/
theorem katoNATLevel_isOpen (hc : KatoContinuous T ρ) (m : ℕ) (x : katoNATLevel T ρ m) :
    IsOpen (MulAction.stabilizer (katoGTOmega ≃ₐ[ℚ] katoGTOmega) x :
      Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) := by
  obtain ⟨t, rfl⟩ := katoNATMk_surjective T ρ m x
  convert hc m t using 1
  ext σ
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, katoNATLevel_smul_mk, katoNATMk_eq_iff]
  rfl

/-- **`A_m = T/2^m T`** as a discrete `Gal(Ω/ℚ)`-module. -/
def katoNATA (hc : KatoContinuous T ρ) (m : ℕ) : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) :=
  discModOfAction (katoNATLevel T ρ m) (katoNATLevel_isOpen T ρ hc m)

theorem katoNATPow_succ_le (m : ℕ) :
    katoNATPow T (m + 1) ≤ (katoNATPow T m).comap LinearMap.id := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [Submodule.comap_id, pow_succ, mul_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- The reduction `T/2^{m+1} T → T/2^m T`. -/
def katoNATLevelRed (m : ℕ) : katoNATLevel T ρ (m + 1) →+ katoNATLevel T ρ m :=
  ((katoNATPow T (m + 1)).mapQ (katoNATPow T m) LinearMap.id (katoNATPow_succ_le T m)).toAddMonoidHom

theorem katoNATLevelRed_mk (m : ℕ) (t : T) :
    katoNATLevelRed T ρ m (katoNATMk T ρ (m + 1) t) = katoNATMk T ρ m t :=
  rfl

/-- The transitions `A_{m+1} → A_m`. -/
def katoNATτ (hc : KatoContinuous T ρ) (m : ℕ) : katoNATA T ρ hc (m + 1) ⟶ katoNATA T ρ hc m :=
  discModHomOfEquivariant _ _ (katoNATLevelRed T ρ m) fun σ x => by
    obtain ⟨t, rfl⟩ := katoNATMk_surjective T ρ (m + 1) x
    rfl

/-- `A_m = T/2^m T` is killed by `2^m`. -/
theorem katoNATA_tors (hc : KatoContinuous T ρ) (m : ℕ) (x : (katoNATA T ρ hc m).obj.V) :
    (2 ^ m : ℕ) • x = 0 := by
  obtain ⟨t, rfl⟩ := katoNATMk_surjective T ρ m x
  change (2 ^ m : ℕ) • (Submodule.Quotient.mk t : T ⧸ katoNATPow T m) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← Nat.cast_smul_eq_nsmul ℤ_[2],
    Nat.cast_pow, Nat.cast_ofNat]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- **Kato's `𝐇^q(T)` built from `T`, natural action**:
`lim_n lim_m H^q(Y_n, j_{n*} π_n^{-1} galoisSheaf (T/2^m T))` (`katoNAHMod`). -/
abbrev katoNATH (hc : KatoContinuous T ρ) (q : ℕ) : Type :=
  katoNAHMod M q (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)

/-- `𝐇^q(T)` as a `KatoLam`-module through `katoFullEquiv`. -/
instance katoNATHModuleLam (hc : KatoContinuous T ρ) (q : ℕ) : Module KatoLam (katoNATH M T ρ hc q) :=
  katoNAHModuleLam M q (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)

/-- **(12.2.1), built from `T`.** Kato's hypotheses on `T` (p. 220, `KatoGlobalTHyp`) imply (12.2.1)
("𝐇^q(T) = 0 if q ≠ 1, 2 and 𝐇¹(T) and 𝐇²(T) are finitely generated ℤ_p[[G_∞]]-modules", the
conclusion `Kato1221`, unchanged) for `𝐇^q(T) = katoNATH M T ρ _ q`. -/
def KatoNAProp1221 : Prop :=
  ∀ hT : KatoGlobalTHyp katoGTOmega T ρ, Kato1221 (katoNATH M T ρ hT.cont)

/-- **(12.2.2), built from `T`.** Kato's hypotheses on `T` imply (12.2.2) ("For any prime ideal 𝔮 of
ℤ_p[[G_∞]] of height 0 (so ℤ_p[[G_∞]]_𝔮 is a field), dim(𝐇¹(T)_𝔮) − dim(𝐇²(T)_𝔮) =
rank_{ℤ_p}(T⁻) where T^± is the part of T on which the complex conjugation acts by ±1", the
conclusion `Kato1222`, unchanged) for `𝐇^q(T) = katoNATH M T ρ _ q`, with
`rank_{ℤ_p}(T⁻) = finrank_{ℤ₂} ker(1 + ρ c)`, `c` a complex conjugation (e.g. `qbConj`). -/
def KatoNAProp1222 (c : katoGTOmega ≃ₐ[ℚ] katoGTOmega) : Prop :=
  ∀ hT : KatoGlobalTHyp katoGTOmega T ρ,
    Kato1222 (katoNATH M T ρ hT.cont) (Module.finrank ℤ_[2] (LinearMap.ker (1 + ρ c)))

/-- **(12.2.3), rank built from `T`.** Kato's local hypotheses on `T` imply (12.2.3) (the conclusion
`Kato1223`, unchanged) for the local object `Hloc q = 𝐇^q_loc(T) = lim←_n H^q(ℚ_p(ζ_{p^n}), T)`
(a parameter here), with `rank_{ℤ_p}(T) = finrank_{ℤ₂} T`. -/
def KatoNAProp1223 (Ω₂ : Type) [Field Ω₂] [Algebra ℚ_[2] Ω₂] (T₂ : Type) [AddCommGroup T₂]
    [Module ℤ_[2] T₂] (ρ₂ : (Ω₂ ≃ₐ[ℚ_[2]] Ω₂) →* (T₂ →ₗ[ℤ_[2]] T₂)) (Hloc : ℕ → Type)
    [∀ q, AddCommGroup (Hloc q)] [∀ q, Module KatoLam (Hloc q)] : Prop :=
  KatoLocalTHyp Ω₂ T₂ ρ₂ → Kato1223 Hloc (Module.finrank ℤ_[2] T₂)

end FromT

section DiscIso

variable {X Y : DiscMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}

/-- An equivariant additive isomorphism of discrete modules. -/
def katoNADiscIso (e : X.obj.V ≃+ Y.obj.V)
    (he : ∀ g x, e ((X.obj.ρ g).asHom.hom x) = (Y.obj.ρ g).asHom.hom (e x)) : X ≅ Y where
  hom := DiscMod.homMk
    { hom := AddCommGrpCat.ofHom e.toAddMonoidHom
      comm := fun g => by
        ext x
        exact he g x }
  inv := DiscMod.homMk
    { hom := AddCommGrpCat.ofHom e.symm.toAddMonoidHom
      comm := fun g => by
        ext y
        apply e.injective
        change e (e.symm ((Y.obj.ρ g).asHom.hom y)) = e ((X.obj.ρ g).asHom.hom (e.symm y))
        rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] }
  hom_inv_id := by
    ext x
    exact e.symm_apply_apply x
  inv_hom_id := by
    ext y
    exact e.apply_symm_apply y

theorem katoNADiscIso_hom_apply (e : X.obj.V ≃+ Y.obj.V)
    (he : ∀ g x, e ((X.obj.ρ g).asHom.hom x) = (Y.obj.ρ g).asHom.hom (e x)) (x : X.obj.V) :
    (katoNADiscIso e he).hom.hom.hom x = e x :=
  rfl

end DiscIso

end ZInQ.Manuscript.RC.KatoSupport
