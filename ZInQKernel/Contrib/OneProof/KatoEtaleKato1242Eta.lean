import ZInQKernel.Contrib.OneProof.AppEE9MjFree
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoForm

/-! # Kato's Theorem 12.4 (2) for `𝐇¹(T)` with the generic-point sheaf `j_* T`

Source: K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
(2004).
* §8.2, pp. 180–181: for a ring `R` with fraction field `K`, `j : Spec K → Spec R`, and a discrete
  `Gal(K̄/K)`-module `𝔄`, `H^q(R, 𝔄) := H^q(R, j_*(𝔄))`; for a `ℤ_p`-module `T`,
  `H^q(R, T) = lim←_n H^q(R, T/p^n)`.
* §12.2, p. 220: `𝐇^q(T) = lim←_n H^q(ℤ[ζ_{p^n}, 1/p], T)`, the inverse limit with respect to trace maps.
* §12.4 (2), p. 221 (PRINTED): "𝐇¹(T) is a torsion free Λ-module, and 𝐇¹(T) ⊗ ℚ = 𝐇¹(V_{F_λ}(f)) is a
  free Λ ⊗ ℚ-module of rank 1", for a `Gal(ℚ̄/ℚ)`-stable `O_λ`-lattice `T` of `V_{F_λ}(f)`, `f` a newform
  (§12.3), any `p`, here `p = 2`.

This file states that theorem with Kato's coefficient sheaves literally: level `(n, m)` is
`H^q(Y_n, (η_n ≫ j_n)_* Res(T/2^m))`, `Y_n = Spec 𝓞_{K_n}[1/2]`, `𝓞_{K_n} = ℤ[ζ_{2^{n+2}}]`
(`katoKF_ringOfIntegers`), `η_n ≫ j_n : Spec K_n → Y_n` the generic point (`katoKFEtaY`), and
`Res(T/2^m)` the discrete `Gal(Ω/K_n)`-module `T/2^m` (`katoGBRes`). The transitions (traces in `n`,
coefficient maps in `m`) and the action of `Λ` are those of Kato's object `katoNAHMod` carried through
the level isomorphisms `katoKFGenericIso` (`j_{n*} π_n^{-1} galoisSheaf ≅ (η_n ≫ j_n)_* Res`); the
coefficient maps are the maps induced on `H^q(Y_n, (η_n ≫ j_n)_* -)` (`katoEtaTm_eq`).

* `KatoNAProp1242Eta M T ρ` (the printed leaf, not proved here): Kato's hypotheses on `T` give
  `Kato1242` for this object.
* **`katoNAProp1242_of_eta`** (PROVED): `KatoNAProp1242Eta M T ρ → KatoNAProp1242 M T ρ`.

The tower index `n` is Kato's `n + 2`; the two inverse limits agree by cofinality
(`katoKFShiftLimitIso`). Scope of the leaf: see the docstring of `KatoNAProp1242`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Conj

variable {H H' : ℕ → ℕ → Type} [∀ n m, AddCommGroup (H n m)] [∀ n m, AddCommGroup (H' n m)]
  (E : ∀ n m, H' n m ≃+ H n m)

/-- Transitions in the tower direction carried through levelwise isomorphisms. -/
def katoConjTn (tn : ∀ n m, H (n + 1) m →+ H n m) : ∀ n m, H' (n + 1) m →+ H' n m :=
  fun n m => ((E n m).symm.toAddMonoidHom.comp (tn n m)).comp (E (n + 1) m).toAddMonoidHom

/-- Transitions in the coefficient direction carried through levelwise isomorphisms. -/
def katoConjTm (tm : ∀ n m, H n (m + 1) →+ H n m) : ∀ n m, H' n (m + 1) →+ H' n m :=
  fun n m => ((E n m).symm.toAddMonoidHom.comp (tm n m)).comp (E n (m + 1)).toAddMonoidHom

/-- Actions carried through levelwise isomorphisms. -/
def katoConjPsi {Λ : Type} [Ring Λ] (ψ : ∀ n m, Λ →+* AddMonoid.End (H n m)) :
    ∀ n m, Λ →+* AddMonoid.End (H' n m) := fun n m =>
  { toFun := fun l => ((E n m).symm.toAddMonoidHom.comp (ψ n m l)).comp (E n m).toAddMonoidHom
    map_one' := AddMonoidHom.ext fun x => by
      change (E n m).symm (ψ n m 1 (E n m x)) = x
      rw [map_one]
      exact (E n m).symm_apply_apply x
    map_mul' := fun l l' => AddMonoidHom.ext fun x => by
      change (E n m).symm (ψ n m (l * l') (E n m x)) =
        (E n m).symm (ψ n m l (E n m ((E n m).symm (ψ n m l' (E n m x)))))
      rw [AddEquiv.apply_symm_apply, map_mul]
      rfl
    map_zero' := AddMonoidHom.ext fun x => by
      change (E n m).symm (ψ n m 0 (E n m x)) = 0
      rw [map_zero]
      exact map_zero (E n m).symm
    map_add' := fun l l' => AddMonoidHom.ext fun x => by
      change (E n m).symm (ψ n m (l + l') (E n m x)) =
        (E n m).symm (ψ n m l (E n m x)) + (E n m).symm (ψ n m l' (E n m x))
      rw [map_add]
      exact map_add (E n m).symm _ _ }

/-- The levelwise isomorphisms intertwine the carried data with the original data. -/
theorem katoConj_isHom {Λ : Type} [Ring Λ] (tn : ∀ n m, H (n + 1) m →+ H n m)
    (tm : ∀ n m, H n (m + 1) →+ H n m) (ψ : ∀ n m, Λ →+* AddMonoid.End (H n m)) :
    KatoKOIsHom (tn := katoConjTn E tn) (tm := katoConjTm E tm) (ψ := katoConjPsi E ψ)
      (tn' := tn) (tm' := tm) (ψ' := ψ) fun n m => (E n m).toAddMonoidHom where
  fst _ _ _ := ((E _ _).apply_symm_apply _).symm
  snd _ _ _ := ((E _ _).apply_symm_apply _).symm
  act _ _ _ _ := (E _ _).apply_symm_apply _

end Conj

variable (M : ℕ) [NeZero M] (q : ℕ)

/-- `H^q(Y_n, -)`, `Y_n = Spec 𝓞_{K_n}[1/2]`. -/
abbrev katoEtaHqYn (n : ℕ) : EtaleAb (katoTowYn n) ⥤ AddCommGrpCat.{0} :=
  etaleK16DegreeZeroFunctor _ ⋙ DerivedCategory.Plus.Q ⋙
    (etaleGamma (katoTowYn n)).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
      DerivedCategory.homologyFunctor AddCommGrpCat.{0} q

/-- Kato's coefficient sheaf `(η_n ≫ j_n)_* Res(-)` on `Y_n`. -/
abbrev katoEtaSheaf (n : ℕ) :
    DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) ⥤ EtaleAb (katoTowYn n) :=
  katoGBRes n ⋙ galoisSheaf (katoKFEtaY n M) katoGTOmega

section Objects

variable (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (t : ∀ m, A (m + 1) ⟶ A m)

/-- **Kato's level** `(n, m)`: `H^q(Y_n, (η_n ≫ j_n)_* Res A_m)`. -/
abbrev katoEtaLevel (n m : ℕ) : AddCommGrpCat.{0} :=
  (katoEtaHqYn q n).obj ((katoEtaSheaf M n).obj (A m))

/-- The level isomorphism with `katoKOLevel`, from `katoKFGenericIso`. -/
def katoEtaLevelIso (n m : ℕ) : katoEtaLevel M q A n m ≅ katoKOLevel M q A n m :=
  ((katoEtaHqYn q n).mapIso ((katoKFGenericIso n M).app (A m))).symm

/-- The level isomorphisms as additive equivalences. -/
def katoEtaE (n m : ℕ) : katoEtaLevel M q A n m ≃+ katoKOLevel M q A n m :=
  (katoEtaLevelIso M q A n m).addCommGroupIsoToAddEquiv

/-- Traces in the tower direction. -/
def katoEtaTn : ∀ n m, katoEtaLevel M q A (n + 1) m →+ katoEtaLevel M q A n m :=
  katoConjTn (katoEtaE M q A) (katoKOTn M q A)

/-- Coefficient maps. -/
def katoEtaTm : ∀ n m, katoEtaLevel M q A n (m + 1) →+ katoEtaLevel M q A n m :=
  katoConjTm (katoEtaE M q A) (katoKOTm M q A t)

/-- The coefficient maps are induced by `A_{m+1} → A_m` on `H^q(Y_n, (η_n ≫ j_n)_* -)`. -/
theorem katoEtaTm_eq (n m : ℕ) (x : katoEtaLevel M q A n (m + 1)) :
    katoEtaTm M q A t n m x = ((katoEtaHqYn q n).map ((katoEtaSheaf M n).map (t m))).hom x := by
  have key : (katoKFGenericIso n M).inv.app (A (m + 1)) ≫
      (galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoFullOpen (Kn n) M) AddCommGrpCat.{0}).map (t m) ≫
        (katoKFGenericIso n M).hom.app (A m) = (katoEtaSheaf M n).map (t m) := by
    rw [(katoKFGenericIso n M).hom.naturality, Iso.inv_hom_id_app_assoc]
  change ((katoEtaHqYn q n).map ((katoKFGenericIso n M).hom.app (A m))).hom
      (((katoEtaHqYn q n).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoFullOpen (Kn n) M) AddCommGrpCat.{0}).map (t m))).hom
        (((katoEtaHqYn q n).map ((katoKFGenericIso n M).inv.app (A (m + 1)))).hom x)) = _
  rw [← key, Functor.map_comp, Functor.map_comp]
  rfl

variable {A} (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- The action of `Λ` on Kato's levels. -/
def katoEtaPsi : ∀ n m, fullIwasawaRing →+* AddMonoid.End (katoEtaLevel M q A n m) :=
  katoConjPsi (katoEtaE M q A) (katoNAKatoPsi M q hA)

theorem katoEta_isHom :
    KatoKOIsHom (tn := katoEtaTn M q A) (tm := katoEtaTm M q A t) (ψ := katoEtaPsi M q hA)
      (tn' := katoKOTn M q A) (tm' := katoKOTm M q A t) (ψ' := katoNAKatoPsi M q hA)
      fun n m => (katoEtaE M q A n m).toAddMonoidHom :=
  katoConj_isHom _ _ _ _

theorem katoEta_compat :
    KatoKOCompat (katoEtaTn M q A) (katoEtaTm M q A t) (katoEtaPsi M q hA) :=
  katoKOCompat_of_equiv _ _ _ (katoEtaE M q A) (katoEta_isHom M q t hA)
    (katoNAKato_compat M q t hA)

/-- **Kato's global object with generic-point coefficient sheaves**,
`lim_n lim_m H^q(Y_n, (η_n ≫ j_n)_* Res A_m)`, as a `Λ`-module. -/
def katoEtaHMod : ModuleCat.{0} fullIwasawaRing := katoKODblMod (katoEta_compat M q t hA)

/-- The identification with `katoNAHMod`, as `Λ`-modules. -/
def katoEtaHModIso : katoEtaHMod M q t hA ≅ katoNAHMod M q t hA :=
  katoKODblIso (katoEta_compat M q t hA) (katoNAKato_compat M q t hA) (katoEtaE M q A)
    (katoEta_isHom M q t hA)

end Objects

/-- **`Kato1242` is invariant under a `KatoLam`-linear isomorphism in degree one.** -/
theorem kato1242_of_linearEquiv {H H' : ℕ → Type} [∀ q, AddCommGroup (H q)]
    [∀ q, Module KatoLam (H q)] [∀ q, AddCommGroup (H' q)] [∀ q, Module KatoLam (H' q)]
    (e : H 1 ≃ₗ[KatoLam] H' 1) (h : Kato1242 H') : Kato1242 H := by
  have := h.torsionFree
  obtain ⟨e'⟩ := h.rationalFree
  refine ⟨⟨fun r hr x y hxy => e.injective (Module.IsTorsionFree.isSMulRegular hr ?_)⟩, ?_⟩
  · change r • e x = r • e y
    rw [← map_smul, ← map_smul]
    exact congrArg e hxy
  · exact ⟨IsLocalizedModule.mapEquiv (Submonoid.powers (2 : KatoLam))
      (LocalizedModule.mkLinearMap (Submonoid.powers (2 : KatoLam)) (H 1))
      (LocalizedModule.mkLinearMap (Submonoid.powers (2 : KatoLam)) (H' 1))
      (Localization.Away (2 : KatoLam)) e ≪≫ₗ e'⟩

section FromT

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T] (ρ : Gal(katoGTOmega/ℚ) →* T →ₗ[ℤ_[2]] T)

/-- **Kato's `𝐇^q(T)`** (§8.2, §12.2): `lim_n lim_m H^q(ℤ[ζ_{2^{n+2}}, 1/2], j_*(T/2^m T))`, `j` the
generic point. -/
abbrev katoNATHEta (hc : KatoContinuous T ρ) (q : ℕ) : Type :=
  katoEtaHMod M q (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)

/-- `𝐇^q(T)` as a `KatoLam`-module through `katoFullEquiv` (not an instance). -/
abbrev katoNATHEtaModuleLam (hc : KatoContinuous T ρ) (q : ℕ) :
    Module KatoLam (katoNATHEta M T ρ hc q) :=
  Module.compHom (katoNATHEta M T ρ hc q) katoFullEquiv.toRingHom

/-- **Kato, Theorem 12.4 (2), p. 221** (the printed leaf): for `T` satisfying Kato's hypotheses,
"𝐇¹(T) is a torsion free Λ-module, and 𝐇¹(T) ⊗ ℚ … is a free Λ ⊗ ℚ-module of rank 1", for Kato's
`𝐇¹(T) = katoNATHEta M T ρ _ 1`. -/
def KatoNAProp1242Eta : Prop :=
  ∀ hT : KatoGlobalTHyp katoGTOmega T ρ,
    @Kato1242 (katoNATHEta M T ρ hT.cont) _ (katoNATHEtaModuleLam M T ρ hT.cont)

/-- **The printed leaf gives `KatoNAProp1242`** (PROVED). -/
theorem katoNAProp1242_of_eta (h : KatoNAProp1242Eta M T ρ) : KatoNAProp1242 M T ρ := by
  intro hT
  let _ : ∀ q, Module KatoLam (katoNATHEta M T ρ hT.cont q) := katoNATHEtaModuleLam M T ρ hT.cont
  let e₀ := (katoEtaHModIso M 1 (katoNATτ T ρ hT.cont) (katoNATA_tors T ρ hT.cont)).toLinearEquiv
  let e : katoNATH M T ρ hT.cont 1 ≃ₗ[KatoLam] katoNATHEta M T ρ hT.cont 1 :=
    { e₀.symm.toAddEquiv with
      map_smul' := fun r y => e₀.symm.map_smul (katoFullEquiv r) y }
  exact kato1242_of_linearEquiv e (h hT)

end FromT

end ZInQ.Manuscript.RC.KatoSupport
