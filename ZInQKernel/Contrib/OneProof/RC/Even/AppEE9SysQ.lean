import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9ConeNat
import ZInQKernel.Contrib.OneProof.GaloisConeLevels

/-! # The six-term systems `sysQ q` and the positive complex

For a six-term datum `D` (profinite `D.G`, finite real subgroup `D.Hreal`) and a tower `T` of discrete
`D.G`-modules, the six-term lane's system `T.sysQ q` has levels `Ext^q_{D.G}(ℤ, Q(T.A n))`,
`Q = coindQuot D.Hreal`. Given any natural comparison `Ext^r(ℤ, N) ≃+ H^r_cts(D.G, N)` (an
`ExtContNat`; lane (a)'s `milneADTExtContCohNat_holds` provides one), this file identifies these levels
with `H^{q+1}` of the positive complex `C⁺(T.A n) = posComplex (T.A n) D.Hreal`, compatibly with the
transitions, and passes to the limit.

PROVED:
* `levQ e q n : Ext^q(ℤ, Q(T.A n)) ≃+ H^{q+1}(C⁺(T.A n))` and `levQ_naturality`;
* `posSys e q h1 h3 : FinSys` (levels `H^{q+1}(C⁺(T.A n))`, transitions `H^{q+1}(posMap (T.u n))`);
* **`sysQPosEquiv e q h1 h3 : (T.sysQ q h1 h3).L ≃ₗ[ℤ_[2]] (posSys e q h1 h3).L`**.
At `q = 0` this is `H⁰(G, Q) = H¹(C⁺)` (the `P` of the six-term data), at `q = 1` it is
`H¹(G, Q) = H²(C⁺)` (the `H2p`).
-/

noncomputable section

open CategoryTheory Limits ZInQ.Contrib.HochschildSerre ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.TopDegreeDescent

namespace ZInQ.Manuscript.RC.Even.AppE

/-- A natural comparison `Ext^r(ℤ, N) ≃+ H^r_cts(G, N)` (the data of `MilneADTExtContCohNat`). -/
structure ExtContNat (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [HasExt.{0} (DiscMod G)] where
  /-- the comparison -/
  e : ∀ (N : DiscMod G) (r : ℕ),
    Abelian.Ext.{0} (trivialZDisc G) N r ≃+ continuousCohomology r ((discModToTopRep G).obj N)
  /-- naturality -/
  nat : ∀ {N N' : DiscMod G} (f : N ⟶ N') (r : ℕ) (ξ : Abelian.Ext.{0} (trivialZDisc G) N r),
    e N' r (ξ.comp (Abelian.Ext.mk₀ f) (add_zero r)) =
      ContinuousCohomology.map (ContinuousMonoidHom.id G) ((discModToTopRep G).map f) r (e N r ξ)

/-- Lane (a)'s theorem gives an `ExtContNat` (a choice). -/
theorem nonempty_extContNat (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [HasExt.{0} (DiscMod G)] :
    Nonempty (ExtContNat G) := by
  obtain ⟨e, he⟩ := milneADTExtContCohNat_holds.{0} G
  exact ⟨⟨e, he⟩⟩

section Levels

variable {D : GSData} (T : GSTower D) [CompactSpace D.G] [TotallyDisconnectedSpace D.G]
  [T2Space D.G] (E : ExtContNat D.G)

/-- `H^{q+1}(C⁺(T.A n))`. -/
abbrev posLev (q : ℕ) (n : ℕ) : ModuleCat ℤ :=
  (mapFiber (resMapD D.Hreal (T.A n))).homology ((q : ℤ) + 1)

/-- **The level comparison** `Ext^q(ℤ, Q(T.A n)) ≃+ H^{q+1}(C⁺(T.A n))`. -/
def levQ (q n : ℕ) : D.H q (D.quotR (T.A n)) ≃+ posLev T q n :=
  (E.e (D.quotR (T.A n)) q).trans
    (((cochainsZHomologyIso ((discModToTopRep D.G).obj (D.quotR (T.A n))) q).symm ≪≫
      posCoindIso D.Hreal (T.A n) q).toLinearEquiv.toAddEquiv)

/-- The transition of `posLev`. -/
def posLevT (q n : ℕ) : posLev T q (n + 1) →+ posLev T q n :=
  (HomologicalComplex.homologyMap (posMap D.Hreal (T.u n)) ((q : ℤ) + 1)).hom.toAddMonoidHom

/-- **`levQ` commutes with the transitions.** -/
theorem levQ_naturality (q n : ℕ) (x : D.H q (D.quotR (T.A (n + 1)))) :
    posLevT T q n (levQ T E q (n + 1) x) =
      levQ T E q n (extMap (trivialZDisc D.G) q (coindQuotMap D.Hreal (T.u n)) x) := by
  rw [extMap_apply]
  simp only [levQ, AddEquiv.trans_apply, E.nat]
  set f := coindQuotMap D.Hreal (T.u n)
  set y := E.e (D.quotR (T.A (n + 1))) q x
  have h1 := ConcreteCategory.congr_hom
    (homologyMap_cochainsZMap_comp_iso (ContinuousMonoidHom.id D.G) ((discModToTopRep D.G).map f) q)
    ((cochainsZHomologyIso _ q).inv y)
  have h2 := ConcreteCategory.congr_hom (posCoindIso_naturality D.Hreal (T.u n) (q : ℤ))
    ((cochainsZHomologyIso ((discModToTopRep D.G).obj (D.quotR (T.A (n + 1)))) q).inv y)
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at h1 h2
  change (HomologicalComplex.homologyMap (posMap D.Hreal (T.u n)) ((q : ℤ) + 1))
      ((posCoindIso D.Hreal (T.A (n + 1)) q).hom ((cochainsZHomologyIso _ q).inv y)) =
    (posCoindIso D.Hreal (T.A n) q).hom ((cochainsZHomologyIso _ q).inv
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        (ContinuousCohomology.map (ContinuousMonoidHom.id D.G) ((discModToTopRep D.G).map f) q) y))
  rw [h2, ← h1, Iso.hom_inv_id_apply]
  rfl

section Sys

/-- **The positive-complex system** `n ↦ H^{q+1}(C⁺(T.A n))`, a `FinSys` (finiteness and the exponent
bound transported from `T.sysQ q` along `levQ`). -/
def posSys (q : ℕ) (h1 : D.FiniteCohGS) (h3 : D.FiniteCohReal) : FinSys where
  X n := posLev T q n
  t n := posLevT T q n
  k := T.k
  hk n y := by
    obtain ⟨x, rfl⟩ := (levQ T E q n).surjective y
    rw [← map_nsmul, show 2 ^ T.k n • x = 0 from (T.sysQ q h1 h3).hk n x, map_zero]
  fin n := by
    have : Finite (D.H q (D.quotR (T.A n))) := (T.sysQ q h1 h3).fin n
    exact Finite.of_equiv _ (levQ T E q n).toEquiv

/-- `levQ` as a morphism of systems. -/
def levQHom (q : ℕ) (h1 : D.FiniteCohGS) (h3 : D.FiniteCohReal) :
    FinSys.Hom (T.sysQ q h1 h3) (posSys T E q h1 h3) :=
  FinSys.Hom.mk (fun n => (levQ T E q n).toAddMonoidHom) fun n x => levQ_naturality T E q n x

/-- `levQ⁻¹` as a morphism of systems. -/
def levQHomInv (q : ℕ) (h1 : D.FiniteCohGS) (h3 : D.FiniteCohReal) :
    FinSys.Hom (posSys T E q h1 h3) (T.sysQ q h1 h3) :=
  FinSys.Hom.mk (fun n => (levQ T E q n).symm.toAddMonoidHom) fun n y => by
    obtain ⟨x, rfl⟩ := (levQ T E q (n + 1)).surjective y
    apply (levQ T E q n).injective
    change levQ T E q n ((T.sysQ q h1 h3).t n ((levQ T E q (n + 1)).symm (levQ T E q (n + 1) x))) =
      levQ T E q n ((levQ T E q n).symm (posLevT T q n (levQ T E q (n + 1) x)))
    rw [AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply, levQ_naturality]
    rfl

/-- **`H^q(G, Q) = H^{q+1}(C⁺)` at the limit**: `(T.sysQ q).L ≃ₗ[ℤ_[2]] (posSys q).L`. -/
def sysQPosEquiv (q : ℕ) (h1 : D.FiniteCohGS) (h3 : D.FiniteCohReal) :
    (T.sysQ q h1 h3).L ≃ₗ[ℤ_[2]] (posSys T E q h1 h3).L :=
  LinearEquiv.ofLinearMap (levQHom T E q h1 h3).lim (levQHomInv T E q h1 h3).lim
    (by
      ext y n
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        FinSys.Hom.lim_apply]
      exact (levQ T E q n).apply_symm_apply _)
    (by
      ext x n
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        FinSys.Hom.lim_apply]
      exact (levQ T E q n).symm_apply_apply _)

theorem sysQPosEquiv_apply (q : ℕ) (h1 : D.FiniteCohGS) (h3 : D.FiniteCohReal) (x : (T.sysQ q h1 h3).L)
    (n : ℕ) : (sysQPosEquiv T E q h1 h3 x).1 n = levQ T E q n (x.1 n) :=
  FinSys.Hom.lim_apply _ x n

end Sys

end Levels

end ZInQ.Manuscript.RC.Even.AppE
