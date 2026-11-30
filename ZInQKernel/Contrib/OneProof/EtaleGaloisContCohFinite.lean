import ZInQKernel.Contrib.OneProof.EtaleGaloisCqTwo

/-! # Finiteness of the continuous cohomology of `G_S` in degrees one and two

For `G_S = GS (k16S M₀)` and a finite discrete `G_S`-module `M` killed by a power of `2`
(`M` an abelian group with the discrete topology and a continuous action), the continuous
cohomology `H^q_cts(G_S, M)` (Mathlib's `continuousCohomology q` of
`TauCeti.ofDiscreteModule ℤ (GS (k16S M₀)) M`) is finite for `q = 1, 2` (`contCohFinite_one`,
`contCohFinite_two`).

Proof: `M` is the underlying group of a discrete module `N_M` (`discreteModOfModule`) of
`2`-power order (`isFiniteTwoPower_discreteModOfModule`). By the finiteness statement of Milne,
ADT (2nd ed.), II, Theorem 2.13(a), p. 174 (`ADTII213aGlobal`), `H^q(U, F_{N_M})` is finite; by the
bijectivity of the canonical map (`etaleGaloisCqBij_one`, `etaleGaloisCqBij_two`), so is
`Ext^q(ℤ, N_M)`; by `milneADTExtContCohNat_holds`, so is `H^q_cts` of `discModToTopRep N_M`.
That representation and `TauCeti.ofDiscreteModule ℤ (GS (k16S M₀)) M` have the same underlying
module and action; their topologies are both discrete but are different instances, so they are
identified by the identity maps in both directions, which induce mutually inverse maps on
continuous cohomology (`finite_continuousCohomology_of_retract`).

The printed instances of ADT II 2.9 enter as in `etaleGaloisCqBij_one` (degree one, at
`N_M`) and `etaleGaloisCqBij_two` (degree one at the finite coinduced modules, degree two at
`N_M`). -/

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Contrib.GaloisPT ZInQ.Contrib.MilneII29Printed ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.K16Finiteness ZInQ.Contrib.HochschildSerre
  ZInQ.Manuscript.RC.Even.AppE

section Generic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A continuous map of representations with a left inverse induces an injection on continuous
cohomology; so finiteness of the target's cohomology gives finiteness of the source's. -/
theorem finite_continuousCohomology_of_retract {X Y : TopRep ℤ G} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : f ≫ g = 𝟙 X) (n : ℕ) (hY : Finite (continuousCohomology n Y)) :
    Finite (continuousCohomology n X) := by
  have key : ContinuousCohomology.map (ContinuousMonoidHom.id G) f n ≫
      ContinuousCohomology.map (ContinuousMonoidHom.id G) g n = 𝟙 _ :=
    (ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) f g
      n).symm.trans ((congrArg (fun φ => ContinuousCohomology.map (ContinuousMonoidHom.id G) φ n)
        hfg).trans (ContinuousCohomology.map_id X n))
  refine Finite.of_injective (ContinuousCohomology.map (ContinuousMonoidHom.id G) f n).hom
    fun a b hab => ?_
  have ha := ConcreteCategory.congr_hom key a
  have hb := ConcreteCategory.congr_hom key b
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at ha hb
  rw [← ha, ← hb]
  exact congrArg _ hab

variable (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

omit [IsTopologicalGroup G] in
/-- The discrete module with underlying group `M` and the given action. -/
def discreteModOfModule : DiscMod G :=
  DiscMod.mk
    { V := AddCommGrpCat.of M
      ρ :=
        { toFun := fun g => End.of (AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x : M => g • x) (smul_add g)))
          map_one' := by
            ext x
            exact one_smul G x
          map_mul' := fun a b => by
            ext x
            exact mul_smul a b x } }
    (fun x => (isOpen_discrete {x}).preimage
      (continuous_id.smul (continuous_const : Continuous fun _ : G => (x : M))))

omit [IsTopologicalGroup G] in
/-- The underlying group of `discreteModOfModule M` is `M`. -/
theorem discreteModOfModule_V : ((discreteModOfModule (G := G) M).obj.V : Type) = M := rfl

omit [IsTopologicalGroup G] in
/-- `discreteModOfModule M` has `2`-power order when `M` is finite and killed by a power
of `2`. -/
theorem isFiniteTwoPower_discreteModOfModule [Finite M]
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0) :
    IsFiniteTwoPower (H := G) (discreteModOfModule (G := G) M) := by
  obtain ⟨k, hk⟩ := hM
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (Multiplicative M) := fun g =>
    ⟨k, Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_one]; exact hk _)⟩
  have : Finite (Multiplicative M) := inferInstanceAs (Finite M)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hp
  exact ⟨inferInstanceAs (Finite M), n, hn⟩

end Generic

section Bridge

attribute [local instance] instAddCommGroupDiscModCarrier instTopologicalSpaceDiscModCarrier
  instDiscreteTopologyDiscModCarrier instDistribMulActionDiscModCarrier

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- The identity of `M`, from `TauCeti.ofDiscreteModule ℤ G M` to the representation of the
discrete module `discreteModOfModule M`. -/
def toDiscModToTopRep :
    TauCeti.ofDiscreteModule ℤ G M ⟶ (discModToTopRep G).obj (discreteModOfModule M) :=
  TauCeti.ofDiscreteModuleMap (N := DiscModCarrier G (discreteModOfModule M))
    (AddMonoidHom.id M).toIntLinearMap fun _ _ => rfl

/-- The identity of `M`, in the other direction. -/
def ofDiscModToTopRep :
    (discModToTopRep G).obj (discreteModOfModule M) ⟶ TauCeti.ofDiscreteModule ℤ G M :=
  TauCeti.ofDiscreteModuleMap (M := DiscModCarrier G (discreteModOfModule M))
    (AddMonoidHom.id M).toIntLinearMap fun _ _ => rfl

omit [IsTopologicalGroup G] in
theorem toDiscModToTopRep_comp :
    toDiscModToTopRep M ≫ ofDiscModToTopRep M = 𝟙 (TauCeti.ofDiscreteModule ℤ G M) := by
  ext x
  rfl

/-- Finiteness of `Ext^q(ℤ, N_M)` gives finiteness of `H^q_cts(G, M)`. -/
theorem finite_continuousCohomology_of_ext [CompactSpace G] [TotallyDisconnectedSpace G]
    [HasExt.{1} (DiscMod G)] (q : ℕ)
    (h : Finite (Ext.{1} (trivialZDisc G) (discreteModOfModule (G := G) M) q)) :
    Finite (continuousCohomology q (TauCeti.ofDiscreteModule ℤ G M)) := by
  obtain ⟨e, -⟩ := milneADTExtContCohNat_holds.{1} G
  have h' : Finite (continuousCohomology q ((discModToTopRep G).obj (discreteModOfModule M))) :=
    Finite.of_equiv _ (e (discreteModOfModule M) q).toEquiv
  exact finite_continuousCohomology_of_retract (toDiscModToTopRep M) (ofDiscModToTopRep M)
    (toDiscModToTopRep_comp M) q h'

end Bridge

section K16

variable (M₀ : ℕ) [NeZero M₀]

/-- Finiteness of `H^q_cts(G_S, M)` from bijectivity of the canonical map in degree `q` at
`discreteModOfModule M` and the finiteness statement ADT II 2.13(a). -/
theorem contCohFinite_of_bij (hFin : ADTII213aGlobal) (q : ℕ)
    {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GS (k16S M₀)) M] [ContinuousSMul (GS (k16S M₀)) M] [Finite M]
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0)
    (hB : EtaleGaloisCqBij M₀ (etaleGaloisExactE M₀) (discreteModOfModule M) q) :
    Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology q (TauCeti.ofDiscreteModule ℤ (GS (k16S M₀)) M))) := by
  have hN := isFiniteTwoPower_discreteModOfModule (G := GS (k16S M₀)) M hM
  have hH : Finite (Sheaf.H ((k16SModuleSheaf M₀).obj (discreteModOfModule M)) q) :=
    hFin ℚ M₀ (NeZero.ne M₀) _ (galoisSheafLocallyConstant M₀ _ hN) q
  have hExt : Finite (Ext (trivialZS (GS (k16S M₀))) (discreteModOfModule M) q) :=
    Finite.of_injective _ (hB hN).1
  have : HasExt.{1} (DiscMod (GS (k16S M₀))) := DiscreteModCat.instHasExt (GS (k16S M₀))
  exact finite_continuousCohomology_of_ext M q hExt

/-- **`H¹_cts(G_S, M)` is finite** for a finite discrete `G_S`-module `M` killed by a power of
`2`, from ADT II 2.13(a) and the printed instance of ADT II 2.9 in degree `1`. -/
theorem contCohFinite_one (hFin : ADTII213aGlobal)
    (hP1 : ∀ (N : DiscreteModCat (GS (k16S M₀))) (hN : IsFiniteTwoPower N),
      MilneADTII29Printed M₀ ((k16SModuleSheaf M₀).obj N) (galoisSheafLocallyConstant M₀ N hN) N
        (k16GenericStalk_nonempty M₀ N) 1)
    {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GS (k16S M₀)) M] [ContinuousSMul (GS (k16S M₀)) M] [Finite M]
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0) :
    Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ (GS (k16S M₀)) M))) :=
  contCohFinite_of_bij M₀ hFin 1 hM (etaleGaloisCqBij_one M₀ hFin hP1 _)

/-- **`H²_cts(G_S, M)` is finite** for a finite discrete `G_S`-module `M` killed by a power of
`2`, from ADT II 2.13(a) and the printed instances of ADT II 2.9 in degrees `1` and `2`. -/
theorem contCohFinite_two (hFin : ADTII213aGlobal)
    (hP1 : ∀ (N : DiscreteModCat (GS (k16S M₀))) (hN : IsFiniteTwoPower N),
      MilneADTII29Printed M₀ ((k16SModuleSheaf M₀).obj N) (galoisSheafLocallyConstant M₀ N hN) N
        (k16GenericStalk_nonempty M₀ N) 1)
    (hP2 : ∀ (N : DiscreteModCat (GS (k16S M₀))) (hN : IsFiniteTwoPower N),
      MilneADTII29Printed M₀ ((k16SModuleSheaf M₀).obj N) (galoisSheafLocallyConstant M₀ N hN) N
        (k16GenericStalk_nonempty M₀ N) 2)
    {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GS (k16S M₀)) M] [ContinuousSMul (GS (k16S M₀)) M] [Finite M]
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0) :
    Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 2 (TauCeti.ofDiscreteModule ℤ (GS (k16S M₀)) M))) :=
  contCohFinite_of_bij M₀ hFin 2 hM (etaleGaloisCqBij_two M₀ hFin hP1 hP2 _)

end K16

end ZInQ.Contrib.EtaleGaloisComparison
