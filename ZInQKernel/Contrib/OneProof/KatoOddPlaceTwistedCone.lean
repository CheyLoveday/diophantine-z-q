import ZInQKernel.Contrib.OneProof.KatoOddPlaceFrobeniusCone
import ZInQKernel.Contrib.OneProof.HochschildSerreTwistedCoefficients

/-! # The K16 local cone at an odd place with coefficients twisted by an unramified module

Notation as in `KatoOddPlaceFrobeniusCone`: `v` a deleted odd place, `D = D_v`, `I = I_v`,
`F = katoOddPlaceFrob K v Ω Ω' ∈ D ⧸ I`. Let `P` be a discrete `D ⧸ I`-module whose underlying
group is a finite free `ℤ`-module (inflated to `D`, so `I` acts trivially: the inactive case),
and `s = ρ_P(F)`. For a discrete `D`-module `N` killed by `2 ^ k`, with `W_N = H¹(I, N)`:

* `katoOddPlaceTwistW : H¹(I, N ⊗ P) ≅ W_N ⊗ P` as discrete `D ⧸ I`-modules, natural in `N`,
  and the Frobenius of the left side corresponds to `F_N ⊗ s` (`katoOddPlaceTwistW_frob`,
  `frobSub_tensObj_tmul`);
* `katoOddPlace_twistedLocalCone`: `H²(D, N ⊗ P) ≅ coker(F_N ⊗ s - 1)`,
  `H¹(Cone) ≅ ker(F_N ⊗ s - 1)`, `H²(Cone) ≅ coker(F_N ⊗ s - 1)` on `W_N ⊗ P`, and
  `H^q(Cone) = 0` for `q ≠ 1, 2`, where `Cone` is the cone of the Hochschild–Serre inflation for
  `N ⊗ P`.

For the manuscript's finite-level coefficients `T/2^k ⊗ ℤ/2^k[Γ_n]`, take `N = T/2^k` and
`P = ℤ[Γ_n]` (a permutation lattice on which `F` acts by `σ_v⁻¹`): then
`N ⊗_ℤ P = N ⊗_{ℤ/2^k} ℤ/2^k[Γ_n]`.
-/

open CategoryTheory Limits NumberField IsLocalRing TensorProduct DerivedCategory
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients

noncomputable section

universe w u

namespace ZInQ.Contrib.DiscreteTensor

lemma tensObj_two_pow_smul {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N Y : DiscMod G) (k : ℕ) (hN : ∀ x : N.obj.V, 2 ^ k • x = 0) :
    ∀ t : (tensObj N Y).obj.V, 2 ^ k • t = 0 := by
  have key : ∀ t : N.obj.V ⊗[ℤ] Y.obj.V, 2 ^ k • t = 0 := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul n y => rw [TensorProduct.smul_tmul', hN n, TensorProduct.zero_tmul]
    | add a b ha hb => rw [smul_add, ha, hb, add_zero]
  exact key

end ZInQ.Contrib.DiscreteTensor

namespace ZInQ.Manuscript.RC.KatoSupport

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable (P : DiscMod (katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω'))
  [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]

/-- `N ⊗ P` as a discrete `D_v`-module (`I_v` acting trivially on `P`). -/
abbrev katoOddPlaceTwist (N : DiscMod (katoOddPlaceD K v Ω Ω')) : DiscMod (katoOddPlaceD K v Ω Ω') :=
  tensObj N ((inflationFunctor (katoOddPlaceI K v Ω Ω')).obj P)

/-- **`H¹(I_v, N ⊗ P) ≅ H¹(I_v, N) ⊗ P`** as discrete `D_v ⧸ I_v`-modules. -/
def katoOddPlaceTwistW (N : DiscMod (katoOddPlaceD K v Ω Ω')) :
    subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (katoOddPlaceTwist K v Ω Ω' P N) ≅
      tensObj (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N) P :=
  subgroupCohTensIsoApp (katoOddPlaceI K v Ω Ω') P 1 N

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- Naturality of `katoOddPlaceTwistW` in `N`. -/
lemma katoOddPlaceTwistW_naturality {N N' : DiscMod (katoOddPlaceD K v Ω Ω')} (f : N ⟶ N') :
    (subgroupCohFunctor (katoOddPlaceI K v Ω Ω') 1).map
        (tensMap f ((inflationFunctor (katoOddPlaceI K v Ω Ω')).obj P)) ≫
        (katoOddPlaceTwistW K v Ω Ω' P N').hom =
      (katoOddPlaceTwistW K v Ω Ω' P N).hom ≫
        tensMap ((subgroupCohFunctor (katoOddPlaceI K v Ω Ω') 1).map f) P :=
  subgroupCohTensIso_naturality (katoOddPlaceI K v Ω Ω') P 1 f

/-- **Frobenius on `H¹(I_v, N ⊗ P)` corresponds to `F_N ⊗ s`**, `s = ρ_P(F)`. -/
lemma katoOddPlaceTwistW_frob (N : DiscMod (katoOddPlaceD K v Ω Ω'))
    (x : (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (katoOddPlaceTwist K v Ω Ω' P N)).obj.V) :
    (katoOddPlaceTwistW K v Ω Ω' P N).hom.hom.hom.hom
        (((subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (katoOddPlaceTwist K v Ω Ω' P N)).obj.ρ
          (katoOddPlaceFrob K v Ω Ω')).asHom.hom x) =
      TensorProduct.map (rhoL (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N).obj
          (katoOddPlaceFrob K v Ω Ω')) (rhoL P.obj (katoOddPlaceFrob K v Ω Ω'))
        ((katoOddPlaceTwistW K v Ω Ω' P N).hom.hom.hom.hom x) :=
  subgroupCohTensIso_frob (katoOddPlaceI K v Ω Ω') P 1 N _ x

omit [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V] in
/-- `F - 1` on `W ⊗ P` is `F_W ⊗ s - 1`. -/
lemma frobSub_tensObj_tmul (W : DiscMod (katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω'))
    (w : W.obj.V) (p : P.obj.V) :
    ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app (tensObj W P)).hom (w ⊗ₜ p) =
      (W.obj.ρ (katoOddPlaceFrob K v Ω Ω')).asHom.hom w ⊗ₜ
        (P.obj.ρ (katoOddPlaceFrob K v Ω Ω')).asHom.hom p - w ⊗ₜ p := rfl

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

section Twisted

variable (N : DiscMod (katoOddPlaceD K v Ω Ω')) (k : ℕ) (hN : ∀ x : N.obj.V, 2 ^ k • x = 0)

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V] [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
include hN in
lemma katoOddPlaceTwist_two_pow : ∀ x : (katoOddPlaceTwist K v Ω Ω' P N).obj.V, 2 ^ k • x = 0 :=
  tensObj_two_pow_smul N _ k hN

/-- **`H²(D_v, N ⊗ P) ≅ coker(F_N ⊗ s - 1 : W_N ⊗ P → W_N ⊗ P)`.** -/
def katoOddPlaceTwistH2Iso :
    groupCoh (katoOddPlaceD K v Ω Ω') 2 (katoOddPlaceTwist K v Ω Ω' P N) ≅
      cokernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (tensObj (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N) P)) :=
  katoOddPlaceH2FrobCokerIso K v Ω Ω' _ k (katoOddPlaceTwist_two_pow K v Ω Ω' P N k hN) ≪≫
    frobCokerTensIso (katoOddPlaceI K v Ω Ω') P 1 N _

/-- **`H¹(Cone) ≅ ker(F_N ⊗ s - 1 : W_N ⊗ P → W_N ⊗ P)`** for the cone of the
Hochschild–Serre inflation of `N ⊗ P`. -/
def katoOddPlaceTwistConeH1Iso :
    (homologyFunctor AddCommGrpCat.{u} 1).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω')
          (katoOddPlaceTwist K v Ω Ω' P N))).obj₃ ≅
      kernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (tensObj (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N) P)) :=
  katoOddPlaceConeH1FrobIso K v Ω Ω' _ k (katoOddPlaceTwist_two_pow K v Ω Ω' P N k hN) ≪≫
    frobKerTensIso (katoOddPlaceI K v Ω Ω') P 1 N _

/-- **`H²(Cone) ≅ coker(F_N ⊗ s - 1 : W_N ⊗ P → W_N ⊗ P)`.** -/
def katoOddPlaceTwistConeH2Iso :
    (homologyFunctor AddCommGrpCat.{u} 2).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω')
          (katoOddPlaceTwist K v Ω Ω' P N))).obj₃ ≅
      cokernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (tensObj (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N) P)) :=
  katoOddPlaceConeH2FrobIso K v Ω Ω' _ k (katoOddPlaceTwist_two_pow K v Ω Ω' P N k hN) ≪≫
    frobCokerTensIso (katoOddPlaceI K v Ω Ω') P 1 N _

include hN in
/-- **The twisted K16 local cone at an odd place** (inactive case: `I_v` trivial on `P`): the
cone of the Hochschild–Serre inflation for `N ⊗ P` has the shape
`[W_N ⊗ P →(F_N ⊗ s - 1) W_N ⊗ P]` in degrees `(1, 2)` on cohomology. -/
theorem katoOddPlace_twistedLocalCone :
    Nonempty (groupCoh (katoOddPlaceD K v Ω Ω') 2 (katoOddPlaceTwist K v Ω Ω' P N) ≅
      cokernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (tensObj (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N) P))) ∧
    Nonempty ((homologyFunctor AddCommGrpCat.{u} 1).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω')
          (katoOddPlaceTwist K v Ω Ω' P N))).obj₃ ≅
      kernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (tensObj (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N) P))) ∧
    Nonempty ((homologyFunctor AddCommGrpCat.{u} 2).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω')
          (katoOddPlaceTwist K v Ω Ω' P N))).obj₃ ≅
      cokernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (tensObj (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N) P))) ∧
    ∀ q : ℤ, q ≠ 1 ∧ q ≠ 2 → IsZero ((homologyFunctor AddCommGrpCat.{u} q).obj
      (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω')
        (katoOddPlaceTwist K v Ω Ω' P N))).obj₃) :=
  ⟨⟨katoOddPlaceTwistH2Iso K v Ω Ω' P N k hN⟩, ⟨katoOddPlaceTwistConeH1Iso K v Ω Ω' P N k hN⟩,
    ⟨katoOddPlaceTwistConeH2Iso K v Ω Ω' P N k hN⟩,
    katoOddPlaceCone_homology_isZero K v Ω Ω' _ k (katoOddPlaceTwist_two_pow K v Ω Ω' P N k hN)⟩

end Twisted

end ZInQ.Manuscript.RC.KatoSupport
