import ZInQKernel.Contrib.OneProof.KatoOddPlaceActiveCone
import ZInQKernel.Contrib.OneProof.KatoOddPlaceTwistedCone

/-! # The K16 local cone at an odd place where the coefficient twist is ramified

Notation as in `KatoOddPlaceActiveCone`: `v` a deleted odd place, `D = D_v`, `I = I_v`, and
`α` the square root of the uniformizer of the strict henselization. Let `N` be a discrete
`D`-module with trivial `I`-action, killed by `2 ^ k` (e.g. `T/2^k` at a good prime), and `P`
a discrete `D`-module on which `I` acts through the ramified quadratic character: trivially by
the elements fixing `α`, by `-1` otherwise (the active case, `χ_x` ramified at `v`). Then for
`N ⊗ P` (`tensObj N P`, diagonal action):

* `katoOddPlaceTwistActive`: `H¹(I, N ⊗ P)` and `H⁰(I, N ⊗ P)` are killed by `2`, every
  cohomology group of the cone of the Hochschild–Serre inflation for `N ⊗ P` is killed by `2`,
  and becomes zero after inverting `2`.
-/

open CategoryTheory Limits NumberField IsLocalRing TensorProduct DerivedCategory
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwoAdicCohomology

noncomputable section

universe w u

namespace ZInQ.Contrib.DiscreteTensor

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N P : DiscMod G)

lemma tensObj_fix_of_fix (σ : G) (hNσ : ∀ n : N.obj.V, (N.obj.ρ σ).asHom.hom n = n)
    (hPσ : ∀ p : P.obj.V, (P.obj.ρ σ).asHom.hom p = p) :
    ∀ t : (tensObj N P).obj.V, ((tensObj N P).obj.ρ σ).asHom.hom t = t := by
  have hk : TensorProduct.map (rhoL N.obj σ) (rhoL P.obj σ) = LinearMap.id :=
    TensorProduct.ext' (fun n p => by
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      change (N.obj.ρ σ).asHom.hom n ⊗ₜ (P.obj.ρ σ).asHom.hom p = n ⊗ₜ p
      rw [hNσ, hPσ])
  intro t
  change TensorProduct.map (rhoL N.obj σ) (rhoL P.obj σ) t = t
  rw [hk]
  rfl

lemma tensObj_neg_of_neg (σ : G) (hNσ : ∀ n : N.obj.V, (N.obj.ρ σ).asHom.hom n = n)
    (hPσ : ∀ p : P.obj.V, (P.obj.ρ σ).asHom.hom p = -p) :
    ∀ t : (tensObj N P).obj.V, ((tensObj N P).obj.ρ σ).asHom.hom t = -t := by
  have hk : TensorProduct.map (rhoL N.obj σ) (rhoL P.obj σ) = -LinearMap.id :=
    TensorProduct.ext' (fun n p => by
      rw [TensorProduct.map_tmul, LinearMap.neg_apply, LinearMap.id_apply]
      change (N.obj.ρ σ).asHom.hom n ⊗ₜ (P.obj.ρ σ).asHom.hom p = -(n ⊗ₜ p)
      rw [hNσ, hPσ, TensorProduct.tmul_neg])
  intro t
  change TensorProduct.map (rhoL N.obj σ) (rhoL P.obj σ) t = -t
  rw [hk]
  rfl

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

variable (N P : DiscMod (katoOddPlaceD K v Ω Ω'))

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- `N ⊗ P` satisfies the quadratic-character hypothesis when `I` acts trivially on `N` and
through the ramified quadratic character on `P`. -/
lemma tensObj_quadFix (hNI : ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ n : N.obj.V, (N.obj.ρ σ).asHom.hom n = n)
    (hP : KatoOddPlaceQuadFix K v Ω Ω' P) : KatoOddPlaceQuadFix K v Ω Ω' (tensObj N P) :=
  fun σ hσ hα => tensObj_fix_of_fix N P σ (hNI σ hσ) (hP σ hσ hα)

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
lemma tensObj_quadNeg (hNI : ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ n : N.obj.V, (N.obj.ρ σ).asHom.hom n = n)
    (hP : KatoOddPlaceQuadNeg K v Ω Ω' P) : KatoOddPlaceQuadNeg K v Ω Ω' (tensObj N P) :=
  fun σ hσ hα => tensObj_neg_of_neg N P σ (hNI σ hσ) (hP σ hσ hα)

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- **The active case of the twisted K16 local cone at an odd place.** `N` has trivial
`I_v`-action and is killed by `2 ^ k`; `I_v` acts on `P` through the ramified quadratic
character (`+1` on the elements fixing `α`, `-1` on the others). Then `W = H¹(I_v, N ⊗ P)` and
`H⁰(I_v, N ⊗ P)` are killed by `2`, every cohomology group of the cone of the
Hochschild–Serre inflation for `N ⊗ P` is killed by `2`, and vanishes after inverting `2`. -/
theorem katoOddPlaceTwistActive (k : ℕ) (hN : ∀ x : N.obj.V, 2 ^ k • x = 0)
    (hNI : ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ n : N.obj.V, (N.obj.ρ σ).asHom.hom n = n)
    (hPfix : KatoOddPlaceQuadFix K v Ω Ω' P) (hPneg : KatoOddPlaceQuadNeg K v Ω Ω' P) :
    2 • 𝟙 (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 (tensObj N P)) = 0 ∧
    2 • 𝟙 (subgroupCoh (katoOddPlaceI K v Ω Ω') 0 (tensObj N P)) = 0 ∧
    (∀ q : ℤ, 2 • 𝟙 ((homologyFunctor AddCommGrpCat.{u} q).obj
      (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω')
        (tensObj N P))).obj₃) = 0) ∧
    ∀ q : ℤ, Subsingleton (LocalizedModule (Submonoid.powers (2 : ℤ))
      ((homologyFunctor AddCommGrpCat.{u} q).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω')
          (tensObj N P))).obj₃)) :=
  katoOddPlaceActive K v Ω Ω' (tensObj N P)
    (fun x => ⟨k, tensObj_two_pow_smul N P k hN x⟩)
    (tensObj_quadFix K v Ω Ω' N P hNI hPfix) (tensObj_quadNeg K v Ω Ω' N P hNI hPneg)

end ZInQ.Manuscript.RC.KatoSupport
