import ZInQKernel.Contrib.OneProof.MjTorsionFreeEtale
import ZInQKernel.Contrib.OneProof.K16IwasawaGlueMod

/-! # Torsion-freeness of `Mj` for the glue's cone data

`katoK16ConeDataApprox'` (through which `katoK16ConeDataOfGapAApprox'`,
`katoK16ConeDataOfGapABad'` and `katoK16ConeDataMod` are built) is
`K16ConeData.ofLimitsR R (katoK16LamTower K M hc) …`, so its `Mfull` is
`R ⊗[Λ] (katoK16LamTower K M hc).limHf1` by definition.

* **`katoK16ConeDataApprox'_noZeroSMulDivisors_Mj`**: `NoZeroSMulDivisors R C.Mj` for
  `C = katoK16ConeDataApprox' L hc htors hWfin R h2 hφ`, for `R` a DVR flat over `Λ = cycIwasawaRing`
  with `2` a unit, `a ∈ Λ` mapping to a uniformizer, under the coefficient hypotheses of
  `lamTower_noZeroSMulDivisors_limHf1` (pro-zero kernels of `a`, finite `H⁰(U, coker a_n)`,
  compatible families of `H⁰(U, coker a_n)` killed by `2^e`).
* `katoK16ConeDataApprox'_Mfull`: the definitional identification of `Mfull`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open NumberField IsLocalRing TensorProduct
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16Finiteness ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.RC.KatoSupport

noncomputable section

namespace ZInQ.Contrib.MjTorsionFree

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

variable (K : Type) [Field K] [NumberField K] (M : ℕ) [NeZero M]
  {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, cycLevel n →+* End (X n)}

/-- The odd places form a finite type. -/
local instance mjOddFintype : Fintype (oddClosedSupport K M) := Fintype.ofFinite _

/-- Decidable equality of odd places (classical). -/
local instance mjOddDecEq : DecidableEq (oddClosedSupport K M) := Classical.decEq _

variable {K M} {A : K16GapA K M}
  {κ : oddClosedSupport K M → Type} [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)]
  {Wb : oddClosedSupport K M → Type} [∀ v, AddCommGroup (Wb v)] [∀ v, Module ℤ_[2] (Wb v)]
  {b : ∀ v, Module.Basis (κ v) ℤ_[2] (Wb v)} {Fr : ∀ v, Wb v →ₗ[ℤ_[2]] Wb v}
  {σ : oddClosedSupport K M → cycIwasawaRingˣ} {k : ℕ}
  (L : K16LevelApproxData K M (X := X) (τ := τ) (act := act) A κ Wb b Fr σ k)
  (hc : IsCompatAction cycTransition X τ act)
  (htors : ∀ n, ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 (X n) = 0)
  [∀ v, Module.Free ℤ_[2] (Wb v)] [∀ v, Module.Finite ℤ_[2] (Wb v)]
  (hWfin : ∀ v n, Finite ((A.W v).obj (X n)))
  (R : Type) [CommRing R] [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
  (h2 : IsUnit (2 : R))
  (hφ : ∀ v, Function.Injective ((cycCone (Fr v) (σ v)).baseChange R))

/-- `Mfull` of `katoK16ConeDataApprox'` is `R ⊗[Λ] lim_n H¹(U, X_n)` (definitional). -/
theorem katoK16ConeDataApprox'_Mfull :
    (katoK16ConeDataApprox' L hc htors hWfin R h2 hφ).Mfull =
      (R ⊗[cycIwasawaRing] (katoK16LamTower K M hc).limHf1) := rfl

/-- **`Mj` of the glue's cone data is torsion-free.** -/
theorem katoK16ConeDataApprox'_noZeroSMulDivisors_Mj [IsDomain R] [IsDiscreteValuationRing R]
    (a : cycIwasawaRing) (ha : Irreducible (algebraMap cycIwasawaRing R a))
    (hK : ∀ n, ∃ m, iterMor (A := fun n => kernel (actMor (act := act) a n))
      (fun n => kernel.map (actMor (act := act) a (n + 1))
      (actMor (act := act) a n) (τ n) (τ n) (actMor_comm hc a n)) m n = 0)
    (hCfin : ∀ n, Finite ((k16TermF (Xs := k16U K M) 0).obj (cokernel (actMor (act := act) a n))))
    (e : ℕ) (hC : ∀ c : ∀ n, (k16TermF (Xs := k16U K M) 0).obj (cokernel (actMor (act := act) a n)),
      (∀ n, ((k16TermF (Xs := k16U K M) 0).map
        (cokernel.map _ _ (τ n) (τ n) (actMor_comm hc a n))).hom (c (n + 1)) = c n) →
        ∀ n, (2 ^ e : ℕ) • c n = 0) :
    NoZeroSMulDivisors R (katoK16ConeDataApprox' L hc htors hWfin R h2 hφ).Mj :=
  haveI : NoZeroSMulDivisors R (katoK16ConeDataApprox' L hc htors hWfin R h2 hφ).Mfull :=
    lamTower_noZeroSMulDivisors_limHf1 K M R hc a ha h2 hK hCfin e hC
  ZInQ.Manuscript.RC.Even.K16ConeData.noZeroSMulDivisors_Mj _

end ZInQ.Contrib.MjTorsionFree
