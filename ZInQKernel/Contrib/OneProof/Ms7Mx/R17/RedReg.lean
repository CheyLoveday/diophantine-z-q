import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.PTBasic

/-!
# Two-regularity of continuous cochains of torsion-free modules

Multiplication by `2` is injective on continuous cochains (global, local and compactly supported)
with coefficients in a `ℤ₂`-module on which it is injective, in particular a free one.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.RedReg

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.RC53Assist.IntegralDuality ZInQ.Contrib.OneProof.Ms7Mx.R17.PTBasic

theorem reg_of_free (X : Type*) [AddCommGroup X] [Module ℤ_[2] X] [Module.Free ℤ_[2] X] :
    IsSMulRegular X (2 : ℤ_[2]) :=
  fun _ _ h => smul_right_injective X (two_ne_zero : (2 : ℤ_[2]) ≠ 0) h

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type} [AddCommGroup X] [Module ℤ_[2] X] [DistribMulAction G X] [SMulCommClass G ℤ_[2] X]
  [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul ℤ_[2] X] [ContinuousSMul G X]

theorem reg_nat (hX : IsSMulRegular X (2 : ℤ_[2])) :
    ∀ n : ℤ, IsSMulRegular ((globalCx ℤ_[2] G X).X n) (2 : ℤ_[2])
  | Int.ofNat _ => fun _ _ h => cochain_ext _ _ fun x => hX (congrArg (fun f => cFun f x) h)
  | Int.negSucc _ => fun _ _ _ => Subsingleton.elim (α := PUnit) _ _

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {M : Type} [AddCommGroup M] [Module ℤ_[2] M] [DistribMulAction (GKS K S) M]
  [SMulCommClass (GKS K S) ℤ_[2] M] [TopologicalSpace M] [ContinuousAdd M]
  [ContinuousConstSMul ℤ_[2] M] [ContinuousSMul (GKS K S) M]

theorem reg_compact (hM : IsSMulRegular M (2 : ℤ_[2])) (n : ℤ) :
    IsSMulRegular ((compactCx (selData ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) M (strictConditions ℤ_[2] (GKS K S)
        (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) M))).X n) (2 : ℤ_[2]) :=
  fun _ _ h => Prod.ext (reg_nat hM n (congrArg Prod.fst h))
    (funext fun v => reg_nat (G := Gloc K v.1) (X := ResMod (locMap K S v.1) M) hM (n - 1)
      (congrFun (congrArg Prod.snd h) v))

end ZInQ.Contrib.OneProof.Ms7Mx.R17.RedReg
