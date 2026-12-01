import ZInQKernel.Contrib.OneProof.Ms7Mx.R8.Levels

/-!
# The compact cone at a finite cyclotomic level

The compact cone `Cone(C^•(G_{K,S}, ℤ/2^k(1)) → ⊕_{v ∈ S} C^•(G_{K_v}, ℤ/2^k(1)))[−1]` and the
inclusion of one local complex, in the same shape as the integral ones of the cited statement.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R8

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.FibreDuality
open ZInQ.Contrib.RC53Assist.IntegralDuality
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality

variable (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
  [HasTwoPowerRoots K S]

/-- The local complexes at level `k`. -/
abbrev levelLocalCx (k : ℕ) (v : Places K S) : GCx ℤ :=
  localCx ℤ (GKS K S) (fun w : Places K S => Gloc K w.1) (fun w => locMap K S w.1)
    (FiniteCyclotomicLine K S k) v

/-- The compact cone at level `k`. -/
abbrev levelCompactTarget (k : ℕ) : GCx ℤ :=
  coneCx (resS ℤ (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1)
    (FiniteCyclotomicLine K S k))

open scoped Classical in
/-- The inclusion of one local complex into the compact cone at level `k`. -/
def levelLocalToCompact (k : ℕ) (v : Places K S) :
    GHom (shiftDown (levelLocalCx K S k v)) (levelCompactTarget K S k) :=
  ghomComp (shiftDownRelationHom (componentRelationInclusion (levelLocalCx K S k) v))
    (coneIncl (resS ℤ (GKS K S) (fun w : Places K S => Gloc K w.1)
      (fun w => locMap K S w.1) (FiniteCyclotomicLine K S k)))

open scoped Classical in
/-- On degree-three elements the level inclusion is the pure local component. -/
theorem levelLocalToCompact_three (k : ℕ) (v : Places K S) (c : (levelLocalCx K S k v).X 2) :
    (levelLocalToCompact K S k v).f 3 3 rfl c =
      ((0, Pi.single v c) : (levelCompactTarget K S k).X 3) := rfl

end ZInQ.Contrib.OneProof.Ms7Mx.R8
