import ZInQKernel.Contrib.OneProof.Ms7E3.Padding.Homotopy

/-!
# Sweep A: the support-cone leaf at a nonempty set of local quotients

The support-cone leaf asks for an upper-triangular model of the specified
complex with the specified old complex and local quotients. The lane records
only the empty-quotient inhabitant. Here the split cone (zero upper block) is an
inhabitant for every old complex and every family of local quotients over any
index type, in particular a nonempty one. So the leaf is not uniformly false at
nonempty graphs; its genuine content is that the actual augmented model is
homotopy equivalent to such a cone.
-/

namespace ZInQ.Contrib.OneProof.Ms7Final.SweepA

open CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Contrib.OneProof.Ms7E3.Padding (SupportConeData ManuscriptSupportConeLeaf)

variable {A : Type} [CommRing A]

/-- The split cone: the old complex beside the product of the local quotients. -/
def splitCone (old : GCx A) (Q : Type) (L : Q → GCx A) : GCx A where
  X n := ModuleCat.of A (old.X n × ((q : Q) → (L q).X n))
  d i j h := LinearMap.prodMap (old.d i j h)
    (LinearMap.pi fun q => (L q).d i j h ∘ₗ LinearMap.proj q)
  d_d i j k hij hjk v := by
    apply Prod.ext
    · exact old.d_d i j k hij hjk v.1
    · funext q
      exact (L q).d_d i j k hij hjk (v.2 q)

/-- The split cone is an upper-triangular model of itself with zero upper block. -/
def splitConeData (old : GCx A) (Q : Type) (L : Q → GCx A) :
    SupportConeData (splitCone old Q L) old Q L where
  D := splitCone old Q L
  comparison := HomotopyEquiv.refl _
  graded n := LinearEquiv.refl A _
  upper _ _ _ := 0
  differential a b hab v := by
    apply Prod.ext
    · change old.d a b hab v.1 = old.d a b hab v.1 + 0
      exact (add_zero _).symm
    · rfl

/-- The leaf holds at the split cone for every index type of local quotients. -/
theorem supportConeLeaf_split (old : GCx A) (Q : Type) [Fintype Q] (L : Q → GCx A) :
    ManuscriptSupportConeLeaf (splitCone old Q L) old Q L :=
  ⟨splitConeData old Q L⟩

/-- In particular at two local quotients (one graph prime, two places). -/
theorem supportConeLeaf_split_two (old : GCx A) (L : Fin 2 → GCx A) :
    ManuscriptSupportConeLeaf (splitCone old (Fin 2) L) old (Fin 2) L :=
  supportConeLeaf_split old (Fin 2) L

end ZInQ.Contrib.OneProof.Ms7Final.SweepA
