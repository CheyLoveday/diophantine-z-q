import ZInQKernel.Contrib.OneProof.MilneADTII29Printed
import ZInQKernel.Contrib.OneProof.EtaleGaloisLocallyConstant

/-!
# Milne, Arithmetic Duality Theorems, Prop. II.2.9, in universal form

`MilneADTII29All` is Milne's Proposition II.2.9 (2nd ed., 2006) as one statement: for every level `M`, every finite
locally constant sheaf `F` of 2-power order on `U = Spec ℤ[1/2M]` whose generic stalk is identified with a discrete
`G_S`-module `N` (`S` the primes of `2M`), and every degree `r`, the instance `MilneADTII29Printed M F hF N e r`.

Scope: each parameter is one of Milne's hypotheses. `2` is invertible on `U = katoTowU M` for every `M`; `hF` says `F`
is finite locally constant of 2-power order; `e` identifies `F_η` with `N` as a `G_S`-module; `r` is arbitrary. The
conclusion (an isomorphism of 2-primary parts) is weaker than the printed one (the natural map is an isomorphism).
-/

noncomputable section

namespace ZInQ.Contrib.MilneII29Printed

open CategoryTheory ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport

/-- **PRINTED (Milne, ADT II Prop. 2.9), universal form.** -/
def MilneADTII29All : Prop :=
  ∀ (M : ℕ) [NeZero M] (F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat)
    (hF : ZInQ.Contrib.K16Finiteness.IsFiniteLocallyConstantTwoPower F)
    (N : DiscreteModCat (GS (k16S M)))
    (e : Nonempty ((genericStalk (katoGTEtaQ M) katoGTOmega).obj F ≅ (k16Infl M).obj N)) (r : ℕ),
    MilneADTII29Printed M F hF N e r

/-- Every instance of the printed statement (PROVED: specialization). -/
theorem MilneADTII29All.apply (h : MilneADTII29All) (M : ℕ) [NeZero M]
    (F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat)
    (hF : ZInQ.Contrib.K16Finiteness.IsFiniteLocallyConstantTwoPower F)
    (N : DiscreteModCat (GS (k16S M)))
    (e : Nonempty ((genericStalk (katoGTEtaQ M) katoGTOmega).obj F ≅ (k16Infl M).obj N)) (r : ℕ) :
    MilneADTII29Printed M F hF N e r :=
  h M F hF N e r

/-- The instance at the sheaf of a finite 2-power `G_S`-module, with the canonical local-constancy and generic-stalk
terms (PROVED: specialization). -/
theorem MilneADTII29All.atModule (h : MilneADTII29All) (M : ℕ) [NeZero M] (N : DiscreteModCat (GS (k16S M)))
    (hN : IsFiniteTwoPower N) (r : ℕ) :
    MilneADTII29Printed M ((k16SModuleSheaf M).obj N) (galoisSheafLocallyConstant M N hN) N
      (k16GenericStalk_nonempty M N) r :=
  h M _ _ N _ r

end ZInQ.Contrib.MilneII29Printed
