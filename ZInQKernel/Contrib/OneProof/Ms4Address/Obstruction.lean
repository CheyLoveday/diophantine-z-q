import ZInQKernel.Contrib.OneProof.Ms2Final.Final

/-!
# Addresses without unused primes, and the family with no primes

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; in particular
tex 4150, the case `U_x = ∅`), Lemma `ex:limits-inner-limit` (tex 4385–4451) and the final family
(tex 2674–2694).

At an address with no unused prime the text has no chain at all (tex 4150). The staged
presentation pins `P.ps.toFinset = unusedAt F x`, so its list of steps is empty there. The final
family predicate `RCData.FinalFamilyAt` admits the family with no primes in dimension `0` (its own
docstring says so); at its one address there is no unused prime. Hence:

* `ps_eq_nil_of_unusedAt` (PROVED): `U_x = ∅` forces `P.ps = []`;
* `emptyFamily`, `unusedAt_emptyFamily`, `finalFamilyAt_emptyFamily` (definition, PROVED): the
  family with no primes in dimension `0` is final for every base datum and every pair of
  constants, and its address has no unused prime.

This edition drops the emptiness results of the previous edition (no address package at an
address with `U_x = ∅`, hence no address data of the final theorem): they rested on the index pin
of the address package, which now asks only that the indices be finite, and they no longer hold.

Kinds: definitions and PROVED.
-/
noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Address

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass

/-! ### No package without unused primes -/

section Package

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}

/-- **No unused prime forces the empty chain** (tex 4142–4146, 4150): `P.ps.toFinset = U_x`.
PROVED. -/
theorem ps_eq_nil_of_unusedAt {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
    (P : StagedPresentation C D F x Ψ) (h : unusedAt F x = ∅) : P.ps = [] := by
  have hps := P.hps
  rw [h] at hps
  exact List.toFinset_eq_empty_iff _ |>.mp hps

end Package

/-! ### The family with no primes is final -/

/-- **The family with no primes in dimension `0`.** Definition. -/
def emptyFamily : Family where
  b := 0
  Q := ∅
  lam := fun _ => 0

/-- It has no unused prime at its address. PROVED. -/
theorem unusedAt_emptyFamily (x : Addr emptyFamily.b) : unusedAt emptyFamily x = ∅ := by
  unfold unusedAt
  rfl

/-- **The family with no primes in dimension `0` is final** for every base datum and all
constants: admissibility is vacuous, and its only address is `0`. PROVED. -/
theorem finalFamilyAt_emptyFamily {ℓ : ℕ} (D : RCData ℓ) (Co Ce : ℤ) :
    D.FinalFamilyAt Co Ce emptyFamily := by
  refine ⟨fun q hq => absurd hq (Finset.notMem_empty q), fun x hx => absurd ?_ hx⟩
  exact funext fun i => i.elim0

end ZInQ.Contrib.OneProof.Ms4Address
