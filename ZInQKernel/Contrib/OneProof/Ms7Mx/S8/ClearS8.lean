import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.SlotV2
import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Clear

/-!
# The clearing blocks over the package with views, phase 2

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 5208–5645); tex 4143 (the
graph primes are odd). The copies of `SlotView.Ms6NV`, `ms6_below_oddV`, `ms6BlocksAtV` and
`ms6SsupV` over `GenuineSelmerPackageV2`: the oddness of the graph primes is read from the chain
view at a chain address and from the view at a no-chain address.

* `slotHprimeS8` (PROVED): the graph primes are odd primes, at either slot;
* `Ms6NS8`, `ms6BlocksAtS8`, `ms6SsupS8` (definitions), `ms6_below_oddS8` (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Manuscript.RC.SelmerComplex (NewPlaces)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

attribute [local instance] ms3Fintype ms3DecEq

/-- **The graph primes are odd primes** (tex 4143), at either slot: the chain view's `hprime` at a
chain address, the view's at a no-chain address. PROVED. -/
theorem slotHprimeS8 {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} :
    AddrSlotV2 C D F x U hU → ∀ q ∈ F.Q, Nat.Prime q ∧ q ≠ 2
  | .chain V => V.hprime
  | .noChain V => V.hprime

/-- The new places of the clearing at an old support `S` (tex 5212–5231). Definition. -/
abbrev Ms6NS8 (pkg : GenuineSelmerPackageV2 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S : Set (HeightOneSpectrum (𝓞 pkg.C.K))) : Type :=
  NewPlaces pkg.C.K S (S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ)

/-- **The graph primes are odd** (tex 2678–2680, 4143), from the slot at any address. PROVED. -/
theorem ms6_below_oddS8 (pkg : GenuineSelmerPackageV2 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) (q : F.Q) : Odd (q : ℕ) :=
  (slotHprimeS8 ((pkg.fam Co Ce F hF).addr x) q q.2).1.odd_of_ne_two
    (slotHprimeS8 ((pkg.fam Co Ce F hF).addr x) q q.2).2

/-- **The limit Frobenius blocks at the new places** (tex 5394–5426, 5455–5463). Definition. -/
def ms6BlocksAtS8 (pkg : GenuineSelmerPackageV2 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (x : Addr F.b) (Ssup : ℕ → Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (full : ∀ i, HasFullTwoTorsion pkg.C.K (Ssup i) ((Ecurve ℓ).baseChange pkg.C.K)) :
    FrobeniusBlocks (Ms6NS8 pkg hF S) :=
  ms3Blocks (pkg.fam Co Ce F hF).U Ssup full (fun v => v.1)
    (ms3_pos (pkg.fam Co Ce F hF).Ψ S) (ms3_φ (pkg.fam Co Ce F hF).Ψ S)
    (fun v => (ms3_below (pkg.fam Co Ce F hF).Ψ S v : ℕ))
    (fun _ => ms6_below_oddS8 pkg hF x _)

/-- **The corrected stage support** `S_{r_i} ∪ S₆` (tex 2729–2741). Definition. -/
abbrev ms6SsupS8 (pkg : GenuineSelmerPackageV2 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S₆ : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (i : ℕ) : Set (HeightOneSpectrum (𝓞 pkg.C.K)) :=
  (pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i) ∪ S₆

end ZInQ.Contrib.OneProof.Ms7Mx.S8
