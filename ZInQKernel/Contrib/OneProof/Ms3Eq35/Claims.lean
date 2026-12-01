import ZInQKernel.Contrib.OneProof.Ms3Eq35.ResidualT
import ZInQKernel.Contrib.OneProof.Ms3Eq35.Central
import ZInQKernel.Contrib.OneProof.Ms3Eq35.Support
import ZInQKernel.Contrib.OneProof.Ms2Retained.RiRetained

/-!
# The retained package with `hpin`, the residual claims, `notBdry` and `corank` derived

Manuscript `diophantine_zq.tex`: the support (tex 2724–2741, 4468–4472), Lemma
`ex:limits-kernel-detection` (tex 4767–4772), Lemma `ex:arith-conjugate-duality`
(tex 2765–2777), Lemma `ex:limits-inner-limit` (tex 4391–4451) and the proof of Proposition
`ex:limits-uniform-lower-bound` (tex 4927–4940).

The ring-instance package `RetainedPackage` (Lemma 9.1 models derived from the prints) still asks,
at each ring instance, for the pinned support `hpin`, the claims `RetainedClaims` (`resH0`,
`resH3`, `notBdry`) and generic corank one `corank`. Here they are derived:

* `RetainedInstanceDataT` (definition): the data of a ring instance as in `RetainedInstanceData`,
  with the support fixed as in the text (`RISupportText`) instead of the free pair `S₁`, `hpin`;
  **`RetainedInstanceDataT.toData`**: `hpin` PROVED (`riSupportPinned_of_text`);
* `RetainedClaimsT pr D` (definition): the text's stage statements (`StageH0SplitT`,
  `StageH3KilledT` at `U`-many stages) and the central fibre facts of the inner limit
  (`CentralFibreFacts`);
* **`RetainedClaimsT.toClaims`** (PROVED): `RetainedClaims pr D`. The claim type is unchanged: its
  `resH0`, `resH3` are residual statements over `Λ_{(2)}`, i.e. over `𝔽₂((t))`, the fibre at
  which the text asserts them (see `ResidualT.lean`), so no consumer of `RetainedClaims` needs to
  change;
* **`RetainedClaimsT.corank`** (PROVED): generic corank one of the derived minimal completed model;
* `RetainedPackageT` (definition) and **`RetainedPackageT.toRetained`** (definition): a
  `RetainedPackage` with every field derived.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Eq35

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.OneProof.Ms2Retained
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (W : WData ℓ)

/-- **The data of a ring instance with the text's support** (tex 2720–2760, 4385–4451,
4468–4472): as `RetainedInstanceData`, with `hS : RISupportText P` (the support of every stage is
the text's) in place of the free pair `S₁`, `hpin`. Kind: definition (data). -/
structure RetainedInstanceDataT (r : RingInstance W) : Type 1 where
  P : RIPresentation ℓ r.h r.k
  dec : ∀ s, DecidableEq (Places P.K (P.S₀ s))
  hS : RISupportText P
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ cofinite
  x : ∀ s, ((riCx P s).X 1 : Type)
  hx : ∀ s, (riCx P s).d 1 2 (by norm_num) (x s) = 0
  lam : ∀ s, (riCx P s).X 2 →ₗ[StageRing s] StageRing s
  hlam : ∀ s, lam s ∘ₗ (riCx P s).d 1 2 rfl = 0

variable {W}

/-- **`RetainedInstanceData` with `hpin` PROVED** from the text's support
(`riSupportPinned_of_text`, `S₁ = riFixed P`). Kind: definition. -/
def RetainedInstanceDataT.toData {r : RingInstance W} (hN : newformLevel (Ecurve ℓ) ≠ 0)
    (D : RetainedInstanceDataT W r) : RetainedInstanceData W r where
  P := D.P
  dec := D.dec
  S₁ := riFixed D.P
  hpin := riSupportPinned_of_text D.P hN D.hS
  U := D.U
  hU := D.hU
  x := D.x
  hx := D.hx
  lam := D.lam
  hlam := D.hlam

/-- **The text's statements behind the claims** at a ring instance (tex 4767–4772, 2765–2777,
4927–4934), each a precise statement:

* `h0` (tex 4767–4772): at `U`-many stages, `d⁰` of the genuine stage complex has a left
  inverse up to `t` (moving-prime inertia);
* `h3` (tex 2765–2777 with 4767–4772): at `U`-many stages, `t` kills `H³` of the genuine stage
  complex (duality with `H⁰` of the conjugate dual);
* `central` (tex 4927–4934, through Lemma 8.8 and (4.5)): the central fibre facts of the inner
  limit of the retained models.

Kind: definition (a proposition; manuscript inputs). -/
structure RetainedClaimsT (pr : RIPrints) {r : RingInstance W} (D : RetainedInstanceData W r) :
    Prop where
  h0 : ∀ᶠ s in (D.U : Filter ℕ), letI := D.dec s; StageH0SplitT (riCx D.P s)
  h3 : ∀ᶠ s in (D.U : Filter ℕ), letI := D.dec s; StageH3KilledT (riCx D.P s)
  central : CentralFibreFacts (limitModel (D.stageModel pr) D.U)

namespace RetainedClaimsT

variable {pr : RIPrints} {r : RingInstance W} {D : RetainedInstanceData W r}

/-- **The claims of the retained package** (tex 4767–4772, 2765–2777, 4927–4934): residual
`H⁰ = H³ = 0` over `Λ_{(2)}` (after inverting `t`) and the class not a boundary. Kind: PROVED. -/
theorem toClaims (hT : RetainedClaimsT pr D) : RetainedClaims pr D where
  resH0 := resH0_of_stage D.P D.dec (D.a pr) (D.G pr) (D.RM pr) (fun s _ => D.x s) (D.lamM pr)
    D.U D.hU (D.hG pr) hT.h0
  resH3 := resH3_of_stage D.P D.dec (D.a pr) (D.G pr) (D.RM pr) (fun s _ => D.x s) (D.lamM pr)
    D.U D.hU (D.hG pr) hT.h3
  notBdry := notBdry_of_central _ hT.central

/-- **Generic corank one** of the derived minimal completed model (tex 4930–4934).
Kind: PROVED. -/
theorem corank (hT : RetainedClaimsT pr D) :
    (D.toInstanceData pr hT.toClaims).reductionHyp.GenericCorankOne :=
  genericCorankOne_of_central _ hT.central _

end RetainedClaimsT

variable (W)

/-- **The ring-instance package with every claim derived** (tex 2403–2446, 4909–4972): at every
ring instance the data with the text's support and the text's statements. Kind: definition
(data). -/
structure RetainedPackageT (pr : RIPrints) (hN : newformLevel (Ecurve ℓ) ≠ 0) : Type 1 where
  D : ∀ r : RingInstance W, RetainedInstanceDataT W r
  claims : ∀ r, RetainedClaimsT pr ((D r).toData hN)

variable {W}

/-- **`RetainedPackage` from the derived claims**: `hpin`, `claims` and `corank` PROVED.
Kind: definition. -/
def RetainedPackageT.toRetained {pr : RIPrints} {hN : newformLevel (Ecurve ℓ) ≠ 0}
    (Q : RetainedPackageT W pr hN) : RetainedPackage W pr where
  D r := (Q.D r).toData hN
  claims r := (Q.claims r).toClaims
  corank r := (Q.claims r).corank

/-- The package's instance data are the derived ones (definitional). Kind: PROVED. -/
theorem RetainedPackageT.toRetained_D {pr : RIPrints} {hN : newformLevel (Ecurve ℓ) ≠ 0}
    (Q : RetainedPackageT W pr hN) (r : RingInstance W) :
    Q.toRetained.D r = (Q.D r).toData hN := rfl

end ZInQ.Contrib.OneProof.Ms3Eq35
