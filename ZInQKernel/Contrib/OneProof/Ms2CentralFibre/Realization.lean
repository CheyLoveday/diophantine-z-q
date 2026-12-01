import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.KummerBaseChange
import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.FourModel
import ZInQKernel.Contrib.OneProof.MsLemma88.Realization
import ZInQKernel.Contrib.OneProof.MsLemma88.Lemma88

/-!
# A realization of the central fibre from a rational Selmer complex retracting onto the model

Manuscript `diophantine_zq.tex`, Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986),
with Lemma 9.1 (`ex:limits-inner-limit`, tex 4391–4442).

The proof of Lemma 8.8 writes `R₀ = C_U(M)₀` (tex 3951) for the central specialization of the
Selmer complex over `A = Λ_(t)`, and compares it with the ordinary rational Kummer complex `K₀`
through `i : K₀ → R₀`, which keeps the global cochains, the full local complexes and the
restriction and changes only the local conditions; `i` is a quasi-isomorphism "by the preceding
local vanishing and the unchanged old conditions" (tex 3957–3960). The central fibre of the
step-0 matrix model is the model of `R₀` given by the retained finite free model (Lemma 9.1:
"a bounded finite free model with actual inclusion, projection and contraction homotopy",
"Retained homotopy inverses remain homotopy inverses").

`CentralSelmer C D` records exactly these objects, with no free isomorphism:

* the local conditions `U_R → L` of `R₀`, sharing the global cochains `G`, the local complexes
  `L` and the restriction of the rational data `D` (for `K₀`: the rational Kummer data
  `kummerSelQ`, by G1);
* the change of conditions `U_K → U_R` with acyclic quotient (`CondChange`: the local vanishing,
  tex 3925–3936);
* a four-term free model `Y` of the matrix complex `C` (`FourModel`);
* a retract of `R₀ = selCx (G, U_R, L)` onto `Y` (`GRetract`: inclusion, projection, contraction
  homotopy).

Then:

* **`CentralSelmer.toRealization`** (definition): the realization `CentralRealization C K₀` for
  any `K₀ ≅ selCx D`, with `i = (K₀ ≅ selCx D) ≫ selChange`, a quasi-isomorphism by Lemma 8.8's
  local vanishing (`CondChange.quasiIso_cmp`), and `fₙ : Hⁿ(R₀) ≃ Hⁿ(Y) ≃ matHⁿ(C)` induced by the
  projection of the retract (a quasi-isomorphism, `GRetract.quasiIso_p`) and the basis of `Y`;
* `KummerCentral C S W hFull` (definition) and **`KummerCentral.toRealization`** (definition):
  the same for the ordinary rational Kummer complex `K₀ = rationalKummerComplex S W hFull`
  through `rationalKummerIso` (G1);
* `CentralSelmer.toRealization_e1` (PROVED, definitional): the degree-one isomorphism of the
  realization is the composite of the three induced maps.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2CentralFibre

open CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.MsLemma88 (CondChange CentralRealization selDataOf homologyEquiv)
open ZInQ.Manuscript.RC.Limits (GRetract)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)
open ZInQ.Manuscript.RC53Assist.CentralKummer (rationalKummerComplex)

variable {K : Type} [Field K] {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3]

/-- **The central fibre as a rational Selmer complex retracting onto the step-0 model**
(tex 3951–3962, 4391–4442), relative to rational local-condition data `D` (the data of `K₀`).
Fields: the conditions `U_R → L` of `R₀`; the change of conditions `U_K → U_R` with acyclic
quotient (Lemma 8.8's local vanishing); a four-term free model of `C`; a retract of `R₀` onto
it. Definition (data). -/
structure CentralSelmer (C : FourCx K ι0 ι1 ι2 ι3) (D : SelData K) where
  /-- the local conditions of `R₀` -/
  UR : GCx K
  /-- their map to the local complexes -/
  ιR : GHom UR D.L
  /-- the change of conditions `U_K → U_R`, injective with acyclic quotient -/
  change : CondChange D.ι ιR
  /-- a four-term free model of the matrix complex `C` -/
  model : FourModel C
  /-- `R₀` retracts onto the model (inclusion, projection, contraction homotopy) -/
  ret : GRetract (selCx (selDataOf D.G D.L D.res UR ιR)) model.Y

namespace CentralSelmer

variable {C : FourCx K ι0 ι1 ι2 ι3} {D : SelData K} (Z : CentralSelmer C D)

/-- The central specialization `R₀ = selCx (G, U_R, L)`. Definition. -/
abbrev R0 : CochainComplex (ModuleCat.{0} K) ℤ :=
  (selCx (selDataOf D.G D.L D.res Z.UR Z.ιR)).toCC

/-- The comparison `selCx D → R₀` along the change of conditions. Definition. -/
abbrev cmp : (selCx (selDataOf D.G D.L D.res D.U D.ι)).toCC ⟶ Z.R0 :=
  Z.change.cmp D.res

/-- The projection of the retract `R₀ → Y`. Definition. -/
abbrev proj : Z.R0 ⟶ Z.model.Y.toCC :=
  GHom.toCC Z.ret.p

instance quasiIso_proj : QuasiIso Z.proj :=
  GRetract.quasiIso_p Z.ret

/-- **The realization of the central fibre** (tex 3951–3962) for any `K₀ ≅ selCx D`:
`i = e ≫ selChange`, a quasi-isomorphism by the local vanishing, and the identifications
`Hⁿ(R₀) ≃ Hⁿ(Y) ≃ matHⁿ(C)` induced by the retract and the basis. Definition. -/
def toRealization {K₀ : CochainComplex (ModuleCat.{0} K) ℤ}
    (e : K₀ ≅ (selCx (selDataOf D.G D.L D.res D.U D.ι)).toCC) : CentralRealization C K₀ where
  R₀ := Z.R0
  i := e.hom ≫ Z.cmp
  qi := by
    have : QuasiIso e.hom := inferInstance
    have : QuasiIso Z.cmp := CondChange.quasiIso_cmp D.res Z.change
    exact inferInstance
  f0 := (homologyEquiv Z.proj 0).trans Z.model.h0
  f1 := (homologyEquiv Z.proj 1).trans Z.model.h1
  f2 := (homologyEquiv Z.proj 2).trans Z.model.h2
  f3 := (homologyEquiv Z.proj 3).trans Z.model.h3

theorem toRealization_R0 {K₀ : CochainComplex (ModuleCat.{0} K) ℤ}
    (e : K₀ ≅ (selCx (selDataOf D.G D.L D.res D.U D.ι)).toCC) :
    (Z.toRealization e).R₀ = Z.R0 :=
  rfl

theorem toRealization_i {K₀ : CochainComplex (ModuleCat.{0} K) ℤ}
    (e : K₀ ≅ (selCx (selDataOf D.G D.L D.res D.U D.ι)).toCC) :
    (Z.toRealization e).i = e.hom ≫ Z.cmp :=
  rfl

/-- The degree-one isomorphism of the realization: `H¹(K₀) ≃ H¹(R₀) ≃ H¹(Y) ≃ matH1 C`, each
induced by a chain map or the basis. PROVED (definitional). -/
theorem toRealization_e1 {K₀ : CochainComplex (ModuleCat.{0} K) ℤ}
    (e : K₀ ≅ (selCx (selDataOf D.G D.L D.res D.U D.ι)).toCC) (x : K₀.homology 1) :
    (Z.toRealization e).e1 x =
      Z.model.h1 (homologyEquiv Z.proj 1
        ((HomologicalComplex.homologyMap (e.hom ≫ Z.cmp) 1).hom x)) :=
  rfl

end CentralSelmer

/-! ### The ordinary rational Kummer complex -/

section Kummer

variable {F : Type} [Field F] [NumberField F]

/-- **The central-fibre data relative to the rational Kummer data** (tex 3951–3962):
`CentralSelmer C (kummerSelQ S W hFull)`. Definition. -/
abbrev KummerCentral (C : FourCx ℚ_[2] ι0 ι1 ι2 ι3)
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)))
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion F S W (2 ^ n)) :=
  CentralSelmer C (kummerSelQ S W hFull)

/-- **The realization of the central fibre by the ordinary rational Kummer complex**
(tex 3951–3962): `K₀ ≅ selCx (kummerSelQ …)` (G1) followed by the comparison. Definition. -/
def KummerCentral.toRealization {C : FourCx ℚ_[2] ι0 ι1 ι2 ι3}
    {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}
    {W : WeierstrassCurve F} [W.IsElliptic]
    {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion F S W (2 ^ n)}
    (Z : KummerCentral C S W hFull) : CentralRealization C (rationalKummerComplex S W hFull) :=
  CentralSelmer.toRealization Z (rationalKummerIso S W hFull)

end Kummer

end ZInQ.Contrib.OneProof.Ms2CentralFibre
