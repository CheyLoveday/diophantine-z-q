import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Coef
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.CondMaps
import ZInQKernel.Contrib.RC53Assist.CentralKummer.RationalKummer

/-!
# The coefficient maps of a stage on cochains (pieces (a)–(b) of Lemma 8.8)

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3904–3938) with the coefficient identification at
`t = 0` (tex 2724–2727, 3912–3916) and the comparison (5.7c) (tex 5315–5324).

At `h_x = 1` (the address `x = 0`), the coefficient map `c : T₂E → M_s`, `y ↦ 1 ⊗ (y mod 2^s)`, is
equivariant modulo `t` (`stageCoef_defect`). Hence `f ↦ c ∘ f ∘ φⁿ` is a map of complexes modulo
`t`:

* `coefModTGlob`: on the global cochains, along the inflation `G_{K,S s} → G_{K,S}`.
* `coefModTLoc`: on the local cochains at a place `v`.

After the base change along `A_s → ℤ/2^s` (which kills `t`), these become genuine cochain maps
(`ModTHom.bc`).

`TateKummerUnramifiedAt`: the statement (c2) that the `2`-adic Kummer cocycles of the local points
at a place are unramified. It holds at good places of odd residue characteristic (Milne, *Abelian
Varieties* (1986), Cor. 20.8; Poonen–Rains, JAMS 2012, §4.2), not at bad or `2`-adic places in
general; the guarded leaf is `KummerUnramifiedGoodOdd` (`GoodOdd.lean`).

Kinds: definitions and PROVED; one hypothesis predicate (`TateKummerUnramifiedAt`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralKummer
open ZInQ.Contrib.CloudB3RC53.RankCounts (GUr)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (resUr)

/-! ### The hypothesis (c2) -/

section Leaf

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

open scoped Classical in
/-- Hypothesis predicate (tex 3471–3487, 5315–5318; at good places of odd residue characteristic:
Milne, *Abelian Varieties* (1986), Cor. 20.8, and Poonen–Rains, JAMS 2012, §4.2; not true in general
at bad or `2`-adic places, see `KummerUnramifiedGoodOdd`).
**The `2`-adic Kummer cocycles of the local points at `q` are unramified**: they vanish on the
inertia subgroup, the kernel of `G_{K_q} → Gal(K_q^{ur}/K_q)`. -/
def TateKummerUnramifiedAt (W : WeierstrassCurve K) [W.IsElliptic]
    (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (q : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (Q : (W.baseChange (q.adicCompletion K)).toAffine.Point) (σ : Gloc K q),
    resUr K q σ = 1 →
      asFun ℤ_[2] (Gloc K q) (ResMod (locMap K S q) (TateS K S W))
        (tateKummerCocycle W hFull q Q).1 (fun _ => σ) = 0

end Leaf

/-! ### The coefficient maps of complexes -/

section Stage

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S s)

/-- **The coefficient map on the global cochains, modulo `t`**: `f ↦ c ∘ f ∘ inflⁿ`, from
`C^•_cont(G_{K,S}, T₂E)` to `C^•_cont(G_{K,S s}, M_s)` (tex 3912–3916, 5315–5324).
Definition (defect PROVED: `stageCoef_defect`). -/
def coefModTGlob :
    ModTHom (algebraMap ℤ_[2] (StageRing s)) (stageMk s PowerSeries.X)
      (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K))))
      (natCx (contCochains (StageRing s) (GKS C.K (P.S s)) (famM P s s))) :=
  coefModT (algebraMap ℤ_[2] (StageRing s)) (inflMap C.K hSs) (stageCoef P hFull s)
    (continuous_stageCoef P hFull s) (stageCoef_defect P hFull s hh hSs)

/-- **The coefficient map on the local cochains at `v`, modulo `t`** (tex 3912–3916, 3933–3938).
Definition (defect PROVED: `stageCoefLoc_defect`). -/
def coefModTLoc (v : HeightOneSpectrum (𝓞 C.K)) :
    ModTHom (algebraMap ℤ_[2] (StageRing s)) (stageMk s PowerSeries.X)
      (natCx (contCochains ℤ_[2] (Gloc C.K v)
        (ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))))
      (natCx (contCochains (StageRing s) (Gloc C.K v)
        (ResMod (locMap C.K (P.S s) v) (famM P s s)))) :=
  coefModT (algebraMap ℤ_[2] (StageRing s)) (ContinuousMonoidHom.id (Gloc C.K v))
    (stageCoefLoc P hFull s v) (continuous_stageCoefLoc P hFull s v)
    (stageCoefLoc_defect P hFull s hh hSs v)

theorem coefModTGlob_f (n : ℕ)
    (f : contCochain ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)) n) :
    (coefModTGlob P hFull s hh hSs).f n f =
      coefCochain (algebraMap ℤ_[2] (StageRing s)) (inflMap C.K hSs) (stageCoef P hFull s)
        (continuous_stageCoef P hFull s) n f :=
  rfl

theorem coefModTLoc_f (v : HeightOneSpectrum (𝓞 C.K)) (n : ℕ)
    (f : contCochain ℤ_[2] (Gloc C.K v)
      (ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) n) :
    (coefModTLoc P hFull s hh hSs v).f n f =
      coefCochain (algebraMap ℤ_[2] (StageRing s)) (ContinuousMonoidHom.id (Gloc C.K v))
        (stageCoefLoc P hFull s v) (continuous_stageCoefLoc P hFull s v) n f :=
  rfl

end Stage

end ZInQ.Contrib.OneProof.Ms7Mx.E4
