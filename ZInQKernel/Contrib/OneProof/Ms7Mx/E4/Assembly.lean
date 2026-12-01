import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.OldConds
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.KummerPk
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.SelModT

/-!
# The stage comparison of Lemma 8.8 as a map of Selmer data (assembly)

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3904–3986) and the comparison (5.7c)
(tex 5315–5335).

At the stage `s = n + 1` and the address with `h_x = 1`, the Kummer support `S` must satisfy
`P_K ⊆ S ⊆ S s` and contain the places of the chain. The map of Selmer data from the `2`-adic
Kummer data over `S` to the stage data is then assembled from these pieces:

* `φ_G`: the coefficient map on the global cochains, along the inflation `G_{K,S s} → G_{K,S}`.
* `φ_L`: the coefficient map at each place of `S`, and zero at the old places outside `S`.
* `φ_U`, at an old place of `S`: into the Kummer condition above `2N`, into the full condition
  elsewhere (`oldCondMap`).
* `φ_U`, at a place of the chain: into the unramified condition (`ChainInput`).
* `κ`: the restriction of the inflated cochain at the old places outside `S`, where the condition
  is full (`oldKappa`).

All of these are maps modulo `t`, so the base change along `fib0 : A_s → ℤ/2^s` gives a genuine
map of the fibre data (`stageHom`).

Kinds: definitions and PROVED; one input structure (`ChainInput`, discharged in `Chain.lean`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC53Assist.CentralKummer
  (tateKummerSelData tateKummerLocalConditions tateKummerCondition tateKummerConditionι)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.LambdaCoef (TateS)
open scoped PowerSeries.WithPiTopology

section Assembly

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S (n + 1))

open scoped Classical in
/-- **The input of piece (c) at the stage `n + 1`**: maps modulo `t` of the `2`-adic Kummer
conditions at the places of the chain into the unramified conditions of the stage, compatible
modulo `t` with the inclusions (tex 3470–3498, 5315–5318). Definition (data). -/
structure ChainInput where
  /-- the maps of the conditions at the places of the chain -/
  F : ∀ j : P.ι × Bool, ModTHom (algebraMap ℤ_[2] (StageRing (n + 1)))
    (stageMk (n + 1) PowerSeries.X)
    (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (genuineUq C.K (P.S (n + 1)) (StageRing (n + 1)) (P.place (n + 1) j)
      (famX P (n + 1) (n + 1) j))
  /-- the compatibility with the inclusions modulo `t` -/
  hι : ∀ (j : P.ι × Bool) (i : ℤ)
    (u : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X i),
    ∃ y, ((famEU P (n + 1) (n + 1) j).i).f i i rfl ((F j).f i u) -
      (coefModTLoc P hFull (n + 1) hh hSs (P.pl j)).f i
        ((tateKummerConditionι ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).f i i rfl u) =
      stageMk (n + 1) PowerSeries.X • y

variable (hpl : ∀ j, P.pl j ∈ S)

open scoped Classical in
/-- **The components of `φ_L`** at the places of the stage: the coefficient map at a place of `S`,
zero at an old place outside `S`. Definition. -/
def stageLocW : (w : Places C.K (P.S₀ (n + 1)) ⊕ (P.ι × Bool)) →
    ModTHom (algebraMap ℤ_[2] (StageRing (n + 1))) (stageMk (n + 1) PowerSeries.X)
      (localSumCx ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
        (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))
      (localCx (StageRing (n + 1)) (GKS C.K (P.S (n + 1)))
        (presGv C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1)))
        (presLoc C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1))) (famM P (n + 1) (n + 1)) w)
  | .inl v₀ =>
    if h : v₀.1 ∈ S then
      (coefModTLoc P hFull (n + 1) hh hSs v₀.1).precomp
        (piProj (localCx ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
          (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) ⟨v₀.1, h⟩)
    else ModTHom.zero _ _
  | .inr j =>
    (coefModTLoc P hFull (n + 1) hh hSs (P.pl j)).precomp
      (piProj (localCx ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
        (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) ⟨P.pl j, hpl j⟩)

variable (hPk : P.Pk ⊆ S) (hkum : KummerPkInput P hFull n) (ch : ChainInput P hFull n hh hSs)

open scoped Classical in
/-- **The components of \`φ_U\`** at the places of the stage (tex 3933–3938, 5315–5318): the old
conditions at the old places of \`S\`, the unramified conditions at the places of the chain, zero
at the old places outside \`S\`. Definition. -/
def stageCondW : (w : Places C.K (P.S₀ (n + 1)) ⊕ (P.ι × Bool)) →
    ModTHom (algebraMap ℤ_[2] (StageRing (n + 1))) (stageMk (n + 1) PowerSeries.X)
      (piCx (tateKummerLocalConditions S ((Ecurve ℓ).baseChange C.K) hFull).U)
      ((presCondS C.K (P.S₀ (n + 1)) (P.S (n + 1)) (StageRing (n + 1)) (famM P (n + 1) (n + 1))
        (famConds P (n + 1) (n + 1)) (P.place (n + 1)) (famX P (n + 1) (n + 1))
        (famEU P (n + 1) (n + 1)) ∅).U w)
  | .inl v₀ =>
    if h : v₀.1 ∈ S then
      (oldCondMap P hFull n hh hSs hkum v₀).F.precomp
        (piProj (tateKummerLocalConditions S ((Ecurve ℓ).baseChange C.K) hFull).U ⟨v₀.1, h⟩)
    else ModTHom.zero _ _
  | .inr j =>
    (ch.F j).precomp
      (piProj (tateKummerLocalConditions S ((Ecurve ℓ).baseChange C.K) hFull).U ⟨P.pl j, hpl j⟩)

open scoped Classical in
/-- **The components of the correction \`κ\`** (tex 5315–5324): the restriction of the inflated
cochain at the old places outside \`S\` (full conditions there), zero elsewhere. Definition. -/
def stageKappaW : (w : Places C.K (P.S₀ (n + 1)) ⊕ (P.ι × Bool)) →
    ModTHom (algebraMap ℤ_[2] (StageRing (n + 1))) (stageMk (n + 1) PowerSeries.X)
      (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K))))
      ((presCondS C.K (P.S₀ (n + 1)) (P.S (n + 1)) (StageRing (n + 1)) (famM P (n + 1) (n + 1))
        (famConds P (n + 1) (n + 1)) (P.place (n + 1)) (famX P (n + 1) (n + 1))
        (famEU P (n + 1) (n + 1)) ∅).U w)
  | .inl v₀ => if h : v₀.1 ∈ S then ModTHom.zero _ _ else (oldKappa P hFull n hh hSs hPk v₀ h).F
  | .inr _ => ModTHom.zero _ _

/-! ### Evaluation of the components -/

omit [(Ecurve ℓ).IsElliptic] in
theorem ModTHom.dite_f_pos {A A' : Type} [CommRing A] [CommRing A'] {σ : A →+* A'} {t : A'}
    {X : GCx A} {Y : GCx A'} {p : Prop} [Decidable p] (a : p → ModTHom σ t X Y)
    (b : ¬p → ModTHom σ t X Y) (h : p) (i : ℤ) (z : X.X i) :
    (dite p a b).f i z = (a h).f i z := by
  rw [dite_eq_left h]

omit [(Ecurve ℓ).IsElliptic] in
theorem ModTHom.dite_f_neg {A A' : Type} [CommRing A] [CommRing A'] {σ : A →+* A'} {t : A'}
    {X : GCx A} {Y : GCx A'} {p : Prop} [Decidable p] (a : p → ModTHom σ t X Y)
    (b : ¬p → ModTHom σ t X Y) (h : ¬p) (i : ℤ) (z : X.X i) :
    (dite p a b).f i z = (b h).f i z := by
  rw [dite_eq_right h]

open scoped Classical in
theorem stageLocW_inl_pos (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∈ S) (i : ℤ)
    (z : (localSumCx ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
      (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K))).X i) :
    (stageLocW P hFull n hh hSs hpl (.inl v₀)).f i z =
      (coefModTLoc P hFull (n + 1) hh hSs v₀.1).f i (z ⟨v₀.1, h⟩) := by
  rw [stageLocW]
  exact ModTHom.dite_f_pos _ _ h _ _

open scoped Classical in
theorem stageLocW_inl_neg (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∉ S) (i : ℤ)
    (z : (localSumCx ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
      (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K))).X i) :
    (stageLocW P hFull n hh hSs hpl (.inl v₀)).f i z = 0 := by
  rw [stageLocW]
  exact ModTHom.dite_f_neg _ _ h _ _

theorem stageLocW_inr (j : P.ι × Bool) (i : ℤ)
    (z : (localSumCx ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
      (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K))).X i) :
    (stageLocW P hFull n hh hSs hpl (.inr j)).f i z =
      (coefModTLoc P hFull (n + 1) hh hSs (P.pl j)).f i (z ⟨P.pl j, hpl j⟩) :=
  rfl

open scoped Classical in
theorem stageCondW_inl_pos (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∈ S) (i : ℤ)
    (u : (piCx (tateKummerLocalConditions S ((Ecurve ℓ).baseChange C.K) hFull).U).X i) :
    (stageCondW P hFull n hh hSs hpl hkum ch (.inl v₀)).f i u =
      (oldCondMap P hFull n hh hSs hkum v₀).F.f i (u ⟨v₀.1, h⟩) := by
  rw [stageCondW]
  exact ModTHom.dite_f_pos _ _ h _ _

open scoped Classical in
theorem stageCondW_inl_neg (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∉ S) (i : ℤ)
    (u : (piCx (tateKummerLocalConditions S ((Ecurve ℓ).baseChange C.K) hFull).U).X i) :
    (stageCondW P hFull n hh hSs hpl hkum ch (.inl v₀)).f i u = 0 := by
  rw [stageCondW]
  exact ModTHom.dite_f_neg _ _ h _ _

theorem stageCondW_inr (j : P.ι × Bool) (i : ℤ)
    (u : (piCx (tateKummerLocalConditions S ((Ecurve ℓ).baseChange C.K) hFull).U).X i) :
    (stageCondW P hFull n hh hSs hpl hkum ch (.inr j)).f i u = (ch.F j).f i (u ⟨P.pl j, hpl j⟩) :=
  rfl

open scoped Classical in
theorem stageKappaW_inl_pos (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∈ S) (i : ℤ)
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X i) :
    (stageKappaW P hFull n hh hSs hPk (.inl v₀)).f i a = 0 := by
  rw [stageKappaW]
  exact ModTHom.dite_f_pos _ _ h _ _

open scoped Classical in
theorem stageKappaW_inl_neg (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∉ S) (i : ℤ)
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X i) :
    (stageKappaW P hFull n hh hSs hPk (.inl v₀)).f i a = (oldKappa P hFull n hh hSs hPk v₀ h).F.f i a := by
  rw [stageKappaW]
  exact ModTHom.dite_f_neg _ _ h _ _

theorem stageKappaW_inr (j : P.ι × Bool) (i : ℤ)
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X i) :
    (stageKappaW P hFull n hh hSs hPk (.inr j)).f i a = 0 :=
  rfl

/-! ### Restriction and the coefficient maps -/

/-- **At a place of `S`, restriction commutes with the coefficient maps** (exactly):
`res_v ∘ φ_G = φ_v ∘ res_v`, since `infl ∘ p_v^{S s} = p_v^S` (`locMap_compat`). PROVED. -/
theorem stage_res_comm (v : HeightOneSpectrum (𝓞 C.K)) :
    ∀ (i : ℤ)
      (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X i),
      (natHom (resCochains (k := StageRing (n + 1)) (M := famM P (n + 1) (n + 1))
          (locMap C.K (P.S (n + 1)) v))).f i i rfl ((coefModTGlob P hFull (n + 1) hh hSs).f i a) =
        (coefModTLoc P hFull (n + 1) hh hSs v).f i
          ((natHom (resCochains (k := ℤ_[2]) (M := TateS C.K S ((Ecurve ℓ).baseChange C.K))
            (locMap C.K S v))).f i i rfl a)
  | Int.ofNat m, a => by
    apply Subtype.ext
    funext g
    change stageCoef P hFull (n + 1) (asFun ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K))
        a.1 (inflMap C.K hSs ∘ (locMap C.K (P.S (n + 1)) v ∘ g))) =
      stageCoef P hFull (n + 1) (asFun ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K))
        a.1 (locMap C.K S v ∘ (ContinuousMonoidHom.id (Gloc C.K v) ∘ g)))
    congr 2
    funext r
    exact locMap_compat C.K hSs v (g r)
  | Int.negSucc _, _ => rfl

/-! ### The two congruences -/

/-- The target inclusion at a place applied to `φ_U`. Definition (auxiliary). -/
def condWf (w : Places C.K (P.S₀ (n + 1)) ⊕ (P.ι × Bool)) (i : ℤ)
    (u : (piCx (tateKummerLocalConditions S ((Ecurve ℓ).baseChange C.K) hFull).U).X i) :
    (localCx (StageRing (n + 1)) (GKS C.K (P.S (n + 1)))
      (presGv C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1)))
      (presLoc C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1))) (famM P (n + 1) (n + 1)) w).X i :=
  ((presCondS C.K (P.S₀ (n + 1)) (P.S (n + 1)) (StageRing (n + 1)) (famM P (n + 1) (n + 1))
    (famConds P (n + 1) (n + 1)) (P.place (n + 1)) (famX P (n + 1) (n + 1))
    (famEU P (n + 1) (n + 1)) ∅).i w).f i i rfl ((stageCondW P hFull n hh hSs hpl hkum ch w).f i u)

/-- `φ_L` at a place. Definition (auxiliary). -/
def locWf (w : Places C.K (P.S₀ (n + 1)) ⊕ (P.ι × Bool)) (i : ℤ)
    (z : (localSumCx ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
      (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K))).X i) :
    (localCx (StageRing (n + 1)) (GKS C.K (P.S (n + 1)))
      (presGv C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1)))
      (presLoc C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1))) (famM P (n + 1) (n + 1)) w).X i :=
  (stageLocW P hFull n hh hSs hpl w).f i z

/-- The target inclusion at a place applied to `κ`. Definition (auxiliary). -/
def kappaWf (w : Places C.K (P.S₀ (n + 1)) ⊕ (P.ι × Bool)) (i : ℤ)
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X i) :
    (localCx (StageRing (n + 1)) (GKS C.K (P.S (n + 1)))
      (presGv C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1)))
      (presLoc C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1))) (famM P (n + 1) (n + 1)) w).X i :=
  ((presCondS C.K (P.S₀ (n + 1)) (P.S (n + 1)) (StageRing (n + 1)) (famM P (n + 1) (n + 1))
    (famConds P (n + 1) (n + 1)) (P.place (n + 1)) (famX P (n + 1) (n + 1))
    (famEU P (n + 1) (n + 1)) ∅).i w).f i i rfl ((stageKappaW P hFull n hh hSs hPk w).f i a)

/-- The target restriction at a place applied to `φ_G`. Definition (auxiliary). -/
def resGWf (w : Places C.K (P.S₀ (n + 1)) ⊕ (P.ι × Bool)) (i : ℤ)
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X i) :
    (localCx (StageRing (n + 1)) (GKS C.K (P.S (n + 1)))
      (presGv C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1)))
      (presLoc C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1))) (famM P (n + 1) (n + 1)) w).X i :=
  (natHom (resCochains (k := StageRing (n + 1)) (M := famM P (n + 1) (n + 1))
    (presLoc C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1)) w))).f i i rfl
    ((coefModTGlob P hFull (n + 1) hh hSs).f i a)

open scoped Classical in
theorem condWf_inl_neg (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∉ S) (i : ℤ)
    (u : (piCx (tateKummerLocalConditions S ((Ecurve ℓ).baseChange C.K) hFull).U).X i) :
    condWf P hFull n hh hSs hpl hkum ch (.inl v₀) i u = 0 := by
  unfold condWf
  rw [stageCondW_inl_neg P hFull n hh hSs hpl hkum ch v₀ h]
  exact map_zero _

open scoped Classical in
theorem locWf_inl_pos (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∈ S) (i : ℤ)
    (z : (localSumCx ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
      (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K))).X i) :
    locWf P hFull n hh hSs hpl (.inl v₀) i z =
      (coefModTLoc P hFull (n + 1) hh hSs v₀.1).f i (z ⟨v₀.1, h⟩) :=
  stageLocW_inl_pos P hFull n hh hSs hpl v₀ h i z

open scoped Classical in
theorem locWf_inl_neg (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∉ S) (i : ℤ)
    (z : (localSumCx ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
      (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K))).X i) :
    locWf P hFull n hh hSs hpl (.inl v₀) i z = 0 :=
  stageLocW_inl_neg P hFull n hh hSs hpl v₀ h i z

theorem locWf_inr (j : P.ι × Bool) (i : ℤ)
    (z : (localSumCx ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
      (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K))).X i) :
    locWf P hFull n hh hSs hpl (.inr j) i z =
      (coefModTLoc P hFull (n + 1) hh hSs (P.pl j)).f i (z ⟨P.pl j, hpl j⟩) :=
  rfl

open scoped Classical in
theorem kappaWf_inl_pos (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∈ S) (i : ℤ)
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X i) :
    kappaWf P hFull n hh hSs hPk (.inl v₀) i a = 0 := by
  unfold kappaWf
  rw [stageKappaW_inl_pos P hFull n hh hSs hPk v₀ h]
  exact map_zero _

open scoped Classical in
theorem kappaWf_inl_neg (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∉ S) (i : ℤ)
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X i) :
    kappaWf P hFull n hh hSs hPk (.inl v₀) i a =
      (famCond P n v₀).i.f i i rfl ((oldKappa P hFull n hh hSs hPk v₀ h).F.f i a) := by
  unfold kappaWf
  rw [stageKappaW_inl_neg P hFull n hh hSs hPk v₀ h]
  rfl

theorem kappaWf_inr (j : P.ι × Bool) (i : ℤ)
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X i) :
    kappaWf P hFull n hh hSs hPk (.inr j) i a = 0 := by
  unfold kappaWf
  rw [stageKappaW_inr P hFull n hh hSs hPk j]
  exact map_zero _

/-- **At a place of `S`, `res' ∘ φ_G = φ_L ∘ res`** (exactly). PROVED. -/
theorem resGWf_eq (w : Places C.K (P.S₀ (n + 1)) ⊕ (P.ι × Bool)) (hw : presPrime C.K (P.S₀ (n + 1))
      (P.S (n + 1)) (P.place (n + 1)) w ∈ S) (i : ℤ)
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X i) :
    resGWf P hFull n hh hSs w i a =
      (coefModTLoc P hFull (n + 1) hh hSs
        (presPrime C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1)) w)).f i
        ((resS ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
          (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K))).f i i rfl a
          ⟨_, hw⟩) :=
  stage_res_comm P hFull n hh hSs _ i a

omit [(Ecurve ℓ).IsElliptic] in
theorem exists_smul_of_sub_sub {k : Type} [CommRing k] {N : Type} [AddCommGroup N] [Module k N]
    (t : k) {A B C : N} (h1 : A = B) (h2 : C = 0) : ∃ y, A - B - C = t • y :=
  ⟨0, by rw [h1, h2, sub_self, sub_zero, smul_zero]⟩

theorem resGWf_inr (j : P.ι × Bool) (i : ℤ)
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X i) :
    resGWf P hFull n hh hSs (.inr j) i a =
      locWf P hFull n hh hSs hpl (.inr j) i
        ((resS ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
          (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K))).f i i rfl a) :=
  stage_res_comm P hFull n hh hSs (P.pl j) i a

open scoped Classical in
/-- **The conditions are carried to the conditions modulo `t`**, componentwise over the places
of the stage (tex 3933–3938, 5315–5318). PROVED. -/
theorem stage_hι_comp (i : ℤ)
    (u : (piCx (tateKummerLocalConditions S ((Ecurve ℓ).baseChange C.K) hFull).U).X i) :
    ∀ w : Places C.K (P.S₀ (n + 1)) ⊕ (P.ι × Bool), ∃ y,
      condWf P hFull n hh hSs hpl hkum ch w i u -
        locWf P hFull n hh hSs hpl w i
          ((piMap (tateKummerLocalConditions S ((Ecurve ℓ).baseChange C.K) hFull).i).f i i rfl u) =
        stageMk (n + 1) PowerSeries.X • y
  | .inl v₀ => by
    by_cases h : v₀.1 ∈ S
    · rw [locWf_inl_pos P hFull n hh hSs hpl v₀ h]
      obtain ⟨y, hy⟩ := (oldCondMap P hFull n hh hSs hkum v₀).hι i (u ⟨v₀.1, h⟩)
      refine ⟨y, Eq.trans ?_ hy⟩
      unfold condWf
      rw [stageCondW_inl_pos P hFull n hh hSs hpl hkum ch v₀ h]
      rfl
    · rw [condWf_inl_neg P hFull n hh hSs hpl hkum ch v₀ h, locWf_inl_neg P hFull n hh hSs hpl v₀ h,
        sub_zero]
      exact ⟨0, (smul_zero _).symm⟩
  | .inr j => ch.hι j i (u ⟨P.pl j, hpl j⟩)

open scoped Classical in
/-- **Restriction up to the correction, modulo `t`**, componentwise over the places of the stage
(tex 5315–5324). PROVED. -/
theorem stage_hres_comp (i : ℤ)
    (a : (natCx (contCochains ℤ_[2] (GKS C.K S) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))).X i) :
    ∀ w : Places C.K (P.S₀ (n + 1)) ⊕ (P.ι × Bool), ∃ y,
      resGWf P hFull n hh hSs w i a -
        locWf P hFull n hh hSs hpl w i
          ((resS ℤ_[2] (GKS C.K S) (fun v : Places C.K S => Gloc C.K v.1)
            (fun v => locMap C.K S v.1) (TateS C.K S ((Ecurve ℓ).baseChange C.K))).f i i rfl a) -
        kappaWf P hFull n hh hSs hPk w i a =
        stageMk (n + 1) PowerSeries.X • y
  | .inl v₀ => by
    by_cases h : v₀.1 ∈ S
    · rw [kappaWf_inl_pos P hFull n hh hSs hPk v₀ h, sub_zero,
        locWf_inl_pos P hFull n hh hSs hpl v₀ h]
      exact ⟨0, (sub_eq_zero.2 (resGWf_eq P hFull n hh hSs (.inl v₀) h i a)).trans
        (smul_zero _).symm⟩
    · rw [kappaWf_inl_neg P hFull n hh hSs hPk v₀ h, locWf_inl_neg P hFull n hh hSs hpl v₀ h,
        sub_zero]
      obtain ⟨y, hy⟩ := (oldKappa P hFull n hh hSs hPk v₀ h).hres i a
      refine ⟨y, Eq.trans ?_ hy⟩
      rfl
  | .inr j => exists_smul_of_sub_sub _ (resGWf_inr P hFull n hh hSs hpl j i a)
      (kappaWf_inr P hFull n hh hSs hPk j i a)

/-! ### The map of the fibre data -/

open ZInQ.Contrib.OneProof.MsHeegnerStages (SelData.bc fib0 Rz stageSelData stageFibreData)

/-- **The stage comparison as a map of Selmer data** at the stage `n + 1` (tex 3912–3938,
5315–5324): from the base change of the `2`-adic Kummer data over `S` along `ℤ₂ → ℤ/2^{n+1}` to
the fibre `t = 0` of the stage data. It is the base change along `fib0` of the maps modulo `t`.
Definition (the two identities PROVED). -/
def stageHom :
    SelDataHom (SelData.bc (Rz (n + 1)) (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull))
      (stageFibreData P (n + 1)) :=
  letI := (fib0 (n + 1)).toAlgebra
  SelDataHom.ofModT (algebraMap ℤ_[2] (StageRing (n + 1))) (fib0_algebraMap (n + 1))
    (fib0_t (n + 1)) (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)
    (stageSelData P (n + 1)) (coefModTGlob P hFull (n + 1) hh hSs)
    (ModTHom.piLift (stageCondW P hFull n hh hSs hpl hkum ch))
    (ModTHom.piLift (stageLocW P hFull n hh hSs hpl))
    (ModTHom.piLift (stageKappaW P hFull n hh hSs hPk))
    (fun i u => pi_exists_smul _ _ (stage_hι_comp P hFull n hh hSs hpl hkum ch i u))
    (fun i a => pi_exists_smul _ _ (stage_hres_comp P hFull n hh hSs hpl hPk i a))

end Assembly

end ZInQ.Contrib.OneProof.Ms7Mx.E4
