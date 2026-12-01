import ZInQKernel.Contrib.OneProof.MsRetarget.Assembly
import ZInQKernel.Contrib.OneProof.RC.AddressGenuine.DensityLeaf

/-!
# The odd minimum `δ_o` on the intrinsic odd filter: the generic part

Manuscript `diophantine_zq.tex`, the order of choices of Theorem 5.3 (tex 2584–2603: `δ_o` is the
minimum of the intrinsic odd source, then the final companion `k` is fixed, and "the intrinsic odd
symbol continues to omit the primes of `k`"), Proposition `ex:app-odd-minimum` (tex 10151–10200:
"Fix the original odd filter … (F.4)–(F.5) before any odd minimum is chosen … an attained finite
integer minimum `δ_o`"), and Proposition `ex:app-final-family` (tex 10792–10861).

The generic assembly `MsRetarget.rcSteps_or_rankOne_of_leavesBrT` takes `δ` as the least visible
depth over the stage support `W.admissible` (rows prime to the final `k`) and runs App G's
final-family argument on that support. Here everything is stated over a second odd filter `oddI`
(the intrinsic one, which keeps indices divisible by primes of `k`):

* `addressInput_mono` (PROVED): the address input of App G is monotone in the odd filter;
* `finalFamilyTarget_of_intrinsic` (PROVED): App G's final family (3.9) on the filter `oddI`, from
  (O.8) and (F.5) on `oddI`, `δ_o` the attained minimum over `oddI` (whence (F.6) on `oddI`), and
  the address input on `oddI`; the proof is batch 3's `finalFamily39_proof` (tex 10808–10861);
* `oddWitness_of_intrinsicMin` (PROVED): the stabilized odd witness of the address construction
  from `δ_o` attained on the intrinsic filter of the label data (tex 2590–2593, 10190–10199,
  10541–10547), by the existing stabilization argument `oddWitness_of_depthMin` run with the
  intrinsic filter as the stage support;
* `AddressDensityLeafI` (definition) and `addressInput_of_intrinsic` (PROVED): the density form of
  the address leaf at label data whose intrinsic filter is `oddI`, and the address input on `oddI`
  at every coarse constant;
* `IntrinsicFinalLeaves`, `RCLeavesBrO` (definitions), `rcSteps_or_rankOne_of_leavesBrO`,
  `branchPackageNode_of_leavesBrO`, **`restrictedConverseGenuine_of_leavesBrO`** (PROVED): the
  add-only variant of the generic assembly in which `δ_o` is the least visible depth over the
  intrinsic filter `oddI ℓ … h …` (a filter depending only on `ℓ` and `h`), chosen from (F.5) on that
  filter and the attained minimum of the stage support (`exists_isLeast_of_F5'`, tex
  10187–10195); the post leaves are asked at that `δ_o`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3OddMin

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.AddressGenuine

attribute [local instance] Nat.fact_prime_two

/-! ## The attained minimum on a larger filter -/

section Minimum

variable {U : Ultrafilter ℕ} {M : ℕ → ℕ} {v : ℕ → ℤ → WithTop ℤ}

/-- The depth set is monotone in the filter (PROVED). -/
theorem depthSet_mono' {adm odd : ℕ → ℤ → Prop} (hsub : ∀ θ d, adm θ d → odd θ d) :
    AppGEndpoints.DepthSet U M v adm ⊆ AppGEndpoints.DepthSet U M v odd := by
  rintro r ⟨Wb, Ds, hev⟩
  exact ⟨Wb, Ds, hev.mono fun θ ⟨h1, h2⟩ => ⟨hsub θ _ h1, h2⟩⟩

/-- **(F.5) bounds the visible depths below** (PROVED): if `min(M, ω(n) − C) ≤ v(n)` on a filter,
every visible depth along that filter is at least `−C` (tex 10186–10195). -/
theorem depth_ge_of_F5' {odd : ℕ → ℤ → Prop} {C : ℚ}
    (hF5 : ∀ j (n : ℤ), odd j n →
      AppGEndpoints.QLe (min (M j : ℚ) (AppGEndpoints.omega n - C)) (v j n)) :
    ∀ r ∈ AppGEndpoints.DepthSet U M v odd, -C ≤ (r : ℚ) := by
  rintro r ⟨Wb, Ds, hev⟩
  obtain ⟨θ, hodd, -, hlt, heq⟩ := hev.exists
  have h := hF5 θ (Ds θ) hodd _ heq
  rw [heq] at hlt
  have hlt' : ((AppGEndpoints.omega (Ds θ) : ℤ) + r : ℤ) < (M θ : ℤ) := by exact_mod_cast hlt
  have hlt'' : ((AppGEndpoints.omega (Ds θ) : ℚ) + r) < (M θ : ℚ) := by exact_mod_cast hlt'
  have h' : min (M θ : ℚ) (AppGEndpoints.omega (Ds θ) - C) ≤
      (AppGEndpoints.omega (Ds θ) : ℚ) + r := by
    have := h
    push_cast at this
    exact this
  rcases le_total (M θ : ℚ) (AppGEndpoints.omega (Ds θ) - C) with hle | hle
  · rw [min_eq_left hle] at h'
    linarith
  · rw [min_eq_right hle] at h'
    linarith

/-- **The attained minimum over a filter containing the stage support** (PROVED; tex 10187–10195:
the set of depths is nonempty, since it contains the attained depth of the stage support, and
bounded below by (F.5); its least element is `δ_o`, and `δ_o ≤ δ`). -/
theorem exists_isLeast_of_F5' {adm odd : ℕ → ℤ → Prop} (hsub : ∀ θ d, adm θ d → odd θ d)
    {δ : ℤ} (hδ : IsLeast (AppGEndpoints.DepthSet U M v adm) δ) {C : ℚ}
    (hF5 : ∀ j (n : ℤ), odd j n →
      AppGEndpoints.QLe (min (M j : ℚ) (AppGEndpoints.omega n - C)) (v j n)) :
    ∃ δo : ℤ, IsLeast (AppGEndpoints.DepthSet U M v odd) δo ∧ δo ≤ δ := by
  classical
  have hne : δ ∈ AppGEndpoints.DepthSet U M v odd := depthSet_mono' hsub hδ.1
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, z ∈ AppGEndpoints.DepthSet U M v odd → b ≤ z :=
    ⟨⌈-C⌉, fun z hz => Int.ceil_le.mpr (depth_ge_of_F5' hF5 z hz)⟩
  obtain ⟨δo, hδo, hmin⟩ := Int.exists_least_of_bdd hbdd ⟨δ, hne⟩
  exact ⟨δo, ⟨hδo, fun z hz => hmin z hz⟩, hmin δ hne⟩

end Minimum

/-! ## App G on an odd filter -/

section AppG

variable {ℓ : ℕ}

/-- **The address input is monotone in the odd filter** (PROVED): the filter enters the
hypothesis (F.6) negatively and the realized addresses positively. -/
theorem addressInput_mono {U : Ultrafilter ℕ} {M : ℕ → ℕ} {v : ℕ → ℤ → WithTop ℤ}
    {adm adm' : ℕ → ℤ → Prop} {prepared : ℤ → Prop} {Lstar : ℤ → ℚ} {k δ CeFinal : ℤ}
    {Ccoarse : ℚ} {Fam : Type} {dim : Fam → ℕ} {hfam : (F : Fam) → (Fin (dim F) → ZMod 2) → ℤ}
    {FamAdm : Fam → Prop} (hsub : ∀ θ D, adm θ D → adm' θ D)
    (h : AppGEndpoints.AddressInput U M v adm prepared Lstar k δ CeFinal Ccoarse Fam dim hfam
      FamAdm) :
    AppGEndpoints.AddressInput U M v adm' prepared Lstar k δ CeFinal Ccoarse Fam dim hfam FamAdm := by
  obtain ⟨b₀, hb⟩ := h
  refine ⟨b₀, fun b hb₀ => ?_⟩
  obtain ⟨Wb, t, A, hA, hreal⟩ := hb b hb₀
  refine ⟨Wb, t, A, hA, fun T hT1 hT2 θ hθ hF6 hM1 hM2 => ?_⟩
  obtain ⟨F, hdim, hadm, hx⟩ :=
    hreal T hT1 hT2 θ hθ (fun D hD => hF6 D (hsub θ D hD)) hM1 hM2
  refine ⟨F, hdim, hadm, fun x hx0 => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hx x hx0
  exact ⟨h1, h2, hsub θ _ h3, h4⟩

/-- **The final family (3.9) on the odd filter `oddI`** (PROVED; App G, Propositions
`ex:app-odd-minimum` and `ex:app-final-family`, tex 10151–10206, 10792–10861): (O.8) and (F.5)
on `oddI`, `δ_o = W.δo` the attained minimum of the visible depths over `oddI`, which gives
(F.6) on `oddI` (`f6_of_isLeast`), and in Branch 2 the address input on `oddI`; then batch 3's
`finalFamily39_proof` with `C_o = δ_o + C_det`, `C_e = C_{e,final}`. -/
theorem finalFamilyTarget_of_intrinsic (W : WData ℓ) (oddI : ℕ → ℤ → Prop)
    (hM : Tendsto W.Mθ (W.stages : Filter ℕ) atTop) {Cdet : ℤ}
    (hvis : ∀ θ Dd, oddI θ Dd → vZ (W.aθ θ Dd) < W.Mθ θ →
      AnalyticRank (Etw ℓ Dd) 1 ∧ (W.jgen Dd : WithTop ℤ) ≤ vZ (W.aθ θ Dd) + Cdet)
    {C : ℚ}
    (hF5 : ∀ θ Dd, oddI θ Dd →
      AppGEndpoints.QLe (min (W.Mθ θ : ℚ) (AppGEndpoints.omega Dd - C)) (vZ (W.aθ θ Dd)))
    (hmin : IsLeast
      (AppGEndpoints.DepthSet W.stages W.Mθ (fun θ Dd => vZ (W.aθ θ Dd)) oddI) W.δo)
    (hAddr : ¬ W.OddEmptyUnit → ∃ CeFinal : ℤ,
      AppGEndpoints.AddressInput W.stages W.Mθ (fun θ Dd => vZ (W.aθ θ Dd)) oddI W.prepared
        W.Lstar W.kfin W.δo CeFinal C Family Family.b Family.h (Family.Admissible W.S W.kfin)) :
    FinalFamilyTarget W.toRCData := by
  intro hU
  obtain ⟨CeFinal, hA⟩ := hAddr hU
  have hF6 := AppGEndpoints.f6_of_isLeast hF5 hmin
  obtain ⟨b₀, hb⟩ := AppGEndpoints.finalFamily39_proof W.stages W.Mθ
    (fun θ Dd => vZ (W.aθ θ Dd)) oddI (fun h => AnalyticRank (Etw ℓ h) 1) W.prepared W.jgen
    W.Lstar W.kfin W.δo Cdet CeFinal C Family Family.b Family.h (Family.Admissible W.S W.kfin)
    hM hvis hF5 hF6 hA
  exact ⟨W.δo + Cdet, CeFinal, b₀, fun b hb₀ => by
    obtain ⟨F, hFb, hadm, hx⟩ := hb b hb₀
    exact ⟨F, hFb, hadm, fun x hx0 => hx x hx0⟩⟩

end AppG

/-! ## The odd witness and the address input on the intrinsic filter -/

section Address

variable {ℓ : ℕ}

/-- The datum `W` with its stage support replaced by an odd filter (definition). Every other
field is that of `W`. -/
def withOddFilter (W : WData ℓ) (oddI : ℕ → ℤ → Prop) : WData ℓ :=
  { W with admissible := oddI }

/-- The label data of `W` read over `withOddFilter W D.oddAdmissible` (definition): the same
moduli, moving primes and intrinsic filter. -/
def LabelData.toOddFilter {W : WData ℓ} (D : LabelData W) :
    LabelData (withOddFilter W D.oddAdmissible) where
  m := D.m
  m₁ := D.m₁
  m₂ := D.m₂
  m_pos := D.m_pos
  m₁_pos := D.m₁_pos
  m₂_pos := D.m₂_pos
  dvd₁ := D.dvd₁
  dvd₂ := D.dvd₂
  four₁ := D.four₁
  four₂ := D.four₂
  eight₁ := D.eight₁
  eight₂ := D.eight₂
  kdvd := D.kdvd
  bad₁ := D.bad₁
  bad₂ := D.bad₂
  ℓ₀ := D.ℓ₀
  ℓ₀_prime := D.ℓ₀_prime
  ℓ₀_cop := D.ℓ₀_cop
  oddAdmissible := D.oddAdmissible
  oddAdmissible_iff := fun _ _ _ => Iff.rfl

/-- **The odd witness from the minimum attained on the intrinsic filter** (PROVED; tex 2590–2593,
10190–10199, 10541–10547): the stabilization argument `oddWitness_of_depthMin`, run with the
intrinsic filter of `D` as the stage support. The witness is a statement about the intrinsic odd
reading `Rodd W D` alone, so the minimum need only be attained on that filter. -/
theorem oddWitness_of_intrinsicMin {W : WData ℓ} (D : LabelData W)
    (hδ : W.δo ∈
      AppGEndpoints.DepthSet W.stages W.Mθ (fun θ Dd => vZ (W.aθ θ Dd)) D.oddAdmissible)
    (hU : ¬ W.OddEmptyUnit) (hodd : OddReadings W D) (hofilt : OddFilter W D)
    (hsf : ∀ θ d, D.oddAdmissible θ d → Squarefree d) : OddWitness W D :=
  oddWitness_of_depthMin (W := withOddFilter W D.oddAdmissible) (LabelData.toOddFilter D) hδ hU
    hodd (fun θ d h => ⟨(hofilt θ d h).1, hsf θ d h⟩) (fun θ d h => (hofilt θ d h).2.2.2)
    (fun _ _ h => h)

/-- **The density form of the address leaf at an intrinsic filter `oddI`** (definition): the
conjuncts of `AddressDensityLeaf` at label data whose intrinsic odd filter is `oddI`. -/
def AddressDensityLeafI (W : WData ℓ) (oddI : ℕ → ℤ → Prop) : Prop :=
  ∃ (D : LabelData W) (Rev : Finset ℕ → ZMod 2), D.oddAdmissible = oddI ∧ FreshPrime W D ∧
    OddDensityModels W D ∧ OddFilter W D ∧ PreparedFilter W D ∧ EvenDensityModels W D Rev ∧
    EvenFilter W D Rev ∧ KSplitSeed W D Rev ∧ EvenReading W D Rev

/-- **The address input on the intrinsic filter** (PROVED): in Branch 2, from the density form
at `oddI`, the companion leaf, `δ_o` attained on `oddI`, squarefree indices of `oddI` and the
stage support inside `oddI`, at every coarse constant: the genuine address package
(`addressPackageStaged_of_genuine`, with the witness `oddWitness_of_intrinsicMin`), its address
input on the stage support, and `addressInput_mono`. -/
theorem addressInput_of_intrinsic {W : WData ℓ} {oddI : ℕ → ℤ → Prop} (hℓ : Adm ℓ)
    (hcomp : CompanionLeaf W) (hU : ¬ W.OddEmptyUnit) (hL : AddressDensityLeafI W oddI)
    (hδ : W.δo ∈ AppGEndpoints.DepthSet W.stages W.Mθ (fun θ Dd => vZ (W.aθ θ Dd)) oddI)
    (hsf : ∀ θ d, oddI θ d → Squarefree d) (hsub : ∀ θ d, W.admissible θ d → oddI θ d)
    (Ccoarse : ℚ) :
    ∃ CeFinal : ℤ, AppGEndpoints.AddressInput W.stages W.Mθ (fun θ Dd => vZ (W.aθ θ Dd)) oddI
      W.prepared W.Lstar W.kfin W.δo CeFinal Ccoarse Family Family.b Family.h
      (Family.Admissible W.S W.kfin) := by
  obtain ⟨D, Rev, hD, hfresh, hodd, hofilt, hprep, hev, hefilt, hseed, hread⟩ := hL
  subst hD
  obtain ⟨_, hksf, _, _, _, h4, _⟩ := hcomp hU
  have hk : Odd W.kfin := Int.odd_iff.mpr (by omega)
  have hR : OddReadings W D := oddReadings_of_galois W D (oddGaloisModels_of_density W D hodd)
  obtain ⟨CeFinal, hA⟩ := addressInput_of_packageZeroTotal W Ccoarse
    (addressPackageZeroTotal_of_staged W Ccoarse
      (addressPackageStaged_of_genuine W D Rev hℓ hk hksf hfresh hR
        (oddWitness_of_intrinsicMin D hδ hU hR hofilt hsf) hofilt hprep
        (evenReadings_of_galois W D Rev (evenGaloisModels_of_density W D Rev hev)) hefilt hseed
        hread Ccoarse))
  exact ⟨CeFinal, addressInput_mono hsub hA⟩

end Address

/-! ## The generic assembly with `δ_o` on the intrinsic filter -/

/-- **The App G inputs on the intrinsic filter at a final datum**: (O.8) on `oddI`, squarefree
indices of `oddI`, and in Branch 2 the density form of the address leaf at label data whose
intrinsic filter is `oddI`. Kind: definition. -/
structure IntrinsicFinalLeaves {ℓ : ℕ} (W : WData ℓ) (oddI : ℕ → ℤ → Prop) : Prop where
  /-- (O.8) on the intrinsic filter (tex 9407–9445) -/
  vis : ∃ Cdet : ℤ, ∀ θ Dd, oddI θ Dd → vZ (W.aθ θ Dd) < W.Mθ θ →
    AnalyticRank (Etw ℓ Dd) 1 ∧ (W.jgen Dd : WithTop ℤ) ≤ vZ (W.aθ θ Dd) + Cdet
  /-- the intrinsic filter consists of squarefree indices (tex 2016–2029) -/
  sqfree : ∀ θ d, oddI θ d → Squarefree d
  /-- the address leaf at the intrinsic filter (tex 10508–10861) -/
  address : ¬ W.OddEmptyUnit → AddressDensityLeafI W oddI

/-- **The leaves of the generic assembly with `δ_o` on the intrinsic filter.** The fields of
`RCLeavesBrT` (the pre leaves unchanged), an intrinsic odd filter `oddI ℓ … h …` depending only on
`ℓ` and `h` (hence fixed before the final datum's `δ_o`, and given before `k` in the manuscript's
order: `k` depends only on `ℓ` and `h`), the stage support inside it, (F.5) on it before any odd
minimum (tex 10155–10158, 10180–10188), and the post leaves together with the App G inputs on
the intrinsic filter at every `δ_o` attained on it. Kind: definition. -/
structure RCLeavesBrO (Eq35L : (ℓ : ℕ) → WData ℓ → Prop)
    (Post : (ℓ : ℕ) → WData ℓ → Prop) where
  /-- as `RCLeavesBrT.hlPrint` -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- as `RCLeavesBrT.shimuraEmbeddings` -/
  shimuraEmbeddings : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms
  /-- as `RCLeavesBrT.carayolEulerFactors` -/
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  /-- as `RCLeavesBrT.faltingsRigidity` -/
  faltingsRigidity :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  /-- as `RCLeavesBrT.data` -/
  data : ∀ ℓ : ℕ, ℤ → WData ℓ
  /-- as `RCLeavesBrT.pre` -/
  pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    PreLeavesT Eq35L ((data ℓ h).withHstar h)
  /-- the intrinsic odd filter (tex 2016–2029, 9471–9489), a function of `ℓ` and `h` only (the
  hypotheses are propositions) -/
  oddI : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h → ℕ → ℤ → Prop
  /-- the stage support lies in the intrinsic odd filter (tex 2027–2029, 10594–10596) -/
  odd_sub : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    ∀ θ d, ((data ℓ h).withHstar h).admissible θ d → oddI ℓ hadm hSel h hG θ d
  /-- (F.5) on the intrinsic odd filter, before any odd minimum (tex 10155–10158, 10180–10188) -/
  odd_F5 : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    ∃ C : ℚ, ∀ θ d, oddI ℓ hadm hSel h hG θ d →
      AppGEndpoints.QLe (min (((data ℓ h).withHstar h).Mθ θ : ℚ) (AppGEndpoints.omega d - C))
        (vZ (((data ℓ h).withHstar h).aθ θ d))
  /-- the post leaves and the App G inputs on the intrinsic filter, in Branch 2, at every `δ_o`
  attained on the intrinsic filter -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    ∀ δ : ℤ, IsLeast (AppGEndpoints.DepthSet ((data ℓ h).withHstar h).stages
      ((data ℓ h).withHstar h).Mθ (fun θ Dd => vZ (((data ℓ h).withHstar h).aθ θ Dd))
      (oddI ℓ hadm hSel h hG)) δ →
      ¬ ((data ℓ h).withChoices h δ).OddEmptyUnit →
      Post ℓ ((data ℓ h).withChoices h δ) ∧
        IntrinsicFinalLeaves ((data ℓ h).withChoices h δ) (oddI ℓ hadm hSel h hG)

variable {Eq35L ClrL : (ℓ : ℕ) → WData ℓ → Prop} {Post : (ℓ : ℕ) → WData ℓ → Prop}

namespace RCLeavesBrO

/-- The leaves of the analytic part, as `RCLeavesBrT` (definition; the post leaves are not
read by the analytic statements). -/
def toBrT (L : RCLeavesBrO Eq35L Post) : RCLeavesBrT Eq35L (fun _ _ => True) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  data := L.data
  pre := L.pre
  post := fun _ _ _ _ _ _ _ _ => trivial

end RCLeavesBrO

/-- **The steps in Branch 2, analytic rank one in Branch 1, with `δ_o` on the intrinsic filter**
(PROVED): as `rcSteps_or_rankOne_of_leavesBrT`, except that `δ_o` is the least visible depth over
the intrinsic filter (it exists by (F.5) on that filter and the attained minimum of the stage
support, `exists_isLeast_of_F5'`, tex 10187–10195), and the final family (3.9) is App G
on the intrinsic filter (`finalFamilyTarget_of_intrinsic`, with the address input
`addressInput_of_intrinsic`). -/
theorem rcSteps_or_rankOne_of_leavesBrO (P : Prints) (L : RCLeavesBrO Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesT ClrL W) {ℓ : ℕ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ} (hG : IsGenusPartner ℓ h) :
    ∃ δ : ℤ, IsLeast (AppGEndpoints.DepthSet ((L.data ℓ h).withHstar h).stages
        ((L.data ℓ h).withHstar h).Mθ (fun θ Dd => vZ (((L.data ℓ h).withHstar h).aθ θ Dd))
        (L.oddI ℓ hadm hSel h hG)) δ ∧
      (((L.data ℓ h).withChoices h δ).OddEmptyUnit → AnalyticRankOne (Ecurve ℓ)) ∧
      (¬ ((L.data ℓ h).withChoices h δ).OddEmptyUnit →
        RCSteps ((L.data ℓ h).withChoices h δ).toRCData) := by
  set W₁ := (L.data ℓ h).withHstar h with hW₁
  have hp := L.pre ℓ hadm hSel h hG
  obtain ⟨hsupp, hnonp, hidx, hone, hglue⟩ := preFields_of_dataSpec hadm.1 hp.data_spec
  have hstages : Tendsto W₁.Mθ (W₁.stages : Filter ℕ) atTop :=
    ZInQ.Contrib.CloudB3RC53.GenusOdd.stagesAdvance_of_nonprincipal _ hnonp _ hidx
  have hHL := (L.toBrT.hl P)
  have hTS := (L.toBrT.twistSign P)
  obtain ⟨Io⟩ := hp.odd
  have I := Io.toGenusOddInstance
  have hL : LstarTarget W₁.toRCData :=
    lstarTarget_of hadm.1 (L.toBrT.rootNumberExists P) (lstarNormalized_of_instance I)
  have hvis : VisibilityTarget W₁.toRCData :=
    visibilityTarget_of_inputs _ (visibilityInputs_of_oddInstance P (L.toBrT.artin P) Io hglue)
  obtain ⟨A₀, haux⟩ := auxFactor_of_inputs W₁ hsupp hp.aux_factor
  obtain ⟨C₁, h33b⟩ := evenUpper33b_of_RC11Inputs W₁ P hadm.1 hL (lstarNormalized_of_instance I)
    hp.even_upper
  have hF3 : F3Target W₁ := f3Target_of W₁ P
    ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof hHL hTS
    (L.toBrT.rootNumberExists P) hadm.1 hL hsupp hp.prepared_spec haux h33b
  obtain ⟨Cdet, hCdet⟩ := hvis
  obtain ⟨A, CE, h33⟩ := hF3
  obtain ⟨Cper, h34, h34k⟩ := gz34Target_of_genusOdd P (L.toBrT.artin P)
    (L.toBrT.rootNumberExists P) I
  have h35 : Eq35Target W₁ := hE ℓ W₁ hp.eq35
  obtain ⟨CR, h35A⟩ := h35 A
  -- the attained minimum of the stage support
  obtain ⟨δa, hδa⟩ := exists_oddMinimum W₁ h33 h34 h35A hCdet hglue
    (witnessLeaf_of_oddInstance Io hstages)
  -- `δ_o`: the attained minimum over the intrinsic filter
  obtain ⟨Co, hF5⟩ := L.odd_F5 ℓ hadm hSel h hG
  obtain ⟨δ, hδ, -⟩ := exists_isLeast_of_F5' (L.odd_sub ℓ hadm hSel h hG) hδa hF5
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro hU
    exact analyticRankOne_of_branchOne ((L.data ℓ h).withChoices h δ).toRCData ⟨Cdet, hCdet⟩
      hstages hone hU
  · intro hU
    set W₂ := (L.data ℓ h).withChoices h δ with hW₂
    obtain ⟨hpost, hI⟩ := L.post ℓ hadm hSel h hG δ hδ hU
    have hq := hPost ℓ W₂ hpost
    have hL₂ : LstarTarget W₂.toRCData := hL
    have hvis₂ : VisibilityTarget W₂.toRCData := ⟨Cdet, hCdet⟩
    have hG₂ : GenusPartnerTarget W₂.toRCData := genusPartnerTarget_of hL₂ hG
    obtain ⟨Cdo, hvisI⟩ := hI.vis
    have hfam : FinalFamilyTarget W₂.toRCData :=
      finalFamilyTarget_of_intrinsic W₂ (L.oddI ℓ hadm hSel h hG) hstages hvisI hF5 hδ
        (fun hU' => addressInput_of_intrinsic hadm hq.companion hU' (hI.address hU') hδ.1
          hI.sqfree (L.odd_sub ℓ hadm hSel h hG) Co)
    have hNF := commonCoordinateInputsNF_of_genuineSR hq.common_coordinate_sr
    have h47 : CommonCoordinateTarget W₂.toRCData :=
      commonCoordinateTarget_of_NF hNF
    have hheight : HeightOneTarget W₂.toRCData :=
      heightOneTarget_of_HPK _ hq.prim_regular h47
    have hclear : ClearingTarget W₂.toRCData := hC ℓ W₂ hq.clearing hheight
    have hbz : BaseZeroTarget W₂.toRCData :=
      baseZeroTarget_of_LF P (commonCoordinateInputsLF_of_NF hNF)
        (primRegularityInputs_of_HPK _ hq.prim_regular)
        (baseZeroLeafInputs_of_text (L.toBrT.artin P) hq.base_zero)
    exact rcSteps_of_targets _ hL₂ hG₂ hvis₂ hstages hone
      (companionTarget_of hL₂ hq.companion)
      ⟨Cper, h34k⟩ hfam (calibrationTarget_of_H P hadm.1 hq.calibration) h47 hheight hclear hbz

/-- **`BranchPackageNode` with `δ_o` on the intrinsic filter** (PROVED). -/
theorem branchPackageNode_of_leavesBrO (P : Prints) (L : RCLeavesBrO Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesT ClrL W) : BranchPackageNode := by
  intro ℓ hadm hSel
  have hw := rootNumberNode_proof P ℓ hadm hSel
  obtain ⟨h, hG⟩ := exists_genusPartner (L.toBrT.hl P) (L.toBrT.twistSign P) P.bcdt hadm.1 hw
  obtain ⟨δ, -, h1, h2⟩ := rcSteps_or_rankOne_of_leavesBrO P L hE hC hPost hadm hSel hG
  by_cases hU : ((L.data ℓ h).withChoices h δ).OddEmptyUnit
  · exact Or.inl (h1 hU)
  · exact Or.inr (fixedFieldPackage_of_steps hadm.1 P
      ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof _ (h2 hU) hSel hU)

/-- **Theorem 5.3 with `δ_o` the minimum over the intrinsic odd filter** (PROVED). -/
theorem restrictedConverseGenuine_of_leavesBrO (P : Prints) (L : RCLeavesBrO Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hC : ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesT ClrL W) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_nodes P (branchPackageNode_of_leavesBrO P L hE hC hPost)
    ZInQ.Manuscript.RC.Boolean.missingAddressNode

end ZInQ.Contrib.OneProof.Ms3OddMin
