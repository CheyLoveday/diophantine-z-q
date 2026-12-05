import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.A3iiNV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ChainModels

/-!
# The localized δ-inverses at the staged frame of a chain address (`hloc` at chain addresses)

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional`, proof (tex 3756–3770):
at a height-one prime `𝔭 ≠ (2)` the representative uses the contractions integral at `𝔭` at the
old places, while the unused good primes of the chain retain the unramified condition and its
orthogonal comparison, so contribute no contraction (tex 3765–3770). At the staged frame
`stagedFrame P` the comparison is the identity at the chain places (`presHomDTS_chain`, `rfl`), and
the chain δ-inverse `locDeltaS` is the identity there (`LocDelta.ofId`): only the old places carry
a scalar.

* **`LocPlaceUS P s' v`**, **`LocPlaceTS P b s' v`** (data): the staged analogues of `LocPlaceU` /
  `LocPlaceT` at an old place `v` of `P.S₀ (s'+1)` outside `P.Pk`;
* `LocPlaceTS.ofU`, `LocPlaceT.ofU` (definitions): an off-`(t)` datum with no `X` part is an
  at-`(t)` datum (central value `2^a` times a unit), e.g. at the active places;
* `A3ii.oldContrOfLCS` (definition), `A3ii.locInvS_of_oldContrS` (definition);
* **`A3ii.locInv_chain`** (definition): a `LocInv` of `stagedFrame P` at every height-one `𝔭 ≠ (2)`;
  **`A3ii.hloc_chain`** (definition): the same in the form taken by the chain start pin.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (stageIdeal ulim)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] SlotView.alphaDS_isOpenKer SlotView.mcoefDSModule
  SlotView.mcoefDSSMulComm SlotView.mcoefDSContinuousConstSMul SlotView.mcoefDSFree
  SlotView.famXDS_continuousSMul SlotView.famXDS_free

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ)

/-- **A localized old-place contraction off `(t)` at a chain address**: at the old place `v` of
`P.S₀ (s'+1)`, a local contraction of the full local complex of the dual module whose scalar is the
stage image of `2^a X^e w`, `a ≤ 2`, `e ≤ 2`, `w` a unit of `Λ`. Definition (data). -/
structure LocPlaceUS (s' : ℕ) (v : Places C.K (P.S₀ (s' + 1))) where
  /-- the scalar -/
  δ : StageRing (s' + 1)
  /-- the local contraction -/
  LC : LocalContraction (Gloc C.K v.1)
    (ResMod (locMap C.K (P.S (s' + 1)) v.1) (famMDS P (s' + 1) (s' + 1))) δ
  /-- the exponent of `2` -/
  a : ℕ
  /-- the exponent of `X` -/
  e : ℕ
  ha : a ≤ 2
  he : e ≤ 2
  /-- the unit part -/
  w : Lambda
  hw : IsUnit w
  /-- the scalar is the stage image of `2^a X^e w` -/
  hd : δ = Ideal.Quotient.mk (stageIdeal (s' + 1)) (2 ^ a * PowerSeries.X ^ e * w)

/-- **A localized old-place contraction at `(t)` at a chain address**: the scalar is the stage
image of `d` with `constantCoeff d = 2^k u`, `k ≤ b`, `u` a `2`-adic unit. Definition (data). -/
structure LocPlaceTS (b s' : ℕ) (v : Places C.K (P.S₀ (s' + 1))) where
  /-- the scalar -/
  δ : StageRing (s' + 1)
  /-- the local contraction -/
  LC : LocalContraction (Gloc C.K v.1)
    (ResMod (locMap C.K (P.S (s' + 1)) v.1) (famMDS P (s' + 1) (s' + 1))) δ
  /-- a lift of the scalar -/
  d : Lambda
  /-- the scalar is its stage image -/
  hd : δ = Ideal.Quotient.mk (stageIdeal (s' + 1)) d
  /-- the `2`-adic order of the central value -/
  k : ℕ
  hk : k ≤ b
  /-- the unit part of the central value -/
  u : ℤ_[2]ˣ
  /-- the central value is `2^k u` -/
  hcc : PowerSeries.constantCoeff d = 2 ^ k * ↑u

variable {P}

omit [(Ecurve ℓ).IsElliptic] in
/-- The central value of `2^a X^0 w`, `w` a unit, is `2^a` times a unit. PROVED. -/
theorem A3ii.constantCoeff_two_pow_mul (a e : ℕ) (he : e = 0) (w : Lambda) (hw : IsUnit w) :
    PowerSeries.constantCoeff (2 ^ a * PowerSeries.X ^ e * w) =
      (2 : ℤ_[2]) ^ a * ((hw.map (PowerSeries.constantCoeff (R := ℤ_[2]))).unit : ℤ_[2]) := by
  rw [IsUnit.unit_spec, he, pow_zero, mul_one, map_mul, map_pow, map_ofNat]

/-- **An off-`(t)` datum with no `X` part is an at-`(t)` datum** (central value `2^a` times a
unit), e.g. at the active places. Definition. -/
def LocPlaceTS.ofU {b s' : ℕ} {v : Places C.K (P.S₀ (s' + 1))} (L : LocPlaceUS P s' v)
    (he : L.e = 0) (hb : L.a ≤ b) : LocPlaceTS P b s' v where
  δ := L.δ
  LC := L.LC
  d := 2 ^ L.a * PowerSeries.X ^ L.e * L.w
  hd := L.hd
  k := L.a
  hk := hb
  u := (L.hw.map (PowerSeries.constantCoeff (R := ℤ_[2]))).unit
  hcc := A3ii.constantCoeff_two_pow_mul L.a L.e he L.w L.hw

/-- **The no-chain analogue of `LocPlaceTS.ofU`.** Definition. -/
def LocPlaceT.ofU {N : ZInQ.Contrib.OneProof.Ms7E9.NoChainPres C D F x Ψ} {b s' : ℕ}
    {v : Places C.K (N.S₀ (s' + 1))} (L : LocPlaceU N s' v) (he : L.e = 0) (hb : L.a ≤ b) :
    LocPlaceT N b s' v where
  δ := L.δ
  LC := L.LC
  d := 2 ^ L.a * PowerSeries.X ^ L.e * L.w
  hd := L.hd
  k := L.a
  hk := hb
  u := (L.hw.map (PowerSeries.constantCoeff (R := ℤ_[2]))).unit
  hcc := A3ii.constantCoeff_two_pow_mul L.a L.e he L.w L.hw

namespace A3ii

section Product

open scoped Classical

variable {s' : ℕ} [Fintype (Places C.K (P.S₀ (s' + 1)))]

/-- The per-place scalar, `1` above `2N`. Definition. -/
def scalAtS (δv : ∀ v : Places C.K (P.S₀ (s' + 1)), v.1 ∉ P.Pk → StageRing (s' + 1))
    (v : Places C.K (P.S₀ (s' + 1))) : StageRing (s' + 1) :=
  if h : v.1 ∉ P.Pk then δv v h else 1

variable (P) in
/-- **The product of per-place contractions at a chain address**, each rescaled to the common
scalar `∏_v δ_v`. Definition. -/
def oldContrOfLCS (δv : ∀ v : Places C.K (P.S₀ (s' + 1)), v.1 ∉ P.Pk → StageRing (s' + 1))
    (LCv : ∀ v (hv : v.1 ∉ P.Pk), LocalContraction (Gloc C.K v.1)
      (ResMod (locMap C.K (P.S (s' + 1)) v.1) (famMDS P (s' + 1) (s' + 1))) (δv v hv)) :
    OldContrS P s' where
  δ := ∏ v, scalAtS δv v
  LC v hv := by
    have hmem : v ∈ (Finset.univ : Finset (Places C.K (P.S₀ (s' + 1)))) := Finset.mem_univ v
    have he : (∏ w ∈ Finset.univ.erase v, scalAtS δv w) * δv v hv = ∏ v, scalAtS δv v := by
      rw [mul_comm, ← Finset.mul_prod_erase _ _ hmem, scalAtS]
      simp only [hv, not_false_eq_true, dite_true]
    exact he ▸ (LCv v hv).smul (∏ w ∈ Finset.univ.erase v, scalAtS δv w)

omit [(Ecurve ℓ).IsElliptic] in
/-- The common scalar of lifted per-place scalars is the stage image of the product. PROVED. -/
theorem prod_scalAtS (δv : ∀ v : Places C.K (P.S₀ (s' + 1)), v.1 ∉ P.Pk → StageRing (s' + 1))
    (dv : ∀ v : Places C.K (P.S₀ (s' + 1)), v.1 ∉ P.Pk → Lambda)
    (hd : ∀ v hv, δv v hv = Ideal.Quotient.mk (stageIdeal (s' + 1)) (dv v hv)) :
    ∏ v, scalAtS δv v = Ideal.Quotient.mk (stageIdeal (s' + 1))
      (∏ v, if h : v.1 ∉ P.Pk then dv v h else 1) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold scalAtS
  by_cases h : v.1 ∉ P.Pk
  · simp only [h, not_false_eq_true, dite_true, hd]
  · simp only [h, dite_false, map_one]

end Product

/-- **A localized δ-inverse of the staged frame from stage old-place contractions** whose limit
scalar is outside `𝔭` (a3-iii's PROVED chain stage identities `kOS_cycle`, `δS_sub_jk`; the chain
places carry the identity). Definition. -/
def locInvS_of_oldContrS {U : Ultrafilter ℕ} (G : Set ℕ) (𝔭 : Ideal Lambda)
    (OC : ∀ s', OldContrS P s') (h : ulimS U G (fun s _ => δFS OC s) ∉ 𝔭) :
    LocInv (stagedFrame P) U G 𝔭 where
  δ s _ := δFS OC s
  k1 s _ := kOS OC s
  H s _ := hOS OC s
  hP2 s _ z hz := kOS_cycle OC s z hz
  hP4 s _ z hz := δS_sub_jk OC s z hz
  hδ := h

section Assemble

open scoped Classical

variable [∀ s, Fintype (Places C.K (P.S₀ s))]

/-- The per-stage exponent of `2` of the `LocPlaceUS` scalars. Definition. -/
def expU2S (datU : ∀ s' (v : Places C.K (P.S₀ (s' + 1))), v.1 ∉ P.Pk → LocPlaceUS P s' v) :
    ℕ → ℕ
  | 0 => 0
  | s' + 1 => ∑ v, if h : v.1 ∉ P.Pk then (datU s' v h).a else 0

/-- The per-stage exponent of `X` of the `LocPlaceUS` scalars. Definition. -/
def expUXS (datU : ∀ s' (v : Places C.K (P.S₀ (s' + 1))), v.1 ∉ P.Pk → LocPlaceUS P s' v) :
    ℕ → ℕ
  | 0 => 0
  | s' + 1 => ∑ v, if h : v.1 ∉ P.Pk then (datU s' v h).e else 0

/-- The per-stage unit part of the `LocPlaceUS` scalars. Definition. -/
def unitUS (datU : ∀ s' (v : Places C.K (P.S₀ (s' + 1))), v.1 ∉ P.Pk → LocPlaceUS P s' v) :
    ℕ → Lambda
  | 0 => 1
  | s' + 1 => ∏ v, if h : v.1 ∉ P.Pk then (datU s' v h).w else 1

/-- The per-stage lift of the `LocPlaceTS` scalars. Definition. -/
def liftTS {b : ℕ}
    (datT : ∀ s' (v : Places C.K (P.S₀ (s' + 1))), v.1 ∉ P.Pk → LocPlaceTS P b s' v) :
    ℕ → Lambda
  | 0 => 1
  | s' + 1 => ∏ v, if h : v.1 ∉ P.Pk then (datT s' v h).d else 1

/-- **`hloc` at the staged frame of a chain address** (tex 3756–3770): from the localized old-place
data off `(t)` (`LocPlaceUS`) and at `(t)` (`LocPlaceTS`, uniform bound `b`) and a uniform bound
`K` on the number of old places, a localized δ-inverse of `stagedFrame P` at every height-one
prime `𝔭 ≠ (2)`; the chain places contribute the identity. Definition. -/
def locInv_chain {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (G : Set ℕ)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) (K : ℕ)
    (hK : ∀ s', Fintype.card (Places C.K (P.S₀ (s' + 1))) ≤ K)
    (datU : ∀ s' (v : Places C.K (P.S₀ (s' + 1))), v.1 ∉ P.Pk → LocPlaceUS P s' v)
    (b : ℕ)
    (datT : ∀ s' (v : Places C.K (P.S₀ (s' + 1))), v.1 ∉ P.Pk → LocPlaceTS P b s' v)
    (𝔭 : Ideal Lambda) [𝔭.IsPrime] (h𝔭 : 𝔭.height = 1) (hne : 𝔭 ≠ Ideal.span {(2 : Lambda)}) :
    LocInv (stagedFrame P) U G 𝔭 := by
  by_cases hX : 𝔭 = Ideal.span {(PowerSeries.X : Lambda)}
  · refine locInvS_of_oldContrS G 𝔭 (fun s' => oldContrOfLCS P (fun v hv => (datT s' v hv).δ)
      (fun v hv => (datT s' v hv).LC)) ?_
    rw [ulimS_eq_ulim U hU G _ (liftTS datT) ?_ hG, hX]
    · refine ulim_not_mem_X U (liftTS datT) (K * b) fun s => ?_
      rcases s with _ | s'
      · exact ⟨0, Nat.zero_le _, 1, by rw [liftTS, map_one, pow_zero, Units.val_one, mul_one]⟩
      · refine ⟨∑ v, if h : v.1 ∉ P.Pk then (datT s' v h).k else 0, ?_,
          ∏ v, if h : v.1 ∉ P.Pk then (datT s' v h).u else 1, ?_⟩
        · calc (∑ v, if h : v.1 ∉ P.Pk then (datT s' v h).k else 0)
              ≤ Fintype.card (Places C.K (P.S₀ (s' + 1))) • b := by
                rw [← Finset.card_univ]
                refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
                by_cases h : v.1 ∉ P.Pk
                · simp only [h, not_false_eq_true, dite_true]
                  exact (datT s' v h).hk
                · simp only [h, dite_false]
                  exact Nat.zero_le _
            _ ≤ K * b := by
                rw [smul_eq_mul]
                exact Nat.mul_le_mul_right b (hK s')
        · rw [liftTS, map_prod, Units.coe_prod, ← Finset.prod_pow_eq_pow_sum,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun v _ => ?_
          by_cases h : v.1 ∉ P.Pk
          · simp only [h, not_false_eq_true, dite_true]
            exact (datT s' v h).hcc
          · simp only [h, dite_false, map_one, pow_zero, Units.val_one, mul_one]
    · intro s hs
      rcases s with _ | s'
      · exact (mk_stage_zero _).symm
      · exact prod_scalAtS _ (fun v hv => (datT s' v hv).d) (fun v hv => (datT s' v hv).hd)
  · refine locInvS_of_oldContrS G 𝔭 (fun s' => oldContrOfLCS P (fun v hv => (datU s' v hv).δ)
      (fun v hv => (datU s' v hv).LC)) ?_
    have hE : ∀ s, (fun s => 2 ^ expU2S datU s * PowerSeries.X ^ expUXS datU s * unitUS datU s) s =
        2 ^ expU2S datU s * PowerSeries.X ^ expUXS datU s * unitUS datU s := fun _ => rfl
    rw [ulimS_eq_ulim U hU G _
      (fun s => 2 ^ expU2S datU s * PowerSeries.X ^ expUXS datU s * unitUS datU s) ?_ hG]
    · have hbd : ∀ (f : ∀ s' (v : Places C.K (P.S₀ (s' + 1))), v.1 ∉ P.Pk → ℕ),
          (∀ s' v h, f s' v h ≤ 2) → ∀ s', (∑ v, if h : v.1 ∉ P.Pk then f s' v h
            else 0) ≤ 2 * K := fun f hf s' => by
        calc (∑ v, if h : v.1 ∉ P.Pk then f s' v h else 0)
            ≤ Fintype.card (Places C.K (P.S₀ (s' + 1))) • 2 := by
              rw [← Finset.card_univ]
              refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
              by_cases h : v.1 ∉ P.Pk
              · simp only [h, not_false_eq_true, dite_true]
                exact hf s' v h
              · simp only [h, dite_false]
                exact Nat.zero_le _
          _ ≤ 2 * K := by
              rw [smul_eq_mul, mul_comm]
              exact Nat.mul_le_mul_left 2 (hK s')
      refine ulim_not_mem_off U 𝔭 (activeInertiaUnit_proof 𝔭 h𝔭 hne).1
        (movingInertiaUnit_proof 𝔭 h𝔭 hX).1 _ (expU2S datU) (expUXS datU) (unitUS datU) (2 * K)
        ?_ ?_ ?_ hE
      · rintro (_ | s')
        · exact Nat.zero_le _
        · exact hbd (fun s' v h => (datU s' v h).a) (fun s' v h => (datU s' v h).ha) s'
      · rintro (_ | s')
        · exact Nat.zero_le _
        · exact hbd (fun s' v h => (datU s' v h).e) (fun s' v h => (datU s' v h).he) s'
      · rintro (_ | s')
        · exact isUnit_one
        · refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
            (fun v _ => ?_)
          by_cases h : v.1 ∉ P.Pk
          · simp only [h, not_false_eq_true, dite_true]
            exact (datU s' v h).hw
          · simp only [h, dite_false]
            exact isUnit_one
    · intro s hs
      rcases s with _ | s'
      · exact (mk_stage_zero _).symm
      · change ∏ v, scalAtS (fun v hv => (datU s' v hv).δ) v = _
        rw [prod_scalAtS _ (fun v hv => 2 ^ (datU s' v hv).a * PowerSeries.X ^ (datU s' v hv).e *
          (datU s' v hv).w) (fun v hv => (datU s' v hv).hd)]
        congr 1
        rw [expU2S, expUXS, unitUS, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        by_cases h : v.1 ∉ P.Pk
        · simp only [h, not_false_eq_true, dite_true]
        · simp only [h, dite_false, pow_zero, mul_one]

/-- **`hloc` at a chain address in the form of the chain start pin** (at `famU`, for every
`famU`-large stage set). Definition. -/
def hloc_chain (K : ℕ) (hK : ∀ s', Fintype.card (Places C.K (P.S₀ (s' + 1))) ≤ K)
    (datU : ∀ s' (v : Places C.K (P.S₀ (s' + 1))), v.1 ∉ P.Pk → LocPlaceUS P s' v)
    (b : ℕ)
    (datT : ∀ s' (v : Places C.K (P.S₀ (s' + 1))), v.1 ∉ P.Pk → LocPlaceTS P b s' v) :
    ∀ Gs : Set ℕ, (∀ᶠ s in (ZInQ.Contrib.OneProof.GenuineSelmerW.famU : Filter ℕ), s ∈ Gs) →
      ∀ (𝔭 : Ideal Lambda) [𝔭.IsPrime], 𝔭.height = 1 → 𝔭 ≠ Ideal.span {(2 : Lambda)} →
        LocInv (stagedFrame P) ZInQ.Contrib.OneProof.GenuineSelmerW.famU Gs 𝔭 :=
  fun Gs hG 𝔭 _ h𝔭 hne => locInv_chain ZInQ.Contrib.OneProof.GenuineSelmerW.famU_le Gs hG K hK
    datU b datT 𝔭 h𝔭 hne

end Assemble

variable (P) in
/-- The zero-contraction datum at stage `1` (scalar `0 = mk(2)`). Definition. -/
def nvLocPlaceUS (v : Places C.K (P.S₀ (0 + 1))) : LocPlaceUS P 0 v where
  δ := 0
  LC := nv_localContraction_zero _ _
  a := 1
  e := 0
  ha := by norm_num
  he := Nat.zero_le 2
  w := 1
  hw := isUnit_one
  hd := by rw [pow_one, pow_zero, mul_one, mul_one, mk_two_stage_one]

variable (P) in
omit [(Ecurve ℓ).IsElliptic] in
/-- **`LocPlaceUS` is inhabited** at every old place of the stage `1`. PROVED. -/
theorem nv_locPlaceUS (v : Places C.K (P.S₀ (0 + 1))) : Nonempty (LocPlaceUS P 0 v) :=
  ⟨nvLocPlaceUS P v⟩

variable (P) in
omit [(Ecurve ℓ).IsElliptic] in
/-- **`LocPlaceTS` is inhabited** at every old place of the stage `1` for `b ≥ 1` (through
`LocPlaceTS.ofU`). PROVED. -/
theorem nv_locPlaceTS {b : ℕ} (hb : 1 ≤ b) (v : Places C.K (P.S₀ (0 + 1))) :
    Nonempty (LocPlaceTS P b 0 v) :=
  ⟨LocPlaceTS.ofU (nvLocPlaceUS P v) rfl hb⟩

end A3ii

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
