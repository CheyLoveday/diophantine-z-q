import ZInQKernel.Contrib.OneProof.GenuineSelmerW.LeavesCanonAddress

/-!
# The odd staged instance of the pre leaves on the final datum

Manuscript `diophantine_zq.tex`, the odd minimum `δ_o` (tex 2584–2593) and the odd staged
instance (tex 2460–2536, 8225–8405).

The pre leaves carry an odd staged instance on `W.withHstar h`; the post leaves are stated on
the final datum `W.withChoices h δ`, which differs only in the field `δo`. No field of
`OddStagedInstance` reads `δo`: the genus data read `h_*`, `L_*`, the prepared filter, `j_gen`,
`j_rc`, the support and `k`; the visibility models read `M_θ`, `a_θ`, the admissible sets and
`h_*`; the stage link reads the stages, `M_θ` and the admissible sets. So the instance is copied
field by field.

* `ThetaSide.withChoices`, `GenusOddInstance.withChoices`, `OddStagedInstance.withChoices`
  (definitions): the transports;
* the stage sequence, the prime exclusion, the theta side, the witness and the selections are
  unchanged (`rfl` lemmas).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsFinalGlue

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53

variable {ℓ : ℕ} {W : WData ℓ} {h : ℤ}

/-- The theta side of (O.7) does not read `δ_o` (definition). -/
def thetaSideWithChoices {O : Type} [CommRing O] (δ : ℤ)
    (T : Visibility.ThetaSide (W.withHstar h).toRCData O) :
    Visibility.ThetaSide (W.withChoices h δ).toRCData O where
  aq := T.aq
  bq := T.bq
  S := T.S
  ζ := T.ζ
  phase_unit := T.phase_unit
  coeff := T.coeff
  ring_two := T.ring_two

/-- The genus data do not read `δ_o` (definition). -/
def genusOddInstanceWithChoices (δ : ℤ) (I : GenusOddInstance (W.withHstar h)) :
    GenusOddInstance (W.withChoices h δ) where
  hE := I.hE
  f := I.f
  hf := I.hf
  Lat := I.Lat
  hLat := I.hLat
  hNC := I.hNC
  κ := I.κ
  hκ := I.hκ
  N := I.N
  hN := I.hN
  hElkikMD := I.hElkikMD
  hgp := I.hgp
  selG := I.selG
  selR := I.selR
  hselG := I.hselG
  hselR := I.hselR
  hprep := I.hprep
  hjg := I.hjg
  hjr := I.hjr
  hcomp := I.hcomp
  hk0 := I.hk0
  hksq := I.hksq
  hk4 := I.hk4
  hk2N := I.hk2N
  hkcop := I.hkcop

/-- **The odd staged instance of the pre leaves on the final datum** (definition): every field
copied; the theta side and the genus data by the transports above, the stage link
componentwise. -/
def oddStagedWithChoices (δ : ℤ) (J : OddStagedInstance (W.withHstar h)) :
    OddStagedInstance (W.withChoices h δ) :=
  haveI := J.eE
  haveI := J.eA
  { toGenusOddInstance := genusOddInstanceWithChoices δ J.toGenusOddInstance
    L := J.L
    hL := J.hL
    ev := J.ev
    hsign := J.hsign
    ω := J.ω
    O := J.O
    ringO := J.ringO
    T := thetaSideWithChoices δ J.T
    hcore := J.hcore
    eE := J.eE
    Dw := J.Dw
    hDw := J.hDw
    dat := J.dat
    hdat := J.hdat
    w := J.w
    eA := J.eA
    Q := J.Q
    hQw := J.hQw
    hQ := J.hQ
    d := J.d
    F₀ := J.F₀
    σ := J.σ
    hσ := J.hσ
    a := J.a
    b := J.b
    hvalue := J.hvalue
    B := J.B
    q := J.q
    hstages := ⟨J.hstages.stages_eq, J.hstages.Mθ_eq, J.hstages.admissible_eq⟩
    hev := J.hev }

variable (δ : ℤ) (J : OddStagedInstance (W.withHstar h))

/-- The prime exclusion is unchanged (PROVED, `rfl`). -/
theorem oddStagedWithChoices_B : (oddStagedWithChoices δ J).B = J.B := rfl

/-- The stage sequence is unchanged (PROVED, `rfl`). -/
theorem oddStagedWithChoices_q : (oddStagedWithChoices δ J).q = J.q := rfl

/-- The genus normalization of `L_*` is unchanged (PROVED, `rfl`). -/
theorem oddStagedWithChoices_N : (oddStagedWithChoices δ J).N = J.N := rfl

/-- The theta stages are unchanged (PROVED, `rfl`). -/
theorem oddStagedWithChoices_T_S : (oddStagedWithChoices δ J).T.S = J.T.S := rfl

/-- **The transport of the nonempty instance** (PROVED). -/
theorem nonempty_oddStaged_withChoices (δ : ℤ)
    (hJ : Nonempty (OddStagedInstance (W.withHstar h))) :
    Nonempty (OddStagedInstance (W.withChoices h δ)) :=
  hJ.map (oddStagedWithChoices δ)

end ZInQ.Contrib.OneProof.MsFinalGlue
