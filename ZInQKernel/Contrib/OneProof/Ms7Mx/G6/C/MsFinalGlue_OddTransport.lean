import ZInQKernel.Contrib.OneProof.MsFinalGlue.OddTransport
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.AddressLeaf_Labels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.KSplitSeed_OldUnit
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_KSplitSeed_Seed

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsFinalGlue.OddTransport` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.MsFinalGlue

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
variable {ℓ : ℕ} {W : WData ℓ} {h : ℤ}
/-- The genus data do not read `δ_o` (definition). -/
def genusOddInstanceWithChoicesNC (δ : ℤ) (I : GenusOddInstanceNC (W.withHstar h)) :
    GenusOddInstanceNC (W.withChoices h δ) where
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
def oddStagedWithChoicesNC (δ : ℤ) (J : OddStagedInstanceNC (W.withHstar h)) :
    OddStagedInstanceNC (W.withChoices h δ) :=
  haveI := J.eE
  haveI := J.eA
  { toGenusOddInstanceNC := genusOddInstanceWithChoicesNC δ J.toGenusOddInstanceNC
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

end ZInQ.Contrib.OneProof.MsFinalGlue
