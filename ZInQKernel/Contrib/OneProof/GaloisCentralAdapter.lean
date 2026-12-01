import ZInQKernel.Contrib.OneProof.RC.Even.EvenSource
import ZInQKernel.Contrib.OneProof.GaloisCentralFinal

/-! # From the held-free central length input to `CentralLengthInput`

`CentralLengthGalois` is the verbatim mirror of `CentralLengthInput` (Appendix E, the central
calibration) without the six held fields. `CentralLengthGalois.toInput` adds them back as explicit
data and hypotheses, stated in terms of the mirror's own `aₛ`, `m`, `p₀`, `lH2p` and `i`:
* `v2u`, `vfree`, `e₂`, `v2exp : ℤ`;
* `wedge : v2u = (aₛ + 1 + vfree − m) + (p₀ − lH2p)` (the wedge (E.4) and the determinant
  conversion, tex 7653–7654, 7748–7750);
* `expStar : v2exp = vfree + i + e₂` (tex 7752).
Every other field is the mirror's (`toInput_*`, all `rfl`).
-/

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open ZInQ.Manuscript.RC.Even

/-- **The central length input** from the held-free part and the held fields. -/
def CentralLengthGalois.toInput (C : CentralLengthGalois) (v2u vfree e₂ v2exp : ℤ)
    (wedge : v2u = ((C.aₛ : ℤ) + 1 + vfree - C.m) + ((C.p₀ : ℤ) - C.lH2p))
    (expStar : v2exp = vfree + C.i + e₂) : CentralLengthInput where
  X₁ := C.X₁
  X₂ := C.X₂
  X₃ := C.X₃
  Xloc := C.Xloc
  XR := C.XR
  X₅ := C.X₅
  g₁ := C.g₁
  m₁ := C.m₁
  g₂ := C.g₂
  m₂ := C.m₂
  g₃ := C.g₃
  m₃ := C.m₃
  gl := C.gl
  ml := C.ml
  gR := C.gR
  mR := C.mR
  g₅ := C.g₅
  m₅ := C.m₅
  f₁ := C.f₁
  f₂ := C.f₂
  f₃ := C.f₃
  f₄ := C.f₄
  ex₁ := C.ex₁
  ex₁₂ := C.ex₁₂
  ex₂₃ := C.ex₂₃
  ex₃₄ := C.ex₃₄
  ex₄ := C.ex₄
  i := C.i
  s := C.s
  G := C.G
  r₂ := C.r₂
  g := C.g
  len₁ := C.len₁
  len₂ := C.len₂
  lenloc := C.lenloc
  lenR := C.lenR
  len₅ := C.len₅
  M := C.M
  HR1 := C.HR1
  gM := C.gM
  mM := C.mM
  gH := C.gH
  mH := C.mH
  ρ := C.ρ
  r₁ := C.r₁
  k := C.k
  m := C.m
  lenHR1 := C.lenHR1
  lenTors := C.lenTors
  lenK := C.lenK
  lenFree := C.lenFree
  Tp := C.Tp
  P := C.P
  gT := C.gT
  mT := C.mT
  gP := C.gP
  mP := C.mP
  a := C.a
  π := C.π
  exa := C.exa
  exaπ := C.exaπ
  exπ := C.exπ
  torsFree := C.torsFree
  p₀ := C.p₀
  aₛ := C.aₛ
  lenP := C.lenP
  lenSat := C.lenSat
  H2p := C.H2p
  gH2 := C.gH2
  mH2 := C.mH2
  j₁ := C.j₁
  j₂ := C.j₂
  j₃ := C.j₃
  exj₁ := C.exj₁
  exj₁₂ := C.exj₁₂
  exj₂₃ := C.exj₂₃
  exj₃ := C.exj₃
  lH2p := C.lH2p
  lenH2p := C.lenH2p
  v2u := v2u
  vfree := vfree
  e₂ := e₂
  v2exp := v2exp
  wedge := wedge
  expStar := expStar

variable (C : CentralLengthGalois) (v2u vfree e₂ v2exp : ℤ)
  (wedge : v2u = ((C.aₛ : ℤ) + 1 + vfree - C.m) + ((C.p₀ : ℤ) - C.lH2p))
  (expStar : v2exp = vfree + C.i + e₂)

@[simp] theorem toInput_s : (C.toInput v2u vfree e₂ v2exp wedge expStar).s = C.s := rfl
@[simp] theorem toInput_i : (C.toInput v2u vfree e₂ v2exp wedge expStar).i = C.i := rfl
@[simp] theorem toInput_G : (C.toInput v2u vfree e₂ v2exp wedge expStar).G = C.G := rfl
@[simp] theorem toInput_g : (C.toInput v2u vfree e₂ v2exp wedge expStar).g = C.g := rfl
@[simp] theorem toInput_r₁ : (C.toInput v2u vfree e₂ v2exp wedge expStar).r₁ = C.r₁ := rfl
@[simp] theorem toInput_v2u : (C.toInput v2u vfree e₂ v2exp wedge expStar).v2u = v2u := rfl
@[simp] theorem toInput_v2exp :
    (C.toInput v2u vfree e₂ v2exp wedge expStar).v2exp = v2exp := rfl
@[simp] theorem toInput_e₂ : (C.toInput v2u vfree e₂ v2exp wedge expStar).e₂ = e₂ := rfl
@[simp] theorem toInput_vfree :
    (C.toInput v2u vfree e₂ v2exp wedge expStar).vfree = vfree := rfl

end ZInQ.Contrib.GaloisPT
