import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.PinFrame

/-!
# The `j`-part of the start pin over a frame (`PinJF`)

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional`, proof (tex 3837–3866).

`PinJF Fr U S O c` collects the fields of `SlotView.StartPinLimF Fr U S O c` that the models and
the comparison `j` provide (all but `st`, `PD`, `hPD`, `lam`, `hlam`, `ha`, `hrep`), plus `hzO`:
the coordinates of `z^⊥` lie in `O`. It is a3-i's `PinJ` over an arbitrary `PinFrame`, field by
field (`selE N ↦ Fr.E`, `selD N ↦ Fr.D`, `selT N ↦ Fr.T`, `jD N ↦ Fr.j`).

Kinds: definitions (data).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7E9
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (RModel ulimOn ulimVecOn classCoord mapCoord0 mapCoord1
  mapCoord2 mapCoord3)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (PinFrame)

/-- **The fields of `StartPinLimF` provided by the models and `j`**, over a frame, plus `hzO`
(`z^⊥` is `O`-integral). Definition (data). -/
structure PinJF (Fr : PinFrame) (U : Ultrafilter ℕ) (S : Type) [CommRing S] [Algebra Lambda S]
    (O : Subring S) (c : ∀ s, ↑((selCx (Fr.T s)).X 1)) : Type 1 where
  G : Set ℕ
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G
  hpos : ∀ s ∈ G, 0 < s
  mX : ℕ × ℕ × ℕ
  mY : ℕ × ℕ × ℕ
  mZ : ℕ × ℕ × ℕ
  RX : ∀ s ∈ G, RModel mX.1 mX.2.1 mX.2.2 (selCx (Fr.E s))
  RY : ∀ s ∈ G, RModel mY.1 mY.2.1 mY.2.2 (selCx (Fr.D s))
  RZ : ∀ s ∈ G, RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (Fr.T s))
  X : FourCx Lambda (Fin mX.1) (cD1 mX.1 mX.2.1 0) (cD2 mX.2.1 mX.2.2 0) (Fin mX.2.2)
  hX : X.d0 = ulimOn U G (fun s h => (RX s h).d0) ∧ X.d1 = ulimOn U G (fun s h => (RX s h).d1) ∧
    X.d2 = ulimOn U G (fun s h => (RX s h).d2)
  Y : FourCx Lambda (Fin mY.1) (cD1 mY.1 mY.2.1 0) (cD2 mY.2.1 mY.2.2 0) (Fin mY.2.2)
  hY : Y.d0 = ulimOn U G (fun s h => (RY s h).d0) ∧ Y.d1 = ulimOn U G (fun s h => (RY s h).d1) ∧
    Y.d2 = ulimOn U G (fun s h => (RY s h).d2)
  Z : FourCx Lambda (Fin mZ.1) (cD1 mZ.1 mZ.2.1 0) (cD2 mZ.2.1 mZ.2.2 0) (Fin mZ.2.2)
  hZ : Z.d0 = ulimOn U G (fun s h => (RZ s h).d0) ∧ Z.d1 = ulimOn U G (fun s h => (RZ s h).d1) ∧
    Z.d2 = ulimOn U G (fun s h => (RZ s h).d2)
  j0 : Matrix (Fin mZ.1) (Fin mY.1) Lambda
  j1 : Matrix (cD1 mZ.1 mZ.2.1 0) (cD1 mY.1 mY.2.1 0) Lambda
  j2 : Matrix (cD2 mZ.2.1 mZ.2.2 0) (cD2 mY.2.1 mY.2.2 0) Lambda
  j3 : Matrix (Fin mZ.2.2) (Fin mY.2.2) Lambda
  hj : j0 = ulimOn U G (fun s h => mapCoord0 (RY s h) (RZ s h) (Fr.j s)) ∧
    j1 = ulimOn U G (fun s h => mapCoord1 (RY s h) (RZ s h) (Fr.j s)) ∧
    j2 = ulimOn U G (fun s h => mapCoord2 (RY s h) (RZ s h) (Fr.j s)) ∧
    j3 = ulimOn U G (fun s h => mapCoord3 (RY s h) (RZ s h) (Fr.j s))
  cL : cD1 mZ.1 mZ.2.1 0 → Lambda
  hcL : cL = ulimVecOn U G (fun s h => classCoord (RZ s h) (c s))
  hjinj : ∀ y : cD1 mY.1 mY.2.1 0 → S, (Y.d1.map (algebraMap Lambda S)) *ᵥ y = 0 →
    (∃ w : Fin mZ.1 → S, (j1.map (algebraMap Lambda S)) *ᵥ y =
      (Z.d0.map (algebraMap Lambda S)) *ᵥ w) →
    ∃ u : Fin mY.1 → S, y = (Y.d0.map (algebraMap Lambda S)) *ᵥ u
  hjsurj : ∀ z : cD1 mZ.1 mZ.2.1 0 → S, (Z.d1.map (algebraMap Lambda S)) *ᵥ z = 0 →
    ∃ y : cD1 mY.1 mY.2.1 0 → S, (Y.d1.map (algebraMap Lambda S)) *ᵥ y = 0 ∧
      ∃ w : Fin mZ.1 → S, (j1.map (algebraMap Lambda S)) *ᵥ y =
        z + (Z.d0.map (algebraMap Lambda S)) *ᵥ w
  zPerp : cD1 mY.1 mY.2.1 0 → S
  hzc : (Y.d1.map (algebraMap Lambda S)) *ᵥ zPerp = 0
  hz : ∃ w : Fin mZ.1 → S, (j1.map (algebraMap Lambda S)) *ᵥ zPerp =
    (algebraMap Lambda S ∘ cL) + (Z.d0.map (algebraMap Lambda S)) *ᵥ w
  /-- `z^⊥ = j^{-1} c(z)` is `O`-integral (the input to `ha`, `a₀ = 0`) -/
  hzO : ∀ b, zPerp b ∈ O

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
