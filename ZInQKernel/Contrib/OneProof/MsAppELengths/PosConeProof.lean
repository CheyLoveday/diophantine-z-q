import ZInQKernel.Contrib.OneProof.MsAppELengths.PosDegreeZero

/-!
# Lane F's inputs `PosConeOne` and `PosConeTwo`, constructed on the genuine objects

Manuscript App. E, tex 7734–7741. The two positive-cone sequences of lane F,

* `0 → T⁺ → P → K → 0` (`T⁺ = H⁰(ℝ, T)`, `P = H¹(C_h⁺)`, `K = ker(H¹(ℚ_S, T) → H¹(ℝ, T))`), with
  the image of `T⁺` meeting `P_tors` trivially, and
* `0 → coker(H¹(ℚ_S, T) → H¹(ℝ, T)) → H²(C_h⁺) → H²(ℚ_S, T) → H²(ℝ, T)` exact,

are constructed from the long exact sequence of `posSES` at every finite precision
(`PosLES.lean`), passed to the limit (`PosConeLimit.lean`), with the degree-zero facts
`H⁰(ℚ_S, T) = 0` and `H⁰(ℝ, T)` torsion free (`PosDegreeZero.lean`). The connecting maps are
constructed (Mathlib's connecting homomorphism of `posSES`, identified with the real restriction
by `delta_eq`), not taken as data.

Inputs: `E` elliptic; the printed leaf `MilneADTI415All` (Milne ADT I Cor. 4.15, READ); and, for
`PosConeOne` only, the finiteness of `E^h(ℚ₂)[2^∞]` (lane F's leaf, `Finite (H0Dloc … placeTwo)`).

Kinds: definitions and PROVED.
-/

open CategoryTheory Limits HomologicalComplex
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.Even
open ZInQ.Manuscript.RC.AppEK1
open NumberField IsDedekindDomain Module

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2) [E.IsElliptic]

/-- **`H⁰(ℝ, T) → H¹(C_h⁺)` is injective**, since `H⁰(ℚ_S, T) = 0`. PROVED. -/
theorem posA_injective [Finite (H0Dloc E fam hN x placeTwo)] :
    Function.Injective (posA E fam hN x) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hfin : ∀ i, Finite ((KG (familyPlaces fam) (posCM E fam hN x i)).homology 0) :=
    fun i => finite_H0 (G := GKS ℚ (familyPlaces fam)) (posCM E fam hN x i)
  obtain ⟨a, ha, hfa⟩ := limit_exact_at
    (A := fun i => (KG (familyPlaces fam) (posCM E fam hN x i)).homology 0)
    (B := fun i => (KR (familyPlaces fam) (posCM E fam hN x i)).homology 0)
    (C := fun i => posTowerH (primTower E fam hN x) 1 0 i)
    (fun i => ((primTower E fam hN x).precH 0 0 i).toAddMonoidHom)
    (fun i => (homologyMap (posRealMap ((primTower E fam hN x).prec 0 i)
        ((primTower E fam hN x).prec_smul 0 i)) 0).hom.toAddMonoidHom)
    (fun i => (rH (familyPlaces fam) (posCM E fam hN x i) 0).toAddMonoidHom)
    (fun i => (iH (familyPlaces fam) (posCM E fam hN x i) 0).toAddMonoidHom)
    (fun i a => (rH_natural (familyPlaces fam) ((primTower E fam hN x).prec 0 i)
        ((primTower E fam hN x).prec_smul 0 i) 0 a))
    (fun i => exact_rH_iH (familyPlaces fam) (posCM E fam hN x i) 0)
    y.1 y.2 (fun i => congrArg (fun w => w.1 i) hy)
  have hz := hGlob_zero_eq_zero E fam hN x ⟨a, ha⟩
  refine Subtype.ext (funext fun i => ?_)
  rw [← hfa i]
  have := congrArg (fun w : HGlob E fam hN x 0 => w.1 i) hz
  change a i = 0 at this
  rw [this]
  exact map_zero _

/-- **The image of `T⁺` meets `P_tors` trivially** (`T⁺` is torsion free). PROVED. -/
theorem posA_free [Finite (H0Dloc E fam hN x placeTwo)] :
    LinearMap.range (posA E fam hN x).toIntLinearMap ⊓
      Submodule.torsion ℤ (PosH E fam hN x 1) = ⊥ := by
  rw [eq_bot_iff]
  rintro p ⟨⟨y, rfl⟩, hp⟩
  obtain ⟨⟨a, ha⟩, hap⟩ := (Submodule.mem_torsion_iff _).1 hp
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have h1 : posA E fam hN x (a • y) = 0 := by
    rw [map_zsmul]; exact hap
  have h2 : a • y = 0 := (posA_injective E fam hN x) (h1.trans (map_zero _).symm)
  have h3 : a.natAbs • y = 0 := by
    rcases Int.natAbs_eq a with h | h
    · rw [← natCast_zsmul, ← h]; exact h2
    · rw [← natCast_zsmul, show (a.natAbs : ℤ) = -a by omega, neg_smul, h2, neg_zero]
  have := hReal_zero_torsionFree E fam hN x y a.natAbs (Int.natAbs_ne_zero.2 ha0) h3
  rw [this, map_zero]
  exact Submodule.zero_mem _

/-- **`PosConeOne`, constructed.** PROVED from `MilneADTI415All` and the finiteness of
`E^h(ℚ₂)[2^∞]`. -/
def posConeOne (hM : MilneADTI415All (familyPlaces fam)) [Finite (H0Dloc E fam hN x placeTwo)] :
    PosConeOne E fam hN x where
  a := posA E fam hN x
  b := posB E fam hN x
  a_inj := posA_injective E fam hN x
  ab := posA_posB_exact E fam hN x
  b_range := posB_range E fam hN x hM
  a_free := posA_free E fam hN x

/-- **`PosConeTwo`, constructed.** PROVED from `MilneADTI415All`. -/
def posConeTwo (hM : MilneADTI415All (familyPlaces fam)) : PosConeTwo E fam hN x where
  φ := posPhi E fam hN x
  ψ := posPsi E fam hN x
  φ_inj := posPhi_injective E fam hN x hM
  φψ := posPhi_posPsi_exact E fam hN x
  ψreal := posPsi_realLocH_exact E fam hN x hM

end ZInQ.Manuscript.MsAppELengths
