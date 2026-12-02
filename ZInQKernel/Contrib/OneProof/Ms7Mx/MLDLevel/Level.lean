import ZInQKernel.Contrib.CloudB3RC53.Duality.LocalKummer
import ZInQKernel.Contrib.RC53Assist.DerivedKummerActual.Actual

/-!
# Local duality: the cup-product pairings are compatible across levels

Milne, *Arithmetic Duality Theorems*, 2nd ed., I.3.4 with Remark I.3.5 (p. 44). For an elliptic
curve `B` over a nonarchimedean local field `F`, the pairing
`⟨x, y⟩_n = inv_F (x ∪_{e_n} y)` on `H¹(F, B[n])` (`localTatePairing`) satisfies, for the
inclusion `ι : B[n] ⊂ B[nm]`,
`⟨κ_{nm} p, ι_* y⟩_{nm} = ⟨κ_n p, y⟩_n`,
with sign `+1`, and `π_{nm} (ι_* y) = π_n y` for `π_n : H¹(F, B[n]) → H¹(F, B)`. The computation
is on cocycles: the Kummer cocycle of `p` at level `n` is `m` times the one at level `nm`
(`Q ↦ m Q` with `nm Q = p`), and the Weil pairing changes level by
`e_{nm}(a, ι b) = e_n(m a, b)` (Silverman III.8.1(e),
`DerivedKummerActual.WeilLevel.weilPairing_change_level`, for Tau Ceti's `Isogeny.weilPairing`).

* `torsionIncl` (definition): `B[n] ⊂ B[nm]` as a map of Galois modules; `torsionMul`
  (definition): multiplication by `m`, `B[nm] → B[n]`.
* `torsionCoeffWeilPairing_change_level` (PROVED): the level change of the Weil pairing on the
  coefficient modules, read in `(Fˢ)ˣ`.
* `kummerProj_incl` (PROVED): `π_{nm} ∘ ι_* = π_n`.
* `localTatePairing_mk` (PROVED): the pairing of two cocycle classes, as a cocycle class.
* **`localTatePairing_incl`** (PROVED): `⟨κ_{nm} p, ι_* y⟩_{nm} = ⟨κ_n p, y⟩_n`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel

open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory ZInQ.Contrib.CloudB3RC53.Duality

section Torsion

variable {K : Type} [Field K] (W : WeierstrassCurve K) (n m : ℕ)

/-- **The inclusion `B[n] ⊂ B[nm]`** as a map of discrete Galois modules. Definition. -/
def torsionIncl : W.TorsionCoeff n →+[AbsoluteGaloisGroup K] W.TorsionCoeff (n * m) where
  toFun t := ⟨t.1, by
    rw [AddSubgroup.torsionBy.nsmul_iff, Nat.mul_comm, mul_nsmul',
      AddSubgroup.torsionBy.nsmul_iff.mp t.2, smul_zero]⟩
  map_smul' σ t := Subtype.ext ((W.coe_smul_torsionCoeff σ t).trans
    (W.coe_smul_torsionCoeff σ _).symm)
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem coe_torsionIncl (t : W.TorsionCoeff n) :
    ((torsionIncl W n m t : W.TorsionCoeff (n * m)) : W.PointCoeff) = t :=
  rfl

/-- **Multiplication by `m`, `B[nm] → B[n]`.** Definition. -/
def torsionMul (a : W.TorsionCoeff (n * m)) : W.TorsionCoeff n :=
  ⟨m • a.1, by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← mul_nsmul']
    exact AddSubgroup.torsionBy.nsmul_iff.mp a.2⟩

end Torsion

section Weil

variable {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] (n m : ℕ)

/-- **The Weil pairing changes level** (Silverman III.8.1(e)): `e_{nm}(a, ι b) = e_n(m a, b)` in
`(Kˢ)ˣ`, on the coefficient modules. PROVED. -/
theorem torsionCoeffWeilPairing_change_level (hn : IsUnit (n : K))
    (hnm : IsUnit ((n * m : ℕ) : K)) (a : W.TorsionCoeff (n * m)) (t : W.TorsionCoeff n) :
    ((Additive.toMul (W.torsionCoeffWeilPairing (n * m) hnm a (torsionIncl W n m t)) :
        rootsOfUnity (n * m) (SeparableClosure K)) : (SeparableClosure K)ˣ) =
      ((Additive.toMul (W.torsionCoeffWeilPairing n hn (torsionMul W n m a) t) :
        rootsOfUnity n (SeparableClosure K)) : (SeparableClosure K)ˣ) := by
  classical
  have hm : IsUnit (m : K) := by
    rw [Nat.cast_mul] at hnm
    exact isUnit_of_mul_isUnit_right hnm
  have := hn.neZero_natCast
  have := hm.neZero_natCast
  have := hnm.neZero_natCast
  have hn' : (n : SeparableClosure K) ≠ 0 := hn.natCast_ne_zero_of_algebra
  have hm' : (m : SeparableClosure K) ≠ 0 := hm.natCast_ne_zero_of_algebra
  have hnm' : ((n * m : ℕ) : SeparableClosure K) ≠ 0 := hnm.natCast_ne_zero_of_algebra
  rw [W.torsionCoeffWeilPairing_apply (n * m) hnm hnm', W.torsionCoeffWeilPairing_apply n hn hn']
  have h := ZInQ.Contrib.RC53Assist.DerivedKummerActual.WeilLevel.weilPairing_change_level
    (W.baseChange (SeparableClosure K)) n m hn' hm'
    ((AddEquiv.torsionByCongr W.pointCoeffEquiv ((n * m : ℕ) : ℤ)).symm a)
    ((AddEquiv.torsionByCongr W.pointCoeffEquiv (n : ℤ)).symm t)
  convert h using 4
  · exact Subtype.ext rfl
  · exact congrArg _ (Subtype.ext rfl)

end Weil

section Proj

variable {K : Type} [Field K] (W : WeierstrassCurve K) (n m : ℕ)

/-- **`π_{nm} ∘ ι_* = π_n`** on `H¹(K, B[n])`. PROVED. -/
theorem kummerProj_incl (y : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff n)) :
    kummerProj W (n * m) (explicitCoeff1 _ _ (torsionIncl W n m) continuous_of_discreteTopology y) =
      kummerProj W n y := by
  induction y using QuotientAddGroup.induction_on with
  | _ z =>
  unfold kummerProj
  rw [explicitCoeff1_mk, explicitCoeff1_mk, explicitCoeff1_mk]
  rfl

end Proj

section Pairing

variable {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The pairing of two cocycle classes is the class of the cup cocycle**, read in `Br K` and
then `ℚ/ℤ`. PROVED. -/
theorem localTatePairing_mk (N : ℕ) (hN : IsUnit (N : K))
    (f g : Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff N)) :
    localTatePairing W N hN (H1pi _ _ f) (H1pi _ _ g) =
      invMap K (unitsRepH2Equiv K ((cocyclesMap2 _ _ _ _ (ContinuousMonoidHom.id _)
        (kummerCoeffInclHom K N : KummerCoeff K N →+ UnitsCoeff K)
        continuous_of_discreteTopology (fun σ x => (kummerCoeffInclHom K N).map_smul σ x)
        (cupZ (W.torsionCoeffWeilPairing N hN)
          (fun σ P Q => W.torsionCoeffWeilPairing_smul N hN σ P Q) f g) :
            Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) :
          H2 (AbsoluteGaloisGroup K) (UnitsCoeff K))) := by
  change invMap K (unitsRepH2Equiv K (explicitCoeff2 _ _ (kummerCoeffInclHom K N) _
    (cupH _ _ (H1pi _ _ f) (H1pi _ _ g)))) = _
  rw [cupH_mk]
  exact congrArg (fun z => invMap K (unitsRepH2Equiv K z)) (explicitCoeff2_mk _ _ _ _ _)

/-- **The cup-product pairings are compatible across levels** (sign `+1`): for `ι : B[n] ⊂ B[nm]`,
`⟨κ_{nm} p, ι_* y⟩_{nm} = ⟨κ_n p, y⟩_n`. On cocycles: with `nm Q = p`, the Kummer cocycle of `p`
at level `n` (from `m Q`) is `m` times the one at level `nm`, and
`e_{nm}(a, ι b) = e_n(m a, b)`. PROVED. -/
theorem localTatePairing_incl [DecidableEq K] (n m : ℕ) (hn : IsUnit (n : K))
    (hnm : IsUnit ((n * m : ℕ) : K)) (p : W.toAffine.Point)
    (y : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff n)) :
    localTatePairing W (n * m) hnm (W.kummerMap (n * m) hnm p)
        (explicitCoeff1 _ _ (torsionIncl W n m) continuous_of_discreteTopology y) =
      localTatePairing W n hn (W.kummerMap n hn p) y := by
  obtain ⟨Q, hQ⟩ := (W.kummerShortExact (n * m) hnm).proj_surjective (W.basePointCoeff p)
  have hQ1 : (n * m) • Q = W.basePointCoeff p := hQ
  have hQ2 : n • (m • Q) = W.basePointCoeff p := by
    rw [← mul_nsmul']
    exact hQ1
  rw [W.kummerMap_eq_H1pi hnm hQ1, W.kummerMap_eq_H1pi hn hQ2]
  induction y using QuotientAddGroup.induction_on with
  | _ z =>
  rw [explicitCoeff1_mk]
  change localTatePairing W (n * m) hnm (H1pi _ _ _) (H1pi _ _ _) =
    localTatePairing W n hn (H1pi _ _ _) (H1pi _ _ z)
  rw [localTatePairing_mk, localTatePairing_mk]
  refine congrArg (fun c : Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K) =>
    invMap K (unitsRepH2Equiv K (c : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)))) ?_
  apply Subtype.ext
  funext q
  obtain ⟨σ, τ⟩ := q
  change kummerCoeffInclHom K (n * m) (W.torsionCoeffWeilPairing (n * m) hnm
      (WeierstrassCurve.kummerCocycle hQ1 σ) (σ • torsionIncl W n m ((z : _ → _) τ))) =
    kummerCoeffInclHom K n (W.torsionCoeffWeilPairing n hn
      (WeierstrassCurve.kummerCocycle hQ2 σ) (σ • (z : _ → _) τ))
  have hk : WeierstrassCurve.kummerCocycle hQ2 σ =
      torsionMul W n m (WeierstrassCurve.kummerCocycle hQ1 σ) := by
    apply Subtype.ext
    change σ • (m • Q) - m • Q = m • (σ • Q - Q)
    rw [smul_sub, smul_comm σ m Q]
  rw [← map_smul (torsionIncl W n m) σ, hk]
  exact congrArg Additive.ofMul (torsionCoeffWeilPairing_change_level W n m hn hnm _ _)

end Pairing

end ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel
