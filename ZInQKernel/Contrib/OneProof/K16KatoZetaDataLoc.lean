import ZInQKernel.Contrib.OneProof.K16KatoPeriodDatum

/-!
# The Kato data node with native local objects

`KatoZetaDataLoc W M Pd` has the fields of `KatoZetaData W M` (all DATA), except:

* `H1loc` is not a field: `H¹(ℚ(ζ_m) ⊗ ℚ₂, V(f)(1))` is the native
  `katoH1locNatL L m = ℚ₂ ⊗_{ℤ₂} lim_k H¹(Spec ℚ₂, (Res_ι (L(1) ⊗ ℤ₂[(ℤ/m)ˣ] / 2^k))~)`
  (`K16KatoLocDescent`; `m = 0` is read as level `1`);
* `zloc` is not a field: the localization at `2` of the level-`D` zeta element
  `_{c,d_s}z_D^{(2)}(f,1,1,ξ,prime(2DN))` is the DEFINITION `KatoZetaDataLoc.zloc Z D =
  katoZlocNat Z.toZetaData D`, C2's localisation of `Z.z D` descended to `ℚ(ζ_D)`, whose layers
  are `loc₂` of the descended global classes (`katoZlocLevel_eq`);
* `expStarF` is retyped on the native domain.

`KatoZetaDataLoc.toZetaData` is the forgetful map (`H1loc := katoH1locNatL`, `expStarF` as given,
and the per-`ξ`-coordinate `zloc` field set to `0`: only the `ξ`-combination at `(c, d_s,
prime(2DN))` is a native object). All results stated on `KatoZetaData` that do not mention `zloc`
(cp4–cp9) apply to `Z.toZetaData` unchanged; the fields used there agree by `rfl`
(`toZetaData_z`, …). Consumers that used `zloc` restate with `KatoZetaDataLoc.zloc`.

`sp`/`spTw` remain DATA (by design: a composite with C2's localisation would differ from
Kato's (13.7.1) by the levelwise translation `τ′_n`, so the printed statements about `spTw` would
become readings); `hsmul` stays OPEN.

Edition 2: the node is parametric in a `KatoPeriodDatum W` (`K16KatoPeriodDatum`), which holds the fields
that depend only on the newform (`ξ`, `Sf`, `f₀`, `VB`, `ιB`, `perf`, `δ`, `LS`, `zdR`, `eB`, `Ωper`). They
are no longer node fields; `Z.ξ`, `Z.Sf`, … are reducible abbreviations for `Pd.ξ`, `Pd.Sf`, …, so every
dot-notation use is unchanged. The node keeps `L`, `c`, `ds`, `z`, `expStarF`, `sp`, `spTw`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic]

/-- **The native `H¹(ℚ(ζ_D) ⊗ ℚ₂, V(f)(1))`** for a lattice `L`. -/
abbrev katoH1locNatL {W : KatoNewformRep E'} (L : KatoLattice W) (D : ℕ+) : Type :=
  ℚ_[2] ⊗[ℤ_[2]] katoLocLim 1
    (katoNATA (katoShapT L.L D) (katoShapRho L.L (katoL1Rep W L) D) (katoShapCont D (katoL1Cont L)))
    (katoNATτ (katoShapT L.L D) (katoShapRho L.L (katoL1Rep W L) D) (katoShapCont D (katoL1Cont L)))
    (katoNATA_tors (katoShapT L.L D) (katoShapRho L.L (katoL1Rep W L) D)
      (katoShapCont D (katoL1Cont L)))

/-- **The Kato data node with native local objects**, over the period datum `Pd`. Every field is DATA. -/
structure KatoZetaDataLoc (W : KatoNewformRep E') (M : ℕ) [NeZero M] (Pd : KatoPeriodDatum W) where
  /-- Kato's lattice `V_{O_λ}(f)`. -/
  L : KatoLattice W
  /-- The smoothing integers `c`, `d_s`. -/
  c : ℕ
  ds : ℕ
  /-- The Shapiro-form `2^∞`-towers `(_{c,d_s}z_{D2ⁿ}(f,1,1,ξ,prime(2DN)))_n`. -/
  z : ∀ D : ℕ+, katoZSHgen L.L (katoL1Rep W L) (katoL1Cont L) M D
  /-- `exp*_f` on the native `H¹(ℚ(ζ_m) ⊗ ℚ₂, V(f)(1))`. -/
  expStarF : (m : ℕ) → katoH1locNatL L (Nat.toPNat' m) →ₗ[ℚ_[2]]
    TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Pd.Sf (CyclotomicField m ℚ))
  /-- Kato's specialization (13.7.1), untwisted. -/
  sp : ∀ D : ℕ+, katoOddChar → katoZSHgen L.L (katoL1Rep W L) (katoL1Cont L) M D →+
    AlgebraicClosure ℚ_[2]
  /-- Kato's specialization (13.7.1) on `𝐇¹(T(χ))`. -/
  spTw : ∀ (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))), katoOddChar →
      katoNAH M E' χ hχ 1 →+ AlgebraicClosure ℚ_[2]

variable {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

namespace KatoZetaDataLoc

/-- The fixed `SL₂(ℤ)`-combination `ξ` (from the period datum). -/
abbrev ξ (_Z : KatoZetaDataLoc W M Pd) : Matrix.SpecialLinearGroup (Fin 2) ℤ →₀ ℤ := Pd.ξ
/-- `S(f)` (from the period datum). -/
abbrev Sf (_Z : KatoZetaDataLoc W M Pd) : Type := Pd.Sf
/-- The de Rham generator `f₀` (from the period datum). -/
abbrev f₀ (_Z : KatoZetaDataLoc W M Pd) : Pd.Sf := Pd.f₀
/-- Betti `V_ℚ(f)` (from the period datum). -/
abbrev VB (_Z : KatoZetaDataLoc W M Pd) : Type := Pd.VB
/-- Complex conjugation on `V_ℚ(f)` (from the period datum). -/
abbrev ιB (_Z : KatoZetaDataLoc W M Pd) : Pd.VB →ₗ[ℚ] Pd.VB := Pd.ιB
/-- `per_f` (from the period datum). -/
abbrev perf (_Z : KatoZetaDataLoc W M Pd) : Pd.Sf →ₗ[ℚ] TensorProduct ℚ ℂ Pd.VB := Pd.perf
/-- `δ(f, 1, ξ)` (from the period datum). -/
abbrev δ (_Z : KatoZetaDataLoc W M Pd) : Matrix.SpecialLinearGroup (Fin 2) ℤ → Pd.VB := Pd.δ
/-- `L_S(f, χ, 1)` (from the period datum). -/
abbrev LS (_Z : KatoZetaDataLoc W M Pd) : Finset ℕ → (m : ℕ) → DirichletCharacter ℂ m → ℂ := Pd.LS
/-- The de Rham zeta elements (from the period datum). -/
abbrev zdR (_Z : KatoZetaDataLoc W M Pd) : (m : ℕ) → ℤ → ℤ → Matrix.SpecialLinearGroup (Fin 2) ℤ →
    Finset ℕ → TensorProduct ℚ Pd.Sf (CyclotomicField m ℚ) := Pd.zdR
/-- The rational basis `e_B^±` (from the period datum). -/
abbrev eB (_Z : KatoZetaDataLoc W M Pd) : Bool → Pd.VB := Pd.eB
/-- The periods `Ω^±` (from the period datum). -/
abbrev Ωper (_Z : KatoZetaDataLoc W M Pd) : Bool → ℂ := Pd.Ωper

end KatoZetaDataLoc


namespace KatoZetaDataLoc

variable (Z : KatoZetaDataLoc W M Pd)

/-- **The forgetful map** to the data-only node. -/
def toZetaData : KatoZetaData W M where
  L := Z.L
  c := Z.c
  ds := Z.ds
  ξ := Z.ξ
  z := Z.z
  Sf := Z.Sf
  f₀ := Z.f₀
  VB := Z.VB
  ιB := Z.ιB
  perf := Z.perf
  δ := Z.δ
  LS := Z.LS
  zdR := Z.zdR
  H1loc m := katoH1locNatL Z.L (Nat.toPNat' m)
  zloc _ _ _ _ _ := 0
  expStarF := Z.expStarF
  eB := Z.eB
  Ωper := Z.Ωper
  sp := Z.sp
  spTw := Z.spTw

theorem toZetaData_L : Z.toZetaData.L = Z.L := rfl
theorem toZetaData_c : Z.toZetaData.c = Z.c := rfl
theorem toZetaData_ds : Z.toZetaData.ds = Z.ds := rfl
theorem toZetaData_ξ : Z.toZetaData.ξ = Z.ξ := rfl
theorem toZetaData_z (D : ℕ+) : Z.toZetaData.z D = Z.z D := rfl
theorem toZetaData_sp : Z.toZetaData.sp = Z.sp := rfl
theorem toZetaData_spTw : Z.toZetaData.spTw = Z.spTw := rfl

/-- **`zloc`, natively**: the localization at `2` of `_{c,d_s}z_D^{(2)}(f,1,1,ξ,prime(2DN))`,
in `H¹(ℚ(ζ_D) ⊗ ℚ₂, V(f)(1)) = katoH1locNatL L D`. -/
def zloc (D : ℕ+) : katoH1locNatL Z.L D := katoZlocNat Z.toZetaData D

/-- Its `m`-th integral layer is `loc₂` of the descended global class of `Z.z D`. -/
theorem zloc_eq (D : ℕ+) :
    Z.zloc D = (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] katoLocOfTower 1 (katoZA_tors Z.toZetaData D) M (Z.z D) :=
  rfl

theorem zloc_layer (D : ℕ+) (m : ℕ) :
    ((katoLocOfTower 1 (katoZA_tors Z.toZetaData D) M (Z.z D) :
      katoLocLim 1 (katoZA Z.toZetaData D) (katoZt Z.toZetaData D) (katoZA_tors Z.toZetaData D)) :
        katoLocPi 1 (katoZA Z.toZetaData D) (katoZA_tors Z.toZetaData D)) m =
      (katoLocRes2 M 1 (katoZA Z.toZetaData D m)).hom
        (katoGlobDesc M 1 m ((Z.z D : katoKOH M 1 (katoZA Z.toZetaData D) _).1 0 m)) :=
  katoZlocLevel_eq Z.toZetaData D m

end KatoZetaDataLoc

end ZInQ.Manuscript.RC.KatoSupport
