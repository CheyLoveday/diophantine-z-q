import ZInQKernel.Contrib.OneProof.GaloisMaxUnramified

/-! # The embedding `ℚ̄ → Ω₂` of the local coefficient form

`katoLEEmb : ℚ̄ →ₐ[ℚ] Ω₂` is the Galois-group package's fixed embedding `qbarEmb (Ωp 2)`, so the
global and local sides use one `ℚ̄ → Ω₂` throughout. It is stated on `AlgebraicClosure ℚ` and
`Ωp 2 = AlgebraicClosure ℚ_[2]` directly (these are the reducible carriers of `katoGTOmega` and
`katoLCOmega2`). After `katoLEEmb_eq` is recorded the definition is made irreducible: this mirrors the
opacity of the previous `IsAlgClosed.lift` choice and prevents the `Subtype.val` elaboration clash that
the unfolded `qbarEmb` (a restricted subtype inclusion) causes in downstream `congrArg Subtype.val`
arguments. Use `katoLEEmb_eq` to pass to `qbarEmb (Ωp 2)`.
-/

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.GaloisPT

/-- The embedding `ℚ̄ → Ω₂`: the Galois-group package's fixed `qbarEmb (Ωp 2)` (made irreducible
below, mirroring the opacity of the previous `IsAlgClosed.lift` choice). -/
noncomputable def katoLEEmb : AlgebraicClosure ℚ →ₐ[ℚ] Ωp 2 := qbarEmb (Ωp 2)

theorem katoLEEmb_eq : katoLEEmb = qbarEmb (Ωp 2) := rfl

attribute [irreducible] katoLEEmb

end ZInQ.Manuscript.RC.KatoSupport
