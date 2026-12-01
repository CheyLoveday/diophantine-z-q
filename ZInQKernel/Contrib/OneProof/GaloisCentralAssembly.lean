import ZInQKernel.Contrib.OneProof.GaloisConeLevels
import ZInQKernel.Contrib.OneProof.GaloisLevelBounds

/-! # Assembly: the held-free central length input from Poitou–Tate along a tower

`GSTower.ptLevels` combines the Selmer part (`GaloisSelmerLevels`), the positive cone
(`GaloisConeLevels`) and the limit-level finiteness facts into `PTLevels`;
`GSTower.centralLength` is the resulting `CentralLengthGalois` (via `PTLevels.toLimit` and
`PTLimitData.toCentral`).

Literature inputs (hypotheses): `PoitouTate410b` (Milne ADT I 4.10(b)), the Poitou–Tate
isomorphisms `e` of NSW (8.6.7) with their naturality `ShaPairingNatural` (our open step),
`LocalDualityH2` at one finite place (NSW (7.2.6)), finiteness `FiniteCohGS` (NSW (8.3.20)),
`FiniteCohLocal`; native: `FiniteCohReal`. Limit-level facts are listed as the remaining
hypotheses.
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent Submodule

noncomputable section

namespace ZInQ.Contrib.GaloisPT

namespace GSTower

variable {D : GSData} [CompactSpace D.G] [TotallyDisconnectedSpace D.G] [T2Space D.G]
  (T : GSTower D) (h1 : D.FiniteCohGS) (h2 : D.FiniteCohLocal) (h3 : D.FiniteCohReal)
  (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0}) (LC : T.LocalConds)
  (e : ∀ n, D.Sha 2 (T.A n) ≃+ (D.Sha 1 (dualTwo (T.A n) (T.hA n).1 D.μ) →+ Λ₂))
  (he : D.ShaPairingNatural T.A T.hA T.u e) (hPT : D.PoitouTate410b)
  (v₀ : D.ι) (hLD : D.LocalDualityH2 v₀)

/-- The limit-level facts consumed by the assembly. -/
structure LimitFacts where
  H0_trivial : ∀ x : (T.sysH 0 h1).L, x = 0
  fin₂ : Finite (T.sysSd h1 μfin LC).L
  finLoc : Finite (T.sysHv 2 h2).L
  finR : Finite (T.sysHR 2 h3).L
  fin₅ : Finite (T.sysZ μfin).L
  finHR : Finite (T.sysHR 1 h3).L
  finTors : Finite (torsion ℤ_[2] (T.sysH 1 h1).L)
  gEq : flen (T.sysZ μfin).L = flen (torsion ℤ_[2] (T.sysH 1 h1).L)
  torsFree : torsion ℤ_[2] (T.sysHR 0 h3).L = ⊥

/-- **The finite-level Poitou–Tate data of the tower.** -/
def ptLevels (F : T.LimitFacts h1 h2 h3 μfin LC) : PTLevels :=
  let C := T.coneLevels h1 h3
  { Sd := T.sysSd h1 μfin LC
    Shd := T.sysShd h1 μfin
    H2 := T.sysH 2 h1
    Lc := T.sysHv 2 h2
    R2 := T.sysHR 2 h3
    Z := T.sysZ μfin
    σ := T.σ h1 μfin LC
    θ := T.θ h1 μfin e he
    resL := T.resL 2 h1 h2
    resR := T.resR 2 h1 h3
    γL := T.γL h2 μfin
    γR := T.γR h3 μfin
    σ_surj := T.σ_surj h1 μfin LC
    θ_inj := T.θ_inj h1 μfin e he
    θ_range := T.θ_range h1 h2 h3 μfin e he
    γ_exact := T.γ_exact h1 h2 h3 μfin hPT
    γL_surj := T.γL_surj h2 μfin v₀ hLD
    H0 := T.sysH 0 h1
    T0 := T.sysHR 0 h3
    Pc := T.sysQ 0 h1 h3
    H1 := T.sysH 1 h1
    HR := T.sysHR 1 h3
    H1Q := T.sysQ 1 h1 h3
    a0 := T.resR 0 h1 h3
    aP := C.aP
    πP := C.πP
    ρ := T.resR 1 h1 h3
    δ := C.δQ
    jQ := C.jQ
    ex_T0 := C.ex_T0
    ex_Pc := C.ex_Pc
    ex_H1 := C.ex_H1
    ex_HR := C.ex_HR
    ex_H1Q := C.ex_H1Q
    ex_H2 := C.ex_H2
    H0_trivial := F.H0_trivial
    fin₂ := F.fin₂
    finLoc := F.finLoc
    finR := F.finR
    fin₅ := F.fin₅
    finHR := F.finHR
    finTors := F.finTors
    gEq := F.gEq
    torsFree := F.torsFree }

/-- **The held-free central length input** of the tower. -/
def centralLength (F : T.LimitFacts h1 h2 h3 μfin LC) : CentralLengthGalois :=
  (T.ptLevels h1 h2 h3 μfin LC e he hPT v₀ hLD F).toLimit.toCentral

end GSTower


namespace PTLimitData

variable (P : PTLimitData)

/-- **`i = s − ℓ(Ш²(T))`**: the length of `X₁ = ker ψ` is that of `X₂ = Sel^∨` minus that of
`Ш²(T) = ker res = range ψ`. -/
theorem i_add_sha : P.toCentral.i + flen (LinearMap.ker P.res) = P.toCentral.s := by
  have := P.fin₂
  have : Finite (LinearMap.ker P.res) := by
    have := P.finite_X₃
    exact Subtype.finite
  have : Finite (LinearMap.ker P.ψ) := Subtype.finite
  have hlen := Module.length_eq_add_of_exact (LinearMap.ker P.ψ).subtype
    (P.ψ.codRestrict (LinearMap.ker P.res) fun x => by
      rw [← P.ψ_range]; exact ⟨x, rfl⟩)
    Subtype.val_injective
    (fun ⟨y, hy⟩ => by
      rw [← P.ψ_range] at hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨x, rfl⟩)
    (fun x => by
      constructor
      · intro hx
        have h0 : P.ψ x = 0 := congrArg Subtype.val hx
        exact ⟨⟨x, h0⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact Subtype.ext y.2)
  rw [flen_spec (LinearMap.ker P.ψ), flen_spec (LinearMap.ker P.res), flen_spec P.X₂] at hlen
  change flen (LinearMap.ker P.ψ) + flen (LinearMap.ker P.res) = flen P.X₂
  exact_mod_cast hlen.symm

end PTLimitData

end ZInQ.Contrib.GaloisPT
