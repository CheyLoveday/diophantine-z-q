import ZInQKernel.Contrib.OneProof.K16KatoTwistScope
import ZInQKernel.Contrib.OneProof.K16KatoH2Torsion
import ZInQKernel.Contrib.OneProof.KatoEtaleKato1242Eta

/-! # Kato's Theorem 12.4 (2) for every lattice of `V_{ℚ₂}(f)`, read at Tate modules

Source: K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
(2004), §12.4 (2), p. 221 (PRINTED): "𝐇¹(T) is a torsion free Λ-module, and 𝐇¹(T) ⊗ ℚ = 𝐇¹(V_{F_λ}(f)) is
a free Λ ⊗ ℚ-module of rank 1", for every `Gal(ℚ̄/ℚ)`-stable `O_λ`-lattice `T` of `V_{F_λ}(f)`, `f` a newform;
here `F = ℚ`, `λ = 2`, `O_λ = ℤ₂`.

* `KatoNAProp1242EtaLattice M W` (the printed statement for one newform representation `W`): the leaf
  `KatoNAProp1242Eta` at every Galois-stable lattice of `W.V`. It enters through the composite leaf
  `KatoModularWith E' (KatoNAProp1242EtaLattice M)` (modularity of `E'` in Kato's normalisation
  `V_{ℚ₂}(f) ≅ V₂E'(−1)`, see `KatoNewformRep`), exactly as `Kato124One` does for 12.4 (1). The reading that
  `W` is Kato's `V_{ℚ₂}(f)` is the one carried by `KatoModularWith`; no further reading is used.
* `katoNAProp1242Eta_of_NA` (PROVED): the converse of `katoNAProp1242_of_eta`, through the same
  `Λ`-linear isomorphism `katoEtaHModIso` in degree one.
* `katoNAProp1242Eta_of_equiv` (PROVED): the leaf is invariant under a Galois-equivariant `ℤ₂`-linear
  isomorphism of lattices (through `katoNAProp1242_of_equiv`).
* `katoNAProp1242Eta_ofTate` (PROVED): for `W : KatoNewformRep E'`, the statement for every lattice of `W.V`
  gives the leaf at `(T₂E', κ⁻¹ · ρ_{E'})`, the Tate module being the lattice `KatoLattice.ofTate W`
  (`katoNewformRep_lattice`).
* **`katoNAProp1242Eta_of_modular`** (PROVED): the composite leaf for every elliptic `E'` and level `M`
  gives the Tate-module form consumed today.

Local instances: the module fields of `KatoNewformRep` (`acg`, `modQ`, `modZ`, `tower`, `fin`).
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16KatoModular
  ZInQ.Contrib.K16CoeffSheaf

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

section Transport

variable (M : ℕ) [NeZero M] {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
  {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)}

/-- **The converse of `katoNAProp1242_of_eta`** (PROVED): Kato's `𝐇¹(T)` with generic-point coefficient
sheaves and the object `katoNATH` are `Λ`-linearly isomorphic in degree one (`katoEtaHModIso`). -/
theorem katoNAProp1242Eta_of_NA (h : KatoNAProp1242 M T ρ) : KatoNAProp1242Eta M T ρ := by
  intro hT
  let _ : ∀ q, Module KatoLam (katoNATHEta M T ρ hT.cont q) := katoNATHEtaModuleLam M T ρ hT.cont
  let e₀ := (katoEtaHModIso M 1 (katoNATτ T ρ hT.cont) (katoNATA_tors T ρ hT.cont)).toLinearEquiv
  let e : katoNATHEta M T ρ hT.cont 1 ≃ₗ[KatoLam] katoNATH M T ρ hT.cont 1 :=
    { e₀.toAddEquiv with
      map_smul' := fun r y => e₀.map_smul (katoFullEquiv r) y }
  exact kato1242_of_linearEquiv e (h hT)

variable {T' : Type} [AddCommGroup T'] [Module ℤ_[2] T']
  {ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')}

/-- **The leaf is invariant under an equivariant isomorphism of lattices** (PROVED). -/
theorem katoNAProp1242Eta_of_equiv (e : T ≃ₗ[ℤ_[2]] T') (he : ∀ σ t, e (ρ σ t) = ρ' σ (e t))
    (h : KatoNAProp1242Eta M T' ρ') : KatoNAProp1242Eta M T ρ :=
  katoNAProp1242Eta_of_NA M (katoNAProp1242_of_equiv e he M (katoNAProp1242_of_eta M T' ρ' h))

end Transport

section Lattice

variable (M : ℕ) [NeZero M] {E' : WeierstrassCurve ℚ}

/-- **Kato, Theorem 12.4 (2), p. 221, for one newform representation** (the printed statement, entered
only through `KatoModularWith`): the leaf `KatoNAProp1242Eta` at every `Gal(ℚ̄/ℚ)`-stable `ℤ₂`-lattice of
`W.V`. -/
def KatoNAProp1242EtaLattice (W : KatoNewformRep E') : Prop :=
  ∀ Λ : KatoLattice W, KatoNAProp1242Eta M Λ.L Λ.rep

/-- **The statement for every lattice gives the leaf at the Tate module** `(T₂E', κ⁻¹ · ρ_{E'})`
(PROVED): `T₂E'` is the lattice `KatoLattice.ofTate W` through `katoTwTateEquiv`. -/
theorem katoNAProp1242Eta_ofTate [E'.IsElliptic] (W : KatoNewformRep E')
    (h : KatoNAProp1242EtaLattice M W) :
    KatoNAProp1242Eta M (ellTate E' Qb) (katoTwInvRep (katoRTTwistRep E' 1)) :=
  katoNAProp1242Eta_of_equiv M (katoTwTateEquiv W) (fun σ t => by
      apply Subtype.ext
      change W.e (1 ⊗ₜ (katoTwInvRep (katoRTTwistRep E' 1) σ t)) = W.ρ σ (W.e (1 ⊗ₜ t))
      rw [katoNewformRep_lattice])
    (h (KatoLattice.ofTate W))

/-- **The Tate-module form of Kato's 12.4 (2) from the composite leaf** (PROVED). -/
theorem katoNAProp1242Eta_of_modular
    (hmod : ∀ (E' : WeierstrassCurve ℚ) [E'.IsElliptic] (M : ℕ) [NeZero M],
      KatoModularWith E' (KatoNAProp1242EtaLattice M))
    (E' : WeierstrassCurve ℚ) [E'.IsElliptic] (M : ℕ) [NeZero M] :
    KatoNAProp1242Eta M (ellTate E' Qb) (katoTwInvRep (katoRTTwistRep E' 1)) := by
  obtain ⟨W, hW⟩ := hmod E' M
  exact katoNAProp1242Eta_ofTate M W hW

end Lattice

end ZInQ.Contrib.K16KatoTwist

end
