import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9KatoFam
import ZInQKernel.Contrib.OneProof.K16KatoLocTwist

/-!
# ELLIOT E9 KC4a: the Kato side of the family-level transport

Kato's native module of a tower `A` (`katoNAHMod`, so in particular `katoNATH M T ρ hc 1` for a continuous
representation, e.g. lane (b)'s family lattice `famTate nb E'` with `famRep χ ψ`) is carried, levelwise by Kato's
Shapiro isomorphism `katoKOE` (Kato p. 228, inverse deck transformation), into the compatible double family
`katoKOOurs M q A t` of étale cohomology groups on `Y`,
`katoKOOursLevel M q A n m = H^q(Y, galoisSheaf (galCoindTensor (katoGBQ n) (A m)))`.

* `katoNARouteOurs` (a definition): `katoKOHIso ∘ katoNAHModAddEquiv⁻¹`; `katoNARouteOurs_apply` (PROVED, by
  definition): the `(n, m)` entry is `katoKOE M q A n m` of the `(n, m)` entry.
* `katoNARouteOurs_natural` (PROVED): naturality in the tower, for a map of towers `f`, through
  `(katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((galCoindTensor (katoGBQ n) _).map (f m)))`
  (`katoKOPsiIso_naturality`).
* `katoKODiagSucc` / `katoKODblDiagSucc` (definitions): compatible sequences on the shifted diagonal `(k+1, k+1)`
  with transition `tn (k+1) (k+1) ∘ tm (k+2) (k+1)`, and the restriction of a compatible double family to it.
* `katoNATRouteOurs`, `katoNATRouteDiag` (definitions) for `katoNATH`, with `_apply`, `_compat`, `_compat'` (the
  transition as the single coefficient map `galCoindTensor (katoGBQ (k+2)) (τ_{k+1}) ≫ katoKOBProj (k+1)`) (PROVED) and the
  naturality `katoNATRouteOurs_map`, `katoNATRouteDiag_map` (PROVED) for an equivariant `φ : T → T'`
  (`katoNATHMap`), through the coefficient map `katoNATAHom … φ m`.
* `famRouteOurs`, `famRouteDiag` (abbreviations) at lane (b)'s family lattice, and `famRouteOurs_famSpec`,
  `famRouteDiag_famSpec` (PROVED): the naturality for the `ε`-specialization `famSpec ε` (lane (b)'s
  `famSpec_equivariant`).

**Where the Γ-direction comes from** (reading note R1 of the KC1 review). Lane (b)'s `katoFamClass` is (K10)'s
finite-level form with `ℤ₂[G]`-coefficients, without the `Γ`-coordinate `[s̄]` (tex 7040–7044); the `Λ`-direction
of (K1) is not in the class itself. It is carried by Kato's Iwasawa cohomology: an element of `katoNATH` is a
compatible family over the tower `n` of fields `K_n` (`katoGBQ n : Gal(Ω/ℚ) →* katoTowG n = Gal(K_n/ℚ)`), and
Kato's Shapiro isomorphism `katoKOE` turns the level `(n, m)` entry into `H¹(Y, galoisSheaf (galCoindTensor
(katoGBQ n) (A m)))`, whose coefficient is `A m ⊗ ℤ[Gal(K_n/ℚ)]` (the `ℤ/2^m[G_n]` factor). On the diagonal
`(k+1, k+1)` the transported class therefore has coefficients `famTate/2^{k+1} ⊗ ℤ[Gal(K_{k+1}/ℚ)]`, which carry
the `Γ_{k+1}`-coordinate; the transitions are the projections `katoKOBProj` (`ℤ[Gal(K_{n+1}/ℚ)] → ℤ[Gal(K_n/ℚ)]`).
The coefficient map of the descent to the model's `towM D k` (the Δ-augmentation on the `G_S` side, outside this
file) must send the `Gal(K_{k+1}/ℚ)`-factor to the `Γ_k`-coordinate of `R_k`, so that the image is (K1)'s full class
over `Λ[G]`.
-/

open CategoryTheory

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.KatoGaloisCoinduction
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.AppE

/-! ## The route for a tower -/

section Tower

variable (M : ℕ) [NeZero M] (q : ℕ) {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
  (t : ∀ m, A (m + 1) ⟶ A m) (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- **Kato's native module into the compatible double family on `Y`** (a definition): `katoKOHIso` (levelwise
Kato's Shapiro `katoKOE`, p. 228, inverse deck) after `katoNAHModAddEquiv⁻¹`. -/
def katoNARouteOurs : katoNAHMod M q t hA →+ katoKOOursMod M q t hA :=
  (katoKOHIso M q t hA).hom.hom.toAddMonoidHom.comp (katoNAHModAddEquiv M q t hA).symm.toAddMonoidHom

/-- **The route levelwise** (PROVED, by definition): the `(n, m)` entry is `katoKOE` of the `(n, m)` entry. -/
theorem katoNARouteOurs_apply (y : katoNAHMod M q t hA) (n m : ℕ) :
    (katoNARouteOurs M q t hA y : katoKOOurs M q A t).1 n m =
      katoKOE M q A n m ((y : katoKOH M q A t).1 n m) :=
  rfl

/-- **Naturality in the tower** (PROVED, `katoKOPsiIso_naturality`): for a map of towers `f`, the route of the
image is the image of the route under `H^q(Y, galoisSheaf (galCoindTensor (katoGBQ n) (f m)))`. -/
theorem katoNARouteOurs_natural {A' : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    {t' : ∀ m, A' (m + 1) ⟶ A' m} (hA' : ∀ m (x : (A' m).obj.V), (2 ^ m : ℕ) • x = 0)
    {f : ∀ m, A m ⟶ A' m} (hf : ∀ m, f (m + 1) ≫ t' m = t m ≫ f m) (y : katoNAHMod M q t hA) (n m : ℕ) :
    (katoNARouteOurs M q t' hA' ((katoNAHModMap M q hA hA' hf).hom y) : katoKOOurs M q A' t').1 n m =
      ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (f m)))).hom
        ((katoNARouteOurs M q t hA y : katoKOOurs M q A t).1 n m) :=
  congrArg (fun g => AddCommGrpCat.Hom.hom g ((y : katoKOH M q A t).1 n m))
    (katoKOPsiIso_naturality M q n (f m))

end Tower

/-! ## The shifted diagonal -/

section Diag

variable (H : ℕ → ℕ → Type*) [∀ n m, AddCommGroup (H n m)] (tn : ∀ n m, H (n + 1) m →+ H n m)
  (tm : ∀ n m, H n (m + 1) →+ H n m)

/-- **Compatible sequences on the shifted diagonal** `(k+1, k+1)`, with transition `tn (k+1) (k+1) ∘ tm (k+2) (k+1)`
(a definition). -/
def katoKODiagSucc : AddSubgroup (∀ k : ℕ, H (k + 1) (k + 1)) where
  carrier := {s | ∀ k, tn (k + 1) (k + 1) (tm (k + 1 + 1) (k + 1) (s (k + 1))) = s k}
  add_mem' {a b} ha hb k := by
    simp only [Pi.add_apply, map_add]
    rw [ha k, hb k]
  zero_mem' k := by
    simp only [Pi.zero_apply, map_zero]
  neg_mem' {a} ha k := by
    simp only [Pi.neg_apply, map_neg]
    rw [ha k]

/-- **The restriction of a compatible double family to the shifted diagonal** (a definition). -/
def katoKODblDiagSucc : katoKODbl tn tm →+ katoKODiagSucc H tn tm where
  toFun x := ⟨fun k => x.1 (k + 1) (k + 1), fun k => by
    rw [(x.2 (k + 1 + 1) (k + 1)).2, (x.2 (k + 1) (k + 1)).1]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- (PROVED, by definition) -/
theorem katoKODblDiagSucc_apply (x : katoKODbl tn tm) (k : ℕ) :
    (katoKODblDiagSucc H tn tm x).1 k = x.1 (k + 1) (k + 1) :=
  rfl

end Diag

/-! ## The route for a continuous representation -/

section Rep

variable (M : ℕ) [NeZero M]

/-- **The route for `katoNATH`** (a definition): `katoNARouteOurs` at the tower `T / 2^m`. -/
abbrev katoNATRouteOurs (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ) :
    katoNATH M T ρ hc 1 →+ katoKOOursMod M 1 (katoNATτ T ρ hc) (katoNATA_tors T ρ hc) :=
  katoNARouteOurs M 1 (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)

/-- **The route for `katoNATH` on the shifted diagonal** (a definition). -/
def katoNATRouteDiag (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ) :
    katoNATH M T ρ hc 1 →+ katoKODiagSucc (fun n m => (katoKOOursLevel M 1 (katoNATA T ρ hc) n m : Type _))
      (katoKOOursTn M 1 (katoNATA T ρ hc)) (katoKOOursTm M 1 (katoNATA T ρ hc) (katoNATτ T ρ hc)) :=
  (katoKODblDiagSucc _ _ _).comp (katoNATRouteOurs M T ρ hc)

/-- **The diagonal route levelwise** (PROVED, by definition): the `k`-th term is `katoKOE` at `(k+1, k+1)`. -/
theorem katoNATRouteDiag_apply (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)
    (y : katoNATH M T ρ hc 1) (k : ℕ) :
    (katoNATRouteDiag M T ρ hc y).1 k =
      katoKOE M 1 (katoNATA T ρ hc) (k + 1) (k + 1)
        ((y : katoKOH M 1 (katoNATA T ρ hc) (katoNATτ T ρ hc)).1 (k + 1) (k + 1)) :=
  rfl

/-- **The diagonal route is a compatible sequence** (PROVED): transition `katoKOOursTn ∘ katoKOOursTm`. -/
theorem katoNATRouteDiag_compat (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)
    (y : katoNATH M T ρ hc 1) (k : ℕ) :
    katoKOOursTn M 1 (katoNATA T ρ hc) (k + 1) (k + 1)
        (katoKOOursTm M 1 (katoNATA T ρ hc) (katoNATτ T ρ hc) (k + 1 + 1) (k + 1)
          ((katoNATRouteDiag M T ρ hc y).1 (k + 1))) =
      (katoNATRouteDiag M T ρ hc y).1 k :=
  (katoNATRouteDiag M T ρ hc y).2 k

/-- **The diagonal transition as one coefficient map** (PROVED, `Functor.map_comp`): the transition of the shifted
diagonal is `H¹(Y, galoisSheaf (galCoindTensor (katoGBQ (k+2)) (τ_{k+1}) ≫ katoKOBProj (k+1)))`. -/
theorem katoNATRouteDiag_compat' (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
    (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)) (hc : KatoContinuous T ρ)
    (y : katoNATH M T ρ hc 1) (k : ℕ) :
    ((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ (k + 1 + 1)) (katoGBQ_continuous (k + 1 + 1))).map (katoNATτ T ρ hc (k + 1)) ≫
          (katoKOBProj (k + 1)).app (katoNATA T ρ hc (k + 1))))).hom
        ((katoNATRouteDiag M T ρ hc y).1 (k + 1)) =
      (katoNATRouteDiag M T ρ hc y).1 k := by
  rw [Functor.map_comp, Functor.map_comp]
  exact katoNATRouteDiag_compat M T ρ hc y k

/-- **Naturality for an equivariant map** `φ : T → T'` (PROVED): the route of `katoNATHMap φ y` is the image of the
route of `y` under the coefficient map `katoNATAHom … φ m`. -/
theorem katoNATRouteOurs_map {T T' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
    {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)}
    {ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')}
    (hc : KatoContinuous T ρ) (hc' : KatoContinuous T' ρ') {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ')
    (y : katoNATH M T ρ hc 1) (n m : ℕ) :
    (katoNATRouteOurs M T' ρ' hc' (katoNATHMap M hc hc' hφ 1 y) :
        katoKOOurs M 1 (katoNATA T' ρ' hc') (katoNATτ T' ρ' hc')).1 n m =
      ((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map (katoNATAHom hc hc' hφ m)))).hom
        ((katoNATRouteOurs M T ρ hc y : katoKOOurs M 1 (katoNATA T ρ hc) (katoNATτ T ρ hc)).1 n m) :=
  katoNARouteOurs_natural M 1 (katoNATτ T ρ hc) (katoNATA_tors T ρ hc) (katoNATA_tors T' ρ' hc')
    (katoNATAHom_comm hc hc' hφ) y n m

/-- **Naturality on the shifted diagonal** (PROVED). -/
theorem katoNATRouteDiag_map {T T' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
    {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)}
    {ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')}
    (hc : KatoContinuous T ρ) (hc' : KatoContinuous T' ρ') {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ')
    (y : katoNATH M T ρ hc 1) (k : ℕ) :
    (katoNATRouteDiag M T' ρ' hc' (katoNATHMap M hc hc' hφ 1 y)).1 k =
      ((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ (k + 1)) (katoGBQ_continuous (k + 1))).map
          (katoNATAHom hc hc' hφ (k + 1))))).hom
        ((katoNATRouteDiag M T ρ hc y).1 k) :=
  katoNATRouteOurs_map M hc hc' hφ y (k + 1) (k + 1)

end Rep

/-! ## Lane (b)'s family lattice and the `ε`-specialization -/

section Family

variable (M : ℕ) [NeZero M] {nb : ℕ} {E' : WeierstrassCurve ℚ}
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
  (hψ : IsOpen (ψ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **The family route** (an abbreviation): `katoNATRouteOurs` at lane (b)'s family lattice. -/
abbrev famRouteOurs : katoNATH M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) 1 →+
    katoKOOursMod M 1 (katoNATτ (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ))
      (katoNATA_tors (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ)) :=
  katoNATRouteOurs M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ)

/-- **The family route on the shifted diagonal** (an abbreviation). -/
abbrev famRouteDiag : katoNATH M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) 1 →+
    katoKODiagSucc
      (fun n m => (katoKOOursLevel M 1 (katoNATA (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ)) n m :
        Type _))
      (katoKOOursTn M 1 (katoNATA (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ)))
      (katoKOOursTm M 1 (katoNATA (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ))
        (katoNATτ (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ))) :=
  katoNATRouteDiag M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ)

/-- **Naturality of the family route for the `ε`-specialization** (PROVED): through the coefficient map
`katoNATAHom … (famSpec_equivariant ε χ ψ) m` into the twist by `χ · ε∘ψ`. -/
theorem famRouteOurs_famSpec (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχε : IsOpen ((χ * ε.comp ψ).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (y : katoNATH M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) 1) (n m : ℕ) :
    (katoNATRouteOurs M (ellTate E' katoGTOmega) (katoRTTwistRep E' (χ * ε.comp ψ))
        (katoRTTwistRep_cont (χ * ε.comp ψ) hχε)
        (katoNATHMap M (famRep_cont χ hχ ψ hψ) (katoRTTwistRep_cont (χ * ε.comp ψ) hχε)
          (famSpec_equivariant ε χ ψ) 1 y) :
        katoKOOurs M 1 (katoNATA (ellTate E' katoGTOmega) (katoRTTwistRep E' (χ * ε.comp ψ))
          (katoRTTwistRep_cont (χ * ε.comp ψ) hχε))
          (katoNATτ (ellTate E' katoGTOmega) (katoRTTwistRep E' (χ * ε.comp ψ))
            (katoRTTwistRep_cont (χ * ε.comp ψ) hχε))).1 n m =
      ((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).map
          (katoNATAHom (famRep_cont χ hχ ψ hψ) (katoRTTwistRep_cont (χ * ε.comp ψ) hχε)
            (famSpec_equivariant ε χ ψ) m)))).hom
        ((famRouteOurs M χ hχ ψ hψ y :
          katoKOOurs M 1 (katoNATA (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ))
            (katoNATτ (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ))).1 n m) :=
  katoNATRouteOurs_map M (famRep_cont χ hχ ψ hψ) (katoRTTwistRep_cont (χ * ε.comp ψ) hχε)
    (famSpec_equivariant ε χ ψ) y n m

/-- **The same on the shifted diagonal** (PROVED). -/
theorem famRouteDiag_famSpec (ε : Multiplicative (Fin nb → ZMod 2) →* ℤˣ)
    (hχε : IsOpen ((χ * ε.comp ψ).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
    (y : katoNATH M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) 1) (k : ℕ) :
    (katoNATRouteDiag M (ellTate E' katoGTOmega) (katoRTTwistRep E' (χ * ε.comp ψ))
        (katoRTTwistRep_cont (χ * ε.comp ψ) hχε)
        (katoNATHMap M (famRep_cont χ hχ ψ hψ) (katoRTTwistRep_cont (χ * ε.comp ψ) hχε)
          (famSpec_equivariant ε χ ψ) 1 y)).1 k =
      ((katoK16HqY ℚ M 1).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ (k + 1)) (katoGBQ_continuous (k + 1))).map
          (katoNATAHom (famRep_cont χ hχ ψ hψ) (katoRTTwistRep_cont (χ * ε.comp ψ) hχε)
            (famSpec_equivariant ε χ ψ) (k + 1))))).hom
        ((famRouteDiag M χ hχ ψ hψ y).1 k) :=
  katoNATRouteDiag_map M (famRep_cont χ hχ ψ hψ) (katoRTTwistRep_cont (χ * ε.comp ψ) hχε)
    (famSpec_equivariant ε χ ψ) y k

end Family

end ZInQ.Manuscript.RC.KatoSupport
