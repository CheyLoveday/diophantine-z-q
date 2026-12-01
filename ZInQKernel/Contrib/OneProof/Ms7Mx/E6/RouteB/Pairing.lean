import ZInQKernel.Contrib.OneProof.RC.CoefModules.Weil
import ZInQKernel.Contrib.TauCeti.Algebra.Module.CharacterModule
import ZInQKernel.Contrib.TauCeti.Algebra.AddCircle

/-!
# Route B: the Weil pairing into `μ_N`, made perfect over `ℤ`

The Weil pairing on the coefficient modules `weilPairingM : M(α) × M(α⁻¹) → A(1)` is `A`-bilinear
and perfect over `A` (`weilPairingM_bijective`). Composing with a nondegenerate Frobenius form
`tr : A → ℤ/N` (a `ℤ/N`-linear map with `tr(a b) = 0 ∀ b ⇒ a = 0`) gives a pairing into
`(ℤ/N)(1) = μ_N` that is perfect over `ℤ`, as the Poitou–Tate row asks.

* `tateTr`: `A(1) → (ℤ/N)(1)` from `tr`, `G`-equivariant (`tateTr_smul`);
* `weilTr`: the composite pairing; equivariant (`weilTr_smul`), `A`-balanced (`weilTr_balanced`);
* `tateEquiv`: `(ℤ/N)(1) ≃+ ℤ/N`, with the cyclotomic action (`tateEquiv_smul`);
* **`weilTr_perfect`**, **`weilTr_flip_perfect`** (PROVED): perfectness over `ℤ`, from
  injectivity and the bound `#Hom(G, ℤ/N) ≤ #G` (`natCard_hom_zmod_le`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E6

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules

/-- `#Hom(G, ℤ/n) ≤ #G` for a finite abelian group `G`. Kind: PROVED. -/
theorem natCard_hom_zmod_le (G : Type) [AddCommGroup G] [Finite G] (n : ℕ) [NeZero n] :
    Nat.card (G →+ ZMod n) ≤ Nat.card G := by
  rw [← TauCeti.natCard_characterModule G]
  have hinj : Function.Injective (ZMod.toRatAddCircle n) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact (ZMod.toRatAddCircle_eq_zero n).1 ha
  have : Finite (CharacterModule G) := Nat.finite_of_card_ne_zero (by
    rw [TauCeti.natCard_characterModule G]
    exact Nat.card_pos.ne')
  exact Nat.card_le_card_of_injective (fun f => (ZMod.toRatAddCircle n).comp f)
    (fun f g h => AddMonoidHom.ext fun x => hinj (DFunLike.congr_fun h x))

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) [W.IsElliptic] {N : ℕ} [NeZero N] (hμ : HasRootsOfUnity K S N)
  (A : Type) [CommRing A] [Algebra (ZMod N) A] (α : GKS K S →* Aˣ) (tr : A →ₗ[ZMod N] ZMod N)

/-- The Frobenius form on the twists: `A(1) → (ℤ/N)(1)`. -/
def tateTr : Tate1 A hμ →+ Tate1 (ZMod N) hμ where
  toFun a := show ZMod N from tr (show A from a)
  map_zero' := map_zero tr
  map_add' a b := map_add tr (show A from a) (show A from b)

/-- `tateTr` is `G_{K,S}`-equivariant. Kind: PROVED. -/
theorem tateTr_smul (g : GKS K S) (a : Tate1 A hμ) :
    tateTr hμ A tr (g • a) = g • tateTr hμ A tr a := by
  apply (CharMod.equiv (ZMod N) (cycA (ZMod N) hμ)).injective
  rw [CharMod.smul_def]
  change tr (CharMod.equiv A (cycA A hμ) (g • a)) = _
  rw [CharMod.smul_def]
  change tr (algebraMap (ZMod N) A ((cycS hμ g : (ZMod N)ˣ) : ZMod N) * _) =
    algebraMap (ZMod N) (ZMod N) ((cycS hμ g : (ZMod N)ˣ) : ZMod N) * tr (show A from a)
  rw [← Algebra.smul_def, map_smul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

/-- **The Weil pairing into `(ℤ/N)(1)`** through the Frobenius form. -/
def weilTr : CoefMod A α (TorsS K S W N) →+ CoefMod A (charInv α) (TorsS K S W N) →+
    Tate1 (ZMod N) hμ :=
  AddMonoidHom.mk' (fun m => (tateTr hμ A tr).comp (weilPairingM W hμ A α m).toAddMonoidHom)
    (fun m m' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
        map_add, LinearMap.add_apply, AddMonoidHom.add_apply])

theorem weilTr_apply (m : CoefMod A α (TorsS K S W N))
    (y : CoefMod A (charInv α) (TorsS K S W N)) :
    weilTr W hμ A α tr m y = tateTr hμ A tr (weilPairingM W hμ A α m y) := rfl

/-- Equivariance: `β(g m, g y) = g β(m, y)`. Kind: PROVED. -/
theorem weilTr_smul (g : GKS K S) (m : CoefMod A α (TorsS K S W N))
    (y : CoefMod A (charInv α) (TorsS K S W N)) :
    weilTr W hμ A α tr (g • m) (g • y) = g • weilTr W hμ A α tr m y := by
  rw [weilTr_apply, weilTr_apply, weilPairingM_smul, tateTr_smul]

/-- `A`-balance: `β(a m, y) = β(m, a y)`. Kind: PROVED. -/
theorem weilTr_balanced (a : A) (m : CoefMod A α (TorsS K S W N))
    (y : CoefMod A (charInv α) (TorsS K S W N)) :
    weilTr W hμ A α tr (a • m) y = weilTr W hμ A α tr m (a • y) := by
  rw [weilTr_apply, weilTr_apply, LinearMap.map_smul₂, LinearMap.map_smul]

/-- `(ℤ/N)(1) ≃+ ℤ/N`. -/
def tateEquiv : Tate1 (ZMod N) hμ ≃+ ZMod N :=
  (CharMod.equiv (ZMod N) (cycA (ZMod N) hμ)).toAddEquiv

/-- The action on `(ℤ/N)(1)` is the cyclotomic character. Kind: PROVED. -/
theorem tateEquiv_smul (g : GKS K S) (a : Tate1 (ZMod N) hμ) :
    tateEquiv hμ (g • a) = ((cycS hμ g : (ZMod N)ˣ) : ZMod N) * tateEquiv hμ a :=
  CharMod.smul_def (ZMod N) (cycA (ZMod N) hμ) g a

/-- The values of the composite pairing in `ℤ/N`. -/
theorem tateEquiv_weilTr (m : CoefMod A α (TorsS K S W N))
    (y : CoefMod A (charInv α) (TorsS K S W N)) :
    tateEquiv hμ (weilTr W hμ A α tr m y) =
      tr (CharMod.equiv A (cycA A hμ) (weilPairingM W hμ A α m y)) := rfl

variable (hnd : ∀ a : A, (∀ b, tr (a * b) = 0) → a = 0)

include hnd in
/-- A value of the Weil pairing on which the Frobenius form vanishes after every `A`-multiple
is zero. Kind: PROVED. -/
theorem weil_eq_zero_of_tr (z : Tate1 A hμ) (hz : ∀ b : A, tr (b * CharMod.equiv A _ z) = 0) :
    z = 0 := by
  apply (CharMod.equiv A (cycA A hμ)).injective
  rw [map_zero]
  exact hnd _ fun b => by rw [mul_comm]; exact hz b

include hnd in
/-- **Perfectness over `ℤ`**, left side. Kind: PROVED. -/
theorem weilTr_perfect (hW : FullTorsion K S W N) [Finite (CoefMod A α (TorsS K S W N))] :
    Function.Bijective (fun m : CoefMod A α (TorsS K S W N) =>
      (tateEquiv hμ).toAddMonoidHom.comp (weilTr W hμ A α tr m)) := by
  let Φ : CoefMod A α (TorsS K S W N) →+ (CoefMod A (charInv α) (TorsS K S W N) →+ ZMod N) :=
    (AddMonoidHom.compHom (tateEquiv hμ).toAddMonoidHom).comp (weilTr W hμ A α tr)
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    have h0 : ∀ y, weilPairingM W hμ A α m y = 0 := fun y =>
      weil_eq_zero_of_tr hμ A tr hnd _ fun b => by
        have e := DFunLike.congr_fun hm (b • y)
        change tr (CharMod.equiv A (cycA A hμ) (weilPairingM W hμ A α m (b • y))) = 0 at e
        rw [LinearMap.map_smul, map_smul, smul_eq_mul] at e
        exact e
    have hW0 : weilPairingM W hμ A α m = weilPairingM W hμ A α 0 := by
      rw [map_zero]
      exact LinearMap.ext h0
    exact (weilPairingM_bijective W hμ A α hW).1 hW0
  have : Finite (CoefMod A (charInv α) (TorsS K S W N)) :=
    inferInstanceAs (Finite (CoefMod A α (TorsS K S W N)))
  have : Finite (CoefMod A (charInv α) (TorsS K S W N) →+ ZMod N) :=
    Finite.of_injective _ DFunLike.coe_injective
  exact hinj.bijective_of_nat_card_le
    (natCard_hom_zmod_le (CoefMod A (charInv α) (TorsS K S W N)) N)

include hnd in
/-- **Perfectness over `ℤ`**, right side. Kind: PROVED. -/
theorem weilTr_flip_perfect (hW : FullTorsion K S W N) [Finite (CoefMod A α (TorsS K S W N))] :
    Function.Bijective (fun y : CoefMod A (charInv α) (TorsS K S W N) =>
      (tateEquiv hμ).toAddMonoidHom.comp ((weilTr W hμ A α tr).flip y)) := by
  let Φ : CoefMod A (charInv α) (TorsS K S W N) →+ (CoefMod A α (TorsS K S W N) →+ ZMod N) :=
    (AddMonoidHom.compHom (tateEquiv hμ).toAddMonoidHom).comp (weilTr W hμ A α tr).flip
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h0 : ∀ m, (weilPairingM W hμ A α).flip y m = 0 := fun m =>
      weil_eq_zero_of_tr hμ A tr hnd _ fun b => by
        have e := DFunLike.congr_fun hy (b • m)
        change tr (CharMod.equiv A (cycA A hμ) (weilPairingM W hμ A α (b • m) y)) = 0 at e
        rw [LinearMap.map_smul₂, map_smul, smul_eq_mul] at e
        exact e
    have hW0 : (weilPairingM W hμ A α).flip y = (weilPairingM W hμ A α).flip 0 := by
      rw [map_zero]
      exact LinearMap.ext h0
    exact (weilPairingM_flip_bijective W hμ A α hW).1 hW0
  have : Finite (CoefMod A α (TorsS K S W N) →+ ZMod N) :=
    Finite.of_injective _ DFunLike.coe_injective
  exact hinj.bijective_of_nat_card_le
    ((natCard_hom_zmod_le (CoefMod A α (TorsS K S W N)) N).trans_eq rfl)

end ZInQ.Contrib.OneProof.Ms7Mx.E6
