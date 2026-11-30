import ZInQKernel.Contrib.OneProof.GaloisX1Local
import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarCore

/-!
# App E, lane (d): `v₂ exp* z = v_free(z) + i + e₂` on the six-term objects

The six-term lane exposes, for an elliptic curve `E/ℚ` and a finite set `S ∋ 2`:
* `L₂ = lim_n H¹(G_{v₂}, E[2ⁿ](K_S)) ⧸ K₂`, `K₂` the compatible Kummer classes (`H¹_f(ℚ₂, T)`);
* `J₂ ⊆ L₂`, the image of `lim_n H¹(G_S, E[2ⁿ](K_S))`;
* `i = flen (L₂ ⧸ J₂)` (`centralLengthE_i`).

This file proves, natively:
* `qsys_torsion_eq_bot`: the limit of the Kummer quotients `H¹(G_v, A n) ⧸ K_v(n)` at any finite
  place has no `ℤ₂`-torsion. The inclusions `A n → A (n+1)` induce injections on the quotients
  (they are detected in `H¹(G_v, E(ℚ̄_p))`, where the Kummer image is the kernel), and doubling
  followed by inclusion is multiplication by `2`;
* `L₂_torsion_eq_bot`, `L₂_isTorsionFree`: hence `L₂` is torsion-free;
* `sixTerm_valuation_dexp_eq` (**expStar**, tex 7752): for any `ℤ₂`-linear `dexp` on the local
  limit killing `K₂`, with global `H¹` of rank one and `L₂ ⧸ J₂` finite,
  `v₂ dexp(loc₂ z) = v_free(z) + i + e₂` with `i = flen (L₂ ⧸ J₂)` the six-term lane's `i`.
-/

noncomputable section

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT WeierstrassCurve

namespace ZInQ.Manuscript.RC.Even.ExpStar

/-! ## The Kummer quotients have torsion-free limit -/

section Kummer

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic] (v : placesS S)
  (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (GvS S v))
    ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1))

omit [E.IsElliptic] in
/-- The inclusion `E[2ⁿ](Ω) ⊆ E[2ⁿ⁺¹](Ω)` followed by `E[2ⁿ⁺¹](Ω) ⊆ E(Ω)` is `E[2ⁿ](Ω) ⊆ E(Ω)`. -/
theorem torsI_torsIncl {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω]
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (ρ : H →* (Ω ≃ₐ[F] Ω))
    (hρ : ∀ z : Ω, IsOpen (ρ ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[F] Ω) z : Set (Ω ≃ₐ[F] Ω))))
    (n : ℕ) : torsI E ρ hρ n ≫ torsIncl E ρ hρ (n + 1) = torsIncl E ρ hρ n :=
  DiscMod.hom_ext fun _ => rfl

omit [E.IsElliptic] in
/-- `towerI` on `H¹(H, A n)` is compatible with the maps to `H¹(H, E(Ω))` (generic local
setting). -/
theorem kummerIncl_towerI {F Ω : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Algebra F Ω] [IsAlgClosed Ω] {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (ρ : H →* (Ω ≃ₐ[F] Ω))
    (hρ : ∀ z : Ω, IsOpen (ρ ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[F] Ω) z : Set (Ω ≃ₐ[F] Ω))))
    (φ : H →ₜ* GS S) (hφ : ∀ h, φ h = locMapGen F Ω S (ρ h)) [E.IsElliptic]
    [HasExt.{0} (DiscMod H)] (n : ℕ)
    (x : Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj (towerA S E n)) 1) :
    kummerIncl S E ρ hρ φ hφ (n + 1)
        (extMap (trivialZDisc H) 1 ((pullbackDisc φ).map (towerI S E n)) x) =
      kummerIncl S E ρ hρ φ hφ n x := by
  have hsq : (pullbackDisc φ).map (towerI S E n) ≫ torsCompare S E ρ hρ φ hφ (n + 1) ≫
      torsIncl E ρ hρ (n + 1) = torsCompare S E ρ hρ φ hφ n ≫ torsIncl E ρ hρ n := by
    rw [← Category.assoc, torsCompare_towerI, Category.assoc, torsI_torsIncl]
  rw [kummerIncl, kummerIncl, ← extMap_comp, hsq]

/-- `towerI` on `H¹(G_v, A n)` is compatible with the maps to `H¹(G_v, E(ℚ̄_p))`. -/
theorem kummerInclV_towerI (n : ℕ)
    (x : Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (towerA S E n)) 1) :
    kummerInclV S E v (n + 1)
        (extMap (trivialZDisc (GvS S v)) 1 ((pullbackDisc (φvS S v)).map (towerI S E n)) x) =
      kummerInclV S E v n x :=
  kummerIncl_towerI S E (MonoidHom.id (GvS S v)) (isOpen_stab_finite S v) (φvS S v)
    (fun _ => rfl) n x

/-- `towerI` on the Kummer quotients `H¹(G_v, A n) ⧸ K_v(n) → H¹(G_v, A (n+1)) ⧸ K_v(n+1)`. -/
def qsysIota (n : ℕ) : (QSys S E v hfin).X n →+ (QSys S E v hfin).X (n + 1) :=
  QuotientAddGroup.map _ _
    (extMap (trivialZDisc (GvS S v)) 1 ((pullbackDisc (φvS S v)).map (towerI S E n)))
    (fun x hx => kummerImage_towerI S E v n x hx)

theorem inclQ_qsysIota (n : ℕ) (y : (QSys S E v hfin).X n) :
    inclQ S E v hfin (n + 1) (qsysIota S E v hfin n y) = inclQ S E v hfin n y := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact kummerInclV_towerI S E v n x

/-- **`towerI` is injective on the Kummer quotients** (PROVED: both sides embed in
`H¹(G_v, E(ℚ̄_p))` by `inclQ_injective`). -/
theorem qsysIota_injective (n : ℕ) : Function.Injective (qsysIota S E v hfin n) :=
  fun a b h => inclQ_injective S E v hfin n (by
    rw [← inclQ_qsysIota S E v hfin n a, h, inclQ_qsysIota])

/-- **Doubling then inclusion is multiplication by `2`** on the Kummer quotients (PROVED). -/
theorem qsysIota_t (n : ℕ) (y : (QSys S E v hfin).X (n + 1)) :
    qsysIota S E v hfin n ((QSys S E v hfin).t n y) = 2 • y := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (kummerImage S E v (n + 1)) y
  show QuotientAddGroup.mk' (kummerImage S E v (n + 1))
      (extMap (trivialZDisc (GvS S v)) 1 ((pullbackDisc (φvS S v)).map (towerI S E n))
        (extMap (trivialZDisc (GvS S v)) 1 ((pullbackDisc (φvS S v)).map (towerU S E n)) x)) =
      2 • QuotientAddGroup.mk' (kummerImage S E v (n + 1)) x
  rw [← extMap_comp, ← Functor.map_comp, towerU_comp_towerI_add, Functor.map_add,
    CategoryTheory.Functor.map_id, extMap_add, extMap_id, ← two_nsmul, map_nsmul]
  rfl

/-- **The limit of the Kummer quotients at a finite place is torsion-free** (PROVED). -/
theorem qsys_torsion_eq_bot : Submodule.torsion ℤ_[2] (QSys S E v hfin).L = ⊥ :=
  FinSys.torsion_eq_bot_of_two _ (qsysIota S E v hfin) (qsysIota_injective S E v hfin)
    (qsysIota_t S E v hfin)

end Kummer

/-! ## `L₂` is torsion-free -/

section L2

attribute [local instance] gsDataSDecEq

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (invv : ∀ v : placesS S,
    Ext.{0} (trivialZDisc (GvS S v)) ((pullbackDisc (φvS S v)).obj (μS S)) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS S))
    ((pullbackDisc (subgroupIncl (HrealS S))).obj (μS S)) 2 →+ Λ₂)
  (hloc : (gsDataS S invv invR).FiniteCohLocal) (h2 : 2 ∈ S)

/-- **`L₂ = H¹(ℚ₂, T) ⧸ H¹_f(ℚ₂, T)` has no `ℤ₂`-torsion** (PROVED, through `L₂Equiv`). -/
theorem L₂_torsion_eq_bot : Submodule.torsion ℤ_[2] (L₂ S E invv invR hloc h2) = ⊥ := by
  have hQ := qsys_torsion_eq_bot S E (placeTwo S h2)
    (finH1_of_finiteCohLocal S E invv invR hloc (placeTwo S h2))
  set e := L₂Equiv S E invv invR hloc h2
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, hax⟩ := (Submodule.mem_torsion_iff x).mp hx
  have hex : e x ∈ Submodule.torsion ℤ_[2] _ := by
    refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
    rw [Submonoid.smul_def] at hax ⊢
    rw [← map_smul, hax, map_zero]
  rw [hQ, Submodule.mem_bot] at hex
  rw [Submodule.mem_bot]
  exact e.injective (hex.trans (map_zero e).symm)

theorem L₂_isTorsionFree : Module.IsTorsionFree ℤ_[2] (L₂ S E invv invR hloc h2) :=
  Submodule.isTorsionFree_iff_torsion_eq_bot.mpr (L₂_torsion_eq_bot S E invv invR hloc h2)

/-! ## expStar on the six-term objects -/

variable (h1 : (gsDataS S invv invR).FiniteCohGS)

/-- **expStar on the six-term objects** (tex 7638–7660, 7752; PROVED from the abstract
`valuation_dexp_eq`): for `dexp` on `lim_n H¹(G_{v₂}, A n)` killing `K₂ = H¹_f(ℚ₂, T)`, global
`H¹` with cyclic free part, `L₂ ⧸ J₂` finite and `dexp (loc₂ z) ≠ 0`,
`v₂ dexp(loc₂ z) = v_free(z) + i + e₂`, `i = flen (L₂ ⧸ J₂)`, `e₂` the valuation of `dexp` on a
generator of `L₂`. -/
theorem sixTerm_valuation_dexp_eq
    (dexp : (sysLoc S E invv invR hloc (placeTwo S h2)).L →ₗ[ℤ_[2]] ℚ_[2])
    (hK : K₂ S E invv invR hloc h2 ≤ LinearMap.ker dexp)
    (hcyc : ∃ g : ((gsTowerS S E invv invR).sysH 1 h1).L,
      ∀ x : ((gsTowerS S E invv invR).sysH 1 h1).L, ∃ c : ℤ_[2],
        x - c • g ∈ Submodule.torsion ℤ_[2] ((gsTowerS S E invv invR).sysH 1 h1).L)
    [Finite (L₂ S E invv invR hloc h2 ⧸ J₂ S E invv invR hloc h1 h2)]
    (z : ((gsTowerS S E invv invR).sysH 1 h1).L)
    (hz : dexp ((resv S E invv invR hloc h1 (placeTwo S h2)).lim z) ≠ 0) :
    (dexp ((resv S E invv invR hloc h1 (placeTwo S h2)).lim z)).valuation =
      vfreeOf z + (flen (L₂ S E invv invR hloc h2 ⧸ J₂ S E invv invR hloc h1 h2) : ℤ) +
        e2Of (K₂ S E invv invR hloc h2) dexp := by
  have _instTF : Module.IsTorsionFree ℤ_[2] (L₂ S E invv invR hloc h2) :=
    L₂_isTorsionFree S E invv invR hloc h2
  have _instFin : Finite (((sysLoc S E invv invR hloc (placeTwo S h2)).L ⧸
      K₂ S E invv invR hloc h2) ⧸
        imJ (K₂ S E invv invR hloc h2) (resv S E invv invR hloc h1 (placeTwo S h2)).lim) :=
    ‹Finite (L₂ S E invv invR hloc h2 ⧸ J₂ S E invv invR hloc h1 h2)›
  have hcard : Nat.card (((sysLoc S E invv invR hloc (placeTwo S h2)).L ⧸
      K₂ S E invv invR hloc h2) ⧸
        imJ (K₂ S E invv invR hloc h2) (resv S E invv invR hloc h1 (placeTwo S h2)).lim) =
      2 ^ flen (L₂ S E invv invR hloc h2 ⧸ J₂ S E invv invR hloc h1 h2) :=
    card_eq_two_pow_length (flen_spec _)
  exact valuation_dexp_eq (K₂ S E invv invR hloc h2) (resv S E invv invR hloc h1 (placeTwo S h2)).lim
    dexp hK hcyc _ hcard z hz

end L2

end ZInQ.Manuscript.RC.Even.ExpStar
