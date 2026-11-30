import ZInQKernel.Contrib.OneProof.EtaleGaloisCanonicalMap
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisBridgeCompat

/-! # The canonical comparison map and corestriction along the cyclotomic covers

For `U = Spec ℤ[1/(2M)]`, `U_n = Spec 𝓞_{K_n}[1/(2M)]` with `K_n = ℚ(ζ_{2^{n+2}})` and the Galois
cover `π : U_n → U` with group `G_n = Gal(K_n/ℚ)` (`katoTowCoverFull`):

* `k16ResCyc M n : G_S →* G_n` is restriction to `K_n ⊂ K_S` (`katoGTEmb_mem_KS`), with
  `k16ResCyc ∘ resKS = katoGBQ n` (`k16ResCyc_comp`);
* the induced-sheaf isomorphism `F_{N ⊗ ℤ[G_n]} ≅ π_* π^{-1} F_N`, written through its inverse:
  `galoisSheaf` of `galCoindTensorInflationIso`, then the inverse of `k16InducedIso` (an instance of
  `katoGBInducedIso`; these are the components of `katoGBInducedIsoTowerS`); `k16CorTrace` is the
  trace `π_* π^{-1} F_N ⟶ F_N` of the cover and `k16CorSum` the augmentation `N ⊗ ℤ[G_n] ⟶ N`,
  `f ↦ ∑ x, f x`;
* `k16CorIso_trace`: under the induced-sheaf isomorphism the trace is `F` of the augmentation;
* `etaleGaloisCq_cor`: hence the corestriction `H^q(U, π_* π^{-1} F_N) → H^q(U, F_N)` corresponds,
  under the canonical maps, to the augmentation `H^q(G_S, N ⊗ ℤ[G_n]) → H^q(G_S, N)`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.MilneII29Printed
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.KatoGaloisCoinduction

variable (M : ℕ) [NeZero M] (n : ℕ)

omit [NeZero M] in
theorem two_mem_k16S [NeZero M] : 2 ∈ k16S M :=
  Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_mul_right 2 M, mul_ne_zero two_ne_zero (NeZero.ne M)⟩

/-- `K_n = ℚ(ζ_{2^{n+2}})`, embedded in `ℚ̄`, lies in `K_S`. -/
theorem katoGTEmb_mem_KS (x : Kn n) : katoGTEmb n x ∈ KS (k16S M) := by
  have hx := (IsCyclotomicExtension.adjoin_roots (S := {2 ^ (n + 2)}) (A := ℚ) (B := Kn n)) x
  refine (Algebra.adjoin_le (S := (KS (k16S M)).toSubalgebra.comap (katoGTEmb n)) ?_) hx
  rintro b ⟨m, hm, -, hb⟩
  rw [Set.mem_singleton_iff] at hm
  subst hm
  change katoGTEmb n b ∈ KS (k16S M)
  apply rootOfUnity_two_pow_mem_KS (k16S M) (two_mem_k16S M) (n + 2)
  rw [← map_pow, hb, map_one]

/-- Restriction to `K_n` kills the kernel of restriction to `K_S`. -/
theorem ker_resKS_le_ker_katoGBQ : (resKS (k16S M)).ker ≤ (katoGBQ n).ker := by
  intro τ hτ
  rw [MonoidHom.mem_ker] at hτ ⊢
  apply AlgEquiv.ext
  intro x
  apply (algebraMap (Kn n) katoGTOmega).injective
  change algebraMap (Kn n) katoGTOmega ((τ.restrictNormal (Kn n)) x) = algebraMap (Kn n) katoGTOmega x
  rw [AlgEquiv.restrictNormal_commutes]
  have h := coe_resKS_apply (k16S M) τ ⟨katoGTEmb n x, katoGTEmb_mem_KS M n x⟩
  rw [hτ] at h
  exact h.symm

/-- Restriction `G_S →* G_n = Gal(K_n/ℚ)`, through the identification `G_S = Gal(ℚ̄/ℚ)/ker`. -/
def k16ResCyc : GS (k16S M) →* katoTowG n :=
  (QuotientGroup.lift (resKS (k16S M)).ker (katoGBQ n) (ker_resKS_le_ker_katoGBQ M n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective (resKS (k16S M))
      (surjective_resKS (k16S M))).symm.toMonoidHom

theorem k16ResCyc_comp : (k16ResCyc M n).comp (resKS (k16S M)) = katoGBQ n := by
  refine MonoidHom.ext fun τ => ?_
  have h : (QuotientGroup.quotientKerEquivOfSurjective (resKS (k16S M))
      (surjective_resKS (k16S M))).symm (resKS (k16S M) τ) = (τ : _ ⧸ (resKS (k16S M)).ker) :=
    (MulEquiv.symm_apply_eq _).2 rfl
  change QuotientGroup.lift (resKS (k16S M)).ker (katoGBQ n) (ker_resKS_le_ker_katoGBQ M n)
    ((QuotientGroup.quotientKerEquivOfSurjective (resKS (k16S M))
      (surjective_resKS (k16S M))).symm (resKS (k16S M) τ)) = katoGBQ n τ
  rw [h]
  rfl

theorem continuous_k16ResCyc : Continuous (k16ResCyc M n) := by
  have := GS_t2Space (k16S M)
  have hq : Topology.IsQuotientMap (resKS (k16S M)) :=
    (continuous_resKS (k16S M)).isClosedMap.isQuotientMap (continuous_resKS (k16S M))
      (surjective_resKS (k16S M))
  rw [hq.continuous_iff]
  have hc : ⇑(k16ResCyc M n) ∘ ⇑(resKS (k16S M)) = ⇑(katoGBQ n) := by
    rw [← MonoidHom.coe_comp, k16ResCyc_comp]
  rw [hc]
  exact katoGBQ_continuous n

/-- The trace of `U_n → U` at `galoisSheaf N`, for any presentation `q` of restriction to `K_n`. -/
theorem k16_inducedIso_trace (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (q : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* katoTowG n) (hq : Continuous q)
    (hqs : Function.Surjective q) (hker : q.ker = (katoGBPhi n).range)
    [(katoGBPhi n).range.FiniteIndex] (h : q = katoGBQ n) :
    (katoGBInducedIso n M (katoGBPhi_isOpenMap n) q hq hqs hker).hom.app N ≫
        (galoisSheaf (katoGTEtaQ M) katoGTOmega).map ((galCoindSum q hq).app N) =
      (etaleGU_trace (katoTowCoverFull n M)).app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) := by
  subst h
  exact (katoGBCTower_trace n M N).symm

/-- `Gal(ℚ̄/K_n)` has finite index in `Gal(ℚ̄/ℚ)`. -/
theorem katoGBPhi_range_finiteIndex : (katoGBPhi n).range.FiniteIndex :=
  galCoind_range_finiteIndex (katoGBPhi n) (katoGBQ n) (katoGBQ_ker n)

/-- The induced-sheaf isomorphism `π_{n*} π_n^{-1} (galoisSheaf N) ≅ galoisSheaf (N ⊗ ℤ[G_n])` of the
cover `U_n → U`, for the presentation `k16ResCyc ∘ resKS` of restriction to `K_n`. -/
def k16InducedIso :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      galCoindTensor ((k16ResCyc M n).comp (resKS (k16S M)))
          ((continuous_k16ResCyc M n).comp (continuous_resKS (k16S M))) ⋙
        galoisSheaf (katoGTEtaQ M) katoGTOmega :=
  haveI := katoGBPhi_range_finiteIndex n
  katoGBInducedIso n M (katoGBPhi_isOpenMap n) ((k16ResCyc M n).comp (resKS (k16S M)))
    ((continuous_k16ResCyc M n).comp (continuous_resKS (k16S M)))
    (by rw [k16ResCyc_comp]; exact katoGBQ_surjective n)
    (by rw [k16ResCyc_comp]; exact katoGBQ_ker n)

/-- The trace `π_* π^{-1} F_N ⟶ F_N` of the cover `U_n → U`. -/
def k16CorTrace (N : DiscreteModCat (GS (k16S M))) :
    (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
          ((k16SModuleSheaf M).obj N)) ⟶ (k16SModuleSheaf M).obj N :=
  (etaleGU_trace (katoTowCoverFull n M)).app ((k16SModuleSheaf M).obj N)

/-- The augmentation `N ⊗ ℤ[G_n] ⟶ N`, `f ↦ ∑ x, f x`. -/
def k16CorSum (N : DiscreteModCat (GS (k16S M))) :
    (galCoindTensorS (k16ResCyc M n) (continuous_k16ResCyc M n)).obj N ⟶ N :=
  (galCoindSum (k16ResCyc M n) (continuous_k16ResCyc M n)).app N

/-- Inflation carries the augmentation of `N ⊗ ℤ[G_n]` to that of the inflated module. -/
theorem k16CorSum_inflation (N : DiscreteModCat (GS (k16S M))) :
    ((galCoindTensorInflationIso (resKS (k16S M)) (continuous_resKS (k16S M)) (k16ResCyc M n)
        (continuous_k16ResCyc M n)).app N).inv ≫
      (galCoindSum ((k16ResCyc M n).comp (resKS (k16S M)))
        ((continuous_k16ResCyc M n).comp (continuous_resKS (k16S M)))).app ((k16Infl M).obj N) =
      (k16Infl M).map (k16CorSum M n N) := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext f
  rfl

/-- The trace of `U_n → U` at `F_N`, through `k16InducedIso`. -/
theorem k16InducedIso_inv_trace (N : DiscreteModCat (GS (k16S M))) :
    ((k16InducedIso M n).app ((k16Infl M).obj N)).inv ≫ k16CorTrace M n N =
      (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((galCoindSum ((k16ResCyc M n).comp (resKS (k16S M)))
          ((continuous_k16ResCyc M n).comp (continuous_resKS (k16S M)))).app ((k16Infl M).obj N)) := by
  have := katoGBPhi_range_finiteIndex n
  have h := k16_inducedIso_trace M n ((k16Infl M).obj N) ((k16ResCyc M n).comp (resKS (k16S M)))
    ((continuous_k16ResCyc M n).comp (continuous_resKS (k16S M)))
    (by rw [k16ResCyc_comp]; exact katoGBQ_surjective n)
    (by rw [k16ResCyc_comp]; exact katoGBQ_ker n) (k16ResCyc_comp M n)
  exact (Iso.inv_comp_eq _).2 h.symm

/-- The inflation square of the augmentation, after `galoisSheaf`. -/
theorem k16CorIso_aux (N : DiscreteModCat (GS (k16S M))) :
    ((galoisSheaf (katoGTEtaQ M) katoGTOmega).mapIso
      ((galCoindTensorInflationIso (resKS (k16S M)) (continuous_resKS (k16S M)) (k16ResCyc M n)
        (continuous_k16ResCyc M n)).app N)).inv ≫
      (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((galCoindSum ((k16ResCyc M n).comp (resKS (k16S M)))
          ((continuous_k16ResCyc M n).comp (continuous_resKS (k16S M)))).app ((k16Infl M).obj N)) =
      (galoisSheaf (katoGTEtaQ M) katoGTOmega).map ((k16Infl M).map (k16CorSum M n N)) := by
  rw [Functor.mapIso_inv, ← Functor.map_comp, k16CorSum_inflation]

/-- Under the induced-sheaf isomorphism `F_{N ⊗ ℤ[G_n]} ≅ π_* π^{-1} F_N` (its inverse is
`galoisSheaf` of `galCoindTensorInflationIso`, then the inverse of `k16InducedIso`), the trace of
`U_n → U` is `F` of the augmentation. -/
theorem k16CorIso_trace (N : DiscreteModCat (GS (k16S M))) :
    ((galoisSheaf (katoGTEtaQ M) katoGTOmega).mapIso
      ((galCoindTensorInflationIso (resKS (k16S M)) (continuous_resKS (k16S M)) (k16ResCyc M n)
        (continuous_k16ResCyc M n)).app N)).inv ≫ (((k16InducedIso M n).app ((k16Infl M).obj N)).inv ≫ k16CorTrace M n N) =
      (galoisSheaf (katoGTEtaQ M) katoGTOmega).map ((k16Infl M).map (k16CorSum M n N)) :=
  (congrArg _ (k16InducedIso_inv_trace M n N)).trans (k16CorIso_aux M n N)

variable (hE : EtaleGaloisExactE M)

/-- **Compatibility with corestriction.** Along the cyclotomic Galois cover `π : U_n → U`: the
corestriction `H^q(U, π_* π^{-1} F_N) → H^q(U, F_N)` (the trace), after the induced-sheaf
isomorphism `F_{N ⊗ ℤ[G_n]} ≅ π_* π^{-1} F_N`, corresponds under the canonical maps to the
augmentation `H^q(G_S, N ⊗ ℤ[G_n]) → H^q(G_S, N)`. -/
theorem etaleGaloisCq_cor (N : DiscreteModCat (GS (k16S M))) {q : ℕ}
    (e : Ext (trivialZS (GS (k16S M)))
      ((galCoindTensorS (k16ResCyc M n) (continuous_k16ResCyc M n)).obj N) q) :
    Sheaf.H.map (k16CorTrace M n N) q (Sheaf.H.map ((k16InducedIso M n).app ((k16Infl M).obj N)).inv q
        (Sheaf.H.map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).mapIso
      ((galCoindTensorInflationIso (resKS (k16S M)) (continuous_resKS (k16S M)) (k16ResCyc M n)
        (continuous_k16ResCyc M n)).app N)).inv q (etaleGaloisCq M hE _ q e))) =
      etaleGaloisCq M hE N q (e.comp (Ext.mk₀ (k16CorSum M n N)) (add_zero q)) := by
  have h1 := Sheaf.H.map_comp_apply ((galoisSheaf (katoGTEtaQ M) katoGTOmega).mapIso
      ((galCoindTensorInflationIso (resKS (k16S M)) (continuous_resKS (k16S M)) (k16ResCyc M n)
        (continuous_k16ResCyc M n)).app N)).inv
    (((k16InducedIso M n).app ((k16Infl M).obj N)).inv ≫ k16CorTrace M n N) (etaleGaloisCq M hE _ q e)
  have h2 := Sheaf.H.map_comp_apply ((k16InducedIso M n).app ((k16Infl M).obj N)).inv (k16CorTrace M n N)
    (Sheaf.H.map ((galoisSheaf (katoGTEtaQ M) katoGTOmega).mapIso
      ((galCoindTensorInflationIso (resKS (k16S M)) (continuous_resKS (k16S M)) (k16ResCyc M n)
        (continuous_k16ResCyc M n)).app N)).inv q (etaleGaloisCq M hE _ q e))
  exact (h2.symm.trans h1.symm).trans ((congrArg (fun f => Sheaf.H.map f q
    (etaleGaloisCq M hE _ q e)) (k16CorIso_trace M n N)).trans
      (etaleGaloisCq_natural M hE (k16CorSum M n N) e).symm)

end ZInQ.Contrib.EtaleGaloisComparison
