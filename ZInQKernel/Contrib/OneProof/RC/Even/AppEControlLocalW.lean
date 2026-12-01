import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlResBridge
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlStep4W

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): step 5, the local comparison and the square (d1)

The étale–Galois lane's local comparison at `2` (`katoRUExt`, the Ext-side restriction to `Spec ℚ₂`;
`etaleGaloisLocCq`, the comparison over `G₂ = Gal(Ω₂/ℚ₂)`) and its square with the global comparison
(`etaleGaloisCq_loc`) give, with the restriction bridge `resExt_bridge` and the decomposition
`etaleGaloisLocPi M = φvS (k16S M) 2` (the hypothesis `hπ`; a theorem in the v2 embedding world):

* `inflTransport` (a definition) with `inflTransport_inflationExt`, `inflTransport_comp_mk₀` (PROVED);
* `locLevel` (a definition): `H¹(U, F_n) → H¹(G₂, E[2ⁿ])` of the six-term local system at `2`, i.e.
  `galoisExtEquiv ∘ inflTransport ∘ etaleGaloisLocCq⁻¹ ∘ katoRUExt`;
* `locLevel_trans` (PROVED): compatibility with the transitions;
* `locLevel_square` (PROVED): **the square (d1) at level `n`**: `locLevel n ∘ etaleGaloisCq = resExt φ₂ ∘
  sixCqExt⁻¹`.

`etaleGaloisLocTwist` (inside `etaleGaloisLocCq`) cancels: `locLevel` uses `etaleGaloisLocCq⁻¹` and the square
`etaleGaloisCq_loc` uses the same `etaleGaloisLocCq`; no other local comparison enters between them.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed
  ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] hasExt_gp2

/-- `Ext` groups of discrete `Gal(Ω₂/ℚ₂)`-modules in universe `0` (the six-term instance, restated for the
spelling `Gal(katoLCOmega2/ℚ₂)`). -/
theorem hasExt_galQ2 : HasExt.{0} (DiscMod Gal(katoLCOmega2/ℚ_[2])) :=
  hasExt_gp2

attribute [local instance] hasExt_galQ2

section Transport

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Transport of the inflated `Ext` along an equality of homomorphisms (a definition). -/
def inflTransport {π₁ π₂ : Gal(Ω/K) →* H} (c₁ : Continuous π₁) (c₂ : Continuous π₂) (hπ : π₁ = π₂)
    (N : DiscreteModCat H) (q : ℕ) :
    Ext (trivialZ Gal(Ω/K)) ((inflation π₁ c₁).obj N) q ≃+
      Ext (trivialZ Gal(Ω/K)) ((inflation π₂ c₂).obj N) q := by
  subst hπ
  exact AddEquiv.refl _

/-- The transport carries inflation to inflation (PROVED). -/
theorem inflTransport_inflationExt {π₁ π₂ : Gal(Ω/K) →* H} (c₁ : Continuous π₁) (c₂ : Continuous π₂)
    (hπ : π₁ = π₂) (N : DiscreteModCat H) (q : ℕ) (e : Ext (trivialZS H) N q) :
    inflTransport c₁ c₂ hπ N q (inflationExt π₁ c₁ N q e) = inflationExt π₂ c₂ N q e := by
  subst hπ
  rfl

omit [IsTopologicalGroup H] in
/-- The transport commutes with the transitions (PROVED). -/
theorem inflTransport_comp_mk₀ {π₁ π₂ : Gal(Ω/K) →* H} (c₁ : Continuous π₁) (c₂ : Continuous π₂)
    (hπ : π₁ = π₂) {N N' : DiscreteModCat H} (f : N ⟶ N') (q : ℕ)
    (y : Ext (trivialZ Gal(Ω/K)) ((inflation π₁ c₁).obj N) q) :
    inflTransport c₁ c₂ hπ N' q (y.comp (Ext.mk₀ ((inflation π₁ c₁).map f)) (add_zero q)) =
      (inflTransport c₁ c₂ hπ N q y).comp (Ext.mk₀ ((inflation π₂ c₂).map f)) (add_zero q) := by
  subst hπ
  rfl

end Transport

section Level

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (invv : ∀ v : placesS (k16S M),
    Ext.{0} (trivialZDisc (GvS (k16S M) v)) ((pullbackDisc (φvS (k16S M) v)).obj (μS (k16S M))) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS (k16S M)))
    ((pullbackDisc (subgroupIncl (HrealS (k16S M)))).obj (μS (k16S M))) 2 →+ Λ₂)
  (hloc : (gsDataS (k16S M) invv invR).FiniteCohLocal) (h2 : 2 ∈ k16S M)
  (hπ : etaleGaloisLocPi M = (φvS (k16S M) (placeTwo _ h2)).toMonoidHom)

/-- The six-term local coefficient at `2`, as a discrete `Gal(Ω₂/ℚ₂)`-module (a definition). -/
abbrev locObjQ2 (n : ℕ) : DiscMod Gal(katoLCOmega2/ℚ_[2]) :=
  (pullbackDisc (φvS (k16S M) (placeTwo _ h2))).obj (towerA (k16S M) E n)

/-- **The local comparison at level `n`** (a definition): `H¹(U, F_n) → H¹(G₂, E[2ⁿ](K_S))` (six-term local
level), `galoisExtEquiv ∘ inflTransport ∘ etaleGaloisLocCq⁻¹ ∘ katoRUExt`. -/
def locLevel (n : ℕ) :
    ((k16SModuleSheaf M).obj (towerCq (k16S M) E n)).H 1 →+
      (sysLoc (k16S M) E invv invR hloc (placeTwo _ h2)).X n :=
  (@galoisExtEquiv ℚ_[2] _ katoLCOmega2 _ _ _ _ hasExt_galQ2
      (locObjQ2 M E h2 n) 1).toAddMonoidHom.comp
    ((inflTransport (etaleGaloisLocPi_continuous M) (φvS (k16S M) (placeTwo _ h2)).continuous hπ
        (towerCq (k16S M) E n) 1).toAddMonoidHom.comp
      ((etaleGaloisLocCqEquiv M (towerCq (k16S M) E n) 1).symm.toAddMonoidHom.comp
        (katoRUExt M 1 ((k16SModuleSheaf M).obj (towerCq (k16S M) E n)))))

/-- **The square (d1) at level `n`** (PROVED): the local comparison of the étale image of a global class is
the six-term restriction of that class: `locLevel n (etaleGaloisCq (sixCqExt x)) = resExt φ₂ x`. -/
theorem locLevel_square (hE : EtaleGaloisExactE M) (n : ℕ)
    (x : Ext.{0} (trivialZDisc (GS (k16S M))) (towerA (k16S M) E n) 1) :
    locLevel M E invv invR hloc h2 hπ n
        (etaleGaloisCq M hE (towerCq (k16S M) E n) 1 (sixCqExt (k16S M) 1 x)) =
      resExt (φvS (k16S M) (placeTwo _ h2)) (towerA (k16S M) E n) 1 x := by
  have hsq := etaleGaloisCq_loc M hE (towerCq (k16S M) E n) 1 (sixCqExt (k16S M) 1 x)
  have hinv : (etaleGaloisLocCqEquiv M (towerCq (k16S M) E n) 1).symm
      (etaleGaloisLocCq M (towerCq (k16S M) E n) 1
        (etaleGaloisResDec M (towerCq (k16S M) E n) 1 (sixCqExt (k16S M) 1 x))) =
      etaleGaloisResDec M (towerCq (k16S M) E n) 1 (sixCqExt (k16S M) 1 x) :=
    (etaleGaloisLocCqEquiv M (towerCq (k16S M) E n) 1).symm_apply_apply _
  have htr := inflTransport_inflationExt (etaleGaloisLocPi_continuous M)
    (φvS (k16S M) (placeTwo _ h2)).continuous hπ (towerCq (k16S M) E n) 1 (sixCqExt (k16S M) 1 x)
  have hb := @resExt_bridge ℚ_[2] katoLCOmega2 _ _ _ _ _ hasExt_galQ2 (GS (k16S M)) _ _ _ _
    (φvS (k16S M) (placeTwo _ h2)) (towerA (k16S M) E n) x
  change (@galoisExtEquiv ℚ_[2] _ katoLCOmega2 _ _ _ _ hasExt_galQ2
      (locObjQ2 M E h2 n) 1)
      (inflTransport (etaleGaloisLocPi_continuous M) (φvS (k16S M) (placeTwo _ h2)).continuous hπ
        (towerCq (k16S M) E n) 1 ((etaleGaloisLocCqEquiv M (towerCq (k16S M) E n) 1).symm
          (katoRUExt M 1 ((k16SModuleSheaf M).obj (towerCq (k16S M) E n))
            (etaleGaloisCq M hE (towerCq (k16S M) E n) 1 (sixCqExt (k16S M) 1 x))))) = _
  rw [hsq, hinv, htr]
  exact (congrArg (@galoisExtEquiv ℚ_[2] _ katoLCOmega2 _ _ _ _ hasExt_galQ2
      (locObjQ2 M E h2 n) 1) hb.symm).trans
    ((@galoisExtEquiv ℚ_[2] _ katoLCOmega2 _ _ _ _ hasExt_galQ2
      (locObjQ2 M E h2 n) 1).apply_symm_apply _)

end Level

section Lim

open ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53

variable (ℓ : ℕ) (h : ℤ) [(ellE ℓ h).IsElliptic] (M : ℕ) [NeZero M]
  (hM : MilneEC2Prop81C (ellE ℓ h) (k16S M)) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = ellE ℓ h) (h2 : 2 ∈ k16S M)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S M → padicValRat p (ellE ℓ h).Δ = 0)
  (hE : EtaleGaloisExactE M)
  (hB : ∀ n, EtaleGaloisCqBij M hE (towerCq (k16S M) (ellE ℓ h) n) 1)
  (invv : ∀ v : placesS (k16S M),
    Ext.{0} (trivialZDisc (GvS (k16S M) v)) ((pullbackDisc (φvS (k16S M) v)).obj (μS (k16S M))) 2 →+ Λ₂)
  (invR : Ext.{0} (trivialZDisc (HrealS (k16S M)))
    ((pullbackDisc (subgroupIncl (HrealS (k16S M)))).obj (μS (k16S M))) 2 →+ Λ₂)
  (h1 : (gsDataS (k16S M) invv invR).FiniteCohGS) (hloc : (gsDataS (k16S M) invv invR).FiniteCohLocal)
  (hπ : etaleGaloisLocPi M = (φvS (k16S M) (placeTwo _ h2)).toMonoidHom)

/-- The global class of an element of the étale limit (a definition): `sixCqLim⁻¹ ∘ etaleGaloisCqLim⁻¹`. -/
abbrev globalOfSheafH
    (w : ↥(sheafHLimGen M (N := towerCq (k16S M) (ellE ℓ h)) (towerUCq (k16S M) (ellE ℓ h)))) :
    ((gsTowerS (k16S M) (ellE ℓ h) invv invR).sysH 1 h1).L :=
  (sixCqLim M (ellE ℓ h) invv invR h1).symm
    ((etaleGaloisCqLim M hE (towerUCq (k16S M) (ellE ℓ h))
      (towerCq_isFiniteTwoPower (k16S M) (ellE ℓ h) hM W hW h2 hgood) hB).symm w)

/-- **The local comparison of an étale class is the six-term restriction of its global class**, levelwise
(PROVED, from `locLevel_square`). -/
theorem locLevel_eq_resv
    (w : ↥(sheafHLimGen M (N := towerCq (k16S M) (ellE ℓ h)) (towerUCq (k16S M) (ellE ℓ h)))) (n : ℕ) :
    locLevel M (ellE ℓ h) invv invR hloc h2 hπ n (w.1 n) =
      ((resv (k16S M) (ellE ℓ h) invv invR hloc h1 (placeTwo _ h2)).lim
        (globalOfSheafH ℓ h M hM W hW h2 hgood hE hB invv invR h1 w)).1 n := by
  set e := (etaleGaloisCqLim M hE (towerUCq (k16S M) (ellE ℓ h))
    (towerCq_isFiniteTwoPower (k16S M) (ellE ℓ h) hM W hW h2 hgood) hB).symm w with he
  have hw : w.1 n = etaleGaloisCq M hE (towerCq (k16S M) (ellE ℓ h) n) 1 (e.1 n) := by
    have := etaleGaloisCqLim_apply M hE (towerUCq (k16S M) (ellE ℓ h))
      (towerCq_isFiniteTwoPower (k16S M) (ellE ℓ h) hM W hW h2 hgood) hB e n
    rw [he, AddEquiv.apply_symm_apply] at this
    exact this
  have hx : sixCqExt (k16S M) 1 ((globalOfSheafH ℓ h M hM W hW h2 hgood hE hB invv invR h1 w).1 n) =
      e.1 n :=
    (sixCqExtLevel M (ellE ℓ h) n).apply_symm_apply (e.1 n)
  rw [hw, ← hx]
  exact locLevel_square M (ellE ℓ h) invv invR hloc h2 hπ hE n _

/-- **The local comparison on the étale limit** (a definition): levelwise `locLevel`; its compatibility with
the transitions is that of the six-term restriction (`locLevel_eq_resv`). -/
def locLim :
    ↥(sheafHLimGen M (N := towerCq (k16S M) (ellE ℓ h)) (towerUCq (k16S M) (ellE ℓ h))) →+
      (sysLoc (k16S M) (ellE ℓ h) invv invR hloc (placeTwo _ h2)).L where
  toFun w := ⟨fun n => locLevel M (ellE ℓ h) invv invR hloc h2 hπ n (w.1 n), fun n =>
    (congrArg ((sysLoc (k16S M) (ellE ℓ h) invv invR hloc (placeTwo _ h2)).t n)
      (locLevel_eq_resv ℓ h M hM W hW h2 hgood hE hB invv invR h1 hloc hπ w (n + 1))).trans
      ((((resv (k16S M) (ellE ℓ h) invv invR hloc h1 (placeTwo _ h2)).lim
        (globalOfSheafH ℓ h M hM W hW h2 hgood hE hB invv invR h1 w)).2 n).trans
        (locLevel_eq_resv ℓ h M hM W hW h2 hgood hE hB invv invR h1 hloc hπ w n).symm)⟩
  map_zero' := Subtype.ext (funext fun n => map_zero (locLevel M (ellE ℓ h) invv invR hloc h2 hπ n))
  map_add' w w' := Subtype.ext (funext fun n =>
    map_add (locLevel M (ellE ℓ h) invv invR hloc h2 hπ n) (w.1 n) (w'.1 n))

end Lim

end ZInQ.Manuscript.RC.Even.ExpStar
