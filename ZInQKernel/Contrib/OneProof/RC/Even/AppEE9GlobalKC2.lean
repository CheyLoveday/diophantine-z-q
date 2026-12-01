import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalEngine
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9DescWrap
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9DescSpec
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalKC2Route
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalX3
import ZInQKernel.Contrib.OneProof.K16KatoE1EllFinal

/-!
# ELLIOT E9, file 5: the KC2 comparison, cone route = chain route at `x` (PROVED)

Part A (`AppEE9GlobalKC2Route`) unfolded the cone route: `katoConeRouteOur y` is, levelwise,
`H¹(Y, j_* aug_k)(katoKOE (y_{k,k}))` with the `Δ`-augmentation
`aug_k = deltaCModProj (katoGBQ k) (deltaCPi k)`. Part B (this file) identifies it with the shared
chain's `x`-specialization, through the six-term lane's engine `e9Cmp` and lane (e)'s descents
`e9DescFam` / `e9DescX`:

* `e9AugDescHom`: lane (a)'s specialization square (`e9DescSpec_square`) as an `E9DescHom` over the
  specialized `Δ`-augmentation `e9AugSpec`;
* `e9ChainLev k w`: the chain at level `k` on Kato's family class `w` at `(k+1, k+1)`, i.e.
  `katoKOE`, `f₁`, the engine at `e9DescFam`, then `Ext.mk₀ (e9CoeffMap ≫ towSpecMap)`;
* **`e9ConeLev_eq_chainLev`**: the engine at `e9DescX` sends the cone route of the
  `ε_x`-specialization of `w` to `e9ChainLev k w` (from `e9Cmp_natural`, `katoKOPsiIso_naturality`
  and the naturality of `f₁ = k16FNat`);
* **`e9ConeRoute_level`**: the same, read on `katoConeRouteOur y`'s level-`(k+1)` entry in the
  glue's coordinates (`katoGLSheafIso⁻¹`);
* **`e9ChainX_eq_coneRoute`**: `e9Eps1 (chain) = katoGLLimHf1⁻¹ (limF₁ (katoConeRouteOur y))` at
  the Iwasawa level, for file 3's `ε₁` with the engine's level maps `e9ConeXPhi`; `_of` at a
  character `χ = χ₀ · (sgnChar x ∘ ψ)` given by an equation;
* **`e9ChainX_eq_coneRoute_atPrime`**: at `(x, 𝔭)`, `e9EpsAtPrime1 (1 ⊗ a) =
  C.f₁ ((katoELConeMj …).symm (1 ⊗ y))`, by part A's `katoELConeMj_f₁_symm_tmul_glue`.

The transition and action hypotheses of file 3 (`hφt`, `hφa`) are those of the six-term lane's
instantiation; the action hypothesis is stated through `E9HφaProp` (a general tower), so that its
instances are the tower's own.
-/

noncomputable section

open CategoryTheory
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.KatoDeltaComponent ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.MilneII29Printed
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.KatoGaloisCoinduction
  ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Manuscript.RC.Even.AppE

section Literal

variable {M nb : ℕ} [NeZero M] {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ}
  [E.IsElliptic] {χ₀ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2)}
  (x : Fin nb → ZMod 2) (hc : KatoContinuous (famTate nb E) (famRep χ₀ ψ))
  (hχo : IsOpen ((χ₀ * (sgnChar x).comp ψ).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (F : E9FamLink D E χ₀ ψ) (L : E9XLink D E (χ₀ * (sgnChar x).comp ψ) x)
  (hLF : ∀ k t, e9XPt L k (F.φT k t) =
    katoRTLevelEquiv E _ hχo (k + 1) (Submodule.Quotient.mk t))

/-- **The specialization square as a morphism of descents** over `e9AugSpec`. -/
def e9AugDescHom (k : ℕ) :
    E9DescHom (e9DescFam F hc (k + 1) k) (e9DescX L hχo k) (e9AugSpec χ₀ ψ x hc hχo k) where
  fN := e9CoeffMap F k ≫ towSpecMap D x k
  comm := e9DescSpec_square x hc hχo F L hLF k

variable {q : ℕ} (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M _ N q)

/-- `f₁ : H^q(Y, j_* ·) → H^q(U, ·)` on a coefficient sheaf. -/
abbrev e9F1 (G : EtaleAb (katoTowU M)) :
    (katoK16HqY ℚ M q).obj G ⟶ (katoK16HqU ℚ M q).obj G :=
  (k16FNat (katoFullOpen ℚ M) (q : ℤ)).app G

omit [NeZero M] in
theorem e9F1_natural {G G' : EtaleAb (katoTowU M)} (g : G ⟶ G') (z : (katoK16HqY ℚ M q).obj G) :
    (e9F1 G').hom (((katoK16HqY ℚ M q).map g).hom z) =
      ((katoK16HqU ℚ M q).map g).hom ((e9F1 G).hom z) :=
  congrArg (fun φ => φ.hom z) ((k16FNat (katoFullOpen ℚ M) (q : ℤ)).naturality g)

theorem e9HqU_map_comp
    {X Y Z : ZInQ.Contrib.EtaleFieldGalois.DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (a : X ⟶ Y)
    (b : Y ⟶ Z) (u : (katoK16HqU ℚ M q).obj ((katoKOSheaf M).obj X)) :
    ((katoK16HqU ℚ M q).map ((katoKOSheaf M).map b)).hom
        (((katoK16HqU ℚ M q).map ((katoKOSheaf M).map a)).hom u) =
      ((katoK16HqU ℚ M q).map ((katoKOSheaf M).map (a ≫ b))).hom u := by
  rw [Functor.map_comp, Functor.map_comp]
  rfl

/-- **The chain at `x`, level `k`**: Kato's level class `w` (coefficients `famTate/2^{k+1}`, field
level `k+1`), through `katoKOE`, `f₁`, the engine at lane (e)'s family descent, and `Ext.mk₀` of the
specialized coefficient map. -/
def e9ChainLev (k : ℕ)
    (w : katoKOLevel M q (fun m => katoNATA (famTate nb E) (famRep χ₀ ψ) hc m) (k + 1) (k + 1)) :
    Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) q :=
  (e9Cmp hB (e9DescFam F hc (k + 1) k) ((e9F1 _).hom
    (katoKOE M q (fun m => katoNATA (famTate nb E) (famRep χ₀ ψ) hc m) (k + 1) (k + 1) w))).comp
    (Abelian.Ext.mk₀ (e9CoeffMap F k ≫ towSpecMap D x k)) (add_zero q)

/-- **The cone route at `x`, level `k`**: the `ε_x`-specialization of `w` on Kato's level, then
`katoKOE`, `f₁`, and the cone route's `Δ`-augmentation read in the glue's coordinates. -/
def e9ConeLev (k : ℕ)
    (w : katoKOLevel M q (fun m => katoNATA (famTate nb E) (famRep χ₀ ψ) hc m) (k + 1) (k + 1)) :
    (katoK16HqU ℚ M q).obj ((katoKOSheaf M).obj
      ((concS E (χ₀ * (sgnChar x).comp ψ) hχo).mod (k + 1))) :=
  ((katoK16HqU ℚ M q).map ((katoKOSheaf M).map
    ((deltaCModProj (katoGBQ (k + 1)) (deltaCPi (k + 1)) (katoGBQ_continuous (k + 1))).app
      (concA E (χ₀ * (sgnChar x).comp ψ) hχo (k + 1)) ≫
    (katoGLLevelIso (k + 1) (concA E (χ₀ * (sgnChar x).comp ψ) hχo (k + 1))
      (katoGL_concA_tors E _ hχo (k + 1))).inv))).hom
    ((e9F1 _).hom (katoKOE M q (concA E (χ₀ * (sgnChar x).comp ψ) hχo) (k + 1) (k + 1)
      ((katoKOKatoMap M q (k + 1) ((katoKOSheaf M).map
        (e9FamSpecA χ₀ ψ x hc hχo (k + 1)))).hom w)))

include hLF in
/-- **Cone route = chain route at `x`, levelwise** (PROVED). -/
theorem e9ConeLev_eq_chainLev (k : ℕ)
    (w : katoKOLevel M q (fun m => katoNATA (famTate nb E) (famRep χ₀ ψ) hc m) (k + 1) (k + 1)) :
    e9Cmp hB (e9DescX L hχo k) (e9ConeLev x hc hχo k w) = e9ChainLev x hc F hB k w := by
  have hE : katoKOE M q (concA E (χ₀ * (sgnChar x).comp ψ) hχo) (k + 1) (k + 1)
      ((katoKOKatoMap M q (k + 1) ((katoKOSheaf M).map
        (e9FamSpecA χ₀ ψ x hc hχo (k + 1)))).hom w) =
      ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensor (katoGBQ (k + 1)) (katoGBQ_continuous (k + 1))).map
          (e9FamSpecA χ₀ ψ x hc hχo (k + 1))))).hom
        (katoKOE M q (fun m => katoNATA (famTate nb E) (famRep χ₀ ψ) hc m) (k + 1) (k + 1) w) := by
    have h := katoKOPsiIso_naturality M q (k + 1) (e9FamSpecA χ₀ ψ x hc hχo (k + 1))
    exact congrArg (fun φ => φ.hom w) h
  have h2 := e9Cmp_natural hB (e9AugDescHom x hc hχo F L hLF k) ((e9F1 _).hom
    (katoKOE M q (fun m => katoNATA (famTate nb E) (famRep χ₀ ψ) hc m) (k + 1) (k + 1) w))
  refine Eq.trans ?_ h2
  congr 1
  change ((katoK16HqU ℚ M q).map ((katoKOSheaf M).map
    ((deltaCModProj (katoGBQ (k + 1)) (deltaCPi (k + 1)) (katoGBQ_continuous (k + 1))).app
      (concA E (χ₀ * (sgnChar x).comp ψ) hχo (k + 1)) ≫
    (katoGLLevelIso (k + 1) (concA E (χ₀ * (sgnChar x).comp ψ) hχo (k + 1))
      (katoGL_concA_tors E _ hχo (k + 1))).inv))).hom
    ((e9F1 _).hom (katoKOE M q (concA E (χ₀ * (sgnChar x).comp ψ) hχo) (k + 1) (k + 1)
      ((katoKOKatoMap M q (k + 1) ((katoKOSheaf M).map
        (e9FamSpecA χ₀ ψ x hc hχo (k + 1)))).hom w))) = _
  rw [hE, e9F1_natural]
  exact e9HqU_map_comp _ _ _

variable (hB1 : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M _ N 1)

include hLF in
/-- **The cone route's level `k+1` entry, read in the glue's coordinates, against the chain**
(PROVED): if `y`'s Kato entry at `(k+1, k+1)` is the `ε_x`-specialization of `w`, then the engine at
lane (e)'s descent `e9DescX` sends `katoGLSheafIso⁻¹ (f₁ (katoConeRouteOur y)_{k+1})` to the chain's
level-`k` class `e9ChainLev k w`. -/
theorem e9ConeRoute_level (k : ℕ) (y : katoNAH M E (χ₀ * (sgnChar x).comp ψ) hχo 1)
    (w : katoKOLevel M 1 (fun m => katoNATA (famTate nb E) (famRep χ₀ ψ) hc m) (k + 1) (k + 1))
    (hy : ((katoNAHModAddEquiv M 1 (concτA E _ hχo) (katoGL_concA_tors E _ hχo)).symm y).1
        (k + 1) (k + 1) =
      (katoKOKatoMap M 1 (k + 1) ((katoKOSheaf M).map (e9FamSpecA χ₀ ψ x hc hχo (k + 1)))).hom w) :
    e9Cmp hB1 (e9DescX L hχo k)
        (((katoK16HqU ℚ M 1).map (katoGLSheafIso M E _ hχo (k + 1)).inv).hom
          ((e9F1 _).hom ((katoConeRouteOur M E _ hχo y).1 (k + 1)))) =
      e9ChainLev x hc F hB1 k w := by
  rw [← e9ConeLev_eq_chainLev x hc hχo F L hLF hB1 k w]
  congr 1
  rw [katoConeRouteOur_apply_katoKOE, hy]
  refine (congrArg (fun u => ((katoK16HqU ℚ M 1).map (katoGLSheafIso M E _ hχo (k + 1)).inv).hom u)
    (e9F1_natural _ _)).trans ((e9HqU_map_comp _ _ _).trans ?_)
  have hI : (katoGLInflIso ((concS E (χ₀ * (sgnChar x).comp ψ) hχo).mod (k + 1)) ≪≫
      katoGLLevelIso (k + 1) (concA E (χ₀ * (sgnChar x).comp ψ) hχo (k + 1))
        (katoGL_concA_tors E _ hχo (k + 1))).inv =
      (katoGLLevelIso (k + 1) (concA E (χ₀ * (sgnChar x).comp ψ) hχo (k + 1))
        (katoGL_concA_tors E _ hχo (k + 1))).inv := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    rfl
  exact congrArg (fun g => ((katoK16HqU ℚ M 1).map ((katoKOSheaf M).map
    (((deltaCModProj (katoGBQ (k + 1)) (deltaCPi (k + 1)) (katoGBQ_continuous (k + 1))).app
      (concA E (χ₀ * (sgnChar x).comp ψ) hχo (k + 1))) ≫ g))).hom
    ((e9F1 _).hom (katoKOE M 1 (concA E (χ₀ * (sgnChar x).comp ψ) hχo) (k + 1) (k + 1)
      ((katoKOKatoMap M 1 (k + 1) ((katoKOSheaf M).map
        (e9FamSpecA χ₀ ψ x hc hχo (k + 1)))).hom w)))) hI

section Iwasawa

variable (tA : ∀ k, Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x (k + 1)) 1 →+
    Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) 1)
  (actA : ∀ k, cycLevel (k + 1) →+*
    AddMonoid.End (Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) 1))
  (hAct : ∀ k (r : cycLevel (k + 2)) (a : Abelian.Ext (trivialZS (GS (k16S M)))
    (towMxDisc D x (k + 1)) 1), tA k (actA (k + 1) r a) = actA k (cycTransition (k + 1) r) (tA k a))

/-- The engine's level map at lane (e)'s descent `e9DescX`, into the glue tower's `Hf1`. -/
def e9ConeXPhi (k : ℕ) : Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) 1 ≃+
    ((katoGLGlueTower M E (χ₀ * (sgnChar x).comp ψ) hχo).E (k + 1)).Hf1 :=
  (e9Cmp hB1 (e9DescX L hχo k)).symm

omit [NeZero M] in
/-- File 3's action hypothesis for level maps `φ k : A k ≃+ (T.E (k+1)).Hf1` (stated for a general
tower, so that the instances are the tower's own). -/
abbrev E9HφaProp.{u} (T : K16Tower cycIwasawaRing) {A : ℕ → Type u} [∀ k, AddCommGroup (A k)]
    (actA : ∀ k, cycLevel (k + 1) →+* AddMonoid.End (A k))
    (φ : ∀ k, A k ≃+ (T.E (k + 1)).Hf1) : Prop :=
  ∀ k (l : cycIwasawaRing) (a : A k),
    φ k (actA k (seqRingLimProj cycTransition (k + 1) l) a) = l • φ k a

variable (hφt : ∀ k (a : Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x (k + 1)) 1),
    e9ConeXPhi x hχo L hB1 k (tA k a) =
      (katoGLGlueTower M E _ hχo).pHf1 (k + 1) (e9ConeXPhi x hχo L hB1 (k + 1) a))
  (hφa : E9HφaProp (katoGLGlueTower M E (χ₀ * (sgnChar x).comp ψ) hχo)
    (A := fun k => Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) 1) actA
    (e9ConeXPhi x hχo L hB1))

omit [NeZero M] in
/-- Two elements of a K16 tower's `limHf1` agreeing at all levels `≥ 1` agree. -/
theorem e9LimHf1_ext (T : K16Tower cycIwasawaRing) (u v : T.limHf1)
    (h : ∀ k, u.1 (k + 1) = v.1 (k + 1)) : u = v := by
  apply Subtype.ext
  funext n
  cases n with
  | succ k => exact h k
  | zero =>
    rw [← (mem_seqLim _).mp u.2 0, ← (mem_seqLim _).mp v.2 0]
    exact congrArg (T.pHf1 0) (h 0)

include hLF in
/-- **KC2 comparison: cone route = chain route at `x`** (PROVED), at the Iwasawa level. Let `a` be a
compatible sequence of chain classes, `a_k = e9ChainLev k (w k)` for Kato's family classes `w k` at
level `(k+1, k+1)`. Let `y` be Kato's `𝐇¹` class at `χ = χ₀ · (sgnChar x ∘ ψ)` whose `(k+1, k+1)`
entries are the `ε_x`-specializations of `w k`. Then `ε₁` (file 3, with the engine's level maps)
sends `a` to the cone route of `y` after `f₁`, read in the glue's tower: `katoGLLimHf1⁻¹`, as in
`katoELConeMj_f₁_symm_tmul_glue`. -/
theorem e9ChainX_eq_coneRoute (a : e9LimMod tA actA hAct)
    (w : ∀ k, katoKOLevel M 1 (fun m => katoNATA (famTate nb E) (famRep χ₀ ψ) hc m) (k + 1) (k + 1))
    (ha : ∀ k, a.1 k = e9ChainLev x hc F hB1 k (w k))
    (y : katoNAH M E (χ₀ * (sgnChar x).comp ψ) hχo 1)
    (hy : ∀ k, ((katoNAHModAddEquiv M 1 (concτA E _ hχo) (katoGL_concA_tors E _ hχo)).symm y).1
        (k + 1) (k + 1) =
      (katoKOKatoMap M 1 (k + 1) ((katoKOSheaf M).map
        (e9FamSpecA χ₀ ψ x hc hχo (k + 1)))).hom (w k)) :
    @Eq (katoGLGlueTower M E (χ₀ * (sgnChar x).comp ψ) hχo).limHf1
      (e9Eps1 (A := fun k => Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) 1) tA actA
        hAct (katoGLGlueTower M E _ hχo) (e9ConeXPhi x hχo L hB1) hφt hφa a)
      ((katoGLLimHf1 M E _ hχo).symm
        ((katoGLOurTower M E _ hχo).limF₁ (katoConeRouteOur M E _ hχo y))) := by
  have hs : ∀ k, (e9Eps1 (A := fun k => Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) 1)
      tA actA hAct (katoGLGlueTower M E _ hχo) (e9ConeXPhi x hχo L hB1)
      hφt hφa a).1 (k + 1) = ((katoGLLimHf1 M E _ hχo).symm
        ((katoGLOurTower M E _ hχo).limF₁ (katoConeRouteOur M E _ hχo y))).1 (k + 1) := by
    intro k
    change (e9Cmp hB1 (e9DescX L hχo k)).symm (a.1 k) =
      ((katoK16HqU ℚ M 1).map (katoGLSheafIso M E _ hχo (k + 1)).inv).hom
        ((e9F1 _).hom ((katoConeRouteOur M E _ hχo y).1 (k + 1)))
    rw [ha]
    exact (AddEquiv.symm_apply_eq (e9Cmp hB1 (e9DescX L hχo k))).mpr
      (e9ConeRoute_level x hc hχo F L hLF hB1 k y (w k) (hy k)).symm
  exact e9LimHf1_ext _ _ _ hs

end Iwasawa

end Literal

section General

/-! ### A general character `χ = χ₀ · (sgnChar x ∘ ψ)` (an equation, for the `A_𝔭` form) -/

variable {M nb : ℕ} [NeZero M] {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ}
  [E.IsElliptic] {χ₀ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2)}
  (x : Fin nb → ZMod 2) (hc : KatoContinuous (famTate nb E) (famRep χ₀ ψ))
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ} (heq : χ = χ₀ * (sgnChar x).comp ψ)
  (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- `e9FamSpecA` at a character `χ` equal to `χ₀ · (sgnChar x ∘ ψ)`. -/
def e9FamSpecAOf (m : ℕ) : katoNATA (famTate nb E) (famRep χ₀ ψ) hc m ⟶ concA E χ hχ m :=
  katoNATAHom hc (katoRTTwistRep_cont _ hχ)
    (heq ▸ famSpec_equivariant (E' := E) (sgnChar x) χ₀ ψ) m ≫
    (katoNATowerIso E _ hχ (ellTate E Qb) (katoRTTwistRep E _) (katoRTLevelEquiv E _ hχ)
      (katoRTLevelEquiv_equivariant E _ hχ) (katoRTTwistRep_cont _ hχ) m).hom

variable (F : E9FamLink D E χ₀ ψ) (L : E9XLink D E χ x)
  (hLF : ∀ k t, e9XPt L k (F.φT k t) = katoRTLevelEquiv E _ hχ (k + 1) (Submodule.Quotient.mk t))
  (hB1 : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M _ N 1)
  (tA : ∀ k, Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x (k + 1)) 1 →+
    Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) 1)
  (actA : ∀ k, cycLevel (k + 1) →+*
    AddMonoid.End (Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) 1))
  (hAct : ∀ k (r : cycLevel (k + 2)) (a : Abelian.Ext (trivialZS (GS (k16S M)))
    (towMxDisc D x (k + 1)) 1), tA k (actA (k + 1) r a) = actA k (cycTransition (k + 1) r) (tA k a))

/-- The engine's level map at `e9DescX`, at a general `χ`. -/
def e9ConeXPhiOf (k : ℕ) : Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) 1 ≃+
    ((katoGLGlueTower M E χ hχ).E (k + 1)).Hf1 :=
  (e9Cmp hB1 (e9DescX L hχ k)).symm

variable (hφt : ∀ k (a : Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x (k + 1)) 1),
    e9ConeXPhiOf x hχ L hB1 k (tA k a) =
      (katoGLGlueTower M E χ hχ).pHf1 (k + 1) (e9ConeXPhiOf x hχ L hB1 (k + 1) a))
  (hφa : E9HφaProp (katoGLGlueTower M E χ hχ)
    (A := fun k => Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) 1) actA
    (e9ConeXPhiOf x hχ L hB1))

include heq hLF in
/-- **`e9ChainX_eq_coneRoute` at a general `χ = χ₀ · (sgnChar x ∘ ψ)`** (PROVED). -/
theorem e9ChainX_eq_coneRoute_of (a : e9LimMod tA actA hAct)
    (w : ∀ k, katoKOLevel M 1 (fun m => katoNATA (famTate nb E) (famRep χ₀ ψ) hc m) (k + 1) (k + 1))
    (ha : ∀ k, a.1 k = e9ChainLev x hc F hB1 k (w k))
    (y : katoNAH M E χ hχ 1)
    (hy : ∀ k, ((katoNAHModAddEquiv M 1 (concτA E χ hχ) (katoGL_concA_tors E χ hχ)).symm y).1
        (k + 1) (k + 1) =
      (katoKOKatoMap M 1 (k + 1) ((katoKOSheaf M).map
        (e9FamSpecAOf x hc heq hχ (k + 1)))).hom (w k)) :
    @Eq (katoGLGlueTower M E χ hχ).limHf1
      (e9Eps1 (A := fun k => Abelian.Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) 1) tA actA
        hAct (katoGLGlueTower M E χ hχ) (e9ConeXPhiOf x hχ L hB1) hφt hφa a)
      ((katoGLLimHf1 M E χ hχ).symm
        ((katoGLOurTower M E χ hχ).limF₁ (katoConeRouteOur M E χ hχ y))) := by
  subst heq
  exact e9ChainX_eq_coneRoute x hc hχ F L hLF hB1 tA actA hAct hφt hφa a w ha y hy

end General

section AtPrime

/-! ### The `A_𝔭` form, at `E_ℓ` and `χ_x` -/

attribute [local instance] katoK16Ell_isElliptic katoNAAlgOfCyc katoNAAlgLamOfCyc

open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16Finiteness

variable {N₀ : ℕ} (ℓ : ℕ) [NeZero ℓ] (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
  (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
  {D : PosTowerData (k16S (ellFamilyM ℓ fam)) fam.b}
  {χ₀ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin fam.b → ZMod 2)}
  (hc : KatoContinuous (famTate fam.b (Ecurve ℓ)) (famRep χ₀ ψ))
  (heq : familyChar Qb fam x = χ₀ * (sgnChar x).comp ψ)
  (F : E9FamLink D (Ecurve ℓ) χ₀ ψ) (L : E9XLink D (Ecurve ℓ) (familyChar Qb fam x) x)

include heq in
/-- **KC2 comparison at `(x, 𝔭)`** (PROVED): `ε₁` at `𝔭` (file 3's `e9EpsAtPrime1`, with the
engine's level maps) sends `1 ⊗ a` (the chain classes of the family class) to
`C.f₁ (e⁻¹(1 ⊗ y))`, where `y` is Kato's class whose `(k+1, k+1)` entries are the
`ε_x`-specializations of the family class and `e = katoELConeMj`. -/
theorem e9ChainX_eq_coneRoute_atPrime
    (hLF : ∀ k t, e9XPt L k (F.φT k t) = katoRTLevelEquiv (Ecurve ℓ) _
      (isOpen_ker_familyChar Qb fam x) (k + 1) (Submodule.Quotient.mk t))
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero (NeZero.ne ℓ) fam⟩
      EtaleGaloisCqBij (ellFamilyM ℓ fam) _ N 1)
    (tA : ∀ k, Abelian.Ext (trivialZS (GS (k16S (ellFamilyM ℓ fam)))) (towMxDisc D x (k + 1)) 1 →+
      Abelian.Ext (trivialZS (GS (k16S (ellFamilyM ℓ fam)))) (towMxDisc D x k) 1)
    (actA : ∀ k, cycLevel (k + 1) →+*
      AddMonoid.End (Abelian.Ext (trivialZS (GS (k16S (ellFamilyM ℓ fam)))) (towMxDisc D x k) 1))
    (hAct : ∀ k (r : cycLevel (k + 2)) (a : Abelian.Ext (trivialZS (GS (k16S (ellFamilyM ℓ fam))))
      (towMxDisc D x (k + 1)) 1),
      tA k (actA (k + 1) r a) = actA k (cycTransition (k + 1) r) (tA k a))
    (hφt : ∀ k (a : Abelian.Ext (trivialZS (GS (k16S (ellFamilyM ℓ fam))))
        (towMxDisc D x (k + 1)) 1),
      haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero (NeZero.ne ℓ) fam⟩
      e9ConeXPhiOf x (isOpen_ker_familyChar Qb fam x) L hB1 k (tA k a) =
        (katoGLGlueTower (ellFamilyM ℓ fam) (Ecurve ℓ) _ (isOpen_ker_familyChar Qb fam x)).pHf1
          (k + 1) (e9ConeXPhiOf x (isOpen_ker_familyChar Qb fam x) L hB1 (k + 1) a))
    (hφa : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero (NeZero.ne ℓ) fam⟩
      E9HφaProp (katoGLGlueTower (ellFamilyM ℓ fam) (Ecurve ℓ) _ (isOpen_ker_familyChar Qb fam x))
        (A := fun k => Abelian.Ext (trivialZS (GS (k16S (ellFamilyM ℓ fam)))) (towMxDisc D x k) 1)
        actA (e9ConeXPhiOf x (isOpen_ker_familyChar Qb fam x) L hB1))
    (a : e9LimMod tA actA hAct)
    (w : ∀ k, haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero (NeZero.ne ℓ) fam⟩
      katoKOLevel (ellFamilyM ℓ fam) 1
        (fun m => katoNATA (famTate fam.b (Ecurve ℓ)) (famRep χ₀ ψ) hc m) (k + 1) (k + 1))
    (ha : ∀ k, haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero (NeZero.ne ℓ) fam⟩
      a.1 k = e9ChainLev x hc F hB1 k (w k))
    (y : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero (NeZero.ne ℓ) fam⟩
      katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
        (isOpen_ker_familyChar Qb fam x) 1)
    (hy : ∀ k, haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero (NeZero.ne ℓ) fam⟩
      ((katoNAHModAddEquiv (ellFamilyM ℓ fam) 1 (concτA (Ecurve ℓ) _
        (isOpen_ker_familyChar Qb fam x)) (katoGL_concA_tors (Ecurve ℓ) _
          (isOpen_ker_familyChar Qb fam x))).symm y).1 (k + 1) (k + 1) =
      (katoKOKatoMap (ellFamilyM ℓ fam) 1 (k + 1) ((katoKOSheaf (ellFamilyM ℓ fam)).map
        (e9FamSpecAOf x hc heq (isOpen_ker_familyChar Qb fam x) (k + 1)))).hom (w k)) :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero (NeZero.ne ℓ) fam⟩
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    e9EpsAtPrime1 (A := fun k => Abelian.Ext (trivialZS (GS (k16S (ellFamilyM ℓ fam))))
        (towMxDisc D x k) 1) tA actA hAct ℓ (NeZero.ne ℓ) fam x 𝔭
        (e9ConeXPhiOf x (isOpen_ker_familyChar Qb fam x) L hB1) hφt hφa (1 ⊗ₜ a) =
      (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).f₁
        ((katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭).symm (1 ⊗ₜ y)) := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero (NeZero.ne ℓ) fam⟩
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  rw [e9EpsAtPrime1_tmul, katoELConeMj_f₁_symm_tmul_glue]
  exact congrArg (fun v => (1 : Localization.AtPrime 𝔭) ⊗ₜ[cycIwasawaRing] v)
    (e9ChainX_eq_coneRoute_of x hc heq (isOpen_ker_familyChar Qb fam x) F L hLF hB1 tA actA hAct
      hφt hφa a w ha y hy)

end AtPrime

end ZInQ.Manuscript.RC.Even.AppE
