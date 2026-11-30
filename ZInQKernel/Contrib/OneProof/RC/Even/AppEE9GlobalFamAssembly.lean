import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalFam
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9FamRoute

/-!
# ELLIOT E9, file 4 assembly: the family class in `lim_k H¹_cts(G_S, B_k)`

The family-level transport of lane (b)'s family class, assembled from KC4a (Kato's side, `AppEE9FamRoute`) and the
six-term lane's generic transport (`AppEE9GlobalFam`).

* `famDiagA k := galCoindTensor (katoGBQ (k+1)) (famTate / 2^{k+1})` and the transition `famDiagTA k :=
  galCoindTensor (katoGBQ (k+2)) (τ_{k+1}) ≫ katoKOBProj (k+1)`: the diagonal `(k+1, k+1)` of Kato's Shapiro tower
  for the family lattice `famTate nb E'` with `famRep χ ψ` (`katoKOOursLevel … (k+1) (k+1)`, reducibly).
* `famRouteY` (a definition): KC4a's diagonal route `famRouteDiag` as a compatible sequence in `e9YSeq M famDiagTA`
  (compatibility: `katoNATRouteDiag_compat'`).
* `e9FamTransport` (a definition): `e9ExtContSeq ∘ e9TransportSeq ∘ famRouteY`, for descents `D k` of `famDiagA k`
  with transition morphisms `tD k` over `famDiagTA k`, coefficient targets `B k` with transitions `tB k`, and
  coefficient maps `c k : (D k).N ⟶ B k` commuting with the transitions (`hc`). `e9FamTransport_apply` (PROVED): the
  `k`-th term is `e9ExtCont (B k) (e9Transport hB (D k) (c k) ((famRouteDiag … y).1 k))`.
* `e9FamTransport_apply'` (PROVED): the same with the transport unfolded.
* **`e9KC4a`** (PROVED): the same at lane (b)'s dyadic-twisted family class `katoFamClassDy`.

**The Γ-direction (reading note R1).** Lane (b)'s family class carries the `ℤ₂[G]`-coefficients only (tex 7040–7044);
the `Γ`-direction of (K1) is the Shapiro factor `ℤ[Gal(K_{k+1}/ℚ)]` of `famDiagA k = galCoindTensor (katoGBQ (k+1))
(·)` (`katoGBQ (k+1) : Gal(Ω/ℚ) →* Gal(K_{k+1}/ℚ)`), with transitions `katoKOBProj`. In `e9FamTransport` it reaches
`B k` only through the coefficient maps `c k`: for the model's tower (`B k = towM D k`, `c k` lane (a)'s
`e9CoeffMap`, the descents `D k` lane (e)'s), `c k` must send the `Gal(K_{k+1}/ℚ)`-factor to the `Γ_k`-coordinate of
`R_k`, and then the image is (K1)'s class over `Λ[G]`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.KatoGaloisCoinduction

section Diag

variable {nb : ℕ} {E' : WeierstrassCurve ℚ}
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
  (hψ : IsOpen (ψ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))

/-- **The diagonal of Kato's Shapiro tower for the family lattice** (an abbreviation): the coefficient
`galCoindTensor (katoGBQ (k+1)) (famTate / 2^{k+1})`, i.e. `famTate/2^{k+1} ⊗ ℤ[Gal(K_{k+1}/ℚ)]`. -/
abbrev famDiagA (k : ℕ) : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) :=
  (galCoindTensor (katoGBQ (k + 1)) (katoGBQ_continuous (k + 1))).obj
    (katoNATA (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) (k + 1))

/-- **The diagonal transition** (an abbreviation): `galCoindTensor (katoGBQ (k+2)) (τ_{k+1})`, then the projection
`katoKOBProj (k+1)` (the order of `katoNATRouteDiag_compat'`). -/
abbrev famDiagTA (k : ℕ) : famDiagA (E' := E') χ hχ ψ hψ (k + 1) ⟶ famDiagA (E' := E') χ hχ ψ hψ k :=
  (galCoindTensor (katoGBQ (k + 1 + 1)) (katoGBQ_continuous (k + 1 + 1))).map
      (katoNATτ (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) (k + 1)) ≫
    (katoKOBProj (k + 1)).app (katoNATA (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) (k + 1))

variable (M : ℕ) [NeZero M]

/-- **KC4a's diagonal route as a compatible sequence on `Y`** (a definition). -/
def famRouteY : katoNATH M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) 1 →+
    e9YSeq M (famDiagTA (E' := E') χ hχ ψ hψ) where
  toFun y := ⟨fun k => (famRouteDiag M χ hχ ψ hψ y).1 k, fun k =>
    katoNATRouteDiag_compat' M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) y k⟩
  map_zero' := by
    apply Subtype.ext
    funext k
    show (famRouteDiag M χ hχ ψ hψ 0).1 k = 0
    rw [map_zero]
    rfl
  map_add' a b := by
    apply Subtype.ext
    funext k
    show (famRouteDiag M χ hχ ψ hψ (a + b)).1 k =
      (famRouteDiag M χ hχ ψ hψ a).1 k + (famRouteDiag M χ hχ ψ hψ b).1 k
    rw [map_add]
    rfl

/-- (PROVED, by definition) -/
theorem famRouteY_apply (y : katoNATH M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) 1) (k : ℕ) :
    (famRouteY χ hχ ψ hψ M y).1 k =
      (famRouteDiag M χ hχ ψ hψ y).1 k :=
  rfl

end Diag

section Assembly

variable {nb : ℕ} {E' : WeierstrassCurve ℚ}
  (χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
  (hψ : IsOpen (ψ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (M : ℕ) [NeZero M]
  (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 1)
  (D : ∀ k, E9Desc M (famDiagA (E' := E') χ hχ ψ hψ k))
  (tD : ∀ k, E9DescHom (D (k + 1)) (D k) (famDiagTA (E' := E') χ hχ ψ hψ k))
  {B : ℕ → DiscreteModCat (GS (k16S M))} (tB : ∀ k, B (k + 1) ⟶ B k) (c : ∀ k, (D k).N ⟶ B k)
  (hc : ∀ k, (tD k).fN ≫ c k = c (k + 1) ≫ tB k)

/-- **The family-level transport** (a definition): Kato's family module, through KC4a's diagonal route, `f₁`, the
engine `e9Cmp` at the descents `D k`, the coefficient maps `c k` and the comparison with continuous cohomology. -/
def e9FamTransport : katoNATH M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) 1 →+ e9ContSeq tB :=
  (e9ExtContSeq tB).toAddMonoidHom.comp
    ((e9TransportSeq hB (famDiagTA (E' := E') χ hχ ψ hψ) D tD tB c hc).comp (famRouteY χ hχ ψ hψ M))

/-- The family-level transport unfolded (PROVED, by definition). -/
theorem e9FamTransport_eq (y : katoNATH M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) 1) :
    e9FamTransport χ hχ ψ hψ M hB D tD tB c hc y =
      e9ExtContSeq tB (e9TransportSeq hB (famDiagTA (E' := E') χ hχ ψ hψ) D tD tB c hc
        (famRouteY χ hχ ψ hψ M y)) := by
  unfold e9FamTransport
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]

/-- **The family-level transport levelwise** (PROVED): the `k`-th term is `e9ExtCont (B k)` of the transport at the
descent `D k` and the coefficient map `c k`, applied to KC4a's route at `(k+1, k+1)`. -/
theorem e9FamTransport_apply (y : katoNATH M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) 1) (k : ℕ) :
    (e9FamTransport χ hχ ψ hψ M hB D tD tB c hc y).1 k =
      e9ExtCont (B k) (e9Transport hB (D k) (c k) ((famRouteDiag M χ hχ ψ hψ y).1 k)) := by
  rw [e9FamTransport_eq, e9ExtContSeq_apply, e9TransportSeq_apply, famRouteY_apply]

/-- **The same, with the transport unfolded** (PROVED): `e9Cmp hB (D k) (f₁ (route k)) ∘ Ext.mk₀ (c k)`. -/
theorem e9FamTransport_apply' (y : katoNATH M (famTate nb E') (famRep χ ψ) (famRep_cont χ hχ ψ hψ) 1) (k : ℕ) :
    (e9FamTransport χ hχ ψ hψ M hB D tD tB c hc y).1 k =
      e9ExtCont (B k) ((e9Cmp hB (D k) (e9F₁ (famDiagA (E' := E') χ hχ ψ hψ k)
        ((famRouteDiag M χ hχ ψ hψ y).1 k))).comp (Ext.mk₀ (c k)) (add_zero 1)) := by
  rw [e9FamTransport_apply, e9Transport_apply]

end Assembly

section KC4a

variable {nb : ℕ} {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E'}
  {M : ℕ} [NeZero M] (Z : KatoZetaData W M) (Dlev : ℕ+) (ψo : (ZMod Dlev)ˣ →* ℤˣ)
  (ψG : (ZMod Dlev)ˣ →* Multiplicative (Fin nb → ZMod 2))
  (χo : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ) (hχo : IsOpen (χo.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin nb → ZMod 2))
  (hψ : IsOpen (ψ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hfo : ∀ σ, χo σ = ψo (katoCycD Dlev σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD Dlev σ))
  (ψ₂ : FullGroup 1 →* ℤˣ)
  (hχ : IsOpen ((χo * katoDyChar ψ₂).ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega)))
  (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 1)
  (D : ∀ k, E9Desc M (famDiagA (E' := E') (χo * katoDyChar ψ₂) hχ ψ hψ k))
  (tD : ∀ k, E9DescHom (D (k + 1)) (D k) (famDiagTA (E' := E') (χo * katoDyChar ψ₂) hχ ψ hψ k))
  {B : ℕ → DiscreteModCat (GS (k16S M))} (tB : ∀ k, B (k + 1) ⟶ B k) (c : ∀ k, (D k).N ⟶ B k)
  (hc : ∀ k, (tD k).fN ≫ c k = c (k + 1) ≫ tB k)

/-- **KC4a: the family class in `lim_k H¹_cts(G_S, B_k)`** (PROVED). The image of lane (b)'s dyadic
twisted family class `katoFamClassDy` under the family-level transport is the compatible sequence whose `k`-th
term is `e9ExtCont (B k)` of `e9Cmp hB (D k) (f₁ (KC4a route at (k+1, k+1)))` composed with the coefficient map
`c k`; the `Γ_k`-coordinate of the model's `R_k` comes only from the Shapiro factor `ℤ[Gal(K_{k+1}/ℚ)]` of
`famDiagA k`, through `c k` (module docstring). -/
theorem e9KC4a (k : ℕ) :
    (e9FamTransport (χo * katoDyChar ψ₂) hχ ψ hψ M hB D tD tB c hc
        (katoFamClassDy Z Dlev ψo ψG χo hχo ψ hψ hfo hfG ψ₂ hχ)).1 k =
      e9ExtCont (B k) ((e9Cmp hB (D k) (e9F₁ (famDiagA (E' := E') (χo * katoDyChar ψ₂) hχ ψ hψ k)
        ((famRouteDiag M (χo * katoDyChar ψ₂) hχ ψ hψ
          (katoFamClassDy Z Dlev ψo ψG χo hχo ψ hψ hfo hfG ψ₂ hχ)).1 k))).comp (Ext.mk₀ (c k)) (add_zero 1)) :=
  e9FamTransport_apply' (χo * katoDyChar ψ₂) hχ ψ hψ M hB D tD tB c hc _ k

end KC4a

end ZInQ.Manuscript.RC.Even.AppE
