import ZInQKernel.Contrib.OneProof.GenuineSelmerB.Core

/-!
# Base change of the comparison and its inverse identities along `A → ℚ₂`

Manuscript `diophantine_zq.tex`, Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986),
tex 3922–3950: "Both contractions commute with `A → ℚ₂`: their defining identities are matrix
identities with invertible denominators in `A`. … Derived base change preserves the specified chain
maps, cup products, and homotopies. It also preserves `j⁻¹`, since the base change of the two
inverse identities is again the two inverse identities. Consequently
`(λ_z)₀ = PD₀(−, j₀⁻¹ c(z₀))`."

On bounded free models the statement is one about matrices. For four-term complexes of finite free
modules (`FourCx`) over a commutative ring `A` and a ring map `ρ : A → k`:

* `FourHom` (definition): a cochain map of four-term matrix complexes; `FourHom.map` (definition):
  its base change along `ρ`, a cochain map of the base-changed complexes `fourMap ρ`;
* `FourHomotopyInverse` (definition, data): a homotopy inverse — the two inverse identities
  `g f = 1 + d h + h d`, `f g = 1 + d h' + h' d` in every degree — and
  **`FourHomotopyInverse.map`** (definition, its identities PROVED): base change carries homotopy
  inverses to homotopy inverses;
* **`map_pairing_eval`** (PROVED): the base change of the value `PD(x, j⁻¹ c(z))` of a matrix
  pairing is the value of the base-changed pairing on the base-changed `j⁻¹`, `c` and `z`:
  `ρ(PD(x, j⁻¹ c z)) = PD₀(ρx, j₀⁻¹ c₀(ρz))`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsLemma88

open Matrix ZInQ.Contrib.CloudB3RC53.Torsion ZInQ.Contrib.OneProof.GenuineSelmerB

variable {A k : Type*} [CommRing A] [CommRing k] (ρ : A →+* k)
  {ι0 ι1 ι2 ι3 κ0 κ1 κ2 κ3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [Fintype κ0] [Fintype κ1] [Fintype κ2] [Fintype κ3]

/-- **A cochain map of four-term matrix complexes** `C → C'`. Definition. -/
structure FourHom (C : FourCx A ι0 ι1 ι2 ι3) (C' : FourCx A κ0 κ1 κ2 κ3) where
  /-- degree `0` -/
  f0 : Matrix κ0 ι0 A
  /-- degree `1` -/
  f1 : Matrix κ1 ι1 A
  /-- degree `2` -/
  f2 : Matrix κ2 ι2 A
  /-- degree `3` -/
  f3 : Matrix κ3 ι3 A
  /-- commutes with `d⁰` -/
  c0 : f1 * C.d0 = C'.d0 * f0
  /-- commutes with `d¹` -/
  c1 : f2 * C.d1 = C'.d1 * f1
  /-- commutes with `d²` -/
  c2 : f3 * C.d2 = C'.d2 * f2

variable {ρ}

/-- **Base change of a cochain map** along `ρ`. Definition (commutations PROVED). -/
def FourHom.map {C : FourCx A ι0 ι1 ι2 ι3} {C' : FourCx A κ0 κ1 κ2 κ3} (φ : FourHom C C') :
    FourHom (fourMap ρ C) (fourMap ρ C') where
  f0 := φ.f0.map ρ
  f1 := φ.f1.map ρ
  f2 := φ.f2.map ρ
  f3 := φ.f3.map ρ
  c0 := by
    change φ.f1.map ρ * C.d0.map ρ = C'.d0.map ρ * φ.f0.map ρ
    rw [← Matrix.map_mul, ← Matrix.map_mul, φ.c0]
  c1 := by
    change φ.f2.map ρ * C.d1.map ρ = C'.d1.map ρ * φ.f1.map ρ
    rw [← Matrix.map_mul, ← Matrix.map_mul, φ.c1]
  c2 := by
    change φ.f3.map ρ * C.d2.map ρ = C'.d2.map ρ * φ.f2.map ρ
    rw [← Matrix.map_mul, ← Matrix.map_mul, φ.c2]

variable [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq κ0] [DecidableEq κ1] [DecidableEq κ2] [DecidableEq κ3]

/-- **A homotopy inverse** `g` of `f`, with the two inverse identities in every degree: on `C`,
`g f = 1 + d h + h d` with `h = (h1, h2, h3)`, and on `C'`, `f g = 1 + d h' + h' d`.
Definition (data). -/
structure FourHomotopyInverse {C : FourCx A ι0 ι1 ι2 ι3} {C' : FourCx A κ0 κ1 κ2 κ3}
    (f : FourHom C C') (g : FourHom C' C) where
  /-- the homotopy on `C` -/
  h1 : Matrix ι0 ι1 A
  h2 : Matrix ι1 ι2 A
  h3 : Matrix ι2 ι3 A
  /-- the homotopy on `C'` -/
  k1 : Matrix κ0 κ1 A
  k2 : Matrix κ1 κ2 A
  k3 : Matrix κ2 κ3 A
  /-- `g f ≃ 1` -/
  e0 : g.f0 * f.f0 = 1 + h1 * C.d0
  e1 : g.f1 * f.f1 = 1 + C.d0 * h1 + h2 * C.d1
  e2 : g.f2 * f.f2 = 1 + C.d1 * h2 + h3 * C.d2
  e3 : g.f3 * f.f3 = 1 + C.d2 * h3
  /-- `f g ≃ 1` -/
  e0' : f.f0 * g.f0 = 1 + k1 * C'.d0
  e1' : f.f1 * g.f1 = 1 + C'.d0 * k1 + k2 * C'.d1
  e2' : f.f2 * g.f2 = 1 + C'.d1 * k2 + k3 * C'.d2
  e3' : f.f3 * g.f3 = 1 + C'.d2 * k3

/-- **Base change preserves homotopy inverses** (tex 3940–3946: "the base change of the two inverse
identities is again the two inverse identities"). Definition (identities PROVED). -/
def FourHomotopyInverse.map {C : FourCx A ι0 ι1 ι2 ι3} {C' : FourCx A κ0 κ1 κ2 κ3}
    {f : FourHom C C'} {g : FourHom C' C} (H : FourHomotopyInverse f g) :
    FourHomotopyInverse (FourHom.map (ρ := ρ) f) (FourHom.map (ρ := ρ) g) where
  h1 := H.h1.map ρ
  h2 := H.h2.map ρ
  h3 := H.h3.map ρ
  k1 := H.k1.map ρ
  k2 := H.k2.map ρ
  k3 := H.k3.map ρ
  e0 := by
    change g.f0.map ρ * f.f0.map ρ = 1 + H.h1.map ρ * C.d0.map ρ
    rw [← Matrix.map_mul, H.e0, Matrix.map_add _ (map_add ρ), Matrix.map_one _ (map_zero ρ)
      (map_one ρ), Matrix.map_mul]
  e1 := by
    change g.f1.map ρ * f.f1.map ρ = 1 + C.d0.map ρ * H.h1.map ρ + H.h2.map ρ * C.d1.map ρ
    rw [← Matrix.map_mul, H.e1, Matrix.map_add _ (map_add ρ), Matrix.map_add _ (map_add ρ),
      Matrix.map_one _ (map_zero ρ) (map_one ρ), Matrix.map_mul, Matrix.map_mul]
  e2 := by
    change g.f2.map ρ * f.f2.map ρ = 1 + C.d1.map ρ * H.h2.map ρ + H.h3.map ρ * C.d2.map ρ
    rw [← Matrix.map_mul, H.e2, Matrix.map_add _ (map_add ρ), Matrix.map_add _ (map_add ρ),
      Matrix.map_one _ (map_zero ρ) (map_one ρ), Matrix.map_mul, Matrix.map_mul]
  e3 := by
    change g.f3.map ρ * f.f3.map ρ = 1 + C.d2.map ρ * H.h3.map ρ
    rw [← Matrix.map_mul, H.e3, Matrix.map_add _ (map_add ρ), Matrix.map_one _ (map_zero ρ)
      (map_one ρ), Matrix.map_mul]
  e0' := by
    change f.f0.map ρ * g.f0.map ρ = 1 + H.k1.map ρ * C'.d0.map ρ
    rw [← Matrix.map_mul, H.e0', Matrix.map_add _ (map_add ρ), Matrix.map_one _ (map_zero ρ)
      (map_one ρ), Matrix.map_mul]
  e1' := by
    change f.f1.map ρ * g.f1.map ρ = 1 + C'.d0.map ρ * H.k1.map ρ + H.k2.map ρ * C'.d1.map ρ
    rw [← Matrix.map_mul, H.e1', Matrix.map_add _ (map_add ρ), Matrix.map_add _ (map_add ρ),
      Matrix.map_one _ (map_zero ρ) (map_one ρ), Matrix.map_mul, Matrix.map_mul]
  e2' := by
    change f.f2.map ρ * g.f2.map ρ = 1 + C'.d1.map ρ * H.k2.map ρ + H.k3.map ρ * C'.d2.map ρ
    rw [← Matrix.map_mul, H.e2', Matrix.map_add _ (map_add ρ), Matrix.map_add _ (map_add ρ),
      Matrix.map_one _ (map_zero ρ) (map_one ρ), Matrix.map_mul, Matrix.map_mul]
  e3' := by
    change f.f3.map ρ * g.f3.map ρ = 1 + C'.d2.map ρ * H.k3.map ρ
    rw [← Matrix.map_mul, H.e3', Matrix.map_add _ (map_add ρ), Matrix.map_one _ (map_zero ρ)
      (map_one ρ), Matrix.map_mul]

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq κ0] [DecidableEq κ1] [DecidableEq κ2] [DecidableEq κ3] in
/-- `ρ ∘ (M v) = ρ(M) (ρ ∘ v)`. PROVED. -/
theorem comp_mulVec {a b : Type*} [Fintype b] (M : Matrix a b A) (v : b → A) :
    ρ ∘ (M *ᵥ v) = M.map ρ *ᵥ (ρ ∘ v) :=
  funext fun i => RingHom.map_mulVec ρ M v i

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  [DecidableEq κ0] [DecidableEq κ1] [DecidableEq κ2] [DecidableEq κ3] in
/-- **`(λ_z)₀ = PD₀(−, j₀⁻¹ c(z₀))`** (tex 3946–3950): for a matrix pairing `PD` (rows the degree
of `x`, columns the degree of `j⁻¹ c z`), the inverse `j⁻¹`, the transport `c` and the class `z`,
the base change of `PD(x, j⁻¹ c z)` is `PD₀(ρ x, j₀⁻¹ c₀ (ρ z))` with every matrix base-changed.
PROVED. -/
theorem map_pairing_eval {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] {q : Type*}
    (PD : Matrix m n A) (jinv : Matrix n p A) (c : Matrix p q A) [Fintype q] (x : m → A)
    (z : q → A) :
    ρ (x ⬝ᵥ (PD *ᵥ (jinv *ᵥ (c *ᵥ z)))) =
      (ρ ∘ x) ⬝ᵥ (PD.map ρ *ᵥ (jinv.map ρ *ᵥ (c.map ρ *ᵥ (ρ ∘ z)))) := by
  rw [RingHom.map_dotProduct, comp_mulVec, comp_mulVec, comp_mulVec]

end ZInQ.Contrib.OneProof.MsLemma88
