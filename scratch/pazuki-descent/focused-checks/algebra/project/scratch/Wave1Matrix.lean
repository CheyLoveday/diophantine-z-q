import MatrixIdempotentRigidity

namespace PazukiFocused

/-- The expected signature for the archived matrix theorem. -/
axiom matrix {R k ι : Type*} [CommRing R] [IsDomain R] [Field k]
    [Fintype ι] [DecidableEq ι]
    (f : R →+* k) (P : Matrix ι ι R) (hP : P * P = P)
    (hsp : f.mapMatrix P = 0) : P = 0

example {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    (f : R →+* k) (P : Matrix (Fin 2) (Fin 2) R)
    (hP : P * P = P) (hsp : f.mapMatrix P = 0) (i j : Fin 2) :
    P i j = 0 := by
  rw [ZInQ.PazukiGlobalRigidity.idempotent_eq_zero_of_map_eq_zero f P hP hsp] <;> rfl

end PazukiFocused
