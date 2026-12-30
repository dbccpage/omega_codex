import Gln.Results.Clauses.AutomorphicForms.MaassForms.ComplementsStatement

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic

theorem algebraic (A : Result) (h : IntegralStructure) : Quarter.EigenvaluesAreAlgebraic := fun N χ f _ pos form ne eig n n0 =>
  (h N pos χ).elim fun _ m => (((m.2 f (((A.forms N pos χ).1.quarter f).1 form)).2 n _ ne (eig n n0)).tower_top (A := ℚ)).isAlgebraic

theorem maassForms (A : Result) : FiniteCoverTheory.Statement.MaassForms := fun N pos χ f a h => by
  obtain ⟨t, ht, eig⟩ := (((A.forms N pos χ).1.eigenforms f a).1 _).1 h
  obtain rfl : t = 0 := by simpa using ht
  obtain ⟨M, ψ, g, b, e, η, s⟩ := A.oldforms _ N χ f a eig
  obtain ⟨r, hr⟩ := s.artin rfl
  refine ⟨r, hr.finite, hr.irreducible.2, hr.unramified, fun ι c m => ?_⟩
  rw [hr.parity c ⟨ι, m⟩, Matrix.det_pow]
  simp [Matrix.det_neg]

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
