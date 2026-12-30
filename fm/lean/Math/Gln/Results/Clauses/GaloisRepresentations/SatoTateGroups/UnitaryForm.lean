import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HaarMean
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.ZariskiClosure

set_option autoImplicit false

open Matrix
open scoped ComplexOrder MatrixOrder

namespace MainClauses.ArithmeticGeometry.Name

theorem FrobeniusEquidistribution.exists_unitary {n : ℕ} (K : Subgroup (GL (Fin n) ℂ)) [CompactSpace K] : ∃ (u : K →ₜ* unitaryGroup (Fin n) ℂ) (b : GL (Fin n) ℂ), ∀ a, (u a).val = (b * a * b⁻¹).val := by
  have cont : Continuous fun k : K => k.val.val := Units.continuous_val.comp continuous_subtype_val
  obtain ⟨q, pos, fix⟩ := (SatoTateMaximalCompact.st_compact SatoTateMaximalCompact.zariskiClosureProperties_holds).form ((Units.coeHom _).comp K.subtype) cont
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 (isStrictlyPositive_iff_posDef.2 pos)
  have mem (k : K) : (g * k.val * g⁻¹).val ∈ unitaryGroup (Fin n) ℂ := by
    have e : star k.val.val * (star g.val * g.val) * k.val.val = star g.val * g.val := fix k
    rw [mem_unitaryGroup_iff', Units.val_mul, Units.val_mul, star_mul, star_mul]
    calc _ = star g⁻¹.val * (star k.val.val * (star g.val * g.val) * k.val.val) * g⁻¹.val := by simp only [mul_assoc]
      _ = star (g.val * g⁻¹.val) * (g.val * g⁻¹.val) := by rw [e, star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [Units.mul_inv, star_one, one_mul]
  exact ⟨⟨((Units.coeHom _).comp ((MulAut.conj g).toMonoidHom.comp K.subtype)).codRestrict _ mem,
    Continuous.subtype_mk ((continuous_const.mul cont).mul continuous_const) mem⟩, g, fun _ => rfl⟩

end MainClauses.ArithmeticGeometry.Name
