import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.EquivariantFibres
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.GrunwaldWang

namespace SteinbergForms.Cover.Points

open Matrix.SpecialLinearGroup (toGL)

variable [Datum] {p : ℕ} [Fact p.Prime] {P : SplitPrime D p} {α : Type*} {φ : (Full D)ˣ → α}

structure IsAdele (g : (Full D)ˣ) (z : Pos P) : Prop where
  mem : g ∈ NormOneGroup D FullAdeleRing
  away : Units.map (Alg.map (FullAdeleRing.away _)).toMonoidHom g = z.1.1
  mat : P.full.glAt g = toGL z.2

theorem Twin.apply_eq {z z' : Pos P} {g g' t d} (h : Twin P z z') (x : IsAdele g z) (y : IsAdele g' z') (f : Fixed φ) (u : Unsigned φ)
    (l : ∀ δ g, φ (Alg.unitOf FullAdeleRing δ * g) = φ g) (r : ∀ g k a b, ‖a‖ = ‖b‖ → Units.val k = levi a b → φ (g * P.full.gl k) = φ g)
    (e : (P.full.glAt t).1 = .diagonal d) : φ (g * t) = φ (g' * t) := by
  obtain ⟨δ, c, a, b, n, q⟩ := h
  rw [← l δ, show Alg.unitOf FullAdeleRing δ * (g * t) = g' * t * (t⁻¹ * (g'⁻¹ * Alg.unitOf FullAdeleRing δ * g) * t) by group, f.of_central u P (a := baseReducedNorm δ.1), r _ _ a b n]
  · simp only [map_mul, map_inv, x.mat, y.mat]
    rw [show P.full.glAt (Alg.unitOf FullAdeleRing δ) = P.unitMat δ by ext1; simp, mul_assoc, Units.val_mul, Units.val_mul, Units.inv_mul_eq_iff_eq_mul, q, e]
    exact Matrix.commute_diagonal ..
  · have : unitReducedNorm (t⁻¹ * (g'⁻¹ * Alg.unitOf FullAdeleRing δ * g) * t) = unitReducedNorm (Alg.unitOf FullAdeleRing δ) := by
      simp only [map_mul, map_inv, MonoidHom.mem_ker.1 x.mem, MonoidHom.mem_ker.1 y.mem, inv_one, one_mul, mul_one, inv_mul_cancel_comm]
    exact (congrArg Units.val this).trans (by simp)
  intro L _ s
  simp only [map_mul, map_inv, x.away, y.away]
  rw [show Units.map (Alg.map (FullAdeleRing.away _)).toMonoidHom (Alg.unitOf FullAdeleRing δ) = P.unitAddr δ by ext1; simp]
  exact (c L s).imp fun _ e => by rw [Units.val_mul, Units.val_mul, map_mul, map_mul, e, ← Algebra.commutes, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]

end SteinbergForms.Cover.Points
