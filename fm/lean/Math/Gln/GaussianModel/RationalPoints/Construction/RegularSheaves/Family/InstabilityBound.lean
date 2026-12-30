import Gln.GaussianModel.RationalPoints.Construction.Instability.Sublinearity

namespace GaussianFoundations.Points.Construction.SlopeInstability
open MeasureTheory Set
open scoped ENNReal
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {C : α → Prop} {d : α → ℝ} {a b : α} {g : ℝ}

theorem pieceInstability_le_variance {μ : Measure ℝ} [IsFiniteMeasure μ] (ha : C a) (hb : C b) (l : a ≤ b) (e : (rk b - rk a) * g = d b - d a)
    (sq : MemLp (fun t => t) 2 μ) (mass : μ.real univ = rk b - rk a) (mean : ∫ t, t ∂μ = d b - d a)
    (h : ∀ x, C x → a ≤ x → x ≤ b → ∀ u, d x - d a + u * (rk x - rk a) ≤ ∫ t, max (t + u) 0 ∂μ) :
    pieceInstability C d a b ≤ .ofReal (∫ t, (t - g) ^ 2 ∂μ) := by
  obtain ⟨i, q⟩ := Flag.integral_sq_eq (P := μ) (X := (· - g)) (by fun_prop) (sq.sub (memLp_const g))
  have one := sq.integrable one_le_two
  have p (f : ℝ → ℝ) : 0 ≤ ∫ t, max (f t) 0 ∂μ := integral_nonneg fun _ => le_max_right ..
  rw [pieceInstability_eq ha hb l e, q, ENNReal.ofReal_mul two_pos.le, ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => add_nonneg (p _) (p _)), pieceMeanSquareSlope,
    ENNReal.ofReal_ofNat, ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage measurableSet_Iic monotone_below.measurable, neg_preimage, neg_Iic,
    neg_zero, ← restrict_Ioi_eq_restrict_Ici, ← lintegral_add_left antitone_above.measurable]
  gcongr with u
  rw [ENNReal.ofReal_add (p _) (p _), above_eq_gain, below_eq_gain]
  gcongr <;> refine gain_le fun x m s t => ENNReal.ofReal_le_ofReal ?_ <;> simp only [tilt]
  · have := h x m s t (-g - u)
    simp only [← add_sub_assoc, ← sub_eq_add_neg] at this; linarith
  · have j : Integrable (· + (u - g)) μ := one.add (integrable_const _)
    have k t : max (-(t - g) - u) 0 = max (t + (u - g)) 0 - (t + (u - g)) := by grind
    simp only [k]; rw [integral_sub j.pos_part j, integral_add one (integrable_const _), integral_const, mass, mean, smul_eq_mul]
    linarith [h x m s t (u - g)]

theorem pieceInstability_eq_zero (ha : C a) (hb : C b) (l : a ≤ b) (e : (rk b - rk a) * g = d b - d a)
    (h : ∀ x, C x → a ≤ x → x ≤ b → d x - d a ≤ g * (rk x - rk a)) : pieceInstability C d a b = 0 := by
  have k u : tail C (tilt d g) a b u = 0 := le_zero_iff.1 <| gain_le fun x m s t => le_of_eq <| ENNReal.ofReal_of_nonpos <| by
    have := h x m s t
    split <;> simp only [tilt] <;> nlinarith [rk_mono s, rk_mono t]
  simp [pieceInstability_eq ha hb l e, pieceMeanSquareSlope_eq, k]

variable {D E : Type*} [AddCommGroup E] [Module ℝ E] {X : Directions D E} (V : DegreeData α X) (c : Chain V.Fin) (p : Module.Dual ℝ E)

theorem DegreeData.instability_le_sum {r : ℝ} (pos : 0 ≤ r) (h : ∑ j ∈ .range c.n, pieceInstability V.Fin (V.along p) (c j) (c (j + 1)) ≤ .ofReal r) :
    c.heat (V.along p) ≠ ∞ ∧ V.instability c p ≤ r := by
  have f : c.heat (V.along p) ≠ ∞ := ENNReal.sum_ne_top.2 fun j m => by
    rw [pieceMeanSquareSlope_eq_add (c.isChain.mem _) (c.isChain.mem _) (c.isChain.mono j.le_succ) (V.mul_chern c p j)]
    simpa using ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) j m
  exact ⟨f, by rw [(instability_eq f).2, centred_chern]; exact ENNReal.toReal_le_of_le_ofReal pos h⟩

end GaussianFoundations.Points.Construction.SlopeInstability
