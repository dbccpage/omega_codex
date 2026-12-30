import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.CountContinuity

namespace SteinbergForms.Theta.Polarised
open Filter Topology GaussianFoundations Maass Abelian
open Fintype (card)

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} [A.Algebraic] (y : Polarised A) [SteinbergRankThree.Datum] {σ : Scale} (K : Lin) [Tensor K] [Complete K]
  [SteinbergRankThree.AdicAction σ K] (num : Qbar →+* SteinbergRankThree.Half.Cl) {w : ℝ} (p : 0 < w)

theorem norm_phase {x : ℝ} (h : ∃ q : ℚ, x = q) : ‖num (phase x)‖ = 1 := by
  obtain ⟨q, e⟩ := id h
  refine (num.toMonoidHom.isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * q.den, by positivity, toC.injective ?_⟩)).norm_eq_one
  rw [map_pow, toComplex_phase h, ← Complex.exp_nat_mul, map_one, ← Complex.exp_int_mul_two_pi_mul_I q.num, e, Rat.cast_def]; push_cast; field_simp

include p

theorem adic_congr (ν) {a b : V} (h : a - b ∈ y.Λ) : (y.adic K num w).ker (a, ν) = (y.adic K num w).ker (b, ν) := by
  obtain ⟨B, R, f, e⟩ := y.exists_adic_eq K num p
  have key {a b : V} (h : a - b ∈ y.Λ) : (y.adic K num w).ker (a, ν) ≤ (y.adic K num w).ker (b, ν) := e ▸ Controls.rowKer_le ⟨0, by
    filter_upwards [B.monomials.mem, f.nonempty] with i m n x ε _ l d
    have r := (m n.some).2.2.rational (m n.some).2.1
    obtain ⟨c, o, e⟩ : ∃ c : Qbar, ‖num c‖ ≤ 1 ∧ ∀ u, B.sec i u b = c • B.sec i u a :=
      ⟨_, (norm_phase num (r.rat (a - b) b)).le, fun u => by simpa using congr($(A.translate_eq r (m u).1 h) b).symm⟩
    convert norm_mul_le_of_le o (l d) using 2
    · simp [rows, jetRows, framed, Matrix.mulVec, dotProduct, e, Finset.mul_sum, mul_assoc]
    simp⟩
  exact (key h).antisymm (key (sub_mem_comm_iff.1 h))

theorem adic_scale (t) : ((y.scale t).adic K num w).Equiv ((y.adic K num).scale t w) := by
  obtain ⟨b, R, f, e⟩ := (y.scale t).exists_adic_eq K num p
  let B : y.Basis σ (Real.exp t * w) := ⟨b.dim, b.cls, b.sec, by simpa [smul_smul, mul_comm w] using b.tendsto_cls,
    by convert b.tendsto_dim using 2; simp [Torus.vol_smul]; ring, b.monomials, b.indep⟩
  rw [e]
  refine .trans ?_ ((B.adic_equiv (by positivity) f num).comap fun a : V × ℝ => (a.1, Real.exp t * a.2))
  refine Config.equiv_of_ker (funext fun a => congrArg (rowKer (μ := fun _ => ι →₀ ℕ) · K R) ?_)
  ext i d u
  exact if_congr (by simp only [weight_eq, scale_weight, ← mul_div_assoc, ← Finset.sum_div, div_lt_iff₀' (Real.exp_pos t), mul_assoc]) rfl rfl

theorem grows_adic [Nonempty ι] : (y.adic K num w).Grows (card ι - 1) (w ^ card ι * y.size) := by
  refine ⟨fun a ν ν' l => ?_, fun a _ _ => y.excess_adic_ker_le K num p a⟩
  obtain ⟨b, R, -, e⟩ := y.exists_adic_eq K num p
  rw [e]
  refine Controls.rowKer_le (.of_rows (.of_forall fun i d => (em' (Finsupp.weight y.weight d < ν * σ.N i)).imp (fun h => funext fun _ => ite_eq_right h) fun h =>
    ⟨d, funext fun _ => (ite_eq_left h).trans (ite_eq_left ?_).symm⟩))
  have := Theta.weight_nonneg y.weight_pos d; have := (σ.N i).cast_nonneg (α := ℝ)
  obtain l | l := le_max_iff.1 l <;> dsimp only <;> nlinarith

end SteinbergForms.Theta.Polarised
