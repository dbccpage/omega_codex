import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

theorem Timelike.tendsto_of_dot {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [LorentzAxis E] {h : E} {l : Filter I} {f : I → E}
    {lo hi : I → ℝ} (t : Timelike h) (p : ∀ i, 0 ≤ h ⬝ f i) (a : ∀ i, lo i ≤ f i ⬝ f i) (b : ∀ i, h ⬝ f i ≤ hi i)
    (c : Tendsto lo l (𝓝 (h ⬝ h))) (d : Tendsto hi l (𝓝 (h ⬝ h))) : Tendsto f l (𝓝 h) := by
  have pos := t.pos
  have deg : Tendsto (h ⬝ f ·) l (𝓝 (h ⬝ h)) := .squeeze (by simpa [Real.sqrt_mul_self pos.le] using (c.const_mul (h ⬝ h)).sqrt) d
    (g := fun i => √(h ⬝ h * lo i)) (fun i => Real.sqrt_le_iff.2 ⟨p i, by grw [a i, t.index]⟩) b
  obtain ⟨C, C0, le⟩ := t.exists_norm_le
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (g := fun i => √(C * (2 * (h ⬝ f i - h ⬝ h) ^ 2 - h ⬝ h * (lo i - 2 * (h ⬝ f i) + h ⬝ h)))) (fun i => Real.le_sqrt_of_sq_le ?_) ?_)
  · grw [le, a i]; simp only [dot_sub, sub_dot, dot_comm (f i) h]; linarith
  · convert (((((deg.sub_const (h ⬝ h)).pow 2).const_mul 2).sub (((c.sub (deg.const_mul 2)).add_const (h ⬝ h)).const_mul (h ⬝ h))).const_mul C).sqrt
    ring_nf; simp

namespace Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {H ξ e a b : V.Cl} {X Z : Sys Ω}

theorem Nef.dot_self_mono (x : Nef a) (y : Nef b) (l : a ≤ b) : a ⬝ a ≤ b ⬝ b := by linarith [x.dot_le l, y.dot_le l, dot_comm a b]

theorem frequently_exists_isRoof_pow (x : V.Finite X) (z : V.Finite Z) (le : V.cls X ≤ V.cls Z) (big : 0 < V.cls Z ⬝ V.cls Z) :
    ∃ᶠ p : ℕ × V.Cl in atTop ×ˢ 𝓝 (V.cls Z), ∃ R, V.IsRoof R (X ^ p.1) (Z ^ p.1) ∧ V.cls R = (p.1 : ℝ) • p.2 := by
  choose m m0 R r h using fun n : ℕ => exists_isRoof_pow_riemann x z le z big (Nat.one_div_pos_of_nat (n := n))
  have pos (n) : (0 : ℝ) < m n := mod_cast m0 n
  have nef (n) := (nef_cls (V := V) (R n)).smul (inv_pos.2 (pos n)).le
  have t := ((nef_cls Z).timelike big).tendsto_of_dot (fun n => (nef_cls Z).dot_nonneg (nef n))
    (fun n => (nef_cls Z).dot_self_mono (nef n) (by
      rw [le_inv_smul_iff_of_pos (pos n), ← cls_pow z]; exact cls_le_of_incl (r n).right (z.pow _) (r n).finite))
    (fun n => by rw [dot_smul, inv_mul_le_iff₀ (pos n)]; exact h n) tendsto_const_nhds
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (V.cls Z ⬝ V.cls Z))
  refine ((tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (m0 n)) tendsto_id).prodMk t).frequently (.of_forall fun n => ?_)
  refine ⟨R n ^ n, by simpa only [pow_mul] using (r n).pow n, ?_⟩
  have := pos n
  rw [cls_pow (r n).finite, smul_smul]; congr 1; push_cast; field_simp

theorem cost_nef_sub_of_selfIntersection_le {u : ℝ} (h : Nef H) (t : Timelike H) (n : Nef ξ) (u0 : 0 ≤ u) (he : H ⬝ e = 0) (xe : ξ ⬝ e = 0) (big : Timelike (ξ - e))
    (pos : 0 < ξ ⬝ ξ) (cost : ∀ ε > 0, ∃ᶠ p : V.Cl × V.Cl in 𝓝 (ξ, e), ∃ a b, Nef a ∧ Nef b ∧ a ≤ b ∧ b ≤ p.1 ∧ b - a ≤ p.2 ∧
      ξ ⬝ ξ + e ⬝ e - ε ≤ a ⬝ a ∧ (u • H + a) ⬝ (u • H + a) - e ⬝ e - ε ≤ (u • H + b) ⬝ (u • H + b)) : Nef (ξ - e) := by
  obtain ⟨ε, -, ε0, zero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose p near a b na nb ab bx diff lo gain using fun i => Metric.nhds_basis_closedBall.frequently_iff.1 (cost _ (ε0 i)) _ (ε0 i)
  have tp : Tendsto p atTop (𝓝 (ξ, e)) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) near zero)
  replace gain (i) : a i ⬝ a i - e ⬝ e - ε i - 2 * u * (H ⬝ (p i).2) ≤ b i ⬝ b i := by
    have := gain i
    grw [← h.dot_le (diff i)]
    simp only [add_dot, dot_add, smul_dot, dot_smul, dot_sub, dot_comm _ H] at this ⊢
    linarith
  have lim {f : ℝ × V.Cl × V.Cl → ℝ} {y} (c : Continuous f) (e : f (0, ξ, e) = y) := (c.tendsto' _ _ e).comp (zero.prodMk_nhds tp)
  have tb : Tendsto b atTop (𝓝 ξ) := (n.timelike pos).tendsto_of_dot (fun i => n.dot_nonneg (nb i))
    (fun i => by dsimp; linarith [gain i, lo i]) (fun i => n.dot_le (bx i))
    (lim (f := fun q => ξ ⬝ ξ - 2 * q.1 - 2 * u * (H ⬝ q.2.2)) (by fun_prop) (by simp [he])) (lim (f := fun q => ξ ⬝ q.2.1) (by fun_prop) rfl)
  obtain ⟨C, C0, norm⟩ := exists_norm_le_dot t
  refine isClosed_nef.mem_of_tendsto (big.tendsto_of_dot (fun i => ?_) lo (fun i => ?_)
    (lim (f := fun q => ξ ⬝ ξ + e ⬝ e - q.1) (by fun_prop) (by simp [dot_comm e ξ, xe]))
    ((Continuous.tendsto' (f := fun q : V.Cl × ℝ × V.Cl × V.Cl =>
      q.1 ⬝ q.1 + e ⬝ e + q.2.1 + 2 * u * (H ⬝ q.2.2.2) + C * (H ⬝ q.1) * ‖ξ - e - (q.1 - q.2.2.2)‖) (by fun_prop) _ _
        (by simp [dot_comm e ξ, xe, he])).comp (tb.prodMk_nhds (zero.prodMk_nhds tp)))) (.of_forall na)
  · simpa only [dot_zero, dot_comm _ (ξ - e)] using (na i).dot_le big.nonneg
  have h₁ := le_of_abs_le (abs_dot_le (a i) (ξ - e - (b i - (p i).2)))
  grw [norm _ (na i), h.dot_le (ab i)] at h₁
  have h₂ := (na i).dot_le (diff i)
  simp only [dot_sub, Function.comp, dot_comm (ξ - e)] at h₁ h₂ ⊢
  linarith [gain i]

end Variety
end SteinbergRankThree.Hodge
