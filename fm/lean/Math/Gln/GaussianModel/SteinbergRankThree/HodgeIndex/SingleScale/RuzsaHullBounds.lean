import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.MeanRadius

noncomputable section

namespace SteinbergRankThree.Hodge.Ruzsa
open Filter Topology Set intervalIntegral

variable {h S D r σ : ℝ → ℝ} {a b γ ε : ℝ}

def Numbers (h S : ℝ → ℝ) (ε : ℝ) (D r σ : ℝ → ℝ) : Prop :=
  D 0 = 0 ∧ σ 0 = 1 ∧ ∀ t ≥ 0, 0 ≤ D t ∧ r t ∈ Icc 0 (σ t + ε) ∧ (∀ t' ≥ 0, D t + t * r t ≤ D t' + t * r t') ∧
    (∀ Λ ≥ 0, h Λ ≤ D t + Λ * σ t) ∧ ∀ t' ∈ Ico 0 t, (t - t') * σ t ≤ S t - S t' + 2 * ε * t

theorem numbers_of_tendsto {ι : Type*} {f : Filter ι} {h' S' : ι → ℝ → ℝ} {e : ι → ℝ} (n : ∃ᶠ i in f, ∃ D r σ, Numbers (h' i) (S' i) (e i) D r σ)
    (i : ∀ᶠ i in f, IsHull (S' i)) (th : ∀ {Λ}, 0 ≤ Λ → Tendsto (h' · Λ) f (𝓝 (h Λ))) (ts : ∀ {Λ}, 0 ≤ Λ → Tendsto (S' · Λ) f (𝓝 (S Λ)))
    (te : Tendsto e f (𝓝 ε)) : ∃ D r σ, Numbers h S ε D r σ := by
  obtain ⟨u, le⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 n)
  obtain ⟨le, n⟩ := le_inf_iff.1 le
  replace n : ∀ᶠ i in u, ∃ D r σ, Numbers (h' i) (S' i) (e i) D r σ := le_principal_iff.1 n
  simp only [Filter.skolem] at n
  obtain ⟨D, r, σ, n⟩ := n
  have (t : ℝ) (z : 0 ≤ t) : ∃ x ∈ Icc (0, 0, -(|ε| + 1)) ((3 * |ε| + 4) * t, 3 * |ε| + 4, 2 * |ε| + 3), Tendsto (fun i => (D i t, r i t, σ i t)) u (𝓝 x) := by
    refine isCompact_Icc.ultrafilter_le_nhds' (u.map _) (mem_map.2 ?_)
    filter_upwards [n, le i, le (te.eventually_le_const ((le_abs_self ε).trans_lt (lt_add_one _)))] with j ⟨d0, s0, n⟩ i l
    obtain ⟨d, ⟨r0, r1⟩, best, -, slope⟩ := n t z
    have := abs_nonneg ε
    have s : σ j t ≤ 2 * |ε| + 3 := by
      obtain rfl | p := z.eq_or_lt
      exacts [by linarith, le_of_mul_le_mul_left (by linear_combination slope 0 ⟨le_rfl, p⟩ + i.le z - i.zero + 2 * t * l) p]
    have : D j t ≤ (3 * |ε| + 4) * t := by linear_combination best 0 le_rfl + d0 + t * (r0 + (n 0 le_rfl).2.1.2 + s0 + l) + 2 * (|ε| + 1) * z
    exact ⟨⟨d, r0, by dsimp; linarith⟩, this, by dsimp; linarith, s⟩
  choose! x _ t using this
  have td {a} (z : 0 ≤ a) : Tendsto (D · a) _ _ := (t a z).fst_nhds
  have tr {a} (z : 0 ≤ a) : Tendsto (r · a) _ _ := (t a z).snd_nhds.fst_nhds
  have tσ {a} (z : 0 ≤ a) : Tendsto (σ · a) _ _ := (t a z).snd_nhds.snd_nhds
  replace te := te.mono_left le
  simp only [Numbers, eventually_and] at n
  refine ⟨fun t => (x t).1, fun t => (x t).2.1, fun t => (x t).2.2, tendsto_nhds_unique_of_eventuallyEq (td le_rfl) tendsto_const_nhds n.1,
    tendsto_nhds_unique_of_eventuallyEq (tσ le_rfl) tendsto_const_nhds n.2.1, fun t z => ?_⟩
  replace n := n.2.2.mono fun _ h => h t z
  simp only [mem_Icc, eventually_and] at n
  obtain ⟨d, ⟨r0, r1⟩, best, cost, slope⟩ := n
  exact ⟨ge_of_tendsto (td z) d, ⟨ge_of_tendsto (tr z) r0, le_of_tendsto_of_tendsto (tr z) ((tσ z).add te) r1⟩,
    fun a l => le_of_tendsto_of_tendsto ((td z).add ((tr z).const_mul t)) ((td l).add ((tr l).const_mul t)) (best.mono fun _ h => h a l),
    fun a l => le_of_tendsto_of_tendsto ((th l).mono_left le) ((td z).add ((tσ z).const_mul a)) (cost.mono fun _ h => h a l),
    fun a l => le_of_tendsto_of_tendsto ((tσ z).const_mul _) ((((ts z).sub (ts l.1)).mono_left le).add ((te.const_mul 2).mul_const t))
      (slope.mono fun _ h => h a l)⟩

namespace Numbers
variable (n : Numbers h S 0 D r σ)
include n

theorem nonneg (z : 0 ≤ a) : 0 ≤ D a + a * r a := add_nonneg (n.2.2 a z).1 (mul_nonneg z (n.2.2 a z).2.1.1)
theorem le (z : 0 ≤ a) : r a ≤ σ a := by simpa using (n.2.2 a z).2.1.2
theorem best (z : 0 ≤ a) (l : 0 ≤ b) : D a + a * r a ≤ D b + a * r b := (n.2.2 a z).2.2.1 b l
theorem cost (z : 0 ≤ a) (l : 0 ≤ b) : h b ≤ D a + b * σ a := (n.2.2 a z).2.2.2.1 b l

theorem slope (z : 0 ≤ a) (l : a ≤ b) : (b - a) * σ b ≤ S b - S a := by
  obtain rfl | p := l.eq_or_lt
  exacts [by simp, by simpa using (n.2.2 b (z.trans l)).2.2.2.2 a ⟨z, p⟩]

theorem anti (i : IsHull S) (z : 0 ≤ a) (l : a ≤ γ) (o : γ ≤ b) : σ b * (γ - a) ≤ S γ - S a := by
  obtain rfl | l := l.eq_or_lt
  · simp
  obtain rfl | o := o.eq_or_lt
  · linarith [n.slope z l.le]
  have := ((le_div_iff₀' (sub_pos.2 o)).2 (n.slope (z.trans l.le) o.le)).trans (i.concaveOn.slope_anti_adjacent z (z.trans (l.trans o).le) l o)
  exact (le_div_iff₀ (sub_pos.2 l)).1 this

theorem integral_le (i : IsHull h) (j : IsHull S) (z : 0 ≤ b) : ∫ x in 0..b, h (x ^ 2) / (2 * x ^ 2) ≤ meanRadius S b := by
  have := le_of_steps (fun y => (∫ x in 0..y, h (x ^ 2) / (2 * x ^ 2)) + (D (y ^ 2) + y ^ 2 * r (y ^ 2)) / (2 * y) - meanRadius S y)
    (fun x => σ (x ^ 2)) z fun x y z l _ => by
      obtain rfl | lt := l.eq_or_lt
      · simp
      have p := z.trans_lt lt
      have d := sub_pos.2 lt
      have s := j.mean.le_sub (s := σ (y ^ 2)) (by simp [j.zero]) z l fun u ⟨a, b⟩ =>
        n.anti j (sq_nonneg x) (by gcongr) (by have := z.trans a; gcongr)
      have c : ContinuousOn (D (x ^ 2) / ·) (Icc x y) := by
        obtain rfl | z := z.eq_or_lt
        exacts [by simpa [n.1] using continuousOn_const, continuousOn_const.div continuousOn_id fun u m => (z.trans_le m.1).ne']
      have v := integral_le_sub_of_hasDeriv_right_of_le (g := fun u => (u * σ (x ^ 2) - D (x ^ 2) / u) / 2) l
        (((continuousOn_id.mul continuousOn_const).sub c).div_const 2) (fun u m => ((((hasDerivAt_id' u).mul_const _).sub
          ((hasDerivAt_const u _).div (hasDerivAt_id' u) (z.trans_lt m.1).ne')).div_const 2).hasDerivWithinAt)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le l).1 (i.mean.1 x y)) fun u m => by
          have := z.trans_lt m.1
          linear_combination (norm := (apply le_of_eq; field)) n.cost (sq_nonneg x) (sq_nonneg u) / (2 * u ^ 2)
      have e : (D (x ^ 2) + x ^ 2 * r (x ^ 2)) / (2 * x) = (D (x ^ 2) / x + x * r (x ^ 2)) / 2 := by
        obtain rfl | z := z.eq_or_lt; exacts [by simp, by field]
      rw [← integral_add_adjacent_intervals (i.mean.1 0 x) (i.mean.1 x y), e]
      generalize D (x ^ 2) / x = w at v
      linear_combination (norm := (apply le_of_eq; field)) v + s + n.best (sq_nonneg y) (sq_nonneg x) / (2 * y) + (y - x) / 2 * n.le (sq_nonneg x)
  simp only [integral_same, mul_zero, div_zero, meanRadius_zero] at this
  linarith [div_nonneg (n.nonneg (sq_nonneg b)) (mul_nonneg two_pos.le z)]

theorem radius_le (i : IsHull h) (j : IsHull S) (p : 0 < a) (l : a ≤ b) : meanRadius h a ≤ meanRadius S b + a ^ 2 / (2 * b) := by
  have z := p.trans_le l
  have e : meanRadius h b - h (b ^ 2) / (2 * b) ≤ _ := (add_sub_cancel_left ..).trans_le (n.integral_le i j z.le)
  linear_combination (norm := (apply le_of_eq; field)) e + (i.sub_le_radius p.le l + i.le (sq_nonneg a)) / (2 * b)

theorem gap (z : 0 ≤ a) (l : a ≤ b) (g : ∀ t ∈ Icc a b, r t + γ ≤ σ t) : D b + b * (r b + γ) - S b ≤ D a + a * (r a + γ) - S a :=
  le_of_steps (fun t => D t + t * (r t + γ) - S t) σ l fun x y u v w => by
    have := sub_nonneg.2 v
    linear_combination n.best (z.trans (u.trans v)) (z.trans u) + n.slope (z.trans u) v + (y - x) * g x ⟨u, v.trans w⟩

theorem hull_le (j : IsHull S) (ge : ∀ t ≥ 0, S t ≤ h t) (small : ∀ ε > 0, ∀ᶠ t in atTop, S t ≤ ε * t) (z : 0 ≤ a) : h a ≤ S a := by
  have lo {t} (z : 0 ≤ t) : D t + t * r t ≤ S t := by simpa [n.1, j.zero] using n.gap (γ := 0) le_rfl z fun t m => by simpa using n.le m.1
  have hi {b} (p : 0 < b) : S b ≤ D b + b * r b := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨t, s, l⟩ := ((small _ (div_pos e p)).and (eventually_ge_atTop b)).exists
    have t0 := p.trans_le l
    have := le_of_steps (fun w => w * (S w⁻¹ - D w⁻¹) - r w⁻¹) (fun w => D w⁻¹) (inv_anti₀ p l) fun x y u v _ => by
      have x0 := (inv_pos.2 t0).trans_le u
      have y0 := x0.trans_le v
      have a := (inv_pos.2 x0).le
      have b := (inv_pos.2 y0).le
      have := sub_nonneg.2 v
      have h₁ := n.slope b (inv_anti₀ x0 v)
      have h₂ := (ge _ a).trans (n.cost a a)
      linear_combination (norm := (apply le_of_eq; field)) y * h₁ + (y - x) * h₂ + x * n.best a b
    simp only [inv_inv] at this
    linear_combination (norm := (apply le_of_eq; field)) b * this + b / t * (s + n.nonneg t0.le)
  obtain rfl | p := z.eq_or_lt
  · simpa [n.1, j.zero] using n.cost le_rfl le_rfl
  refine le_of_forall_pos_le_add fun ε e => not_lt.1 fun lt => ?_
  have l : a ≤ a + ε / 2 := by linarith
  have := n.gap (γ := ε / 2 / a) z l fun t ⟨u, v⟩ => by
    have t0 := z.trans u
    have := sub_nonneg.2 u
    linear_combination (norm := (apply le_of_eq; field)) (lt.le + n.cost t0 z + lo t0 + j.le_add z u + v + (t - a) * (n.2.2 t t0).2.1.1) / a
  linarith [lo z, hi (p.trans_le l), show 0 < ε / 2 * (ε / 2 / a) by positivity]

end Numbers
end SteinbergRankThree.Hodge.Ruzsa
