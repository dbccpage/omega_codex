import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Rank
import Gln.GaussianModel.MaassForms.Variety.Limit.VolumeSemicontinuity

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {Y : ∀ n, (Ω n).Sub Unit} {α : 𝓕.Cl} {C ε q w : ℝ}

omit [∀ n, Complete (Ω n)] in
theorem Sheaf.tendsto_diagonal {f : ℕ → I → ℝ} {a : ℕ → ℝ} (h : ∀ j, Tendsto (f j) 𝓕.𝒰 (𝓝 (a j))) (t : Tendsto a atTop (𝓝 w)) :
    ∀ᶠ k in 𝓕.slow, Tendsto (fun n => f (k n) n) 𝓕.𝒰 (𝓝 w) := by
  simp only [Metric.tendsto_nhds]
  exact slow_forall_pos (fun ε e => slow_of_eventually ((Metric.tendsto_nhds.1 t ε e).mono fun j => ((h j).dist tendsto_const_nhds).eventually_lt_const))
    fun _ _ _ _ l h => h.mono fun _ h => h.trans_le l

theorem dot_slow_diagonal {R : ℕ → ∀ n, Sys (Ω n)} (a : Nef α) (r : ∀ᶠ j in atTop, 𝓕.Rational (R j) ∧ ∀ i, 𝓕.deg (R j) i ≤ C)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, 𝓕.dot α (𝓕.cls (R j)) ≤ q + ε) :
    ∀ᶠ k in 𝓕.slow, 𝓕.Rational (fun n => R (k n) n) ∧ 𝓕.dot α (𝓕.cls fun n => R (k n) n) ≤ q := by
  suffices ∀ᶠ k in 𝓕.slow, ∀ ε > 0, 𝓕.Rational (fun n => R (k n) n) ∧ 𝓕.dot α (𝓕.cls fun n => R (k n) n) ≤ q + ε + ε * C ^ 2 from
    this.mono fun k h => ⟨(h 1 one_pos).1, Degree.le_of_small (fun ε => q + ε + ε * C ^ 2) fun ε e => (h ε e).2⟩
  refine slow_forall_pos (fun ε e => ?_) fun _ _ _ _ l h => ⟨h.1, h.2.trans (by gcongr)⟩
  obtain ⟨L, x, eq⟩ := (a.smul (inv_pos.2 e).le).exists_cls
  have vol {R} (r : 𝓕.Rational R) : 𝓕.vol (𝓕.cls (R * L)) = 𝓕.vol (ε⁻¹ • α) + ε⁻¹ * 𝓕.dot α (𝓕.cls R) + 𝓕.vol (𝓕.cls R) := by
    simp [cls_mul r x, eq, vol_eq_dot, dot_comm _ α]; ring
  have one : (𝓕.scale fun _ => 1) = 𝓕 := 𝓕.scale_one
  have := vol_diagonal (𝓕 := 𝓕) (X := fun j => R j * L) (u := fun _ _ => 1) (a := fun i => C + 𝓕.deg L i) (v := 𝓕.vol (ε⁻¹ • α) + ε⁻¹ * (q + ε) + C ^ 2) (by
    filter_upwards [r, h ε e] with j ⟨r, d⟩ h
    rw [one, vol r]
    refine ⟨r.mul x, fun i => by linarith [deg_mul r x i, d i], add_le_add (by gcongr) ((Nef.cls _).vol_le.trans ?_)⟩
    simp only [degree_cls r, Fin.prod_univ_two, sq]
    exact mul_le_mul (d 0) (d 1) (deg_nonneg ..) ((deg_nonneg ..).trans (d 0)))
  rw [one] at this
  filter_upwards [this, slow_of_eventually (r.mono fun j r => r.1.over)] with k ⟨y, _, v⟩ o
  have y : 𝓕.Rational fun n => R (k n) n := Rational.of_mul (Y := L) y o x.over
  refine ⟨y, le_of_mul_le_mul_left ?_ (inv_pos.2 e)⟩
  rw [mul_add, inv_mul_cancel_left₀ e.ne']
  linarith [(vol y).ge.trans v, (Nef.cls (𝓕 := 𝓕) fun n => R (k n) n).vol_nonneg]

theorem Rational.semicontinuous {N : ∀ n, Sys (Ω n)} (x : 𝓕.Rational N) (a : Nef α) (C : ℝ) (e : 0 < ε) : ∃ δ > 0, ∀ M, 𝓕.Rational M →
    (∀ i, 𝓕.deg M i ≤ C) → (∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) δ (M n) (N n)) → 𝓕.dot α (𝓕.cls N) ≤ 𝓕.dot α (𝓕.cls M) + ε := by
  by_contra! h
  choose M m d c l using fun j : ℕ => h (1 / (j + 1)) (by positivity)
  obtain ⟨k, ⟨r, le⟩, c, top⟩ := ((dot_slow_diagonal (q := 𝓕.dot α (𝓕.cls N) - ε) a (.of_forall fun j => ⟨m j, d j⟩)
    fun δ d => .of_forall fun j => by linarith [l j]).and ((slow_of_eventually (.of_forall c)).and slow_tendsto)).exists
  have : 𝓕.Covers (fun n => M (k n) n) N := fun δ d => by
    filter_upwards [c, top.eventually ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const d)] with n c using c.mono
  linarith [a.dot_mono (this.cls_le r x)]

theorem subsheaf_slow_diagonal {X : ℕ → ∀ n, (Ω n).Sub Unit} (a : Nef α) (x : ∀ j, 𝓕.Subsheaf (X j)) (b : ∀ j, 𝓕.dot 𝓕.rulings (𝓕.chern (X j)) ≤ C)
    (t : Tendsto (fun j => 𝓕.corank (X j)) atTop (𝓝 w)) (h : ∀ ε > 0, ∀ᶠ j in atTop, 𝓕.dot α (𝓕.chern (X j)) ≤ q + ε) :
    ∀ᶠ k in 𝓕.slow, 𝓕.Subsheaf (fun n => X (k n) n) ∧ 𝓕.corank (fun n => X (k n) n) = w ∧ 𝓕.dot α (𝓕.chern fun n => X (k n) n) ≤ q := by
  have c : ∀ᶠ k in 𝓕.slow, 𝓕.corank (fun n => X (k n) n) = w := (Sheaf.tendsto_diagonal (fun j => tendsto_corank (X j)) t).mono fun _ => 𝓕.lim_eq
  have f := slow_of_eventually (.of_forall fun j => (x j).field)
  obtain rfl | p := (ge_of_tendsto' t fun j => corank_nonneg _).eq_or_lt
  · filter_upwards [c, f] with k c f
    refine ⟨⟨f, by simp [c]⟩, c, le_of_forall_pos_le_add fun ε e => ?_⟩
    simpa [chern, c] using (a.dot_nonneg (nef_chern _)).trans (h ε e).exists.choose_spec
  have := dot_slow_diagonal (R := fun j => quot (X j)) (C := C / (w / 2)) (q := q / w) a (by
    filter_upwards [t.eventually_const_lt (half_lt_self p)] with j l
    refine ⟨(x j).rational (by linarith), fun i => (le_div_iff₀' (half_pos p)).2 ?_⟩
    grw [← b j, ← (nef_chern _).degree_le_total i, (x j).degree_chern]
    exact mul_le_mul_of_nonneg_right l.le (deg_nonneg ..)) (fun ε e => by
    filter_upwards [h (w * ε / 2) (by positivity), t.eventually_const_lt p, (t.mul_const (q / w + ε)).eventually_const_lt (u := q + w * ε / 2) (by
      rw [mul_add, mul_div_cancel₀ _ p.ne']; linarith [mul_pos p e])] with j h p l
    exact le_of_mul_le_mul_left (by simpa [chern] using h.trans l.le) p)
  filter_upwards [c, f, this] with k c f ⟨r, l⟩
  exact ⟨⟨f, fun _ => r⟩, c, by simpa [chern, c] using (le_div_iff₀' p).1 l⟩

theorem subsheaf_of_near (y : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)) (a : Nef α)
    (h : ∀ δ > 0, ∃ X, 𝓕.Subsheaf X ∧ 𝓕.dot 𝓕.rulings (𝓕.chern X) ≤ C ∧ 𝓕.gap X Y ≤ δ ∧ 𝓕.dot α (𝓕.chern X) ≤ q + δ) :
    𝓕.Subsheaf Y ∧ 𝓕.dot α (𝓕.chern Y) ≤ q := by
  choose X x b g l using fun j : ℕ => h (1 / (j + 1)) (by positivity)
  have zero := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have t := squeeze_zero (fun j => gap_nonneg _ _) g zero
  obtain ⟨k, ⟨s, -, l⟩, e⟩ := ((subsheaf_slow_diagonal (w := 𝓕.corank Y) (q := q) a x b
    (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun j => abs_corank_sub_le _ _) t))
    fun ε e => (zero.eventually_le_const e).mono fun j e => by linarith [l j]).and (Sheaf.tendsto_diagonal (fun j => tendsto_gap (X j) Y) t)).exists
  replace e : 𝓕.gap Y (fun n => X (k n) n) = 0 := (gap_comm ..).trans (𝓕.lim_eq e)
  exact ⟨s.of_gap y e, s.chern_of_gap y e ▸ l⟩

theorem Subsheaf.semicontinuous (y : 𝓕.Subsheaf Y) (a : Nef α) (C : ℝ) (e : 0 < ε) : ∃ δ > 0, ∀ X, 𝓕.Subsheaf X →
    𝓕.dot 𝓕.rulings (𝓕.chern X) ≤ C → 𝓕.gap X Y ≤ δ → 𝓕.dot α (𝓕.chern Y) ≤ 𝓕.dot α (𝓕.chern X) + ε := by
  by_contra! h
  linarith [(subsheaf_of_near (q := 𝓕.dot α (𝓕.chern Y) - ε) y.field a fun δ d => (h δ d).imp fun X ⟨x, b, g, l⟩ => ⟨x, b, g, by linarith⟩).2]

end
end Maass.Varieties
