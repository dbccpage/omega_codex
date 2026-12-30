import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Projectors
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.RationalFlags
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.Defs
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Cover Frac Finset
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg volume)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} {ι Λ : Type} [Fintype ι] {l : Filter Λ} {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] {Y : ∀ j, Fibre n (K j)}
  {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {a u x y z : ∀ j, Frac (Y j) 𝒰} {c : ι → ∀ j, Frac (Y j) 𝒰} {D E : Filling.Divisor n} {C N : Λ → Filling.Divisor n}

variable (l) in
def Tends (r : ℝ) (x : ∀ j, Frac (Y j) 𝒰) : Prop := Tendsto (‖x ·‖) l (𝓝 r)

namespace Tends
theorem mul_left (h : Tends l 0 x) (y) : Tends l 0 (y * x) := squeeze_zero (fun _ => norm_nonneg _) (fun _ => Frac.norm_mul_le_right ..) h
theorem mul_right (h : Tends l 0 x) (y) : Tends l 0 (x * y) := squeeze_zero (fun _ => norm_nonneg _) (fun _ => Frac.norm_mul_le_left ..) h
protected theorem add (h : Tends l 0 x) (k : Tends l 0 y) : Tends l 0 (x + y) :=
  squeeze_zero (fun _ => norm_nonneg _) (fun j => norm_add_le (x j) (y j)) (add_zero (0 : ℝ) ▸ Tendsto.add h k)
theorem full_mul (h : Tends l 1 u) {r} : Tends l r (u * x) ↔ Tends l r x :=
  tendsto_iff_of_dist <| squeeze_zero (fun _ => dist_nonneg) (fun j => by
    rw [Pi.mul_apply, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (Frac.norm_mul_le_right ..))]; linarith [Frac.sylvester (u j) (x j)]) (sub_self (1 : ℝ) ▸ Tendsto.const_sub 1 h)
end Tends

theorem tendsto_volume (h : Tendsto (fun j => deg (C j)) l (𝓝 (deg D))) : Tendsto (fun j => volume (C j)) l (𝓝 (volume D)) :=
  (Continuous.tendsto (f := fun w : Fin 2 → ℝ => (∏ k, max (w k) 0) ^ (n - 1)) (by fun_prop) _).comp h

variable (l a c D y) in
def Splitter : Prop := ∃ (N : Λ → Filling.Divisor n) (u : ∀ j, Frac (Y j) 𝒰) (p : ι → ∀ j, Frac (Y j) 𝒰), Tendsto (fun j => deg (N j)) l (𝓝 0) ∧ Tends l 1 u ∧
  (∀ j, u j ∈ S (Y j) 𝒰 (N j)) ∧ (∀ o j, p o j ∈ S (Y j) 𝒰 (D + N j)) ∧ (∀ o, Tends l 0 (c o * p o)) ∧ ∀ t, Tends l 0 (a * u * t) → Tends l 0 ((y * u - ∑ o, p o) * t)

theorem Splitter.mono (le : D ≤ E) : Splitter l a y c D → Splitter l a y c E :=
  fun ⟨N, u, p, t, f, m, k, r⟩ => ⟨N, u, p, t, f, m, fun o j => S_mono (k o j) (by gcongr), r⟩

theorem Splitter.move [n.AtLeastTwo] {Γ : Λ → Type} [∀ j, Group (Γ j)] (T : ∀ j, (Y j).Toric (Γ j)) (b : SL(n, ℚ_[SteinbergRankThree.Datum.ℓ])) :
    Splitter l (fun j => move (T j) (fun _ => (1, b))⁻¹ (a j)) 1 (fun o j => move (T j) (fun _ => (1, b))⁻¹ (c o j)) D → Splitter l a 1 c (D.mapDomain (b • ·)) := by
  rintro ⟨N, u, p, t, f, m, k, r, s⟩
  have e (D : Filling.Divisor n) : deg (D.mapDomain (b • ·)) = deg D := D.induction_linear (by simp) (by simp +contextual [Finsupp.mapDomain_add]) (by simp)
  have back (j) (x : Frac (Y j) 𝒰) := (norm_move (T j) (fun _ => (1, b))⁻¹ x).symm
  refine ⟨fun j => (N j).mapDomain (b • ·), fun j => Frac.move (T j) (fun _ => (1, b)) (u j), fun o j => Frac.move (T j) (fun _ => (1, b)) (p o j), by simpa only [e],
    by simpa [Tends] using! f, fun j => move_S _ (m j) fun _ => ⟨0, by simp⟩, fun o j => move_S _ (k o j) fun _ => ⟨0, by simp [Finsupp.mapDomain_add]⟩,
    fun o => (r o).congr fun j => ?_, fun t h => (s (fun j => Frac.move (T j) (fun _ => (1, b))⁻¹ (t j)) (h.congr fun j => (back ..).trans (by simp only [Pi.mul_apply, map_mul, ← mul_move, inv_mul_cancel, one_move]))).congr fun j => ?_⟩
  all_goals refine .trans ?_ (back ..).symm
  all_goals simp only [Pi.mul_apply, Pi.sub_apply, Finset.sum_apply, one_mul, map_mul, map_sub, map_sum, ← mul_move, inv_mul_cancel, one_move]

variable [Unbounded l] [NeZero n]

theorem exists_ore (s : Tendsto (fun j => deg (C j)) l (𝓝 (deg D))) (t : Tendsto (fun j => deg (N j)) l (𝓝 0)) (full : Tends l 1 u) (h : ∀ j, z j ∈ S (Y j) 𝒰 (C j))
    (k : ∀ j, u j ∈ S (Y j) 𝒰 (N j)) : ∃ (M : Λ → Filling.Divisor n) (e f : _), Tendsto (fun j => deg (M j)) l (𝓝 0) ∧ Tends l 1 e ∧ (∀ j, e j ∈ S (Y j) 𝒰 (M j)) ∧
      (∀ j, f j ∈ S (Y j) 𝒰 (C j + M j - N j)) ∧ z * e = u * f := by
  obtain ⟨η, lim, pos⟩ := exists_errors (l := l) (p := fun _ _ => True) (by simp) (by simp)
  obtain ⟨ε, lim, h⟩ := exists_errors (l := l) (p := fun j ε => ∃ e ∈ S (Y j) 𝒰 (ε • std n 1), ∃ f ∈ S (Y j) 𝒰 (C j + ε • std n 1 - N j), z j * e = u j * f ∧ 1 - ε ≤ ‖e‖)
    (fun ε p => by
      have a := tendsto_volume (C := fun j => C j + ε • std n 1) (D := D + ε • std n 1) (by simpa using s.add_const _)
      have b := tendsto_volume (C := fun j => C j + (ε - η j) • std n 1 - N j) (D := D + ε • std n 1) (by simpa using (s.add ((lim.const_sub ε).smul_const _)).sub t)
      have c := tendsto_volume (C := fun j => (ε - η j) • std n 1) (D := ε • std n 1) (by simpa using (lim.const_sub ε).smul_const (1 : Fin 2 → ℝ))
      filter_upwards [lim.eventually_lt_const p, (a.sub (b.mul full)).eventually_lt (c.mul_const ε) (by simpa [p] using (Divisor.ample_std.smul p).volume_pos)] with j lt small
      obtain ⟨d, m, unit, x, y⟩ := IsForm.exists_pair (h j) (k j) (Divisor.ample_std.smul (pos j).1)
      obtain ⟨e, me, f, mf, eq, le⟩ := ore_exact x y ((ε - η j) • std n 1)
      refine ⟨d * e, exact_le (mul_exact m me), d * f, exact_le (mul_exact m mf), by simpa only [mul_assoc] using eq, ?_⟩
      rw [Frac.norm_unit_mul _ unit, sub_le_comm]
      refine le_of_mul_le_mul_left (le.trans (le_of_eq_of_le ?_ small.le)) (Divisor.ample_std.smul (sub_pos.2 lt)).volume_pos
      rw [Frac.norm_mul_unit _ unit]
      exact congrArg₂ (volume · - volume · * _) (by module) (by module))
    fun j => ⟨0, zero_mem _, 0, by simp⟩
  choose _ e me f mf eq le using h
  exact ⟨_, e, f, by simpa using lim.smul_const (1 : Fin 2 → ℝ), tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using lim.const_sub 1) tendsto_const_nhds le
    fun _ => Frac.norm_le_one _, me, mf, funext eq⟩

namespace Splitter

protected theorem add : Splitter l a x c D → Splitter l a y c D → Splitter l a (x + y) c D := by
  rintro ⟨N, u, p, t, full, m, k, r, s⟩ ⟨N', u', p', t', full', m', k', r', s'⟩
  obtain ⟨M, e, f, lim, g, me, mf, eq⟩ := exists_ore (D := 0) (by simpa) t' full' m m'
  refine ⟨N + M, u * e, fun o => p o * e + p' o * f, by simpa using t.add lim, full.full_mul.2 g, fun j => mul_S (m j) (me j) rfl,
    fun o j => add_mem (mul_S (k o j) (me j) (add_assoc ..)) (mul_S (k' o j) (mf j) (by rw [Pi.add_apply]; abel)),
    fun o => by simpa only [mul_add, mul_assoc] using ((r o).mul_right e).add ((r' o).mul_right f), fun t h => ?_⟩
  convert (s (e * t) (by simpa only [mul_assoc] using h)).add (s' (f * t) (by rw [eq] at h; simpa only [mul_assoc] using h)) using 1
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  linear_combination (norm := noncomm_ring) y * eq * t

protected theorem sum {J : Type} {s : Finset J} {y : J → ∀ j, Frac (Y j) 𝒰} (h : ∀ i, Splitter l a (y i) c D) : Splitter l a (∑ i ∈ s, y i) c D :=
  sum_induction _ (Splitter l a · c D) (fun _ _ => .add) ⟨0, 1, 0, by simp [Tends, exact_le one_exact, tendsto_const_nhds]⟩ fun i _ => h i

protected theorem mul (mz : ∀ j, z j ∈ S (Y j) 𝒰 E) (comm : Commute a z) : Splitter l a y c D → Splitter l a (y * z) c (D + E) := by
  rintro ⟨N, u, p, t, full, m, k, r, s⟩
  obtain ⟨M, e, f, lim, g, me, mf, eq⟩ := exists_ore tendsto_const_nhds t full mz m
  refine ⟨M, e, (p · * f), lim, g, me, fun o j => mul_S (k o j) (mf j), fun o => by simpa only [mul_assoc] using (r o).mul_right f, fun t h => ?_⟩
  convert s (f * t) (by convert h.mul_left z using 1; linear_combination (norm := noncomm_ring) comm.eq * e * t - a * eq * t) using 1
  rw [← sum_mul]
  linear_combination (norm := noncomm_ring) y * eq * t

omit [Unbounded l] [NeZero n] in
theorem cancel (lim : Tendsto (fun j => deg (C j)) l (𝓝 0)) (pos : 0 ≤ C) (g : Tends l 1 y) (my : ∀ j, y j ∈ S (Y j) 𝒰 (C j)) (comm : Commute a y) :
    Splitter l a y c D → Splitter l a 1 c D := fun ⟨N, u, p, t, full, m, k, r, s⟩ =>
  ⟨C + N, y * u, p, by simpa using lim.add t, g.full_mul.2 full, fun j => mul_S (my j) (m j) rfl, fun o j => S_mono (k o j) (by simpa using pos j), r,
    fun t h => (one_mul (y * u)).symm ▸ s t (g.full_mul.1 (by simpa only [← mul_assoc, comm.eq] using h))⟩

theorem basis {Γ : Λ → Type} [∀ j, Group (Γ j)] (T : ∀ j, (Y j).Toric (Γ j)) (b : SL(n, ℚ_[SteinbergRankThree.Datum.ℓ])) (w : Wall n) {t : ℝ} (pos : 0 ≤ t)
    (h : ∀ i, Splitter l a 1 c (D + .single (b • .coord w.side i) t)) : Splitter l a 1 c (D + .single w (n * t)) := by
  have key (j) : ∃ z : Fin n → Frac (Y j) 𝒰, (∀ i, z i ∈ S (Y j) 𝒰 (.single w (n * t) - .single (b • .coord w.side i) t) ∧ Commute (a j) (z i)) ∧ ∑ i, z i = 1 := by
    obtain ⟨s, int⟩ := (((T j).vertex b 0).eventually_integral ((Y j).one_mem (D := .single w (n * t)) (Finsupp.single_nonneg.2 (by positivity)))).exists
    obtain ⟨U, -, count, fix⟩ := Nominal.lies (a j)
    obtain ⟨f, m, e⟩ := ((T j).graded b 0).exists_sum (k := w.side) (e := fun _ => t) (fun _ => rfl) (fun _ => pos) (by simp [-Finsupp.single_mul]) count int (Off.pw.mul .one)
    have mem (i) := (Y j).mul_mem' ((Y j).const_mem (Bop.power (K j) s)⁻¹.1) (m i).1.mem (zero_add _)
    refine ⟨fun i => of 𝒰 fun _ => ⟨_, _, mem i⟩, fun i => ⟨exact_le ⟨_, fun _ => mem i, rfl⟩, MeanField.commute ⟨U, ⟨U, le_rfl, count, fix⟩, ?_⟩⟩, ?_⟩
    · obtain ⟨V, v, o⟩ := (Y j).exists_on (mem i)
      exact ⟨V ∩ Uᶜ, by simp, v.mono (by simp), fun g k => (smul_of ..).trans (congrArg _ (funext fun _ => Subtype.ext (funext fun y =>
        ((o y).inter ((on_power_inv ..).mul ((m i).2 y))).fixed k)))⟩
    rw [← map_sum, ← map_one (of 𝒰)]
    exact of_congr (.of_forall fun _ => e.mono fun y e => by simp only [mul_one, Finset.sum_apply] at e; simp [← mul_sum, ← e])
  choose z m e using key
  convert Splitter.sum (s := univ) fun i => add_add_sub_cancel D .. ▸ (h i).mul (m · i |>.1) (funext (m · i |>.2))
  simp [funext_iff, e]

end Splitter
end SteinbergForms.Sections
