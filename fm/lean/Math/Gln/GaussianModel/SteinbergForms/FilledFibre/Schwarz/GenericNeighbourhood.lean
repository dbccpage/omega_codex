import Gln.GaussianModel.SteinbergForms.FilledFibre.Schwarz.UniformBound

noncomputable section
namespace SteinbergForms.Filling.Schwarz
open SteinbergRankThree.Datum (ℓ)
open Filter Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential
open SteinbergForms.Leaf.Grids (Chamber growth one_le_growth growth_le)
open scoped NNReal Topology
variable [SteinbergRankThree.Datum] {m : ℕ} (v : Leaf.Vertex m) {K : Set (Pt (m + 1))} {𝒜 : Set (Set (Pt (m + 1)))} {c : Rim} {z : Pt (m + 1)} {μ : ℝ}

def spread (c : Rim) (z : Pt (m + 1)) : ℝ := ∑ k, lg (growth v (c.side k) z)

omit [SteinbergRankThree.Datum] in
theorem sum_le_add {ι : Type} [Fintype ι] {f : ι → ℝ} {B N : ℝ} (h : ∀ j, f j ≤ B) (p : 0 ≤ B) (c : Fintype.card ι ≤ N) (i) : ∑ j, f j ≤ f i + N * B - B := by
  have := Finset.single_le_sum (fun j _ => sub_nonneg.2 (h j)) (Finset.mem_univ i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith [mul_le_mul_of_nonneg_right c p]

section
variable {v} (i : z ∈ (v.over c).piece 1 μ)
include i

theorem lg_growth_side_nonneg (k) : 0 ≤ lg (growth v (c.side k) z) := by simpa using log_le_log₂ one_pos (one_le_growth i k)
theorem spread_nonneg : 0 ≤ spread v c z := Finset.sum_nonneg fun k _ => lg_growth_side_nonneg i k
theorem coord_pos (j) : 0 < ‖(v.over c).coord j z‖₊ := (negPower_pos _).trans_le (i.2.1 j).1

theorem lg_coord_le_spread (j) : lg ‖(v.over c).coord j z‖₊ ≤ spread v c z :=
  (log_le_log₂ (coord_pos i j) (((growth_le i).1 le_rfl).2 j rfl)).trans (Finset.single_le_sum (fun k _ => lg_growth_side_nonneg i k) (Finset.mem_univ _))

theorem dist_le_size {r : ℝ} (p : 0 ≤ r) (h : ‖(v.over c).coord none z‖₊ ≤ pw (-r)) (y) : ‖z.base - y‖₊ ≤ pw (-r) * c.size y := by
  have _ := i
  rw [← sub_sub_sub_cancel_right _ _ c.centre]
  exact nn_sub_le ((Grids.centre_eq (v.over c) z).trans_le (mul_le_mul' h le_sup_right))
    (le_sup_left.trans (le_mul_of_one_le_left' (negPower_zero.ge.trans (negPower_anti (by linarith)))))

theorem exists_margin (h : ∀ j, |lg ‖(v.over c).coord j z‖₊| < μ) : ∃ ν < μ, z ∈ (v.over c).piece 1 ν :=
  (eventually_all.2 fun j => eventually_ge_nhds (h j)).exists_lt.imp fun ν => .imp_right fun e =>
    ⟨i.1, fun j => by rw [← powNeg_neg_log (coord_pos i j).ne']; simpa [abs_le, neg_le] using e j, by simpa using (abs_nonneg _).trans (e none)⟩

end

theorem exists_fence (b : Leaf.Bounded K) (a : ∀ k, Above K (‖v.form k 0 ·‖₊)) (fine : 𝒜 ∈ fine K) (N : ℕ) : ∀ᶠ μ : ℚ in 𝓝[>] 0, ∃ δ > (0 : ℝ),
    ∀ W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ])), ∀ r > 0, ∃ r' > 0, ∀ c (Y : Finset (Roots ℂ_[ℓ])), Y.card ≤ N → ∃ T ∈ (v.over c).generic, ∀ x ∈ T, x ∈ K →
      (∀ l ∈ W, r ≤ x.wall l.1 l.2) → ∀ U C, Chamber (v.over c) 1 μ U C → x ∈ U → ∃ V ∈ 𝒜, x ∈ V ∧ V ⊆ U ∧ Readable v V ∧ ∃ h ∈ logs V,
        (∀ z ∈ V, z ∈ T → 0 ≤ h z) ∧
        (∀ z ∈ V, h z ≤ spread v c z + 3 * δ ∧ (∀ l ∈ W, r' ≤ z.wall l.1 l.2) ∧ ∀ y ∈ Y, pw μ * c.size y ≤ ‖z.base - y‖₊) ∧
        Cusps V {z | z ∈ C ∧ (∃ ν < (μ : ℝ), z ∈ (v.over c).piece 1 ν) ∨ h z ≤ spread v c z - δ} := by
  obtain ⟨R, form⟩ := (eventually_all.2 (around_form v b a)).exists
  obtain ⟨B, near, aff⟩ := around_bounded b
  filter_upwards [eventually_hasSmallGenericComponents v b a ((fine_forall fine).and ((fine_readable v b a).and (fine_subset (inter_mem near (eventually_all.2 form))))),
    self_mem_nhdsWithin] with μ fenced (p : 0 < μ)
  have p' : (0 : ℝ) < μ := mod_cast p
  obtain ⟨e, pe, he⟩ : ∃ e > (0 : ℝ), e * (Fintype.card (Colour m) + N) = 1 := ⟨_, by positivity, inv_mul_cancel₀ (by positivity)⟩
  refine ⟨e * μ / 16, by positivity, fun W r pr => ?_⟩
  obtain ⟨Q, top⟩ := (W.eventually_all.2 fun l _ => form_bdd aff.1 l.1 (algebraMap ℚ_[ℓ] _ ∘ l.2)).exists
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (show 0 < e * μ / 16 by positivity) (W.card * |Q + 2 * R - lg r|)
  obtain ⟨s, ps, hs⟩ : ∃ s > 0, η * s = e * μ / 4 := ⟨_, by positivity, mul_div_cancel₀ _ pη.ne'⟩
  refine ⟨pw (2 * s) * (r / pw (-R)) * pw R, by simp [pr], fun c Y card => ?_⟩
  obtain ⟨T, hT, H⟩ := fenced c
  choose M same using fun l : W => show ∃ M, ∀ᶠ z in (v.over c).generic, z.wall l.1.1 l.1.2 / ‖v.form l.1.1 0 z‖₊ = M from (eq_or_ne l.1.2 0).elim
    (fun e => ⟨0, by simp [e, Grids.wall_zero]⟩) fun n => (Grids.hasPositiveGenericLimit_wall (v.over c) _ n).imp fun _ h => h.2.2
  refine ⟨_, inter_mem (inter_mem hT (Grids.piece_mem (F := 1) (by simp [Grids.Primitive]))) (inter_mem (eventually_all.2 same)
    (Y.eventually_all.2 fun y _ => (Grids.same_base (v.over c) y).2.2)), fun x ⟨⟨xT, _⟩, same, (size : ∀ y ∈ Y, _ = c.size y)⟩ mx wx U C ch xU => ?_⟩
  obtain ⟨V₀, ⟨mem, read, sub⟩, xV, g, q, pq, an, gT, g1, edge⟩ := H x xT mx
  have gx := gT x xV xT
  replace pq : (0 : ℝ) < q := mod_cast pq
  let ρ (l : W) (z : Pt (m + 1)) := z.wall l.1.1 l.1.2 / ‖v.form l.1.1 0 z‖₊
  have ρx (l) : r / pw (-R) ≤ ρ l x := div_le_div₀ zero_le (wx l l.2) ((negPower_pos _).trans_le ((sub xV).2 _).1) ((sub xV).2 _).2
  have ρp (l) := (div_pos pr (negPower_pos _)).trans_le (ρx l)
  obtain ⟨V₁, s₁, x₁, c₁, base⟩ := (Readable.cusps (v := v.over c) read p.le (q := 2 * q) an (by simpa using edge) ch).exists_fence (x := x)
    (fun y : Y => (read.dist y).subset fun _ i => i.1.1) ⟨⟨xV, xU⟩, (negPower_anti (by push_cast; linarith)).trans gx⟩
    (fun y => (size y y.2).trans_ne (c.size_pos _).ne') (half_pos p')
  obtain ⟨V, s₂, x₂, c₂, wall⟩ := c₁.exists_fence (ρ := ρ) (fun l => .subset ⟨_, read.2 l.1.1 (algebraMap ℚ_[ℓ] _ ∘ l.1.2), fun z i => by
    simp [ρ, z.wall_eq (read.1.log_ne i)]⟩ fun _ i => (s₁ i).1.1) x₁ (ρp · |>.ne') ps
  have s₀ : V ⊆ V₀ := fun _ i => (s₁ (s₂ i)).1.1
  have piece {z} (i : z ∈ V) := ch.subset (s₁ (s₂ i)).1.2
  let τ (j : Colour m ⊕ Y) (z : Pt (m + 1)) := j.elim (lg ‖(v.over c).coord · z‖₊) fun y => lg ‖z.base - y.1‖₊ - lg ‖x.base - y.1‖₊
  have A {z} (i : z ∈ V) (j) : e * ∑ j, τ j z ≤ e * τ j z + spread v c z - e * spread v c z := by
    have p := spread_nonneg (piece i)
    grw [sum_le_add (N := Fintype.card (Colour m) + N) (f := (τ · z)) (Sum.rec (lg_coord_le_spread (piece i)) fun y => ?_) p (by simpa using card) j]
    · linear_combination spread v c z * he
    have := log_le_log₂ ((mul_pos (negPower_pos _) (size y y.2 ▸ c.size_pos _)).trans_le ((base y).2 z (s₂ i)))
      (dist_le_size (piece i) p ((log_le_iff_le_powNeg (coord_pos (piece i) _).ne').1 (lg_coord_le_spread (piece i) _)) y)
    simpa [τ, size y y.2, log_mul₂ (negPower_pos _).ne' (c.size_pos _).ne'] using this
  have A' {z} (i : z ∈ V) : e * ∑ j, τ j z ≤ spread v c z := by linarith [A i (.inl none), mul_le_mul_of_nonneg_left (show τ (.inl none) z ≤ _ from lg_coord_le_spread (piece i) _) pe.le]
  have ρle {z} (i : z ∈ V) (l) : lg (ρ l z) - lg (ρ l x) ≤ |Q + 2 * R - lg r| := by
    have u := log_le_log₂ ((mul_pos (negPower_pos _) (ρp l)).trans_le ((wall l).2 z i))
      (div_le_div₀ zero_le ((z.wall_eq (piece i).1 ..).trans_le (top l l.2 z (sub (s₀ i)).1)) (negPower_pos _) ((sub (s₀ i)).2 _).1)
    have w := log_le_log₂ (div_pos pr (negPower_pos _)) (ρx l)
    simp only [log_div₂, pr.ne', (negPower_pos _).ne', ne_eq, not_false_eq_true, log_negPower] at u w; linarith [le_abs_self (Q + 2 * R - lg r)]
  have B {z} (i : z ∈ V) : η * ∑ l, (lg (ρ l z) - lg (ρ l x)) ≤ e * μ / 16 := by
    grw [Finset.sum_le_sum fun l _ => ρle i l, ← small]; simp [mul_comm]
  have G {z} (i : z ∈ V) : e * μ / 8 * (lg ‖g z‖₊ / q) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (log_nonpos_of_le_one (g1 z (s₀ i) (piece i))) pq.le)
  refine ⟨V, mem V s₀, x₂, fun _ i => (s₁ (s₂ i)).1.2, read.subset s₀,
    fun z => e * (∑ j, τ j z) / 2 + e * μ / 8 * (lg ‖g z‖₊ / q + 1) + η * ∑ l, (lg (ρ l z) - lg (ρ l x)), ?_, ?_,
    fun z i => ⟨by linarith [A' i, B i, G i, spread_nonneg (piece i)], fun l k => ?_, fun y k => by simpa [size y k, mul_div_cancel₀] using (base ⟨y, k⟩).2 z (s₂ i)⟩,
    c₂.mono fun z i k => or_iff_not_imp_right.2 fun n => ?_⟩
  · have t : ∀ j, τ j ∈ logs V := Sum.rec (fun j => mem_logs (Readable.coord (v := v.over c) (read.subset s₀) j) ⟨_, negPower_pos μ, fun z i => ((piece i).2.1 j).1⟩)
      fun y => logs_anti s₂ (base y).1
    exact logs_congr (add_mem (add_mem (Submodule.smul_mem _ (e / 2) (sum_mem (t := .univ) fun j _ => t j)) (Submodule.smul_mem _ (e * μ / 8)
      (add_mem (Submodule.smul_mem _ (q : ℝ)⁻¹ (mem_logs ((Modulus.of_analytic an).subset s₀) ⟨_, negPower_pos _, fun z i => (s₁ (s₂ i)).2⟩)) (const_mem_logs 1))))
      (Submodule.smul_mem _ η (sum_mem (t := .univ) fun l _ => (wall l).1))) fun z _ => by
        simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; ring
  · rintro z i ⟨⟨zT, gen⟩, same', size'⟩
    have t : ∀ j, τ j z = 0 := Sum.rec (fun j => by simp [τ, show ‖(v.over c).coord j z‖₊ = 1 by simpa using gen.2.1 j]) fun y =>
      sub_eq_zero.2 (congrArg lg ((size' y y.2).trans (size y y.2).symm))
    simp only [t, fun l => show ρ l z = ρ l x from (same' l).trans (same l).symm]; grw [← neg_le_log₂ (gT z (s₀ i) zT)]; simp [pq.ne']
  · grw [ρx ⟨l, k⟩, (wall _).2 z i, ((sub (s₀ i)).2 l.1).1]; exact (div_mul_cancel₀ _ ((negPower_pos _).trans_le ((sub (s₀ i)).2 _).1).ne').le
  have a := A' i; have b := B i; have g₀ := G i; have pos := spread_nonneg (piece i); have := mul_nonneg pe.le pos; have := mul_pos pe p'
  have far (j) : -(μ / 2 : ℝ) < τ j z := lt_of_mul_lt_mul_left (by linarith [A i j]) pe.le
  obtain ((k | k) | ⟨y, k⟩) | ⟨l, k⟩ := k
  · have : e * μ ≤ μ := mul_le_of_le_one_left p'.le (he ▸ le_mul_of_one_le_right pe.le (mod_cast Nat.add_pos_left Fintype.card_pos N))
    exact ⟨k, exists_margin (piece i) fun j => abs_lt.2 ⟨lt_trans (by linarith) (far (.inl j)), by linarith [lg_coord_le_spread (piece i) j]⟩⟩
  · simp only [k, log_negPower, Rat.cast_mul, Rat.cast_ofNat, neg_div, mul_div_cancel_right₀ _ pq.ne'] at n; exfalso; linarith
  · exact ((far (.inr y)).not_ge k).elim
  · have := mul_le_mul_of_nonneg_left ((sum_le_add (N := W.card) (ρle i) (abs_nonneg _) (by simp) l).trans
      ((sub_le_self _ (abs_nonneg _)).trans (add_le_add_left k _))) pη.le
    exfalso; linarith

end SteinbergForms.Filling.Schwarz
