import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.VolumeExhaustion

noncomputable section

namespace SteinbergRankThree.Hodge.Family
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {X Y Z M : ℕ → Sys Ω}

theorem frequently_serre (x : 𝓕.Rational X) (p : 0 < 𝓕.vol X) : ∃ᶠ k in 𝓕.slow, ∀ W, (𝓕.scale k).IsPencil W (fun n => X n ^ k n) →
    ∃ G S, (𝓕.scale k).Rational G ∧ (𝓕.scale k).IsCut 1 W G S 1 := Form.serre x p

theorem inter_comm (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : 𝓕.inter X Y = 𝓕.inter Y X := by
  suffices ∀ {X Y}, 𝓕.Rational X → 𝓕.Rational Y → 𝓕.inter X Y ≤ 𝓕.inter Y X from (this x y).antisymm (this y x)
  intro X Y x y
  obtain ⟨H, h, p⟩ := 𝓕.exists_vol_pos
  refine (ge_of_tendsto ((tendsto_const_div_atTop_nhds_zero_nat (𝓕.inter Y H)).const_add (𝓕.inter Y X))
    ((eventually_gt_atTop 0).mono fun i z => ?_)).trans_eq (add_zero _)
  have m := (x.pow i).mul h
  have a : 𝓕.inter (X ^ i * H) Y ≤ 𝓕.inter Y (X ^ i * H) := ge_of_tendsto (tendsto_inter y m) ((eventually_gt_atTop 0).mono fun j z => by
    have := Form.vol_add_le (y.pow j) m (p.trans_le (by rw [mul_comm]; exact (covers_mul h.over (x.pow i).over).vol_le (h.mul (x.pow i)) h.over))
    rw [inter_pow m y, mul_comm _ (Y ^ j)] at this
    rw [le_div_iff₀ (by positivity)]
    linarith [vol_nonneg m])
  have b := (incl_mul (X ^ i) h.over).inter_le (x.pow i) m y
  rw [inter_mul y (x.pow i) h, inter_pow y x] at a
  rw [inter_pow_left x y] at b
  linear_combination (norm := (apply le_of_eq; field)) (a + b) / (i : ℝ)

theorem mul_inter (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (z : 𝓕.Rational Z) : 𝓕.inter (X * Y) Z = 𝓕.inter X Z + 𝓕.inter Y Z := by
  rw [inter_comm (x.mul y) z, inter_mul z x y, inter_comm z x, inter_comm z y]

theorem vol_mul (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : 𝓕.vol (X * Y) = 𝓕.vol X + 2 * 𝓕.inter X Y + 𝓕.vol Y := by
  rw [← inter_self (x.mul y), mul_inter x y (x.mul y), inter_mul x x y, inter_mul y x y, inter_self x, inter_self y, inter_comm y x]; ring

theorem exists_nearly_null {ε : ℝ} (x : 𝓕.Rational X) (m : 𝓕.Rational M) (p : 0 < 𝓕.vol M) (e : 0 < ε) : ∃ᶠ k in 𝓕.slow, ∃ O Z,
    (𝓕.scale k).Rational O ∧ 𝓕.HasShare Z (O * fun n => X n ^ k n) 1 ∧ (𝓕.scale k).inter (fun n => M n ^ k n) O ≤ ε ∧
      (𝓕.scale k).vol Z ≤ ε ∧ 𝓕.inter M X - ε ≤ (𝓕.scale k).inter (fun n => M n ^ k n) Z ∧
        ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, V.Narrow (O n ^ j) (ε * j * (𝓕.scale k).unit n) ε := by
  obtain ⟨j, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (127 / 128 : ℝ)) (by norm_num) (by norm_num)).mul_const
    (𝓕.vol X)).eventually_le_const (u := ε / 2) (by simpa)).exists
  refine (Form.frequently_absorbs_pow x m p (half_pos e) j).mp ?_
  filter_upwards [x.slow_pure, slow_inter m x] with k ⟨_, v⟩ i ⟨O, Z, o, s, d, a, b, c⟩
  rw [v] at b
  exact ⟨O, Z, o, hasShare_scale.1 s, by linarith, by linarith, by linarith, a.mono fun j a => a.mono fun n a =>
    a.mono (mul_le_mul_of_nonneg_right (by grw [half_le_self e.le]) (unit_pos _ n).le) (half_le_self e.le)⟩

theorem Null.inter_eq (y : 𝓕.Null Y) (x : 𝓕.Rational X) : 𝓕.inter X Y = 0 := by simp [inter, y.vol_mul (x.pow _)]

theorem inter_prod {α : Type*} {s : Finset α} {X : α → ℕ → Sys Ω} (m : 𝓕.Rational M) (r : ∀ a ∈ s, 𝓕.Rational (X a)) :
    𝓕.inter M (∏ a ∈ s, X a) = ∑ a ∈ s, 𝓕.inter M (X a) := by
  induction s using Finset.cons_induction with
  | empty => exact Null.one.inter_eq m
  | cons a s _ h =>
    rw [Finset.forall_mem_cons] at r
    rw [Finset.prod_cons, Finset.sum_cons, inter_mul m r.1 (.prod r.2), h r.2]

theorem PositivePartCovers.inter_nonneg {α : Type} {s : Finset α} {c} {X : α → ℕ → Sys Ω} (h : 𝓕.PositivePartCovers s c X) (r : ∀ a ∈ s, 𝓕.Rational (X a))
    (m : 𝓕.Rational M) : 0 ≤ ∑ a ∈ s, c a * 𝓕.inter M (X a) := by
  refine le_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (-∑ a ∈ s, 𝓕.inter M (X a))) ((eventually_gt_atTop 0).mono fun t z => ?_)
  have lim (e : α → ℕ) := tendsto_inter m (Rational.prod fun a i => (r a i).pow (e a))
  have := le_of_tendsto_of_tendsto' (lim fun a => ⌈-(t * c a)⌉₊) (lim fun a => ⌈⌈-(t * c a)⌉₊ + t * c a⌉₊) fun j =>
    div_le_div_of_nonneg_right (sub_le_sub_right (h.vol_le r (m.pow j) t.cast_nonneg fun _ _ => Nat.le_ceil _) _) (by positivity)
  rw [inter_prod m fun a i => (r a i).pow _, inter_prod m fun a i => (r a i).pow _, ← sub_nonneg, ← Finset.sum_sub_distrib] at this
  rw [div_le_iff₀ (by positivity), neg_le_iff_add_nonneg, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine this.trans (Finset.sum_le_sum fun a i => ?_)
  rw [inter_pow m (r a i), inter_pow m (r a i)]
  linear_combination mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (neg_le_iff_add_nonneg.1 (Nat.le_ceil (-(t * c a))))).le
    (Family.inter_nonneg m (r a i))

end SteinbergRankThree.Hodge.Family
