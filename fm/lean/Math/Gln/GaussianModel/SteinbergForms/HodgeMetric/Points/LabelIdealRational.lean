import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.GaussVertices
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.PeakExistence

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Filling.FilledFibreForms
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open scoped NNReal

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Ω K : Lin} [Tensor Ω] [Tensor K] [ValuedField K] {Y : Filling.Fibre n K} {G : Type} [Group G] {T : Y.Toric G}
  {D E : Filling.Divisor n} {A U U' : Set Y.Pt} {e f : Y.Pt → Bop K} {b w : Fin 2 → ℝ} {c r t ε : ℝ} {R : Set (Y.Pt → Bop K)} {k : SubField K} {φ : Y.Pt → SitedFieldEmbedding Ω K}

omit [n.AtLeastTwo] in
theorem rk_frame_le (p : 0 ≤ t) (h : deg D ≤ t • deg E) : rk (Y.frame D) ≤ t ^ (2 * (n - 1)) * rk (Y.frame E) := by
  rw [Y.rk_frame, Y.rk_frame, mul_left_comm, ← Filling.Divisor.volume_smul p]
  exact mul_le_mul_of_nonneg_left (Filling.Divisor.volume_le (by simpa)) Y.unit_pos.le

theorem IsLabel.len_peak (h : IsLabel T A e b c) (p : 0 ≤ r) {B} (k : IsPeak (ray T r) U U' c (c * ε) (std n w) B)
    (u : (ray T r).mean.prob (Aᶜ \ U) ≤ ε) (u' : (ray T r).mean.prob (A \ U') ≤ ε) :
    let S := above (ray T r) _ 0 ⊓ productValuationModule (ray T r) (std n w) (std n b) e c
    len (B ⊔ above (ray T r) _ c) S + len S (B ⊔ above (ray T r) _ c) ≤ 6 * (c * ε) * rk (Y.frame (std n w + std n b)) := by
  intro S
  have c0 := h.pos.le
  have e0 := mul_nonneg c0 ((Weight.prob_nonneg ..).trans u)
  have d := Filling.Divisor.deg_nonneg (Filling.Divisor.std_nonneg (n := n) h.nonneg)
  have lo : above (ray T r) _ c ≤ S := le_inf (above_mono _ c0) (h.above_le p)
  have hi : S ≤ _ := inf_le_left
  have k₁ := k.1
  have wi := above_within (ray T r) (std n w) 0 c
  have val : ∀ᶠ y in (ray T r).mean.ae, lenIn 0 c (e y) = A.indicator (fun _ => c) y := (h.values p).mono fun y ⟨u, v⟩ => by
    by_cases m : y ∈ A; exacts [by simp [lenIn, u m, m, len_ball_ball c0], (len_of_le (inf_le_left.trans (v m))).trans (by simp [m])]
  have a₁ := (k.2 h.form d (h.le_ball p) c ⟨c0, le_rfl⟩).2
  rw [Weight.congr_ae _ (g := (A \ U').indicator fun _ => c) (val.mono fun y e => by by_cases m : y ∈ U' <;> by_cases a : y ∈ A <;> simp [m, a, e]),
    Weight.indicator_const, ← len_inf_of_le k₁, inf_comm, ← len_sup_of_le lo] at a₁
  have a₂ := (k.2 .one (by simp) (by simp) c ⟨c0, le_rfl⟩).1
  rw [productValuationModule_zero_one, ← len_sup, show (fun y => lenIn 0 c ((1 : Y.Pt → Bop K) y)) = fun _ => c by simp [lenIn, len_ball_ball c0], Weight.indicator_const] at a₂
  have a₃ := (ray T r).le_len_act (((ray T r).vanishes_iff_ae (h.form.acts (std n w)).1).2 (by simpa using h.le_ball p)).integral h.form.2 c
  rw [FilledFibreForms.len_act_eq _ _ _ (within_twist_iff.2 ((ray T r).act_within (h.form.acts _))), ← len_inf_of_le ((ray T r).lattice_le_sub _), inf_comm] at a₃
  replace a₃ : rk (Y.frame (std n w)) * ((ray T r).mean.prob A * c) ≤ len (above (ray T r) _ 0) (productValuationModule (ray T r) (std n w) (std n b) e c) := by
    simpa only [Frames.List.depth, Frames.List.length, above, productValuationModule, map_add, map_sub, height_std, add_zero, sub_zero, neg_zero, twist_zero,
      Weight.congr_ae _ val, Weight.indicator_const] using a₃
  have a₄ := len_add lo hi wi
  rw [len_above _ c0, ValuedField.len_inf] at a₄
  have a₅ := len_sub_len_of_le lo (le_sup_right (a := B))
  have a₆ : 1 - (ray T r).mean.prob A - ε ≤ (ray T r).mean.prob U := by
    linarith [(ray T r).mean.prob_inter_add_diff Aᶜ U, (ray T r).mean.prob_compl A, (ray T r).isMean.1, (ray T r).mean.prob_mono (Aᶜ.inter_subset_right (t := U))]
  grw [← a₆] at a₂
  grw [u'] at a₁
  · have := rk_frame_le (Y := Y) (D := std n w) (E := std n w + std n b) zero_le_one (by simpa using h.nonneg)
    rw [one_pow, one_mul] at this; nlinarith
  all_goals exact rk_nonneg _

variable (T k φ A) in
def Recognised : Prop := ∀ ε > 0, ∃ l m, Separates k (1 / 2) l m ∧ ∀ U ∈ l, ∀ U' ∈ m, ∃ᶠ r in atTop,
  (ray T r).mean.prob (Aᶜ \ φ ⁻¹' U) ≤ ε ∧ (ray T r).mean.prob (A \ φ ⁻¹' U') ≤ ε

variable (T R) in
def NearBuilt (D E : Filling.Divisor n) (e : Y.Pt → Bop K) (c ε : ℝ) : Prop := ∃ X, Built T R D X ∧ X ∈ Set.Icc (above (ray T 0) D c) (above (ray T 0) D 0) ∧
  len X (productValuationModule (ray T 0) D E e c) + len (above (ray T 0) D 0 ⊓ productValuationModule (ray T 0) D E e c) X ≤ ε

namespace IsLabel

variable (h : IsLabel T A e b c)
include h

theorem grid {x : ℝ≥0} {N Q : ℕ} [NeZero Q] [NeZero N] {b'} (k : IsLabel T A f b' (Q * c)) (p : 0 ≤ r) (xr : x * r = Q * c) (w0 : 0 ≤ w) (far : ∀ k, (w + b) k ≤ x)
    {S} (s : Built T R (std n fun k => w k + n * x * (N + 1)) S) (lo : above (ray T r) _ (Q * c) ≤ S) (hi : S ≤ above (ray T r) _ 0) :
    let S' := above (ray T r) _ 0 ⊓ productValuationModule (ray T r) _ (std n b') f (Q * c)
    ∃ D ∈ toric n, deg D = w ∧
      NearBuilt T R D (std n b) e c ((len S S' + len S' S) / (N ^ (2 * (n - 1)) * Q) + (c + r * ∑ k, (w + b) k) / Q * rk (Y.frame (std n w))) := by
  obtain ⟨I, _, α, κ, card, bd, lev, sep⟩ := exists_grid (n := n) x N Q
  have : Nonempty I := Fintype.card_pos_iff.1 (card ▸ NeZero.pos _)
  have Q0 : (0 : ℝ) < Q := mod_cast NeZero.pos Q
  have bd' (i k) : ∑ l, (α i k l : ℝ) ≤ n * (x * N) := mod_cast (bd i k).2
  let β (i k) := α i k + Pi.single 0 (n * (x * N) - ∑ l, α i k l + n * x)
  have ht (i) {β : Fin 2 → Fin n → ℝ≥0} (e : ∀ k, ∀ l ≠ 0, β k l = α i k l) : (ray T r).height (zeros β) = κ i * c := by
    have : ∑ k, ∑ l, (α i k l : ℝ) = x * (κ i / Q) := by simpa using congr(($(lev i) : ℝ))
    rw [height_zeros, Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl (g := fun l => (α i k l : ℝ)) fun l _ => by split <;> simp [*], this]
    field_simp; linear_combination κ i * xr
  obtain ⟨D, t, d, X, u, m, l⟩ := h.layer (α := α) (β := β) (κ := κ) (τ := (Q : ℝ)⁻¹) k p x.2 ⟨by positivity, Nat.cast_inv_le_one _⟩ (by field_simp) xr w0
    (fun i => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finsupp.single_mono (NNReal.coe_le_coe.2 le_self_add))
    (fun i k => by simp [deg_zeros]; linarith [bd' i k, show 0 ≤ w k from w0 k])
    (fun i => funext fun k => by simp [deg_zeros, β, Finset.sum_add_distrib, NNReal.coe_sub (bd i k).2]; ring)
    (fun i => ⟨ht i fun _ _ _ => rfl, ht i (by simp +contextual [β])⟩)
    (fun i j d e => let ⟨k, l, o, u⟩ := sep i j d e; ⟨k, l, by grw [far]; simpa [β, o] using NNReal.coe_le_coe.2 u⟩) s lo hi
  refine ⟨D, t, d, X, u, m, ?_⟩
  rw [inv_mul_eq_div, card] at l
  have z : 0 ≤ (c + r * ∑ k, (w + b) k) / Q := div_nonneg (add_nonneg h.pos.le (mul_nonneg p (Finset.sum_nonneg fun k _ => add_nonneg w0 h.nonneg k))) Q0.le
  generalize (c + r * ∑ k, (w + b) k) / Q = δ at l z ⊢
  have a := len_eq_of_le_right X (productValuationModule_anti (ray T 0) (sub_le_self c z)) ((above_within ..).mono m.2 (h.above_le le_rfl))
  have := len_le_mul_rk (Y := X ⊓ productValuationModule (ray T 0) D (std n b) e (c - δ)) (Z := productValuationModule (ray T 0) D (std n b) e c) z (by grw [inf_le_right]; simp)
  grw [span_le_iff.2 (inf_le_left.trans (m.2.trans (Points.above_le _))), rk_frame_le (D := D) (E := std n w) zero_le_one (by simp [d]), one_pow, one_mul] at this
  push_cast at l; linarith

theorem exists_narrow (a : Recognised T A k φ) (s : ∀ r > 0, Spanning k φ R {ray T r} atTop) (w0 : 0 ≤ w) (p : 0 < ε) :
    ∃ D ∈ toric n, deg D = w ∧ NearBuilt T R D (std n b) e c ε := by
  have c0 := h.pos
  have W : 0 ≤ ∑ k, (w + b) k := Finset.sum_nonneg fun k _ => add_nonneg w0 h.nonneg k
  obtain ⟨x, small, x0, far⟩ := (((tendsto_id.const_div_atTop (c * (c + ∑ k, (w + b) k) * rk (Y.frame (std n w)))).eventually_le_const (half_pos p)).and
    ((eventually_gt_atTop 0).and (eventually_all.2 fun k => eventually_ge_atTop ((w + b) k)))).exists
  let F := std n fun k => 2 * (w k + n * (x + c) * 2)
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt (half_pos p) (6 * c * rk (Y.frame F))
  obtain ⟨l, m, sep, a⟩ := a δ δ0
  obtain ⟨U, u, U', u', peak⟩ := sep.peaks (φ := φ)
  obtain ⟨r, ⟨u, u'⟩, r1⟩ := ((a U u U' u').and_eventually (eventually_ge_atTop 1)).exists
  have r0 := one_pos.trans_le r1
  obtain ⟨Q, Q0, lo, hi⟩ : ∃ Q : ℕ, Q ≠ 0 ∧ x ≤ Q * c / r ∧ Q * c / r ≤ x + c := ⟨⌈x * r / c⌉₊, by positivity, by grw [← Nat.le_ceil]; field_simp; rfl, by
    grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; nlinarith⟩
  obtain ⟨y, ey⟩ : ∃ y : ℝ≥0, Q * c / r = y := ⟨⟨_, x0.le.trans lo⟩, rfl⟩
  rw [ey] at lo hi
  have y0 := x0.trans_le lo
  have n0 : (0 : ℝ) < n := mod_cast NeZero.pos n
  obtain ⟨N, ⟨⟨_, B, _, P, peak⟩, wide⟩, N0⟩ := (((tendsto_atTop.2 fun z => eventually_all.2 fun k => (tendsto_atTop_add_const_left _ (w k)
    ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop (mul_pos n0 y0))).eventually_ge_atTop (z k) :
      Tendsto (fun (N : ℕ) k => w k + n * y * (N + 1)) atTop atTop).eventually
        ((peak (s r r0) (Q * c) (by positivity) (Q * c * δ) (by positivity)).and (eventually_ge_atTop (Q • b)))).and (eventually_ne_atTop 0)).exists
  have := NeZero.mk Q0
  have := NeZero.mk N0
  have N1 : (1 : ℝ) ≤ N := mod_cast NeZero.one_le
  obtain ⟨D, t, d, X, i, j, l⟩ := h.grid (h.pow Q0) r0.le (by rw [← ey]; field_simp) w0 (fun k => (far k).trans lo)
    ((P.built T (.above (std_toric _) (fun _ => r) 0)).sup (.above (std_toric _) _ _)) le_sup_right (sup_le (P.le_above _) (above_mono _ (by positivity)))
  refine ⟨D, t, d, X, i, j, l.trans ((add_le_add (le_trans ?_ tiny.le) (le_trans ?_ small)).trans_eq (add_halves ε))⟩
  · refine (div_le_div_of_nonneg_right ((h.pow Q0).len_peak r0.le (peak _ rfl) u u') (by positivity)).trans ?_
    grw [rk_frame_le (E := F) N.cast_nonneg fun k => ?_]
    · field_simp; rfl
    have := wide k
    simp only [F, map_add, Filling.Divisor.deg_std, Pi.add_apply, Pi.smul_apply _ (fun _ => _ * _), smul_eq_mul] at this ⊢
    grw [this, ← hi]; nlinarith [mul_pos n0 y0, show 0 ≤ w k from w0 k]
  have := rk_nonneg (Y.frame (std n w))
  rw [mul_div_right_comm, id]; gcongr ?_ * _
  grw [lo, ← ey]; field_simp; nlinarith

theorem act_le (a : Y.Acts D E f) (i : ∀ᶠ y in (ray T 0).mean.ae, (f y).lattice ≤ ball 0) : (∀ t, (Y.act D E f).act (above (ray T 0) D t) ≤ above (ray T 0) E t) ∧
    (Y.act D E f).act (above (ray T 0) D 0 ⊓ productValuationModule (ray T 0) D (std n b) e c) ≤ productValuationModule (ray T 0) E (std n b) e c := by
  have o : IsForm Y.toFrames _ f := ⟨a.1, a.2⟩
  refine ⟨fun t => act_le_iff.2 ?_, act_le_iff.2 ((h.le_productValuationModule' (c' := c) (h.form.mul o) le_rfl (by simp) ?_).trans ((preact_vanishingModule_eq_mul _ h.form a (h.form.mul o)).ge.trans inf_le_right))⟩
  · exact (above_le_vanishingModule _ o i).trans (by simpa only [one_mul, productValuationModule_zero_one] using (preact_vanishingModule_eq_mul (ray T 0) (t := t) .one a (by simpa using o)).ge.trans inf_le_right)
  filter_upwards [i, h.values le_rfl, h.le_ball le_rfl] with y i u v
  rw [Pi.mul_apply, Bop.lattice_mul]
  exact ⟨(act_mono _ i).trans v, fun m => (act_mono _ i).trans (u.2 m)⟩

theorem nearBuilt (a : Recognised T A k φ) (s : ∀ r > 0, Spanning k φ R {ray T r} atTop)
    (u : ∀ E ∈ toric n, deg E = 0 → ∃ f ∈ R, ∃ g, Y.Inverse E f g ∧ Off Y.sites f ∧ Off Y.sites g) (t : D ∈ toric n) (d : 0 ≤ deg D) (p : 0 < ε) :
    NearBuilt T R D (std n b) e c ε := by
  obtain ⟨E, t', d, X, x, ⟨lo, hi⟩, l⟩ := h.exists_narrow a s d p
  obtain ⟨f, m, g, i, o, o'⟩ := u _ (sub_mem t t') (by simp [d])
  have F : Y.Acts E D f := ⟨i.1.1, o⟩
  have G : Y.Acts D E g := .of_mem i.2.1 o'
  have int {D f} (t : D ∈ toric n) (i : Y.Integral D f) : ∀ᶠ y in (ray T 0).mean.ae, (f y).lattice ≤ ball 0 := by
    rw [← Fibre.integral_iff, ← ray_zero T] at i; simpa [height_ray T t 0] using i.vanishes.ae
  obtain ⟨f₁, f₂⟩ := h.act_le F (int (sub_mem t t') i.1)
  obtain ⟨g₁, g₂⟩ := h.act_le G (int (neg_mem (sub_mem t t')) i.2)
  have inv {M N} (m : M ≤ sub (Y.frame D)) (l : (Y.act D E g).act M ≤ N) : M ≤ (Y.act E D f).act N := by
    grw [← l, ← act_comp, ← F.act_mul G, Y.gauss.act_congr (F.mul G) (.one le_rfl) i.mul, ← inf_eq_right.2 m, ← act_sub, ← act_inf_preact, act_act le_rfl le_rfl]
  have w : X ≲ above (ray T 0) E 0 ⊓ productValuationModule (ray T 0) E (std n b) e c := hi.within.inf ((above_within ..).mono hi (h.above_le le_rfl))
  have w' : above (ray T 0) E 0 ⊓ productValuationModule (ray T 0) E (std n b) e c ≲ X := (above_within ..).mono inf_le_left lo
  refine ⟨_, x.act t (.inr m) F, ⟨inv (Points.above_le _) ((g₁ c).trans lo), (act_mono _ hi).trans (f₁ 0)⟩, le_trans (add_le_add ?_ ?_) l⟩
  · exact (len_mono_right _ f₂ (w.act _)).trans ((len_act_le _ _ _ w).trans_eq (by rw [inf_comm, len_inf_of_le hi]))
  exact (len_mono_left (inv (inf_le_left.trans (Points.above_le _)) (le_inf ((act_mono _ inf_le_left).trans (g₁ 0)) g₂)) _ (w'.act _)).trans (len_act_le _ _ _ w')

end IsLabel

end SteinbergForms.Cover.Points
