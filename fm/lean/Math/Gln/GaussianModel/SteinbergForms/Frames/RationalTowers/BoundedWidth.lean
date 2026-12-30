import Gln.GaussianModel.SteinbergForms.Frames.Width.SystemWidth
import Gln.GaussianModel.SteinbergForms.Frames.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Tower.RandomDivisor

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell
open SteinbergRankThree.Pads (tower bulk summable_bulk)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {T : Frame Ω G P} {α : Cell G} {X Y : Sys Ω} {Z : ℝ → Sys Ω} {ε δ : ℝ} {w w' : Width}

theorem Cell.thin_below {p : Cell G → Prop} (h : ∀ᶠ α in G.thin, p α) : ∀ᶠ α in G.thin, ∀ β ≤ α, β ≠ 0 → p β :=
  let ⟨V, m, δ, d, h⟩ := Cell.eventually_thin.1 h
  Cell.eventually_thin.2 ⟨V, m, δ, d, fun _ _ s l _ le z => h _ z ((supp_subset le).trans s) fun i => (peak_mono le i).trans (l i)⟩

namespace Variety.Var

theorem Has.into_of_lt (h : v.Has ε w α X) (k : v.Corrects) (m : T ∈ v.frames) (f : S.Fits T α) (l : ∀ i, T.width i < w i) (e : ε < δ) :
    Into v.const δ (v.pad T α) X := by
  obtain ⟨η, a, b⟩ := exists_between e
  obtain ⟨T', m', rfl, -, i⟩ := h.into η a
  simpa using (k.widen m m' f h.ne_zero l _ (sub_pos.2 b)).trans i

theorem Has.narrow (h : v.Has ε w α X) (k : v.Corrects) (p : w'.Pos) (f : S.bound • α.peak ≤ w') (l : ∀ i, w' i < w i) : v.Has ε w' α X := by
  obtain ⟨T, m, rfl⟩ := v.exists_frame p
  obtain ⟨_, -, -, g, -⟩ := h.into _ (lt_add_one ε)
  exact has_of_into m ⟨v.subset m, g.small, f⟩ h.ne_zero h.over fun _ => h.into_of_lt k m ⟨v.subset m, g.small, f⟩ l

theorem Corrects.has_tower (k : v.Corrects) (τ : Scaling G) : ∀ᶠ ε₀ in 𝓝[>] 0, ∀ᶠ γ : Cell G in G.thin, ∀ᶠ r : ℕ in atTop, ∀ᶠ β : Cell G in G.thin,
    ∀ {c : ℝ} {Z : ℝ → Sys Ω} {Y}, 0 < c → (∀ w > 0, v.Has ε₀ (w • τ.scale) (w • τ.app γ) (Z w)) →
      v.Has (2⁻¹ ^ r) (c • (r + 1 : ℝ) • τ.scale) (c • τ.app β) Y → ∀ J,
        v.Has (9 * 2⁻¹ ^ r) ((c * 2 ^ J) • τ.scale) (c • τ.app β) (tower Z (c * 2 ^ J) (range (J + 1)) ((.C r + .X) ^ 2) * Y) := by
  obtain ⟨ε₁, p₁, r₀, step⟩ := k.step
  have χ := τ.scale_pos
  have turn := (tendsto_scale_thin χ.inv).comp τ.tendsto_app_thin
  have same {s : ℝ} (p : 0 < s) (α : Cell G) : (s • τ.scale) • τ.scale⁻¹ • α = s • α := by rw [← smul_scale p, scale_inv χ]
  filter_upwards [Ioc_mem_nhdsGT p₁] with ε₀ e₀
  filter_upwards [turn.eventually step] with γ step
  filter_upwards [eventually_gt_atTop r₀] with r big
  filter_upwards [thin_below (turn.eventually step), Cell.thin_ne_zero, τ.tendsto_app_thin.eventually (thin_peak_le (χ.smul (inv_pos.2 S.bound_pos)))]
    with β step β0 low c Z Y q z y J
  let H (ε a : ℝ) X := ∃ b ≥ a, v.Has ε (b • τ.scale) (c • τ.app β) X
  have next {n σ ε a X} (l : r ≤ n) (s : c ≤ σ) (h : H ε a X) (wide : n / 8 * σ ≤ a) : H (ε + 2 * 2⁻¹ ^ n) (a + n / 2 * σ) (Z σ ^ n * X) := by
    obtain ⟨b, le, h⟩ := h
    have p := q.trans_le s
    have t := step ((c / σ) • β) (by simpa using Cell.smul_le_smul ((div_le_one p).2 s) β) (area_pos.1 (by have := area_pos.2 β0; simp; positivity))
      n (by omega) (ε := ε) (X := Z σ) (Y := X) (w := b • τ.scale) (χ.smul p) (by rw [_root_.smul_smul]; exact smul_le_smul_of_nonneg_right (wide.trans le) χ.le)
    simp only [Function.comp, same p, τ.app_smul, Cell.smul_smul p, mul_div_cancel₀ _ p.ne', _root_.smul_smul, ← add_smul] at t
    exact ⟨_, by linarith, t ((z σ p).mono e₀.2) h⟩
  have mono {ε δ a b X X'} (h : H ε a X) (e : ε ≤ δ) (l : b ≤ a) (x : X = X') : H δ b X' := h.imp fun _ h => ⟨l.trans h.1, x ▸ h.2.mono e⟩
  have more {ε a σ X} {n n' : ℕ} (p : 0 < σ) (h : H ε a (Z σ ^ n * X)) (l : n ≤ n') : H ε a (Z σ ^ n' * X) := h.imp fun _ h =>
    ⟨h.1, by simpa only [← mul_assoc, ← _root_.pow_add, Nat.sub_add_cancel l] using h.2.mul_left ((z σ p).over.pow (n' - n))⟩
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 (by omega)
  have foot n (l : r ≤ n) : H (5 * 2⁻¹ ^ r - 4 * 2⁻¹ ^ n) (c * (n + 1)) (Z c ^ n ^ 2 * Y) := by
    induction n, l using Nat.le_induction with
    | base => exact more (n := 0) q (mono ⟨_, le_rfl, _root_.smul_smul c (r + 1 : ℝ) τ.scale ▸ y⟩ (by linarith) le_rfl (by simp)) (by omega)
    | succ n l ih =>
      have : (1 : ℝ) ≤ n := r1.trans (mod_cast l)
      refine more (n := n + 1 + n ^ 2) q (mono (next (n := n + 1) (by omega) le_rfl ih (by push_cast; nlinarith)) ?_ (by push_cast; nlinarith)
        (by rw [← mul_assoc, ← _root_.pow_add])) (by nlinarith)
      rw [_root_.pow_succ]; linarith [pow_pos (show (0 : ℝ) < 2⁻¹ by simp) n]
  have up : ∀ n ≥ r, H (5 * 2⁻¹ ^ r + 4 * 2⁻¹ ^ n) (c * 2 ^ J * (n + 1)) (tower Z (c * 2 ^ J) (range (J + 1)) ((.C n + .X) ^ 2) * Y) := by
    induction J with
    | zero => exact fun n l => mono (foot n l) (by linarith [pow_pos (show (0 : ℝ) < 2⁻¹ by simp) n]) (by simp) (by simp [tower])
    | succ J ih =>
      intro n l
      have : 0 ≤ c * 2 ^ J := by positivity
      have n0 := n.cast_nonneg (α := ℝ)
      refine mono (more (n' := n ^ 2) (by positivity) (next (σ := c * 2 ^ (J + 1)) l (le_mul_of_one_le_right q.le (one_le_pow₀ one_le_two))
        (ih (n + 1) (by omega)) (by push_cast; rw [_root_.pow_succ]; nlinarith)) (by nlinarith)) (le_of_eq (by ring)) (le_of_eq (by push_cast; ring)) ?_
      rw [← mul_assoc, tower, tower, prod_range_succ' _ (J + 1), mul_comm (∏ _ ∈ _, _)]
      simp [_root_.pow_succ (2 : ℝ), ← mul_assoc, mul_div_mul_right, add_assoc, add_comm 1]
  obtain ⟨b, l, h⟩ := up r le_rfl
  have p : 0 < c * 2 ^ J := by positivity
  refine (h.narrow k (χ.smul p) (fun i => ?_) fun i => mul_lt_mul_of_pos_right (by nlinarith) (χ i)).mono (by linarith)
  have low := (le_inv_mul_iff₀ S.bound_pos).1 (low i)
  simp only [peak_smul, max_eq_left q.le, Pi.smul_apply, smul_eq_mul]
  have := χ i
  grw [mul_left_comm, low, ← one_le_pow₀ (n := J) one_le_two, mul_one]

omit [IsRich Ω]

theorem Within.prod {I : Type*} {s : Finset I} {ε a : I → ℝ} {X : I → Sys Ω} (h : ∀ i, v.Within (ε i) (a i) (X i)) :
    v.Within (∑ i ∈ s, ε i) (∑ i ∈ s, a i) (∏ i ∈ s, X i) := by
  induction s using Finset.cons_induction with
  | empty => exact .one
  | cons i s _ k => simpa only [sum_cons, prod_cons] using (h i).mul k

variable (v) in
def HasPolynomialWidth (Z : ℝ → Sys Ω) : Prop := ∃ C : ℕ, ∀ x ≥ (2 : ℝ), ∀ s > 0, v.Within x⁻¹ (s * x ^ C) (Z s)

namespace HasPolynomialWidth

theorem one : v.HasPolynomialWidth fun _ => 1 := ⟨0, fun _ _ _ _ => Within.one.mono (by positivity) (by positivity)⟩

theorem mul {Z'} : v.HasPolynomialWidth Z → v.HasPolynomialWidth Z' → v.HasPolynomialWidth fun s => Z s * Z' s := fun ⟨C, h⟩ ⟨D, k⟩ => ⟨2 * (C + D) + 1, fun x l s p => by
  have two : 2 ≤ x ^ 2 := by nlinarith
  refine ((h _ two s p).mul (k _ two s p)).mono (by field_simp; linarith) ?_
  grw [_root_.pow_succ x (2 * _), pow_mul, pow_le_pow_right₀ (by linarith) (C.le_add_right D), pow_le_pow_right₀ (m := D) (by linarith) (D.le_add_left C)]
  linear_combination s * (x ^ 2) ^ (C + D) * l⟩

variable (h : v.HasPolynomialWidth Z)
include h

open Polynomial in
theorem exists_tower : ∃ c : ℕ, ∀ (f : ℕ[X]) (k : ℕ) (I), 0 < k → ∀ s > 0,
    v.Within (k : ℝ)⁻¹ (s * bulk I (f * (C k * (f + 1) * ((.X + 1) * (.X + 2))) ^ c)) (tower Z s I f) := h.imp fun c h f k I q s p => by
  have k1 : (1 : ℝ) ≤ k := mod_cast q
  refine (Within.prod fun i : ℕ => (h (k * ((f.eval i : ℕ) + 1) * ((i + 1) * (i + 2))) ?_ (s / 2 ^ i) (by positivity)).pow (f.eval i)).mono ?_ ?_
  · grw [ge_iff_le, ← k1, ← Nat.cast_nonneg (f.eval i), ← Nat.cast_nonneg i]; simp
  · obtain ⟨n, sub⟩ := I.exists_nat_subset_range
    refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans <| le_trans (sum_le_sum fun i _ => ?_) <|
      (sum_range_sub' (fun i => (k : ℝ)⁻¹ / (i + 1)) n).trans_le (by simp; positivity)
    push_cast; field_simp; linarith
  · rw [bulk, mul_sum]; exact sum_le_sum fun i _ => le_of_eq (by simp; ring)

theorem tower_le (f) (e : 0 < ε) : ∃ g, ∀ I, ∀ s > 0, v.Within ε (s * bulk I g) (tower Z s I f) :=
  let ⟨_, h⟩ := h.exists_tower; let ⟨k, l⟩ := exists_nat_one_div_lt e
  ⟨_, fun I s p => (h f (k + 1) I k.succ_pos s p).mono (by simpa using l.le) le_rfl⟩

theorem tower_bounded (f) (e : 0 < ε) : ∀ᶠ a in atTop, ∀ I, ∀ s > 0, v.Within ε (s * a) (tower Z s I f) := by
  obtain ⟨g, h⟩ := h.tower_le f e
  exact (eventually_ge_atTop _).mono fun a l I s p => (h I s p).mono le_rfl
    (mul_le_mul_of_nonneg_left (((summable_bulk g).sum_le_tsum I fun _ _ => by positivity).trans l) p.le)

theorem tower_narrow (f) (e : 0 < ε) (d : 0 < δ) : ∀ᶠ T in atTop, ∀ I, Disjoint I T → ∀ s > 0, v.Within ε (s * δ) (tower Z s I f) := by
  obtain ⟨g, h⟩ := h.tower_le f e
  obtain ⟨T, tail⟩ := (summable_bulk g).vanishing (Iic_mem_nhds d)
  exact (eventually_ge_atTop T).mono fun _ l I d s p => (h I s p).mono le_rfl (mul_le_mul_of_nonneg_left (tail I (d.mono_right l)) p.le)

theorem tower_poly : ∀ᶠ C : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ r ≤ k, ∀ I, ∀ s > 0, v.Within (k : ℝ)⁻¹ (s * k ^ C) (tower Z s I ((.C r + .X) ^ 2)) := by
  obtain ⟨c, h⟩ := h.exists_tower
  obtain ⟨B, b⟩ := summable_bulk ((1 + .X) ^ 2 * (((1 + .X) ^ 2 + 1) * ((.X + 1) * (.X + 2))) ^ c)
  filter_upwards [eventually_ge_atTop (2 + 3 * c + 1)] with C big
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with k l one r le I s p
  refine (h _ k I (mod_cast one) s p).mono le_rfl (mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ one big)) p.le)
  rw [_root_.pow_succ (k : ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sum_le_hasSum I (fun _ _ => by positivity) b).trans l) (by positivity))
  rw [bulk, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have a : (r + i : ℝ) ≤ k * (1 + i) := by nlinarith [i.cast_nonneg (α := ℝ), show (r : ℝ) ≤ k from mod_cast le]
  calc _ = (r + i : ℝ) ^ 2 * (k * ((r + i) ^ 2 + 1) * ((i + 1) * (i + 2))) ^ c / 2 ^ i := by simp
    _ ≤ (k * (1 + i) : ℝ) ^ 2 * (k * ((k * (1 + i)) ^ 2 + k ^ 2) * ((i + 1) * (i + 2))) ^ c / 2 ^ i := by gcongr; exact one_le_pow₀ one
    _ = _ := by rw [show (k * ((k * (1 + i)) ^ 2 + k ^ 2) : ℝ) = k ^ 3 * ((1 + i) ^ 2 + 1) by ring]; simp [mul_pow]; ring

end HasPolynomialWidth
end Variety.Var
end SteinbergForms
