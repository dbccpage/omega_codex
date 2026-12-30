import Gln.GaussianModel.MaassForms.Variety.Roof.CoveringPowers
import Gln.GaussianModel.MaassForms.Variety.Cut.Basic
import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions

namespace Maass.Roofs
open GaussianFoundations GaussianFoundations.Galois Finset Filter Topology Varieties Real
noncomputable section

theorem law_of_large_numbers_draws (P : ℕ → ℕ → ℕ → ℝ → Prop) {p : ℕ → ℝ} {L : ℕ} {θ c : ℝ} (p0 : ∀ i, 0 ≤ p i) (t0 : 0 ≤ θ)
    (total : ∑ i ∈ range (L + 1), p i = 1 - θ) (mean : ∑ i ∈ range (L + 1), p i * i ≤ c)
    (mono : ∀ {a n m w w'}, P a n m w → w' ≤ w → P a n m w') (zero : ∀ a n m, P a n m 0) (base : ∀ n, P 0 n 0 1)
    (step : ∀ {a n m m' l} (w : ℕ → ℝ), l ≤ L → l ≤ n → m = m' ∨ m = m' + 1 → P a n m' (w 0) → (∀ i < l, P a (n - (i + 1)) m (w (i + 1))) →
      P (a + 1) n m (∑ i ∈ range (l + 1), p i * w i))
    {a n m : ℕ} (hn : a * c < n) (hm : m < a * p 0) : P a n m (1 - a * θ - a * L * c / (n - a * c) ^ 2 - a / (a * p 0 - m) ^ 2) := by
  have m0 : 0 ≤ ∑ i ∈ range (L + 1), p i * i := sum_nonneg fun i _ => mul_nonneg (p0 i) i.cast_nonneg
  have p1 : p 0 ≤ 1 - θ := total ▸ single_le_sum (fun i _ => p0 i) (by simp)
  generalize e : ∑ i ∈ range (L + 1), p i * i = μ at mean m0
  have main {D E u v : ℝ} (d0 : 0 < D) (e0 : 0 < E) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (hu : u * D ^ 2 = 1) (hv : v * E ^ 2 = 1) (f : ℕ → ℝ → ℝ → ℝ)
      (hf : ∀ a x y, f a x y = 1 - a * θ - u * (x - a * μ - D) ^ 2 - u * (a * L * μ) - v * (a * p 0 - E - y) ^ 2 - v * a) (a n : ℕ) (m : ℤ) :
      P a n m.toNat (f a n m) := by
    have le (a x y) : f a x y ≤ 1 - u * (x - a * μ - D) ^ 2 ∧ f a x y ≤ 1 - v * (a * p 0 - E - y) ^ 2 ∧ f a x y ≤ 1 := by
      have : 0 ≤ a * θ + u * (a * L * μ) + v * a := by positivity
      have := mul_nonneg u0 (sq_nonneg (x - a * μ - D))
      have := mul_nonneg v0 (sq_nonneg (a * p 0 - E - y))
      rw [hf]; and_intros <;> linarith
    induction a generalizing n m with
    | zero =>
      obtain l | l := le_total m 0
      · rw [Int.toNat_of_nonpos l]; exact mono (base n) (le ..).2.2
      · have : 0 ≤ v * (2 * E * m + (m : ℝ) ^ 2) := by positivity
        exact mono (zero ..) ((le ..).2.1.trans (by push_cast; linarith))
    | succ a h =>
      refine mono (step (l := min L n) (m' := (m - 1).toNat) (fun i => f a (n - i) (if i = 0 then m - 1 else m)) (by omega) (by omega) (by omega)
        (by simpa using h n (m - 1)) fun i l => by simpa [Nat.cast_sub (show i + 1 ≤ n by omega)] using h (n - (i + 1)) m) ?_
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonpos (t := range (L + 1)) (range_mono (by omega)) fun i x y =>
        mul_nonpos_of_nonneg_of_nonpos (p0 i) ((le ..).1.trans ?_))
      · refine le_trans ?_ (sum_le_sum (f := fun i => p i * f a n m + p i * i * (u * (2 * (n - a * μ - D) - L)) -
          if i = 0 then p 0 * v * (2 * (a * p 0 - E - m) + 1) else 0) fun i l => ?_)
        · have x := mul_le_mul_of_nonneg_left (le a n m).2.2 t0
          rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, total, e, sum_ite_eq_of_mem' _ _ _ (by simp)]
          simp only [hf, Nat.cast_succ] at x ⊢
          linarith [mul_nonneg u0 (sq_nonneg μ), mul_nonneg v0 (sq_nonneg (p 0)), mul_nonneg v0 (show 0 ≤ 1 - p 0 by linarith)]
        · have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 (mem_range_succ_iff.1 l)) (mul_nonneg (mul_nonneg (p0 i) u0) i.cast_nonneg)
          simp only [hf]
          split_ifs with z
          · subst z; push_cast; linarith
          · linarith
      · have : (n : ℝ) ≤ i := by simp at x y; exact_mod_cast (by omega : n ≤ i)
        have : D ^ 2 ≤ (D + (i - n) + a * μ) ^ 2 := by gcongr; linarith [mul_nonneg a.cast_nonneg m0]
        linarith [mul_le_mul_of_nonneg_left this u0]
  have d0 : 0 < n - a * μ := by grw [mean]; linarith
  have e0 := sub_pos.2 hm
  refine mono (main d0 e0 (by positivity) (by positivity) (inv_mul_cancel₀ (by positivity)) (inv_mul_cancel₀ (by positivity)) _ (fun _ _ _ => rfl) a n m) ?_
  have c0 := m0.trans mean
  have := sub_pos.2 hn
  have : a * L * μ / (n - a * μ) ^ 2 ≤ a * L * c / (n - a * c) ^ 2 := by gcongr
  simp [div_eq_inv_mul] at this ⊢
  linarith

theorem keeps_pow {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {V X W : Sys Ω} {G : ℕ → Sys Ω} {p : ℕ → ℝ} {j L a n m : ℕ} {η q θ c : ℝ}
    (r : k.Rich) (v : k V.source) (x : X.Over k F) (o : W.Over k F) (g : (G 0).Over k F) (e0 : 0 ≤ η) (q0 : 0 < q) (p0 : ∀ i, 0 < p i) (t0 : 0 ≤ θ)
    (total : ∑ i ∈ range (L + 1), p i = 1 - θ) (mean : ∑ i ∈ range (L + 1), p i * i ≤ c)
    (cut : ∀ i ≤ L, Sys.IsCut k V j η (G i) (X * W ^ i) ∧ q * (∑ l ∈ range (i + 1), p l) * (X * W ^ i).rank ≤ (G i).rank)
    (hn : a * c < n) (hm : m < a * p 0) : Keeps k V (a * j) ((2 * (L + 1)) ^ a * η)
      (q ^ a * (1 - a * θ - a * L * c / (n - a * c) ^ 2 - a / (a * p 0 - m) ^ 2)) (G 0 ^ m) (X ^ a * W ^ n) := by
  refine law_of_large_numbers_draws (fun a n m w => Keeps k V (a * j) ((2 * (L + 1)) ^ a * η) (q ^ a * w) (G 0 ^ m) (X ^ a * W ^ n)) (fun i => (p0 i).le) t0 total mean
    (fun h l => h.mono le_rfl (by gcongr)) (fun _ _ _ => (keeps_zero r v ..).mono (by positivity) (by simp))
    (fun n => by simpa using (keeps_one r (o.pow n)).mono e0 le_rfl) ?_ hn hm
  intro a n m m' l w le ln e first rest
  rw [Nat.succ_mul a, add_comm (a * j), pow_succ' X]
  refine (keeps_step (G := G) (p := fun i => q * p i) (w := fun i => q ^ a * w i) r v x (x.pow a) o (g.pow m).source (fun i => mul_pos q0 (p0 i)) ln
    (fun i h => ⟨isCut_mono (cut i (h.trans le)).1 (le_mul_of_one_le_left e0 (one_le_pow₀ (by linarith [L.cast_nonneg (α := ℝ)]))),
      mul_sum _ p q ▸ (cut i (h.trans le)).2⟩) first rest (e.imp (congrArg _) fun e => by rw [e, pow_succ'])).mono ?_ ?_
  · rw [pow_succ', mul_assoc _ (_ ^ a)]; gcongr
  · rw [mul_sum]; exact sum_le_sum fun _ _ => le_of_eq (by ring)

theorem exists_pos_weights_mean_le_two_mul {θ : ℝ} (t0 : 0 < θ) (t1 : θ < 1) : ∃ p : ℕ → ℝ, p 0 = 1 - θ ∧ (∀ i, 0 < p i) ∧
    (∀ L, ∑ i ∈ range (L + 1), p i = 1 - 2 * θ / ((L + 1) * (L + 2))) ∧ ∀ L, ∑ i ∈ range (L + 1), p i * i ≤ 2 * θ := by
  refine ⟨fun i => if i = 0 then 1 - θ else 4 * θ / (i * (i + 1) * (i + 2)), rfl, fun i => ?_, fun L => ?_, fun L => ?_⟩
  · dsimp only; split_ifs; exacts [sub_pos.2 t1, by positivity]
  · induction L with
    | zero => simp
    | succ L h => rw [sum_range_succ, h]; simp; field_simp; ring
  · refine le_of_eq_of_le (b := 2 * θ - 4 * θ / (L + 2)) ?_ (sub_le_self _ (by positivity))
    induction L with
    | zero => simp; ring
    | succ L h => rw [sum_range_succ, h]; simp; field_simp; ring

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X U V W G : ∀ n, Sys (Ω n)} {j : I → ℕ} {w τ σ θ c u δ : ℝ}

theorem exists_isCut (x : 𝓕.Over X) (u : 𝓕.Over U) (w0 : 0 < w) (h : ∀ η > 0, ∀ᶠ n in 𝓕.𝒰, Keeps (𝓕.const n) (V n) (j n) η w (U n) (X n)) :
    ∃ σ C, 𝓕.IsCut V j σ C X ∧ w ≤ σ ∧ ∀ δ, 0 ≤ δ → (1 - δ) * σ < w → ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) δ (C n) (U n) := by
  obtain ⟨C, h⟩ := exists_diagonal_pos h fun _ l h => ⟨isCut_mono h.1 l, h.2⟩
  have mem : ∀ᶠ n in 𝓕.𝒰, (C n).rank / (X n).rank ∈ Set.Icc w 1 := by
    filter_upwards [h 1 one_pos, x, u] with n ⟨⟨J, D, N, A, _, c, e, f⟩, h⟩ x u
    have a := h 1 .one 1 zero_le_one
    rw [mul_one, mul_one, u.hull_of_le_one zero_le_one le_rfl, mul_one] at a
    have s : (C n).IsSub (𝓕.const n) (X n) := ⟨D, N, A, c.const, c.le, e, f⟩
    exact ⟨(le_div_iff₀ x.pos).2 (a.trans (mul_le_of_le_one_right (Sys.rank_nonneg _) (Sys.hull_le s.source zero_le_one))), (div_le_one x.pos).2 s.rank_le⟩
  refine ⟨_, C, ⟨x, fun η e => (h η e).mono fun _ => And.left, 𝓕.tendsto_lim mem⟩, (𝓕.lim_mem mem).1, fun δ d l => ?_⟩
  filter_upwards [h 1 one_pos, x, u, mem, ((𝓕.tendsto_lim mem).const_mul _).eventually_le_const l] with n h x u mem l M m Λ z
  have p := (div_pos_iff_of_pos_right x.pos).1 (w0.trans_le mem.1)
  rw [← mul_div_assoc, div_le_iff₀ x.pos, mul_comm] at l
  have := h.2.mono l M m Λ z
  rw [mul_assoc, mul_le_mul_iff_right₀ p] at this
  linarith [mul_le_mul_of_nonneg_left ((u.top.mul m).hull_le z) d]

theorem eventually_isCut {N M : ℕ → ℕ} (t : 𝓕.Timed V j τ) (g : 𝓕.IsCut V j σ G X) (o : 𝓕.Over W) (t0 : 0 < θ) (t1 : θ < 1)
    (first : (1 - θ) * exp (-τ) < σ) (cuts : ∀ i : ℕ, 0 < i → ∃ s > (1 - 2 * θ / ((i + 1) * (i + 2))) * exp (-τ), 𝓕.HasCut V j s (X * W ^ i))
    (hn : Tendsto (fun a => (N a / a : ℝ)) atTop (𝓝 c)) (hm : Tendsto (fun a => (M a / a : ℝ)) atTop (𝓝 u)) (lc : 2 * θ < c) (lu : u < 1 - θ) (d0 : 0 < δ) :
    ∀ᶠ a : ℕ in atTop, ∃ s S, 𝓕.IsCut V (fun n => a * j n) s S (X ^ a * W ^ N a) ∧ 1 - δ ≤ s * exp (a * τ) ∧
      ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) δ (S n) (G n ^ M a) := by
  obtain ⟨p, e, p0, total, mean⟩ := exists_pos_weights_mean_le_two_mul t0 t1
  have og := g.over_left ((mul_pos (sub_pos.2 t1) (exp_pos _)).trans first)
  have (i : ℕ) : ∃ s C, 𝓕.IsCut V j s C (X * W ^ i) ∧ exp (-τ) * ∑ l ∈ range (i + 1), p l < s ∧ (i = 0 → C = G) := by
    rw [mul_comm (exp _), total]
    obtain rfl | z := i.eq_zero_or_pos
    · exact ⟨σ, G, by simpa, by simpa, by simp⟩
    · obtain ⟨s, l, s', C, l', c⟩ := cuts i z
      exact ⟨s', C, c, l.trans_le l', by omega⟩
  choose s C cut big z using this
  obtain rfl := z 0 rfl
  obtain ⟨γ, g0, small⟩ := exists_pos_mul_lt (lt_min d0 one_pos) (2 * θ / (c - 2 * θ) ^ 2)
  have hl := (tendsto_nat_floor_mul_div_atTop g0.le).comp tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have lim := (((hi.const_mul (2 * θ)).div ((hl.add hi).mul (hl.add (hi.const_mul 2))) (by simp [g0.ne'])).add
    ((hl.mul_const (2 * θ)).div ((hn.sub_const (2 * θ)).pow 2) (pow_pos (sub_pos.2 lc) 2).ne')).add
      (hi.div ((hm.const_sub (1 - θ)).pow 2) (pow_pos (sub_pos.2 lu) 2).ne')
  filter_upwards [lim.eventually_lt_const (lt_of_eq_of_lt (by ring) small), hn.eventually_const_lt lc, hm.eventually_lt_const lu,
    eventually_gt_atTop 0] with a lim hn hm a0
  simp only [Pi.div_apply, Function.comp_apply] at lim
  generalize ⌊γ * a⌋₊ = L at lim
  obtain ⟨f, hf⟩ : ∃ f, f = 1 - a * (2 * θ / ((L + 1) * (L + 2))) - a * L * (2 * θ) / (N a - a * (2 * θ)) ^ 2 - a / (a * p 0 - M a) ^ 2 := ⟨_, rfl⟩
  rw [lt_div_iff₀' (by positivity)] at hn
  rw [div_lt_iff₀' (by positivity), ← e] at hm
  obtain ⟨f1, f0⟩ : 1 - f < δ ∧ 1 - f < 1 := lt_min_iff.1 (lt_of_eq_of_lt (by
    rw [hf, sub_sub, sub_sub, sub_sub_cancel, ← add_assoc, e]
    congrm ?_ + ?_ + ?_ <;> field_simp) lim)
  have q : exp (-τ) ^ a = exp (-(a * τ)) := by rw [← exp_nat_mul, mul_neg]
  replace f0 : 0 < f := by linarith
  obtain ⟨s, S, c, l, h⟩ := exists_isCut (V := V) (j := fun n => a * j n) (w := exp (-τ) ^ a * f) ((g.over.pow a).mul (o.pow (N a))) (og.pow (M a))
    (by positivity) fun η h => by
      filter_upwards [t.over, g.over, o, og, (eventually_all_finset (Iic L)).2 fun i _ =>
        ((cut i).cut (η / (2 * (L + 1)) ^ a) (by positivity)).and ((cut i).share.eventually_const_le (big i))] with n v x o g c
      exact (keeps_pow (G := (C · n)) (𝓕.term n).rich v.source x o g (by positivity) (exp_pos (-τ)) p0 (by positivity) (total L) (mean L)
        (fun i l => (c i (by simpa)).imp_right (le_div_iff₀ (x.mul (o.pow i)).pos).1) hn hm).mono (mul_div_cancel₀ _ (by positivity)).le (by rw [hf])
  have le := c.share_le (t.mul a)
  rw [q] at l h
  refine ⟨s, S, c, ?_, h δ d0.le ?_⟩
  · grw [← l, mul_right_comm, ← exp_add, neg_add_cancel, exp_zero]; linarith
  · have := (mul_pos (exp_pos _) f0).trans_le l
    nlinarith

end
end Maass.Roofs
