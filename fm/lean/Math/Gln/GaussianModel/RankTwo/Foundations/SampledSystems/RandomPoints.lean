import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Cells
import Gln.GaussianModel.RankTwo.Foundations.Weights.LawOfLargeNumbersSample

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Finset Filter Topology

variable {K : Lin} [Ranked K] {P ι : Type} [Finite ι] (w : Weight P) [w.IsMean] (N : K.Sub ι) (A : P → K.Sub ι) {J : K.Sub ι} {Λ r h c ε : ℝ} {n : ℕ}

namespace Sample
variable (y : Fin n → P)

def cost (r : ℝ) : ℝ := ⨅ J : Set.Iic N, r * exc N J.1 + ∑ i, exc J.1 (A (y i))

theorem le_mul_exc_add_sum_exc_for_cost (p : 0 ≤ r) (i : J ≤ N) : cost N A y r ≤ r * exc N J + ∑ i, exc J (A (y i)) :=
  ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun _ => add_nonneg (mul_nonneg p (exc_nonneg ..)) (sum_nonneg fun _ _ => exc_nonneg ..)⟩ ⟨J, i⟩ le_rfl

theorem le_infWeightedExcess_for_cost (h : ∀ J ≤ N, c ≤ r * exc N J + ∑ i, exc J (A (y i))) : c ≤ cost N A y r := le_ciInf fun J => h J J.2

theorem cost_infWeightedExcess_nonneg (p : 0 ≤ r) : 0 ≤ cost N A y r := le_infWeightedExcess_for_cost N A y fun _ _ => add_nonneg (mul_nonneg p (exc_nonneg ..)) (sum_nonneg fun _ _ => exc_nonneg ..)

theorem cost_bdd_at_random_points (p : 0 ≤ r) : Bdd fun y : Fin n → P => cost N A y r :=
  .of_mem (b := r * rk N) fun y => ⟨cost_infWeightedExcess_nonneg N A y p, (le_mul_exc_add_sum_exc_for_cost N A y p bot_le).trans (by simp [excess_eq_zero₂.2 bot_le])⟩

theorem cost_infWeightedExcess_add (p : 0 ≤ r) (q : 0 ≤ h) : cost N A y (r + h) - cost N A y r ∈ Set.Icc 0 (h * rk N) :=
  ⟨sub_nonneg.2 (le_infWeightedExcess_for_cost N A y fun J i => by nlinarith [le_mul_exc_add_sum_exc_for_cost N A y p i, exc_nonneg N J]),
    sub_le_comm.1 (le_infWeightedExcess_for_cost N A y fun J i => by nlinarith [le_mul_exc_add_sum_exc_for_cost N A y (add_nonneg p q) i, excess_le_rk₂ N J])⟩

theorem step (p : 0 ≤ r) (q : 0 ≤ h) (e : h * Λ = 1) :
    h * w.hull Λ N A + cost N A y (r + 1) + cost N A y r - (w fun z => cost N A (Fin.snoc y z) (r + 1)) ≤ cost N A y (r + h) := le_infWeightedExcess_for_cost N A y fun J i => by
  have p' : 0 ≤ r + 1 := by linarith
  have k z : exc J (A z) + (cost N A y (r + 1) + cost N A y r - (r * exc N J + ∑ i, exc J (A (y i)))) ≤ cost N A (Fin.snoc y z) (r + 1) := le_infWeightedExcess_for_cost N A _ fun Y j => by
    have a := excess_submodular₄ N J N Y
    have b := sum_le_sum (s := univ) fun i _ => excess_submodular₄ J (A (y i)) Y (A (y i))
    have c : exc N (J ⊔ Y) = exc N Y - exc J Y := by rw [sup_comm, exc_sup_eq_sub_of_le i]
    simp only [sup_idem, inf_idem, sum_add_distrib, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at a b ⊢
    nlinarith [le_mul_exc_add_sum_exc_for_cost N A y p' (sup_le i j), le_mul_exc_add_sum_exc_for_cost N A y p (inf_le_left.trans i : J ⊓ Y ≤ N), excess_triangle₄ J Y (A z)]
  have m := w.mono k (by fun_prop) ((cost_bdd_at_random_points N A p').comp _)
  rw [w.map_add, w.const, Weight.IsMean.mass_eq, ← w.share_def] at m
  linear_combination m + h * w.hull_le Λ N A J + w.share A J * e

theorem hull_le (o : 1 ≤ Λ) (pos : 0 < n) (m : ℕ) :
    m * w.hull Λ N A ≤ m * (w.pow n fun y => (Weight.uniform _).hull Λ N fun i => A (y i)) + (1 + m ^ 2 * (Λ / n)) * rk N := by
  obtain ⟨h, q, q1, e⟩ : ∃ h, 0 < h ∧ 0 ≤ 1 - h ∧ h * Λ = 1 := ⟨Λ⁻¹, by positivity, sub_nonneg.2 (inv_le_one_of_one_le₀ o), by field_simp⟩
  let g n r := w.pow n fun y => cost N A y r
  have lip n {r h} (p : 0 ≤ r) (q : 0 ≤ h) : g n (r + h) - g n r ∈ Set.Icc 0 (h * rk N) := by simpa only [Weight.map_sub] using (w.pow n).mem_Icc (cost_infWeightedExcess_add N A · p q)
  have st n {r} (p : 0 ≤ r) : h * w.hull Λ N A + g n (r + 1) + g n r - g (n + 1) (r + 1) ≤ g n (r + h) := by
    have p' : 0 ≤ r + 1 := by linarith
    simpa [g, w.pow_succ_apply'] using (w.pow n).mono (step w N A · p q.le e)
      ((((Bdd.const _).add (cost_bdd_at_random_points N A p')).add (cost_bdd_at_random_points N A p)).sub (w.bdd_apply ((cost_bdd_at_random_points N A p').comp _))) (cost_bdd_at_random_points N A (by positivity))
  have key (n : ℕ) : n * h * (m * w.hull Λ N A - rk N) ≤ ∑ p ∈ range m, g n (n * h + (p + 1) * (1 - h)) := by
    induction n with
    | zero => exact le_trans (by simp) (sum_nonneg fun p _ => cost_infWeightedExcess_nonneg N A _ (by positivity))
    | succ n i =>
      let D (p : ℕ) := g n (n * h + p * (1 - h) + h) - g n (n * h + p * (1 - h))
      have s (p : ℕ) : g n (n * h + (p + 1) * (1 - h)) + h * w.hull Λ N A + (D (p + 1) - D p) ≤ g (n + 1) ((n + 1) * h + (p + 1) * (1 - h)) := by
        have := st n (r := n * h + p * (1 - h)) (by positivity)
        simp only [D]; push_cast; ring_nf at this ⊢; linarith
      replace s := sum_le_sum (s := range m) fun p _ => s p
      rw [sum_add_distrib, sum_add_distrib, sum_range_sub D, sum_const, card_range, nsmul_eq_mul] at s
      have a : 0 ≤ D m := (lip n (by positivity) q.le).1
      have b : D 0 ≤ _ := (lip n (by positivity) q.le).2
      push_cast; linarith
  have a : g n (n * h) ≤ n * h * w.pow n fun y => (Weight.uniform _).hull Λ N fun i => A (y i) := by
    rw [← Weight.const_mul]
    refine (w.pow n).mono (fun y => (div_le_iff₀' (by positivity)).1 (Weight.le_hull_of_le _ fun J i => ?_)) (cost_bdd_at_random_points N A (by positivity))
    grw [le_mul_exc_add_sum_exc_for_cost N A y (by positivity) i, Weight.share_uniform, Fintype.card_fin, eq_inv_of_mul_eq_one_right e]
    apply le_of_eq; field_simp
  have b := (key n).trans (sum_le_card_nsmul _ _ (g n (n * h) + m * rk N) fun p i => by
    have : (p + 1) * (1 - h) ≤ m := (mul_le_of_le_one_right (by positivity) (by linarith)).trans (mod_cast mem_range.1 i)
    exact sub_le_iff_le_add'.1 ((lip n (by positivity) (by positivity)).2.trans (by gcongr; simp)))
  grw [card_range, nsmul_eq_mul, a] at b
  refine le_of_mul_le_mul_left ?_ (show 0 < n * h by positivity)
  have f : n * h * (Λ / n) = 1 := by rw [← e]; field_simp
  linear_combination b - m ^ 2 * rk N * f

end Sample

namespace Weight

theorem mean_hull_sample_le (Λ : ℝ) (pos : 0 < n) : (w.pow n fun y => (uniform _).hull Λ N fun i => A (y i)) ≤ w.hull Λ N A := w.le_hull fun J =>
  ((w.pow n).mono fun y => hull_le _ Λ N _ J).trans <| by
    simp only [share_uniform, map_add, const_mul, div_const, w.pow_sum fun z => exc J (A z)]; simp [pos.ne', share]

theorem hull_le_mean_sample (pos : 0 < n) (l : 0 ≤ Λ := by positivity) :
    w.hull Λ N A ≤ (w.pow n fun y => (uniform _).hull Λ N fun i => A (y i)) + 3 * √(Λ / n) * rk N := by
  have := rk_nonneg N
  have : NeZero n := ⟨pos.ne'⟩
  obtain o | o := le_total Λ 1
  · refine le_add_of_le_of_nonneg ((w.hull_le_mul ..).trans ?_) (by positivity)
    simp only [(uniform (Fin n)).hull_of_le_one N _ (by simpa using o) l, share_uniform, const_mul, div_const, w.pow_sum fun z => exc N (A z)]; simp [pos.ne', share]
  have s : 0 < √(Λ / n) := by positivity
  have k := Sample.hull_le w N A o pos
  rw [← Real.sq_sqrt (x := Λ / n) (by positivity)] at k
  generalize √(Λ / n) = t at s k
  obtain b | b := le_total 1 t
  · exact le_add_of_nonneg_of_le ((w.pow n).nonneg fun _ => hull_nonneg _ _ _) (by nlinarith [w.hull_le_rk Λ N A])
  obtain ⟨m, p, lo, hi⟩ : ∃ m : ℕ, 0 < (m : ℝ) ∧ 1 ≤ m * t ∧ m * t ≤ 2 := ⟨⌈1 / t⌉₊, by positivity, (div_le_iff₀ s).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; linarith⟩
  have : 1 + m ^ 2 * t ^ 2 ≤ 3 * m * t := by nlinarith
  exact le_of_mul_le_mul_left (by grw [k m, this]; linarith) p

theorem mean_abs_hull_sample_le (pos : 0 < n) (l : 0 ≤ Λ := by positivity) :
    (w.pow n fun y => |(uniform _).hull Λ N (fun i => A (y i)) - w.hull Λ N A|) ≤ (3 * √Λ + Λ) * rk N / √n := by
  suffices w.hull Λ N A + ((w.pow n fun y => |(uniform _).hull Λ N (fun i => A (y i)) - w.hull Λ N A|) - (3 * √Λ + Λ) * rk N / √n) / 2 ≤ w.hull Λ N A by linarith
  refine w.le_hull_of_le fun J i => ?_
  let f z := exc J (A z)
  have a (y : Fin n → P) : |(uniform (Fin n)).hull Λ N (fun i => A (y i)) - w.hull Λ N A| ≤ Λ / n * |∑ i, f (y i) - n * w f| + (exc N J + Λ * w f - w.hull Λ N A) +
      (exc N J + Λ / n * ∑ i, f (y i) - (uniform (Fin n)).hull Λ N fun i => A (y i)) := by
    have a : _ ≤ exc N J + Λ / n * ∑ i, f (y i) := ((uniform (Fin n)).hull_le Λ N (fun i => A (y i)) J).trans_eq (by rw [share_uniform, Fintype.card_fin]; ring)
    have b : _ ≤ exc N J + Λ * w f := w.hull_le Λ N A J
    have c : Λ / n * ∑ i, f (y i) - Λ * w f ≤ Λ / n * |∑ i, f (y i) - n * w f| := by grw [← le_abs_self]; apply le_of_eq; field_simp
    have d : Λ * w f - Λ / n * ∑ i, f (y i) ≤ Λ / n * |∑ i, f (y i) - n * w f| := by grw [← neg_le_abs]; apply le_of_eq; field_simp; ring
    rw [_root_.abs_le]; constructor <;> linarith
  have b : (w.pow n fun y => |∑ i, f (y i) - n * w f|) ≤ √n * rk N := by
    have v : w.var f ≤ rk N ^ 2 := w.le_const fun z => by
      have m z : f z ∈ Set.Icc 0 (rk N) := ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (rk_mono i)⟩
      exact sq_le_sq' (by linarith [(m z).1, (w.mem_Icc m).2]) (by linarith [(m z).2, (w.mem_Icc m).1])
    grw [← pow_sum, (w.pow n).abs_sub_le_sqrt_var _, var_pow_sum, v, Real.sqrt_mul n.cast_nonneg, Real.sqrt_sq (rk_nonneg N)]
  have m := (w.pow n).mono a
  simp only [map_add, map_sub, const_mul, const, IsMean.mass_eq, one_mul, pow_sum] at m
  have e : Λ / n * (√n * rk N) + 3 * √(Λ / n) * rk N = (3 * √Λ + Λ) * rk N / √n := by rw [Real.sqrt_div l]; field_simp; rw [Real.sq_sqrt n.cast_nonneg]; ring
  grw [b, show Λ / n * (n * w f) = Λ * w f by field_simp] at m
  change _ ≤ _ + Λ * w f
  linarith [w.hull_le_mean_sample N A pos l]

theorem prob_hull_sample_le (e : 0 < ε) (pos : 0 < n) (l : 0 ≤ Λ := by positivity) :
    (w.pow n).prob {y | ε ≤ |(uniform _).hull Λ N (fun i => A (y i)) - w.hull Λ N A|} ≤ (3 * √Λ + Λ) * rk N / √n / ε := by
  grw [(w.pow n).prob_ge_le (fun _ => abs_nonneg _) e, w.mean_abs_hull_sample_le N A pos]

theorem tendsto_prob_hull_sample (e : 0 < ε) (l : 0 ≤ Λ := by positivity) :
    Tendsto (fun n => (w.pow n).prob {y | ε ≤ |(uniform _).hull Λ N (fun i => A (y i)) - w.hull Λ N A|}) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall (by simp)) ((eventually_gt_atTop 0).mono fun _ p => w.prob_hull_sample_le N A e p)
    (by simpa using (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).div_const ε)

theorem exists_hull_sample {p : P → Prop} (h : ∀ᶠ z in w.ae, p z) (pos : 0 < n) (e : 3 * √(Λ / n) * rk N < ε) (l : 0 ≤ Λ := by positivity) :
    ∃ y : Fin n → P, (∀ i, p (y i)) ∧ w.hull Λ N A - ε < (uniform _).hull Λ N fun i => A (y i) :=
  ((w.ae_pow h).and_frequently ((w.pow n).frequently_const_lt (by linarith [w.hull_le_mean_sample N A pos l]))).exists

end Weight
end RankTwoForms
