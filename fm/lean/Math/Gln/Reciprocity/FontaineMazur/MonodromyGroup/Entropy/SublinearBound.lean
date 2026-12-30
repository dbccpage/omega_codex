import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.NearlyFlatPiece
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.Product
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.Germs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Barycentre.Main

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Entropy

open CompleteMetricLattice

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {H : Ground Λ'} (v : Value G H) {P : PrimeDepths Λ} {𝓠 : Filter ℕ} [thick : IsThick 𝓠]
  {ι : Type*} {F : Filter ι} {A : ι → ℝ → G.Sub} {a w ε q σ : ℝ} {k : ℕ}

variable (F) in
abbrev lists (k : ℕ) : Filter (Fin k → ι) := Filter.pi fun _ => F

theorem eventually_lists {p : ι → Prop} (h : ∀ᶠ i in F, p i) (k : ℕ) : ∀ᶠ i in lists F k, ∀ j, p (i j) :=
  eventually_all.2 fun j => (tendsto_eval_pi _ j).eventually h

variable (A) in
def productOf (i : Fin k → ι) (u : ℝ) : G.Sub := product k fun j => A (i j) u

theorem value_productOf (i : Fin k → ι) : v (productOf A i) = product k fun j => v (A (i j)) := value_product v _

theorem fine_productOf (hA : Fine P atTop 𝓠 F A) (k : ℕ) : Fine P atTop 𝓠 (lists F k) (productOf A) :=
  fine_product fun j => hA.comp (tendsto_eval_pi _ j)

variable (base : G.HasBaseCurve P) (hA : Fine P atTop 𝓠 F A) (ha : a ∈ Ioc 0 1) (large : ∀ᶠ i in F, ∀ᶠ u in atTop, a ≤ val (A i u))
include ha large

theorem le_val_productOf (k : ℕ) : ∀ᶠ i in lists F k, a ^ k ≤ val (v (productOf A i)) := by
  filter_upwards [eventually_lists large k] with i h
  rw [value_productOf]
  exact le_val_product ha.1.le fun j => v.le_val (h j)

include base hA

theorem exists_small_closure (hw : w ∈ Ioc 0 1) (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, ∀ m > 0, ∀ᶠ i in lists F (n * m), ∃ R ∈ (v.rational P).carrier,
      val R ≤ C * ((1 + w) ^ n / (a * w)) ^ m * val (v (productOf A i)) ∧
      relVal (H.tensor.left (v (productOf A i))) R ≤ ε * val (v (productOf A i)) := by
  have a_pos := ha.1
  have w_pos := hw.1
  obtain ⟨Q, mem, inv⟩ := hA (ε / (4 * n) * a) (by positivity)
  obtain ⟨s, hs, share⟩ := thick.exists_share Q mem
  refine ⟨3 / s, fun m hm => ?_⟩
  set ρ := ((1 + w) ^ n / (a * w)) ^ m with hρ
  have ρ_pos : 0 < ρ := by positivity
  have least : 0 < a ^ (n * m) := by positivity
  obtain ⟨η, η_pos, hη⟩ := exists_pos_mul_lt (show 0 < min (ρ * a ^ (n * m)) (ε / 2 * a ^ (n * m)) by positivity) 10
  rw [lt_min_iff] at hη
  filter_upwards [eventually_lists large _, eventually_lists inv _, le_val_productOf v ha large _,
    (fine_productOf hA (n * m)).tame η_pos, v.eventually_val (fine_productOf hA (n * m)) least,
    (fine_most (F := lists F (n * m)) (fun j => hA.comp (tendsto_eval_pi _ j)) m).tame η_pos] with i large inv le hy near hV
  set d := val (v (productOf A i))
  have d_pos : 0 < d := least.trans_le le
  have dims : ∀ᶠ u in atTop, (∀ j, a ≤ val (A (i j) u)) ∧ val (productOf A i u) ≤ 2 * d :=
    (eventually_all.2 large).and (near.mono fun u h => by linarith [(abs_le.1 h).2])
  obtain ⟨R, rational, hR⟩ := exists_closure (e := ε / 2 * d) (a := ρ * (2 * d)) base η_pos (by positivity) hV hy share hs (by
    filter_upwards [dims] with u h
    rw [hρ, div_pow, ← pow_mul, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    exact (val_most_le a_pos.le w_pos.le (mul_le_one₀ ha.2 w_pos.le hw.2) h.1 m).trans
      (mul_le_mul_of_nonneg_left h.2 (by positivity))) (by
    obtain ⟨θ, each, (hθ : 0 < θ)⟩ := ((eventually_all.2 fun j => (inv j).eventually).and self_mem_nhdsWithin).exists
    refine ⟨θ, hθ, ?_⟩
    filter_upwards [eventually_all.2 each, IsRange.forall_ge dims] with u each dims p mem ge
    by_cases hp : p.Prime
    swap; · rw [relAt_of_not_prime hp]; positivity
    have log_pos := log_prime_pos hp
    have ht : 0 < θ * exp u := by positivity
    obtain ⟨lower, upper⟩ := dims _ (le_add_log u p)
    rw [relAt_le_iff hp ht]
    refine le_of_mul_le_mul_left (((lengthMod_most_le (c := ε / (4 * n) * (θ * exp u * log p)) (depth_nonneg P p ht.le)
      (fun j => ?_) m).trans (mul_le_mul_of_nonneg_left upper (by positivity))).trans_eq ?_) (by positivity)
    · refine ((relAt_le_iff hp ht).1 (relAt_le_distAt'.trans ((each j).distAt_le p mem ge))).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (lower j) (by positivity)
    · push_cast; field_simp; ring)
  refine ⟨v R, ⟨R, rational, rfl⟩, (v.val_le (hR.mono fun _ h => h.1)).trans ?_, ?_⟩
  · rw [mul_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [hη.1, mul_le_mul_of_nonneg_left le ρ_pos.le]) hs.le
  · rw [← v.map_left]
    exact (v.relVal_le (hR.mono fun _ h => h.2)).trans (by linarith [hη.2, mul_le_mul_of_nonneg_left le hε.le])

theorem exists_entropy_lt (hq : q ∈ Ioo 0 1) (hσ : 0 < σ) :
    ∃ K M : ℕ, q ^ M ≤ a ^ K / 2 ∧ ∀ᶠ i in lists F K, (v.rational P).entropy q M (v (productOf A i)) < K * σ := by
  have a_pos := ha.1
  have q_pos := hq.1
  have power {x y : ℝ} (C : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (pos : 0 < y) : ∃ n > 0, C * x ^ n < y :=
    ((eventually_gt_atTop 0).and (((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul C).eventually_lt_const
      (by simpa))).exists
  obtain ⟨B, hB, deep⟩ := power 2 q_pos.le hq.2 a_pos
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / σ)
  have r_pos : 0 < r := Nat.cast_pos.1 (lt_trans (by positivity) hr)
  obtain ⟨w, slow, hw⟩ : ∃ w : ℝ, q * (1 + w) ^ r < 1 ∧ w ∈ Ioc 0 1 :=
    (((Continuous.continuousWithinAt (f := fun w : ℝ => q * (1 + w) ^ r) (by fun_prop)).eventually_lt_const
      (by simpa using hq.2)).and (Ioc_mem_nhdsGT one_pos)).exists
  have w_pos := hw.1
  obtain ⟨n, hn, ratio⟩ := power 1 (by positivity) slow (mul_pos a_pos w_pos)
  have hε : 0 < σ / (4 * B) := by positivity
  obtain ⟨C, closure⟩ := exists_small_closure v base hA ha large hw hε (Nat.mul_pos r_pos hn)
  obtain ⟨m, hm, small⟩ := power C (by positivity) ((div_lt_one (mul_pos a_pos w_pos)).2 ratio) hε
  refine ⟨r * n * m, B * (r * n * m), ?_, ?_⟩
  · rw [pow_mul q]
    calc _ ≤ (a / 2) ^ (r * n * m) := by gcongr; linarith
      _ ≤ _ := by rw [div_pow]; gcongr; exact le_self_pow₀ one_le_two (by positivity)
  filter_upwards [closure m hm, le_val_productOf v ha large _] with i ⟨R, mem, le, holds⟩ ge
  refine ((v.rational P).entropy_le (m := n * m) (value_productOf v i ▸ roomy_product _) (lt_of_lt_of_le (by positivity) ge)
    (Ioo_subset_Icc_self hq) hε.le mem ?_ holds).trans_lt ?_
  · refine (mul_le_mul_of_nonneg_left le (by positivity)).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right small.le (val_nonneg _)))
    simp only [div_pow, mul_pow, pow_mul, one_pow]
    generalize 1 + w = z
    ring
  · have : (B * (r * n * m) : ℕ) * (2 * (σ / (4 * B))) = r * n * m * σ / 2 := by push_cast; field_simp; ring
    rw [this]
    push_cast
    linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ hσ).1 hr) (show (0 : ℝ) < n * m by positivity)]

theorem exists_pieces (hσ : 0 < σ) : ∃ (k : ℕ) (F' : Filter (Fin k → ι)), F'.NeBot ∧ F' ≤ lists F k ∧ ∃ b > (0 : ℝ),
    ∀ᶠ x in F ×ˢ F', ∃ t T' T R, (v.rational P).IsPiece σ t (v (productOf A x.2)) (v (A x.1)) T' T R ∧
      b ≤ relVal (v (productOf A x.2) ⊓ T) T' := by
  have a_pos := ha.1
  obtain ⟨K, M, deep, bound⟩ := exists_entropy_lt v base hA ha large (q := (1 + σ)⁻¹) (σ := σ / 4)
    ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩ (by positivity)
  have hM : M ≠ 0 := by rintro rfl; linarith [pow_le_one₀ a_pos.le ha.2 (n := K), pow_zero (1 + σ)⁻¹]
  let low (k : ℕ) (i : Fin k → ι) := (v.rational P).entropy (1 + σ)⁻¹ M (v (productOf A i)) < k * (σ / 4)
  have first (K) (h : ∀ᶠ i in lists F K, low K i) :
      ∃ k ≤ K, (∃ᶠ i in lists F k, ¬low k i) ∧ ∀ᶠ i in lists F (k + 1), low (k + 1) i := by
    induction K with
    | zero =>
      have : (lists F 0).NeBot := pi_neBot.2 fun j => j.elim0
      obtain ⟨i, h⟩ := h.exists
      exact (h.not_ge (by simpa using (v.rational P).entropy_nonneg)).elim
    | succ K ih =>
      by_cases before : ∀ᶠ i in lists F K, low K i
      · exact (ih before).imp fun k h => ⟨by omega, h.2⟩
      · exact ⟨K, by omega, not_eventually.1 before, h⟩
  obtain ⟨k, le, high, next⟩ := first K bound
  refine ⟨k, lists F k ⊓ 𝓟 {i | ¬low k i}, frequently_iff_neBot.1 high, inf_le_left, a ^ K / (4 * M), by positivity, ?_⟩
  have snd : Tendsto Prod.snd (F ×ˢ (lists F k ⊓ 𝓟 {i | ¬low k i})) (lists F k) := tendsto_snd.mono_right inf_le_left
  have cons : Tendsto (fun x => Fin.cons x.1 x.2) (F ×ˢ (lists F k ⊓ 𝓟 {i | ¬low k i})) (lists F (k + 1)) :=
    tendsto_pi.2 (Fin.cases tendsto_fst fun j => (tendsto_eval_pi _ j).comp snd)
  filter_upwards [cons.eventually next, snd.eventually (le_val_productOf v ha large k), tendsto_fst.eventually large,
    tendsto_snd.eventually (p := fun i => ¬low k i) (mem_inf_of_right (mem_principal_self _))] with x next ge large high
  replace ge := (pow_le_pow_of_le_one a_pos.le ha.2 le).trans ge
  obtain ⟨t, T', T, R, piece, size⟩ := (v.rational P).exists_isPiece (y := v (productOf A x.2)) (M := M)
    (value_productOf v x.2 ▸ roomy_product _) hσ (a_pos.trans_le (v.le_val large)) (by linarith) (by
      simp only [low, value_productOf, product, Fin.cons_succ, Fin.cons_zero, Nat.cast_succ] at next high ⊢
      linarith)
  exact ⟨t, T', T, R, piece, le_trans (by gcongr) size⟩

end Entropy

end FontaineMazurTheory.Monodromy
