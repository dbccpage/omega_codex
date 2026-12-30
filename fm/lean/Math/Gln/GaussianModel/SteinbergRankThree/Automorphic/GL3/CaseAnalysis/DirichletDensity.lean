import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.OverRationals.RankinSelbergPoles
import Gln.GaussianModel.MaassForms.Automorphic.Places.Weight

noncomputable section

namespace SteinbergRankThree.Full.Cases

open Real (log norm_of_nonneg rpow_le_one_of_one_le_of_nonpos abs_rpow_of_nonneg one_le_rpow rpow_neg rpow_add rpow_le_rpow_of_exponent_le rpow_mul_natCast)
open Filter Topology ComplexConjugate AutomorphicGLn.Statement AutomorphicGLn.Converse.Rational

def large : Filter ℕ := map (α := Nat.Primes) (fun p => p.1) cofinite

theorem large_iff {P : ℕ → Prop} : (∀ᶠ p in large, P p) ↔ ∀ᶠ p : ℕ in atTop, p.Prime → P p := by
  rw [← Nat.cofinite_eq_atTop]
  refine ⟨fun h => (Set.Finite.image (fun p : Nat.Primes => p.1) h).subset fun p m => ?_,
    fun h => (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually h).mono fun p h => h p.2⟩
  exact have ⟨a, b⟩ := Classical.not_imp.1 m; ⟨⟨p, a⟩, b, rfl⟩

theorem large_prime : ∀ᶠ p in large, p.Prime := large_iff.2 (by simp)

theorem large_le : large ≤ atTop := fun _ h => large_iff.2 (Eventually.mono h fun _ h _ => h)

instance : large.NeBot := (@cofinite_neBot _ Nat.infinite_setOfPred_prime.to_subtype).map _

structure Grows (t : ℝ → Nat.Primes → ℝ) (m : ℝ) : Prop where
  summable : ∀ s > 1, Summable (t s)
  bounded (p) : ∃ C, ∀ s > 1, |t s p| ≤ C
  tendsto : Tendsto (fun s => (∑' p, t s p) / log (1 / (s - 1))) (𝓝[>] 1) (𝓝 m)

variable {t u w : ℝ → Nat.Primes → ℝ} {m n : ℝ} {f g e : ℕ → ℝ}

theorem Grows.add (h : Grows t m) (k : Grows u n) : Grows (fun s p => t s p + u s p) (m + n) where
  summable s l := (h.1 s l).add (k.1 s l)
  bounded p := have ⟨_, a⟩ := h.2 p; have ⟨_, b⟩ := k.2 p; ⟨_, fun s l => norm_add_le_of_le (E := ℝ) (a s l) (b s l)⟩
  tendsto := (h.3.add k.3).congr' <| eventually_nhdsWithin_of_forall fun s l => by simp only [(h.1 s l).tsum_add (k.1 s l), add_div]

theorem Grows.near (h : Grows t m) (k : Grows u n) (b : ∀ p, ∃ C, ∀ s > 1, |w s p| ≤ C)
    (l : ∀ ε > 0, ∀ᶠ p in cofinite, ∀ s > 1, |w s p - t s p| ≤ ε * u s p) : Grows w m := by
  have sum (s) (o : s > 1) : Summable (w s) := by
    simpa using (Summable.of_norm_bounded_eventually (E := ℝ) ((k.1 s o).mul_left 1) ((l 1 one_pos).mono fun p l => l s o)).add (h.1 s o)
  refine ⟨sum, b, h.3.congr_dist (Metric.tendsto_nhds.2 fun δ d => ?_)⟩
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt d n
  have (p : Nat.Primes) : ∃ c : ℝ, (∀ s > 1, |w s p - t s p| ≤ ε * u s p + c) ∧ ((∀ s > 1, |w s p - t s p| ≤ ε * u s p) → c = 0) := by
    by_cases x : ∀ s > 1, |w s p - t s p| ≤ ε * u s p
    · exact ⟨0, by simpa, by simp⟩
    obtain ⟨⟨A, a⟩, ⟨B, b⟩, C, c⟩ := And.intro (h.2 p) (And.intro (b p) (k.2 p))
    exact ⟨A + B + ε * C, fun s o => by nlinarith [a s o, b s o, neg_le_of_abs_le (c s o), abs_sub (w s p) (t s p)], (absurd · x)⟩
  choose c le zero using this
  have ⟨C, sc⟩ : Summable c := summable_of_hasFiniteSupport ((l ε e).mono zero)
  filter_upwards [((k.3.const_mul ε).add (tendsto_log_pole.const_div_atTop C)).eventually_lt_const (u := δ) (by linarith),
    self_mem_nhdsWithin, tendsto_log_pole.eventually_gt_atTop 0] with s lt o pos
  rw [dist_zero_right, norm_of_nonneg dist_nonneg, dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, ← (sum s o).tsum_sub (h.1 s o)]
  rw [← mul_div_assoc, ← add_div] at lt
  exact lt.trans_le' (div_le_div_of_nonneg_right (tsum_of_norm_bounded (E := ℝ) (((k.1 s o).hasSum.mul_left ε).add sc) (le · s o)) pos.le)

theorem grows_of_slope {a} (h : Slope a m) : Grows (fun s p => ∑' j : ℕ+, a p j * weight s p j) m where
  summable s l := (h.2 s l).prod
  bounded p := ⟨_, fun s l => tsum_of_norm_bounded (E := ℝ) (h.1 p).norm.hasSum fun j => by
    simp only [norm_mul, norm_of_nonneg (weight_nonneg ..)]; gcongr; exact weight_le (le_of_lt l) _ _⟩
  tendsto := h.3.congr' <| eventually_nhdsWithin_of_forall fun s l => by simp only [(h.2 s l).tsum_prod]

def Density (g : ℕ → ℝ) (m : ℝ) : Prop := Grows (fun s p => g p * (p : ℝ) ^ (-s)) m

theorem bounded_term (g : ℕ → ℝ) (p : Nat.Primes) : ∃ C, ∀ s > (1 : ℝ), |g p * (p : ℝ) ^ (-s)| ≤ C :=
  ⟨_, fun s l => norm_mul_le_of_le (α := ℝ) le_rfl <| (norm_of_nonneg (by positivity)).trans_le <|
    rpow_le_one_of_one_le_of_nonpos (mod_cast p.2.pos) (by linarith)⟩

namespace Density

theorem of_eq (h : Density f m) (e : ∀ p, f p = g p) (k : m = n) : Density g n := funext e ▸ k ▸ h

theorem add (h : Density f m) (k : Density g n) : Density (fun p => f p + g p) (m + n) := by simpa only [Density, add_mul] using Grows.add h k

theorem smul (h : Density f m) (r : ℝ) : Density (fun p => r * f p) (r * m) :=
  ⟨fun s l => by simpa only [mul_assoc] using (h.1 s l).mul_left r, bounded_term (r * f ·),
    by simpa only [mul_assoc, tsum_mul_left, mul_div_assoc] using h.3.const_mul r⟩

theorem unique (h : Density f m) (k : Density f n) : m = n := tendsto_nhds_unique h.3 k.3

theorem near (h : Density f m) (k : Density e n) (l : ∀ ε > 0, ∀ᶠ p in large, |g p - f p| ≤ ε * e p) : Density g m :=
  Grows.near h k (bounded_term g) fun ε o => (eventually_map.1 (l ε o)).mono fun p l s _ => by
    rw [← sub_mul, abs_mul, abs_rpow_of_nonneg p.1.cast_nonneg, Nat.abs_cast, ← mul_assoc]; gcongr

theorem congr (h : Density f m) (e : ∀ᶠ p in large, f p = g p) : Density g m := h.near (h.smul 0) fun _ _ => e.mono fun p e => by simp [e]

theorem const (r : ℝ) : Density (fun _ => r) r := by
  simpa using smul (f := 1) (m := 1) ⟨fun s l => by simpa [Nat.Primes.summable_rpow], bounded_term 1,
    by simpa using Maass.Automorphic.PrimeDensity.Selection.tendsto_prime_zeta⟩ r

end Density

theorem tsum_sub_first {a : ℕ → ℝ} {C x : ℝ} (p : 0 ≤ x) (l : x ≤ 1 / 2) (h : ∀ j, |a j| ≤ C * x ^ j) : |∑' j : ℕ+, a j - a 1| ≤ C * x ^ 2 * 2 := by
  have s : Summable a := .of_norm_bounded ((summable_geometric_of_lt_one p (by linarith)).mul_left C) h
  have c : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
  rw [tsum_pnat_eq_tsum_succ, ((summable_nat_add_iff 1).2 s).tsum_eq_zero_add, add_sub_cancel_left]
  refine tsum_of_norm_bounded (E := ℝ) (hasSum_geometric_two.mul_left _) fun j => (h _).trans ?_
  grw [← l]; exact le_of_eq (by ring)

def Tame (α : ℕ → Multiset ℂ) : Prop := ∀ᶠ p in large, ∀ z ∈ α p, ‖z‖ ≤ min ((p : ℝ) ^ (2 / 5 : ℝ)) (2 + ‖(α p).sum‖)

theorem tame_of_le {α : ℕ → Multiset ℂ} (h : ∀ᶠ p in large, ∀ z ∈ α p, ‖z‖ ≤ 1) : Tame α :=
  (h.and large_prime).mono fun p h z m => (h.1 z m).trans <|
    le_min (one_le_rpow (mod_cast h.2.pos) (by norm_num)) (by linarith [norm_nonneg (α p).sum])

open Classical in
theorem orthogonal {Q : RationalCuspForms} (H : Q.RationalCuspFormHypotheses) {π σ : Q.Form} (a : Tame (Q.α π)) (b : Tame (Q.α σ)) :
    Density (fun p => ((Q.α π p).sum * conj (Q.α σ p).sum).re) (if π = σ then 1 else 0) := by
  have one (π σ) (s : ℝ) (p : ℕ) : pairing (Q.α π) (Q.α σ) p 1 * weight s p 1 = ((Q.α π p).sum * conj (Q.α σ p).sum).re * (p : ℝ) ^ (-s) := by
    simp [pairing, powerSum, weight, rpow_neg]
  have le (π) {s} (l : 1 < s) (p : Nat.Primes) : ‖(Q.α π p).sum‖ ^ 2 * (p : ℝ) ^ (-s) ≤ ∑' j : ℕ+, pairing (Q.α π) (Q.α π) p j * weight s p j := by
    refine le_of_eq_of_le ?_ ((((slope_pairing H π π).2 s l).prod_factor p).le_tsum 1 fun j _ => mul_nonneg ?_ (weight_nonneg ..))
    · simp only [PNat.val_ofNat, one, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    · simp [pairing, Complex.mul_conj, Complex.normSq_nonneg]
  have g (π σ) := grows_of_slope (slope_pairing H π σ)
  refine (g π σ).near (((g π π).add (g σ σ)).add (Density.const 8)) (bounded_term fun p => ((Q.α π p).sum * conj (Q.α σ p).sum).re) fun ε e => ?_
  have t := ((tendsto_rpow_neg_atTop (y := 1 / 5) (by simp)).comp tendsto_natCast_atTop_atTop).mono_left large_le
  filter_upwards [eventually_map.1 <| Eventually.and a <| Eventually.and b <| (t.eventually_le_const one_half_pos).and <|
    (t.const_mul (2 * Q.rank π * Q.rank σ : ℝ)).eventually_le_const (u := ε) (by simpa)] with p ⟨a, b, half, small⟩ s l
  have o : (1 : ℝ) ≤ p.1 := mod_cast p.2.pos
  have h := abs_pairing_le a b
  rw [H.card_α _ _ p.2, H.card_α _ _ p.2] at h
  generalize r : min _ (2 + ‖(Q.α π p).sum‖) * min _ (2 + ‖(Q.α σ p).sum‖) = R at h
  have pos : 0 ≤ R := by rw [← r]; positivity
  have x : R * (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-(1 / 5) : ℝ) := by
    grw [← r, min_le_left, min_le_left, ← rpow_add (by linarith), ← rpow_add (by linarith)]
    exact rpow_le_rpow_of_exponent_le o (by linarith)
  have y : R ≤ ‖(Q.α π p).sum‖ ^ 2 + ‖(Q.α σ p).sum‖ ^ 2 + 8 := by
    grw [← r, min_le_right, min_le_right]
    linarith [sq_nonneg (‖(Q.α π p).sum‖ - 2), sq_nonneg (‖(Q.α σ p).sum‖ - 2), sq_nonneg (‖(Q.α π p).sum‖ - ‖(Q.α σ p).sum‖)]
  rw [abs_sub_comm, ← one]
  refine (tsum_sub_first (a := fun j => pairing _ _ p j * weight s p j) (C := Q.rank π * Q.rank σ) (by positivity) (x.trans half) fun j => ?_).trans ?_
  · rw [mul_pow, ← mul_assoc]
    refine norm_mul_le_of_le (α := ℝ) (h j) ?_
    rw [norm_of_nonneg (weight_nonneg ..), weight, mul_inv, ← rpow_mul_natCast p.1.cast_nonneg, neg_mul, rpow_neg p.1.cast_nonneg, mul_comm s]
    exact mul_le_of_le_one_left (by positivity) (Nat.cast_inv_le_one _)
  · grw [← le π l, ← le σ l, ← add_mul, ← add_mul, ← y, ← small, Function.comp, ← x]
    exact le_of_eq (by ring)

end SteinbergRankThree.Full.Cases
