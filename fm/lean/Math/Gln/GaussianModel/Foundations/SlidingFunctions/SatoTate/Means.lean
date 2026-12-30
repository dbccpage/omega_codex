import Gln.GaussianModel.Foundations.Statement.SatoTate
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Defs
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.PrimeWeights

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Finset Module Filter Topology NumberField IsDedekindDomain Systems Systems.Calculus Real
open Integers (primesIn mem_primesIn)
open Motives.Classic (below mem_below)

theorem card_below (P : ℝ) : #(below P) ≤ exp P := by
  refine (Nat.le_floor_iff (exp_nonneg P)).1 ((card_le_card_of_injOn (t := Ioc 0 ⌊exp P⌋₊) (fun p : Nat.Primes => p.1) (fun p m => ?_)
    Subtype.val_injective.injOn).trans (by simp))
  exact mem_Ioc.2 ⟨p.2.pos, Nat.le_floor (le_exp_of_log_le (mem_below.1 m).le)⟩

theorem sum_below {a : Nat.Primes → ℝ} {m B : ℝ} (h : PrimeMean a m) (neg : m < 0) (pos : 0 ≤ B) (le : ∀ p, a p ≤ B) :
    ∀ᶠ P in atTop, ∑ p ∈ below P, a p + exp (P / 2) * B ≤ 0 := by
  obtain ⟨ε, e, l⟩ : ∃ ε > 0, m + (exp ε - 1) * B < 0 :=
    (ContinuousAt.eventually_lt (f := fun ε => m + (exp ε - 1) * B) (by fun_prop) continuousAt_const (by simpa)).exists_gt
  obtain ⟨c, l, n⟩ := exists_between (mul_neg_of_pos_of_neg e l)
  have step : ∀ᶠ P in atTop, ∑ p ∈ below (P + ε), a p ≤ ∑ p ∈ below P, a p + c * (exp P / P) ∧ 0 < P := by
    filter_upwards [(h.add (.const ((exp ε - 1) * B)) ε e.le).eventually_le_const l, eventually_ge_atTop 1] with P k one
    have : primesIn ε P = below (P + ε) \ below P := by ext; simp [mem_primesIn, and_comm]
    refine ⟨?_, by linarith⟩
    rw [← sub_le_iff_le_add', ← sum_sdiff_eq_sub fun p m => mem_below.2 (by linarith [mem_below.1 m]), ← this, ← inv_div, le_mul_inv_iff₀ (by positivity), sum_mul]
    refine (sum_le_sum fun p m => ?_).trans k
    obtain ⟨u, v⟩ := mem_primesIn.1 m
    have p0 : (0 : ℝ) < p := mod_cast p.2.pos
    have x : log p / p ≤ P / exp P := by
      simpa using log_div_self_antitoneOn (exp_le_exp.2 one) ((le_log_iff_exp_le p0).1 (one.trans u)) ((le_log_iff_exp_le p0).1 u)
    have y : P / exp P ≤ log p / p * exp ε := calc
      _ = P / exp (P + ε) * exp ε := by rw [exp_add]; field_simp
      _ ≤ _ := by gcongr; exact le_exp_of_log_le v.le
    rw [smul_eq_mul]; nlinarith [le p]
  obtain ⟨P₀, s⟩ := eventually_atTop.1 step
  have bound (j : ℕ) : ∀ P ≤ P₀ + ε + j * ε, ∑ p ∈ below P, a p ≤ exp (P₀ + ε) * B := by
    have base (P) (l : P ≤ P₀ + ε) : ∑ p ∈ below P, a p ≤ exp (P₀ + ε) * B := by
      grw [sum_le_card_nsmul _ _ _ fun p _ => le p, nsmul_eq_mul, card_below, l]
    induction j with
    | zero => simpa using base
    | succ j i =>
      refine fun P l => (le_total P (P₀ + ε)).elim (base P) fun g => ?_
      obtain ⟨s, p⟩ := s (P - ε) (by linarith)
      rw [sub_add_cancel] at s; push_cast at l
      nlinarith [i (P - ε) (by linarith), div_pos (exp_pos (P - ε)) p]
  have t := ((tendsto_exp_mul_div_rpow_atTop 1 (1 / 2) one_half_pos).const_mul_atTop_of_neg n).atBot_add (tendsto_const_nhds (x := exp (ε / 2) * B))
  rw [← map_add_atTop_eq ε, eventually_map]
  filter_upwards [step, ((tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).atTop_mul_atBot₀ t).eventually_le_atBot (-(exp (P₀ + ε) * B))] with P s t
  obtain ⟨j, l⟩ := Archimedean.arch (P - P₀ - ε) e
  have : exp (P / 2) * (c * (exp (1 / 2 * P) / P ^ (1 : ℝ)) + exp (ε / 2) * B) = c * (exp P / P) + exp ((P + ε) / 2) * B := by
    rw [add_div, exp_add, show exp P = exp (P / 2) * exp (1 / 2 * P) by rw [← exp_add]; ring_nf, rpow_one]; ring
  rw [nsmul_eq_mul] at l
  linarith [bound j P (by linarith), s.1, this.symm.trans_le t]

variable [Calculus] {k : IntermediateField ℚ Qbar} [NumberField k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (k) in
abbrev PrimeIndex := HeightOneSpectrum (𝓞 k)

variable (k) in
def ofNorm (p : Nat.Primes) : Finset (PrimeIndex k) := {𝔭 ∈ idealsOver k p | degOf 𝔭 = 1}

@[simp] theorem mem_ofNorm {p 𝔭} : 𝔭 ∈ ofNorm k p ↔ normOf 𝔭 = p := by simp [ofNorm, (ideals k).mem_idealsOver, (ideals k).normOf_eq, p.2.pow_eq_iff]

def under (𝔭 : PrimeIndex k) : Nat.Primes := ⟨_, (ideals k).prime_primeOf 𝔭⟩

theorem under_eq {𝔭 : PrimeIndex k} {p} : under 𝔭 = p ↔ 𝔭 ∈ idealsOver k p := Subtype.ext_iff.trans (ideals k).mem_idealsOver.symm

theorem under_of_norm {𝔭 : PrimeIndex k} {p : Nat.Primes} (e : normOf 𝔭 = p) : under 𝔭 = p := under_eq.2 (mem_filter.1 (mem_ofNorm.2 e)).1

theorem tendsto_under : Tendsto (under (k := k)) cofinite cofinite :=
  .cofinite_of_finite_preimage_singleton fun p => (idealsOver k p).finite_toSet.subset fun _ => under_eq.1

theorem eventually_ofNorm {Q : PrimeIndex k → Prop} (h : ∀ᶠ 𝔭 in cofinite, Q 𝔭) : ∀ᶠ p in cofinite, ∀ 𝔭 ∈ ofNorm k p, Q 𝔭 :=
  ((eventually_cofinite.1 h).image under).eventually_cofinite_notMem.mono fun _ n 𝔭 m => by_contra fun q => n ⟨𝔭, q, under_of_norm (mem_ofNorm.1 m)⟩

def IdealMean (f : PrimeIndex k → E) (m : E) : Prop := PrimeMean (fun p => ∑ 𝔭 ∈ ofNorm k p, f 𝔭) m

variable (k) in
class Counts : Prop where
  out : IdealMean (fun _ : PrimeIndex k => (1 : ℝ)) 1

theorem finite_window (L P) : (window k L P).Finite := ((primesIn L P).finite_toSet.biUnion fun p _ => (ofNorm k p).finite_toSet).subset
  fun _ m => Set.mem_biUnion (x := ⟨_, m.1⟩) (mem_primesIn.2 m.2) (mem_ofNorm.2 rfl)

theorem sum_window (f : PrimeIndex k → E) (L P) :
    ∑ᶠ 𝔭 ∈ window k L P, weight 𝔭 • f 𝔭 = (finrank ℚ k : ℝ)⁻¹ • ∑ p ∈ primesIn L P, (log p / p) • ∑ 𝔭 ∈ ofNorm k p, f 𝔭 := by
  simp only [finsum_mem_eq_finite_toFinset_sum _ (finite_window L P), smul_sum, sum_sigma']
  refine sum_bij' (fun 𝔭 m => ⟨⟨_, ((finite_window L P).mem_toFinset.1 m).1⟩, 𝔭⟩) (fun x _ => x.2)
    (fun 𝔭 m => mem_sigma.2 ⟨mem_primesIn.2 ((finite_window L P).mem_toFinset.1 m).2, mem_ofNorm.2 rfl⟩) (fun x m => ?_) (fun _ _ => rfl)
    (fun x m => Sigma.ext (Subtype.ext (mem_ofNorm.1 (mem_sigma.1 m).2)) .rfl) fun _ _ => by rw [smul_smul, inv_mul_eq_div]; rfl
  rw [Set.Finite.mem_toFinset, SatoTate.window, Set.mem_ofPred_eq, mem_ofNorm.1 (mem_sigma.1 m).2]
  exact ⟨x.1.2, mem_primesIn.1 (mem_sigma.1 m).1⟩

theorem finite_le (x : ℕ) : {𝔭 : PrimeIndex k | normOf 𝔭 ≤ x}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 k) x).preimage HeightOneSpectrum.asIdeal_injective.injOn

namespace IdealMean
variable {f g : PrimeIndex k → E} {m n : E}

omit [Calculus] in
theorem add (a : IdealMean f m) (b : IdealMean g n) : IdealMean (fun 𝔭 => f 𝔭 + g 𝔭) (m + n) := by
  simpa only [IdealMean, sum_add_distrib] using PrimeMean.add a b

omit [Calculus] in
theorem map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : IdealMean f m) (L : E →L[ℝ] F) : IdealMean (fun 𝔭 => L (f 𝔭)) (L m) := by
  simpa only [IdealMean, map_sum] using PrimeMean.map a L

theorem congr (a : IdealMean f m) (e : ∀ᶠ 𝔭 in cofinite, f 𝔭 = g 𝔭) : IdealMean g m :=
  PrimeMean.congr a ((eventually_ofNorm e).mono fun _ => sum_congr rfl)

theorem window (a : IdealMean f m) {L} (l : 0 ≤ L) :
    Tendsto (fun P => ∑ᶠ 𝔭 ∈ window k L P, weight 𝔭 • f 𝔭) atTop (𝓝 ((L / finrank ℚ k) • m)) := by
  simpa only [sum_window, smul_smul, inv_mul_eq_div] using (a L l).const_smul (finrank ℚ k : ℝ)⁻¹

theorem nonpos {f : PrimeIndex k → ℝ} {m B : ℝ} (a : IdealMean f m) (neg : m < 0) (pos : 0 ≤ B) (le : ∀ 𝔭, f 𝔭 ≤ B) :
    ∀ᶠ x in atTop, ∑ 𝔭 ∈ (finite_le x).toFinset, f 𝔭 ≤ 0 := by
  have few {s : Finset (PrimeIndex k)} {p} (h : ∀ 𝔭 ∈ s, under 𝔭 = p) : ∑ 𝔭 ∈ s, f 𝔭 ≤ finrank ℚ k * B := by
    grw [sum_le_card_nsmul _ _ _ fun p _ => le p, nsmul_eq_mul, ← (ideals k).sum_degOf_le p, card_le_card fun 𝔭 m => under_eq.1 (h 𝔭 m), card_eq_sum_ones]
    gcongr; exact (ideals k).degOf_pos _
  filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually
    (sum_below a neg (by positivity) fun p => few fun _ m => under_of_norm (mem_ofNorm.1 m))] with x h
  have e {y : ℕ} (p : 0 < y) : log y < log ↑(x + 1) ↔ y ≤ x := by rw [log_lt_log_iff (by positivity) (by positivity), Nat.cast_lt, Nat.lt_succ_iff]
  have pos (𝔭 : PrimeIndex k) := ((ideals k).prime_primeOf 𝔭).pos
  classical
  rw [← sum_filter_add_sum_filter_not _ (degOf · = 1)]
  refine le_trans (add_le_add ?_ ?_) h
  · rw [← sum_fiberwise_of_maps_to (g := under) (t := below (log ↑(x + 1))) fun 𝔭 m => mem_below.2 ((e (pos 𝔭)).2 (by
      simp [(ideals k).normOf_eq] at m; simpa [m.2] using m.1))]
    refine (sum_congr rfl fun p m => sum_congr ?_ fun _ _ => rfl).le
    have := (e p.2.pos).1 (mem_below.1 m)
    ext 𝔭; simp only [ofNorm, mem_filter, under_eq, (ideals k).mem_idealsOver, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, (ideals k).normOf_eq]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => by simpa [h]⟩
  · rw [← sum_fiberwise_of_maps_to (g := under) (t := below (log ↑(x + 1) / 2)) fun 𝔭 m => mem_below.2 (by
      simp [(ideals k).normOf_eq] at m
      have := (e (pow_pos (pos 𝔭) 2)).2 ((Nat.pow_le_pow_right (pos 𝔭) (by have := (ideals k).degOf_pos 𝔭; omega)).trans m.1)
      rw [Nat.cast_pow, log_pow] at this; exact (lt_div_iff₀' two_pos).2 this)]
    grw [sum_le_card_nsmul _ _ _ fun p _ => few fun _ m => (mem_filter.1 m).2, nsmul_eq_mul, card_below]; rfl

variable [Counts k]

omit [Calculus] in
theorem const (m : E) : IdealMean (fun _ : PrimeIndex k => m) m := by simpa using (Counts.out (k := k)).map (.toSpanSingleton ℝ m)

omit [Calculus] in
theorem frequently : ∃ᶠ p in cofinite, ∃ 𝔭, 𝔭 ∈ ofNorm k p := fun h =>
  one_ne_zero (PrimeMean.unique (Counts.out (k := k)) ((PrimeMean.const 0).congr (h.mono fun _ n => by simp [not_nonempty_iff_eq_empty.1 n])))

omit [Calculus] in
theorem close (h : ∀ ε > 0, ∃ g n, IdealMean g n ∧ dist n m ≤ ε ∧ ∀ 𝔭, dist (f 𝔭) (g 𝔭) ≤ ε) : IdealMean f m := fun L l => by
  refine Metric.tendsto_nhds.2 fun δ p => ?_
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p (2 * L + 2)
  obtain ⟨g, n, a, b, c⟩ := h ε e
  filter_upwards [Metric.tendsto_nhds.1 (a L l) ε e, (const (k := k) ε L l).eventually_le_const (lt_add_of_pos_right _ e)] with P u v
  have : dist (∑ p ∈ primesIn L P, (log p / p) • ∑ 𝔭 ∈ ofNorm k p, f 𝔭) (∑ p ∈ primesIn L P, (log p / p) • ∑ 𝔭 ∈ ofNorm k p, g 𝔭) ≤ L * ε + ε :=
    (dist_sum_sum_le_of_le _ fun p _ => by grw [dist_smul₀, dist_sum_sum_le_of_le _ fun 𝔭 _ => c 𝔭, norm_of_nonneg (by positivity)]; rfl).trans v
  grw [dist_triangle4 _ _ (L • n), this, u, dist_smul₀, b, norm_of_nonneg l]; linarith

theorem natural {f : PrimeIndex k → ℝ} {m B : ℝ} (a : IdealMean f m) (le : ∀ 𝔭, |f 𝔭| ≤ B) :
    Tendsto (fun x => (∑ 𝔭 ∈ (finite_le x).toFinset, f 𝔭) / #(finite_le (k := k) x).toFinset) atTop (𝓝 m) := by
  have key {f : PrimeIndex k → ℝ} {m b} (a : IdealMean f m) (le : ∀ 𝔭, |f 𝔭| ≤ B) (l : m < b) :
      ∀ᶠ x in atTop, (∑ 𝔭 ∈ (finite_le x).toFinset, f 𝔭) / #(finite_le (k := k) x).toFinset < b := by
    obtain ⟨c, u, v⟩ := exists_between l
    obtain ⟨-, 𝔭, -⟩ := (frequently (k := k)).exists
    filter_upwards [(a.add (const (-c))).nonpos (by linarith) (abs_nonneg (B - c)) fun 𝔭 => by linarith [le_abs_self (B - c), le_of_abs_le (le 𝔭)],
      eventually_ge_atTop (normOf 𝔭)] with x h m
    exact ((div_le_iff₀' (mod_cast card_pos.2 ⟨𝔭, by simpa⟩)).2 (by simpa [sum_add_distrib] using h)).trans_lt v
  exact tendsto_order.2 ⟨fun b l => by simpa [neg_div] using key (a.map (-.id ℝ ℝ)) (by simpa) (neg_lt_neg l), fun _ => key a le⟩

theorem hasMean {f : PrimeIndex k → ℂ} {m : ℂ} {B} (a : IdealMean f m) (le : ∀ᶠ 𝔭 in cofinite, ‖f 𝔭‖ ≤ B) : HasMean f m where
  windows L l := by
    have : ((L / finrank ℚ k : ℝ) : ℂ) ≠ 0 := by simp [l.ne', finrank_pos.ne']
    simpa only [Complex.real_smul, mul_one, mul_div_cancel_left₀ _ this, Pi.div_def] using
      (a.window l.le).div ((const (k := k) (1 : ℂ)).window l.le) (by rwa [Complex.real_smul, mul_one])
  natural := by
    obtain ⟨B, le⟩ := (isBoundedUnder_of_eventually_le le).bddAbove_range_of_cofinite
    convert ((a.map Complex.reCLM).natural fun 𝔭 => (Complex.abs_re_le_norm _).trans (le ⟨𝔭, rfl⟩)).ofReal.add
      (((a.map Complex.imCLM).natural fun 𝔭 => (Complex.abs_im_le_norm _).trans (le ⟨𝔭, rfl⟩)).ofReal.mul_const Complex.I) using 2 with x
    · rw [finsum_mem_eq_finite_toFinset_sum _ (finite_le x), Set.ncard_eq_toFinset_card _ (finite_le x)]; simp [Complex.ext_iff]
    · simp

end GaussianFoundations.SlidingFunctions.SatoTate.IdealMean
