import Gln.GaussianModel.RankTwo.Points.FarLegs
import Gln.GaussianModel.RankTwo.Foundations.TypicalSequences.Integral
import Gln.GaussianModel.RankTwo.Planes.Basic
import Gln.GaussianModel.RankTwo.BaseField.Basic
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.PrimePowers
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology MeasureTheory Finset Real
open RankTwoForms.Motives.PrimeWeights (tendsto_sum window_univ)
open Maass.Reduction.ValuationRanks.Valuations (ord Numbers)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {I α : Type} {𝒰 : Ultrafilter I} {t : I → ℝ} {Q : Far W → Prop}

variable (W) in
abbrev places (p : RayPrime) : Measure L.Place := placesOver W.primes p

theorem eventually_typicalFar : (∀ᶠ F in typicalFar W, Q F) ↔
    ∀ ε > (0 : ENNReal), ∃ B, (∀ᶠ t in atTop, primeLaw W t B ≤ ε) ∧ ∀ F : Far W, (∀ᶠ i in F.𝒰, (F.p i, F.v i) ∉ B) → Q F := .rfl

theorem typical_of_typicalFar (h : ∀ᶠ F in typicalFar W, Q F) (l : Tendsto t 𝒰 atTop) :
    ∀ᶠ ω in typical 𝒰 fun i => primeLaw W (t i), ∀ h V, Q ⟨I, 𝒰, fun i => (ω i).1, fun i => (ω i).2, h, V⟩ := fun ε e =>
  let ⟨B, b, k⟩ := h ε e; ⟨fun _ => B, l.eventually b, fun _ m _ _ => k _ m⟩

theorem primeLaw_eq {t : ℝ} (h : firstWindow ≤ t) :
    primeLaw W t = (window W.primes 1 t .univ)⁻¹ • window W.primes 1 t := by
  simp [primeLaw, h, ProbabilityTheory.cond]

theorem typicalFar_of_monotone (h : ∀ ε > (0 : ENNReal), ∃ B : ℕ → Set (PrimePlace L), Monotone B ∧ (∀ n, ∀ᶠ t in atTop, primeLaw W t (B n) ≤ ε) ∧
    ∀ F : Far W, (∀ n, ∀ᶠ i in F.𝒰, (F.p i, F.v i) ∉ B n) → Q F) : ∀ᶠ F in typicalFar W, Q F := fun ε e => by
  obtain ⟨B, m, b, k⟩ := h ε e
  choose T b using fun n => eventually_atTop.1 (b n)
  refine ⟨{x | ∃ n, T n + 1 ≤ log x.1 ∧ x ∈ B n}, (eventually_ge_atTop firstWindow).mono fun t o => ?_, fun F a => k F fun n => ?_⟩
  · have : ∀ᵐ x ∂primeLaw W t, x.1 ∈ primesIn 1 t := by simp +contextual [primeLaw_eq o, ae_iff, window_apply, -mem_primesIn]
    refine le_trans (measure_mono_ae (this.mono ?_)) ((m.comp (Subtype.mono_coe (T · ≤ t))).measure_iUnion.trans_le (iSup_le fun n => b n t n.2))
    exact fun x p ⟨n, l, m⟩ => Set.mem_iUnion.2 ⟨⟨n, by linarith [(mem_primesIn.1 p).2]⟩, m⟩
  filter_upwards [a, (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp F.tendsto)).eventually_ge_atTop (T n + 1)] with i a l m using a ⟨n, l, m⟩

instance : CountableInterFilter (typicalFar W) where
  countable_sInter_mem S c h := by
    rcases S.eq_empty_or_nonempty with rfl | n; simp
    obtain ⟨s, rfl⟩ := c.exists_eq_range n
    refine typicalFar_of_monotone fun ε e => ?_
    obtain ⟨δ, d, sum⟩ := ENNReal.exists_pos_sum_of_countable' e.ne' ℕ
    choose B b h using fun n => h _ ⟨n, rfl⟩ _ (d n)
    refine ⟨fun N => ⋃ n ∈ range N, B n, fun _ _ l => Set.biUnion_subset_biUnion_left (range_mono l), fun N => ((range N).eventually_all.2 fun n _ => b n).mono fun t b =>
      (measure_biUnion_finset_le _ _).trans ((sum_le_sum b).trans ((ENNReal.sum_le_tsum _).trans sum.le)), ?_⟩
    rintro F m _ ⟨n, rfl⟩
    exact h n F ((m (n + 1)).mono fun _ => mt (Set.mem_biUnion (self_mem_range_succ n)))

theorem primeLaw_lt_le {f : PrimePlace L → ℝ} {t a ε : ℝ} (p : ∀ x, 0 ≤ f x) (i : Integrable f (primeLaw W t)) (o : 0 < a) (l : ∫ x, f x ∂primeLaw W t ≤ a * ε) :
    primeLaw W t {x | a < f x} ≤ .ofReal ε := (ofReal_measureReal (by simp)).ge.trans (ENNReal.ofReal_le_ofReal (measureReal_lt_le p i o l))

theorem typicalFar_bounded {f : ℕ → PrimePlace L → ℝ} {c : ℝ} (m : Monotone f) (p : ∀ n x, 0 ≤ f n x) (i : ∀ n t, Integrable (f n) (primeLaw W t))
    (h : ∀ n, ∀ᶠ t in atTop, ∫ x, f n x ∂primeLaw W t ≤ c) : ∀ᶠ F in typicalFar W, ∃ M, ∀ n, ∀ᶠ i in F.𝒰, f n (F.p i, F.v i) ≤ M :=
  typicalFar_of_monotone fun _ e => by
    obtain ⟨ε, -, e, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 e
    obtain ⟨M, o, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const (ENNReal.ofReal_pos.1 e)).eventually_ge_atTop c)).exists
    exact ⟨fun n => {x | M < f n x}, fun _ _ l x k => (m l x).trans_lt' k, fun n => (h n).mono fun t h => (primeLaw_lt_le (p n) (i n t) o (h.trans big)).trans l.le,
      fun F k => ⟨M, by simpa using k⟩⟩

theorem tendsto_primeLaw {Q : PrimePlace L → Prop} (h : ∀ᶠ x in most W.primes, Q x) : Tendsto (primeLaw W · {x | ¬Q x}) atTop (𝓝 0) := by
  have := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (tendsto_sum zero_le_one)).inv (by simp) (most_iff.2 h 1) (by simp)
  exact (mul_zero (_ : ENNReal) ▸ this).congr' ((eventually_ge_atTop firstWindow).mono fun t h => by simp [primeLaw_eq h, window_univ])

theorem typical_of_most {Q : PrimePlace L → Prop} (h : ∀ᶠ x in most W.primes, Q x) (l : Tendsto t 𝒰 atTop) :
    ∀ᶠ ω in typical 𝒰 fun i => primeLaw W (t i), ∀ᶠ i in 𝒰, Q (ω i) := typical_of_tendsto (p := fun _ => Q) ((tendsto_primeLaw h).comp l)

theorem typicalFar_of_most {Q : PrimePlace L → Prop} (h : ∀ᶠ x in most W.primes, Q x) :
    ∀ᶠ F in typicalFar W, ∀ᶠ i in F.𝒰, Q (F.p i, F.v i) := fun _ e => ⟨_, (tendsto_primeLaw h).eventually_le_const e, by simp⟩

theorem typicalFar_of_ae {Q : RayPrime → L.Place → Prop} (h : ∀ᶠ p in cofinite, ∀ᵐ v ∂places W p, Q p v) :
    ∀ᶠ F in typicalFar W, ∀ᶠ i in F.𝒰, Q (F.p i) (F.v i) :=
  typicalFar_of_most (Q := fun x => Q x.1 x.2) (most_le_likely (likely_of_ae h))

theorem typical_window (h : ∀ᶠ F in typicalFar W, Q F) (l : Tendsto t 𝒰 atTop) (ℓ) :
    ∀ᶠ ω in typical 𝒰 fun i => window W.primes ℓ (t i), ∀ h V, Q ⟨I, 𝒰, fun i => (ω i).1, fun i => (ω i).2, h, V⟩ := fun ε e => by
  have := Unbounded.of_tendsto l
  let D := W.primes
  choose B small k using fun n : Fin ⌈ℓ⌉₊ => typical_of_typicalFar h (tendsto_atTop_add_const_right _ (n : ℝ) l)
    (ε / ⌈ℓ⌉₊ / .ofReal (classDeg * log 4 * exp 1)) (by simp [e.ne'])
  refine ⟨fun i => ⋂ n, B n i, ?_, fun ω m => (Ultrafilter.eventually_exists_iff.1 (by simpa using m)).elim (k · ω)⟩
  filter_upwards [eventually_all.2 small, l.eventually_ge_atTop firstWindow] with i small pos
  have := classDeg_pos
  calc
    _ ≤ ∑ n : Fin ⌈ℓ⌉₊, window D 1 (t i + n) (⋂ n, B n i) := by
      simp only [window_apply]
      rw [← sum_biUnion]
      · refine sum_le_sum_of_subset fun p m => ?_
        obtain ⟨a, b⟩ := mem_primesIn.1 m
        have c := Nat.floor_le (sub_nonneg.2 a); have d := Nat.lt_floor_add_one (log p - t i)
        exact mem_biUnion.2 ⟨⟨⌊log p - t i⌋₊, Nat.lt_ceil.2 (by linarith)⟩, mem_univ _, mem_primesIn.2 ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
      refine ((pairwise_disjoint_on _).2 fun m n lt => disjoint_left.2 fun p a b => ?_).set_pairwise _
      linarith [(mem_primesIn.1 a).2, (mem_primesIn.1 b).1, show (m + 1 : ℝ) ≤ n from mod_cast lt]
    _ ≤ ∑ n : Fin ⌈ℓ⌉₊, ε / ⌈ℓ⌉₊ := sum_le_sum fun n _ => by
      have s := small n
      grw [primeLaw_eq (le_add_of_le_of_nonneg pos n.1.cast_nonneg), Measure.smul_apply, smul_eq_mul, window_univ, sum_primesIn_le,
        ENNReal.inv_mul_le_iff (by positivity) (by finiteness), ENNReal.mul_div_le] at s
      exact (measure_mono (Set.iInter_subset _ n)).trans s
    _ ≤ ε := by simpa using ENNReal.mul_div_le

theorem Far.tendsto_real (F : Far W) : Tendsto (fun i => (F.p i : ℝ)) F.𝒰 atTop := tendsto_natCast_atTop_atTop.comp F.tendsto

theorem Far.tendsto_cofinite (F : Far W) : Tendsto F.p F.𝒰 cofinite :=
  le_cofinite_iff_eventually_ne.2 fun p => (F.tendsto.eventually_ne_atTop p).mono fun _ n e => n (congrArg _ e)

theorem Far.exists_cls (F : Far W) : ∃ c, ∀ᶠ i in F.𝒰, (F.p i).cls = c :=
  let ⟨c, h⟩ := (Ultrafilter.eventually_exists_iff (f := F.𝒰) (P := fun (c : ∀ j, Fin (datum.ord j)) i => (F.p i).cls = fun j => (c j : ℤ))).1
    (.of_forall fun i => ⟨fun j => ⟨_, (F.p i).natCls_lt j⟩, rfl⟩)
  ⟨_, h⟩

def Far.cls (F : Far W) : Cls := F.exists_cls.choose

theorem Far.eventually_cls (F : Far W) : ∀ᶠ i in F.𝒰, (F.p i).cls = F.cls := F.exists_cls.choose_spec

def dyadic (P : ℕ) : Finset RayPrime := (RayPrime.finite_val_le (2 * P)).toFinset.filter (P < ·.1)

@[simp] theorem mem_dyadic {P p} : p ∈ dyadic P ↔ P < p ∧ p ≤ 2 * P := by simp [dyadic, and_comm]

def dyadicBase (p : ℕ) : ℕ := 2 ^ Nat.log 2 (p - 1)

theorem dyadicBase_lt (p : RayPrime) : dyadicBase p < p := by
  have := p.2.two_le; exact (Nat.pow_log_le_self 2 (by omega)).trans_lt (by omega)

theorem le_dyadicBase (p : ℕ) : p ≤ 2 * dyadicBase p := by have := Nat.lt_pow_succ_log_self one_lt_two (p - 1); unfold dyadicBase; omega

theorem tendsto_dyadicBase : Tendsto dyadicBase atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun p _ => by linarith [le_dyadicBase p]⟩

def dyadicMean (W : AllFields τ L) (P : ℕ) (f : RayPrime → L.Place → ℝ) : ℝ := (∑ p ∈ dyadic P, log p / classDeg * ∫ v, f p v ∂places W p) / P

theorem sum_dyadic_le (P) : ∑ p ∈ dyadic P, log p / classDeg ≤ 4 * P := by
  have : ∑ p ∈ ((Ioc P (2 * P)).subtype _ : Finset Nat.Primes), log p ≤ Chebyshev.theta (2 * P : ℕ) := (sum_subtype_eq_sum_filter fun p : ℕ => log p).trans_le <|
    sum_le_sum_of_subset_of_nonneg (by rw [Nat.floor_natCast]; gcongr; simp) fun _ _ _ => log_natCast_nonneg _
  rw [← sum_div, div_le_iff₀' (mod_cast classDeg_pos)]
  refine (sum_rat_le (t := (Ioc P (2 * P)).subtype _) (fun p m => mem_subtype.2 (mem_Ioc.2 (mem_dyadic.1 m))) (fun q => log q)
    fun _ _ => log_natCast_nonneg _).trans (mul_le_mul_of_nonneg_left (this.trans ?_) (Nat.cast_nonneg _))
  grw [Chebyshev.theta_le_log4_mul_x (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, log_le_sub_one_of_pos two_pos]
  push_cast; linarith

structure IsError (f : RayPrime → L.Place → ℝ) : Prop where
  nonneg (p v) : 0 ≤ f p v
  bdd : Bdd fun x : PrimePlace L => f x.1 x.2
  measurable (p) : Measurable (f p)

namespace IsError
variable {f : RayPrime → L.Place → ℝ} (h : IsError f)
include h

theorem integrable (μ : Measure (PrimePlace L)) [IsFiniteMeasure μ] : Integrable (fun x => f x.1 x.2) μ :=
  h.bdd.integrable (measurable_from_prod_countable_right h.measurable).aestronglyMeasurable

theorem integral_primeLaw {t : ℝ} (o : firstWindow ≤ t) :
    ∫ x, f x.1 x.2 ∂primeLaw W t = (∑ p ∈ primesIn 1 t, log p / p)⁻¹ * ∑ p ∈ primesIn 1 t, log p / p * ∫ v, f p v ∂places W p := by
  have : window W.primes 1 t = ∑ p ∈ primesIn 1 t, ENNReal.ofReal (log p / p) • (places W p).map (Prod.mk p) := by
    ext s k; simp [window_apply, Measure.map_apply measurable_prodMk_left k, Set.preimage]
  rw [primeLaw_eq o, integral_smul_measure, window_apply, this, integral_finsetSum_measure fun _ _ => (h.integrable _).smul_measure ENNReal.ofReal_ne_top]
  simp [integral_map measurable_prodMk_left.aemeasurable (h.integrable _).1, ENNReal.toReal_sum, (weight_pos _).le]

end IsError

variable {c : ℝ}

theorem IsError.integral_le {f : ℕ → RayPrime → L.Place → ℝ} (h : IsError fun p => f (dyadicBase p) p) (k : ∀ᶠ P in atTop, dyadicMean W P (f P) ≤ c) :
    ∀ᶠ t in atTop, ∫ x, f (dyadicBase x.1) x.1 x.2 ∂primeLaw W t ≤ 6 * classDeg * c := by
  have base {n p} (m : p ∈ dyadic (2 ^ n)) : dyadicBase p = 2 ^ n := by
    rw [mem_dyadic] at m; exact congrArg _ (Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega))
  filter_upwards [(tendsto_dyadicBase.comp (tendsto_nat_ceil_atTop.comp tendsto_exp_atTop)).eventually (eventually_forall_ge_atTop.2 k), eventually_ge_atTop firstWindow,
    (tendsto_sum zero_le_one).eventually_const_le one_half_lt_one] with t k o w
  have pos (p : RayPrime) : 0 ≤ log p / p * ∫ v, f (dyadicBase p) p v ∂places W p := mul_nonneg (weight_pos p).le (integral_nonneg (h.nonneg p))
  let n := Nat.log 2 (⌈exp t⌉₊ - 1)
  have le : ∑ p ∈ primesIn 1 t, log p / p * ∫ v, f (dyadicBase p) p v ∂places W p ≤ ∑ _j ∈ range 3, classDeg * c := by
    grw [sum_le_sum_of_subset_of_nonneg (t := (range 3).biUnion fun j => dyadic (2 ^ (n + j))) _ fun p _ _ => pos p, sum_biUnion]
    · refine sum_le_sum fun j _ => le_trans ?_ (mul_le_mul_of_nonneg_left (k (2 ^ (n + j)) (Nat.pow_le_pow_right two_pos le_self_add)) (Nat.cast_nonneg _))
      simp only [dyadicMean, div_mul_eq_mul_div _ (classDeg : ℝ), ← sum_div]
      rw [div_right_comm, mul_div_cancel₀ _ (mod_cast classDeg_pos.ne'), sum_div]
      refine sum_le_sum fun p m => ?_
      rw [← base m, mul_div_right_comm]; gcongr
      exacts [integral_nonneg (h.nonneg p), by unfold dyadicBase; positivity, (dyadicBase_lt p).le]
    · exact fun i _ j _ n => disjoint_left.2 fun p a b => n (by simpa using (base a).symm.trans (base b))
    intro p m
    obtain ⟨a, b⟩ := mem_primesIn.1 m
    rw [le_log_iff_exp_le (prime_pos p), ← Nat.ceil_le] at a
    rw [log_lt_iff_lt_exp (prime_pos p), exp_add] at b
    have b : p ≤ 3 * ⌈exp t⌉₊ := by rify; nlinarith [Nat.le_ceil (exp t), exp_one_lt_three, exp_pos t]
    have a : 2 ^ n < p.1 := lt_of_le_of_lt (by unfold dyadicBase n; gcongr <;> simp) (dyadicBase_lt p)
    have : _ ≤ 2 * 2 ^ n := le_dyadicBase ⌈exp t⌉₊
    simp [range_add_one, pow_add]; omega
  rw [h.integral_primeLaw o, inv_mul_le_iff₀ (by linarith)]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at le
  nlinarith [sum_nonneg (s := primesIn 1 t) fun p _ => pos p]

theorem typicalFar_exists_le {f : α → ℕ → RayPrime → L.Place → ℝ} (h : ∀ a, IsError fun p => f a (dyadicBase p) p)
    (k : ∀ ε > 0, ∃ a, ∀ᶠ P in atTop, dyadicMean W P (f a P) ≤ ε) :
    ∀ᶠ F in typicalFar W, ∀ ε > 0, ∃ a, ∀ᶠ i in F.𝒰, f a (dyadicBase (F.p i)) (F.p i) (F.v i) ≤ ε :=
  eventually_forall_pos (fun ε e _ d => by
    obtain ⟨δ, -, d, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 d
    have := classDeg_pos
    obtain ⟨a, k⟩ := k (ε * δ / (6 * classDeg)) (by have := ENNReal.ofReal_pos.1 d; positivity)
    exact ⟨_, ((h a).integral_le k).mono fun t k => (primeLaw_lt_le (fun _ => (h a).nonneg ..) ((h a).integrable _) e (k.trans_eq (by field_simp))).trans l.le,
      fun F k => ⟨a, by simpa using k⟩⟩) fun _ _ _ _ l => .imp fun _ h => h.mono fun _ => l.trans'

theorem typicalFar_tendsto {f : ℕ → RayPrime → L.Place → ℝ} (h : IsError fun p => f (dyadicBase p) p) (k : ∀ ε > 0, ∀ᶠ P in atTop, dyadicMean W P (f P) ≤ ε) :
    ∀ᶠ F in typicalFar W, Tendsto (fun i => f (dyadicBase (F.p i)) (F.p i) (F.v i)) F.𝒰 (𝓝 0) :=
  (typicalFar_exists_le (f := fun _ : Unit => f) (fun _ => h) (by simpa only [exists_const] using k)).mono fun _ k =>
    (tendsto_zero_iff_le fun _ => h.nonneg ..).2 (by simpa only [exists_const] using k)

structure IsFarLaw (ν : Weight (Far W)) : Prop where
  isMean : ν.IsMean
  ae_le : ν.ae ≤ typicalFar W
  apply_le {f Φ c} : IsError f → Bdd Φ → (∀ᶠ F in typicalFar W, Tendsto (fun i => f (F.p i) (F.v i)) F.𝒰 (𝓝 (Φ F))) →
    (∀ᶠ t in atTop, ∫ x, f x.1 x.2 ∂primeLaw W t ≤ c) → ν Φ ≤ c

variable [HasCopies L]

variable (W) in
theorem typical_exists_far (l : Tendsto t 𝒰 atTop) : ∀ᶠ ω in typical 𝒰 fun i => primeLaw W (t i),
    ∃ (F : Far W) (h : _) (V : _), F = ⟨I, 𝒰, fun i => (ω i).1, fun i => (ω i).2, h, V⟩ := by
  have := Unbounded.of_tendsto l
  have k (n : ℕ) := typical_of_most (W := W) (Q := fun x => n ≤ x.1 ∧ 0 < ord (power W x.1 1) x.2) (most_le_likely <| likely_of_ae <|
    (RayPrime.tendsto_val.eventually_ge_atTop n).mono fun p h =>
      (placeLaw_power W p one_pos).ae_ord_pos.mono fun _ k => ⟨h, k⟩) l
  filter_upwards [eventually_countable_forall.2 k] with ω k
  obtain ⟨V, -⟩ := ValuedLimits.of_places 𝒰 (fun _ => L) (fun i => Numbers.power W (ω i).1 one_pos) (fun i => (ω i).2) ((k 0).mono fun _ h => ⟨h.2, one_pos⟩)
  exact ⟨_, tendsto_atTop.2 fun n => (k n).mono fun _ => And.left, by simpa using V, rfl⟩

instance : (typicalFar W).NeBot := ⟨fun e =>
  have l := Ultrafilter.of_le (atTop : Filter ℝ)
  let ⟨_, h, _, a, b, _⟩ := ((typical_of_typicalFar (𝒰 := .of atTop) (t := id) (eventually_false_iff_eq_bot.2 e) l).and (typical_exists_far W (t := id) l)).exists; h a b⟩

omit [HasCopies L] in
variable (W) in
theorem exists_le_principal : ∃ c > 0, ∀ᶠ t in atTop, c < primeLaw W t {x | x.1.Principal} := by
  have pos : 0 < log 2 / Fintype.card RayClass := by positivity
  refine ⟨.ofReal _, ENNReal.ofReal_pos.2 (half_pos pos), ?_⟩
  filter_upwards [(((RayPrime.tendsto_window_principal one_le_two).comp tendsto_exp_atTop).div (tendsto_sum zero_le_one) one_ne_zero).eventually_const_lt
    ((half_lt_self pos).trans_eq (div_one _).symm), eventually_ge_atTop firstWindow] with t h o
  refine ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos pos).le).2 h).trans_le ?_
  rw [primeLaw_eq o, Measure.smul_apply, window_univ, Pi.div_apply, ENNReal.ofReal_div_of_pos (sum_pos (fun p _ => weight_pos p) (primesIn_nonempty o)),
    ENNReal.div_eq_inv_mul, smul_eq_mul, window_apply]
  gcongr _ * ?_
  rw [Function.comp, ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le]
  refine le_trans (sum_le_sum fun p m => by simp [(Finset.mem_filter.1 m).2]) (sum_le_sum_of_subset (s := Finset.filter _ _) fun p m => ?_)
  simp only [Finset.mem_filter, Finset.mem_sdiff, RayPrime.mem_upTo, not_le] at m
  refine mem_primesIn.2 ⟨(le_log_iff_exp_le (prime_pos p)).2 m.1.2.le, (log_lt_iff_lt_exp (prime_pos p)).2 ?_⟩
  rw [exp_add]; nlinarith [exp_pos t, add_one_lt_exp one_ne_zero]

omit [HasCopies L] in
variable (W) in
theorem frequently_typical_principal (l : Tendsto t 𝒰 atTop) : ∃ᶠ ω in typical 𝒰 fun i => primeLaw W (t i), ∀ i, (ω i).1.Principal := fun h => by
  obtain ⟨c, p, k⟩ := exists_le_principal W
  obtain ⟨B, b, h⟩ := h c p
  have : Nonempty {x : PrimePlace L | x.1.Principal} := let ⟨_, k⟩ := k.exists; (nonempty_of_measure_ne_zero k.ne_bot).to_subtype
  obtain ⟨ω, m⟩ := (skolem (P := fun i (z : {x : PrimePlace L | x.1.Principal}) => z.1 ∉ B i)).1 (b.mp ((l.eventually k).mono fun i l b =>
    let ⟨x, a, b⟩ := Set.not_subset.1 fun s => (b.trans_lt l).not_ge (measure_mono s); ⟨⟨x, a⟩, b⟩))
  exact h (ω · |>.1) m fun i => (ω i).2

variable (W) in
theorem frequently_principal : ∃ᶠ F in typicalFar W, F.Principal := fun h =>
  have l := Ultrafilter.of_le (atTop : Filter ℝ)
  let ⟨_, p, h, _, a, b, _⟩ := ((frequently_typical_principal W (𝒰 := .of atTop) (t := id) l).and_eventually
    ((typical_of_typicalFar (t := id) h l).and (typical_exists_far W (t := id) l))).exists
  h a b ⟨p⟩

theorem exists_principal (h : ∀ᶠ F in typicalFar W, Q F) : ∃ F : Far W, F.Principal ∧ Q F := ((frequently_principal W).and_eventually h).exists

instance : Nonempty (Far W) := nonempty_of_neBot (typicalFar W)

variable (W 𝒰 t) in
def farLaw : Weight (Far W) := (Weight.loeb 𝒰 fun i => primeLaw W (t i)).map fun ω =>
  Classical.epsilon fun F => ∃ h V, F = ⟨I, 𝒰, fun i => (ω i).1, fun i => (ω i).2, h, V⟩

instance : (farLaw W 𝒰 t).IsMean := inferInstanceAs (Weight.map _ _).IsMean

theorem ae_farLaw_le (l : Tendsto t 𝒰 atTop) : (farLaw W 𝒰 t).ae ≤ typicalFar W := fun s h => by
  have := Unbounded.of_tendsto l
  rw [farLaw, Weight.ae_map]; apply Weight.ae_loeb_le
  filter_upwards [typical_of_typicalFar h l, typical_exists_far W l] with ω h e
  obtain ⟨a, b, e⟩ := Classical.epsilon_spec e
  rw [Set.mem_preimage, e]; exact h a b

theorem tendsto_farLaw (l : Tendsto t 𝒰 atTop) {f : PrimePlace L → ℝ} {Φ} (m : Measurable f) (b : Bdd f) (b' : Bdd Φ)
    (h : ∀ᶠ F in typicalFar W, Tendsto (fun i => f (F.p i, F.v i)) F.𝒰 (𝓝 (Φ F))) : Tendsto (fun i => ∫ x, f x ∂primeLaw W (t i)) 𝒰 (𝓝 (farLaw W 𝒰 t Φ)) := by
  have := Unbounded.of_tendsto l
  have r : Bdd fun ω : I → PrimePlace L => ultrafilterLimitMean 𝒰 fun i => f (ω i) := Weight.bdd_apply _ (b.comp _)
  convert Weight.tendsto_loeb (μ := fun i => primeLaw W (t i)) (.of_forall fun _ => m.aestronglyMeasurable) (fun ω => tendsto_ultrafilterLimitMean 𝒰 _ (b.comp ω)) r using 2
  refine Weight.loeb_congr ?_ (b'.comp _) r
  filter_upwards [typical_of_typicalFar h l, typical_exists_far W l] with ω h e
  obtain ⟨a, b, e⟩ := Classical.epsilon_spec e
  exact (congrArg Φ e).trans (ultrafilterLimitMean_eq (h a b)).symm

variable (W) in
theorem isFarLaw_farLaw (l : Tendsto t 𝒰 atTop) : IsFarLaw (farLaw W 𝒰 t) := ⟨inferInstance, ae_farLaw_le l, fun {f _ _} h b k c =>
  le_of_tendsto (tendsto_farLaw l (f := fun x => f x.1 x.2) (measurable_from_prod_countable_right h.measurable) h.bdd b k) (l.eventually c)⟩

end RankTwoForms.Points
