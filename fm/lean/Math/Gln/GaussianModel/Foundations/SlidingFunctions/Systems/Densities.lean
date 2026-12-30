import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Ideals
import Gln.GaussianModel.Foundations.CodesAndCurves.Symmetry.Weights

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Asymptotics NumberField IsDedekindDomain
open GaussianFoundations.Integers (placesOver window primesIn mem_primesIn weight_pos most HoldsForMostPlaces)
open scoped Classical
variable {s : Set ℕ} {x : ℕ} {l P : ℝ}

def primeCount (s : Set ℕ) (x : ℕ) : ℝ := {p ∈ s | p.Prime ∧ p ≤ x}.ncard

def primeWeight (s : Set ℕ) (l P : ℝ) : ℝ := ∑ p ∈ primesIn l P with p.1 ∈ s, log p / p

namespace Proof

theorem finite_primes (s : Set ℕ) (x : ℕ) : {p ∈ s | p.Prime ∧ p ≤ x}.Finite := (finite_Iic x).subset fun _ m => m.2.2
theorem count_nonneg : 0 ≤ primeCount s x := Nat.cast_nonneg _
theorem weight_nonneg : 0 ≤ primeWeight s l P := Finset.sum_nonneg fun p _ => (weight_pos p).le

theorem weight_le (h : exp (P + l) ≤ x) : primeWeight s l P ≤ primeCount s x * (log x / exp P) := by
  have k (p : Nat.Primes) (m : p ∈ primesIn l P) : exp P ≤ p ∧ (p : ℝ) ≤ x := by
    rw [mem_primesIn, mem_Ico, le_log_iff_exp_le (mod_cast p.2.pos), log_lt_iff_lt_exp (mod_cast p.2.pos)] at m
    exact ⟨m.1, m.2.le.trans h⟩
  refine (Finset.sum_le_card_nsmul _ _ (log x / exp P) fun p m => ?_).trans ?_
  · obtain ⟨a, b⟩ := k p (Finset.mem_filter.1 m).1
    exact div_le_div₀ (log_natCast_nonneg _) (log_le_log (mod_cast p.2.pos) b) (exp_pos _) a
  rw [nsmul_eq_mul, primeCount, ← ncard_coe_finset]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
  exact ncard_le_ncard_of_injOn Subtype.val (fun p m => have m := Finset.mem_filter.1 m; ⟨m.2, p.2, Nat.cast_le.1 (k p m.1).2⟩)
    Subtype.val_injective.injOn (finite_primes ..)

theorem count_le {x : ℝ} (h : 2 < x) : primeCount s ⌊x⌋₊ ≤ primeCount s ⌊x / 2⌋₊ + primeWeight s 1 (log (x / 2)) / (log (x / 2) / x) := by
  have pos : 0 < log (x / 2) := log_pos (by linarith)
  let F := {p ∈ {p ∈ primesIn 1 (log (x / 2)) | p.1 ∈ s} | p.1 ≤ x}
  trans primeCount s ⌊x / 2⌋₊ + F.card
  · rw [primeCount, primeCount, ← Finset.card_image_of_injective F Nat.Primes.coe_nat_injective, ← ncard_coe_finset, ← Nat.cast_add, Nat.cast_le]
    refine (ncard_le_ncard (fun p m => or_iff_not_imp_left.2 fun n => ?_) ((finite_primes ..).union (Finset.finite_toSet _))).trans (ncard_union_le ..)
    obtain ⟨m, q, b⟩ := m
    have a := Nat.lt_of_floor_lt (not_le.1 fun k => n ⟨m, q, k⟩)
    rw [Nat.le_floor_iff (by linarith)] at b
    refine Finset.mem_image.2 ⟨⟨p, q⟩, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_primesIn.2 ⟨log_le_log (by linarith) a.le, ?_⟩, m⟩, b⟩, rfl⟩
    rw [log_div (by linarith) two_ne_zero]
    exact (log_le_log (mod_cast q.pos) b).trans_lt (by linarith [log_two_lt_d9])
  gcongr
  rw [le_div_iff₀ (by positivity), ← nsmul_eq_mul]
  refine (F.card_nsmul_le_sum _ _ fun p m => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun p _ _ => (weight_pos p).le)
  simp only [F, Finset.mem_filter, mem_primesIn] at m
  exact div_le_div₀ (log_natCast_nonneg _) m.1.1.1 (mod_cast p.2.pos) m.2

theorem tendsto_weight (h : ∀ᶠ p in usual, p ∉ s) (l) : Tendsto (primeWeight s l) atTop (𝓝 0) := by
  replace h : primeCount s =o[atTop] fun x => x / log x := compl_mem_comk.1 h
  have e := tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ l tendsto_id)
  have := ((h.tendsto_div_nhds_zero.comp tendsto_nat_ceil_atTop).mul tendsto_nat_ceil_div_atTop).comp e |>.mul_const (exp l)
  rw [zero_mul, zero_mul] at this
  refine squeeze_zero (fun _ => weight_nonneg) (fun P => (weight_le (Nat.le_ceil _)).trans_eq ?_) this
  simp only [Function.comp_apply, id, exp_add]; field_simp

theorem isLittleO_sqrt : (fun x : ℕ => √x + 1) =o[atTop] fun x => x / log x := by
  refine IsLittleO.natCast_atTop (f := fun x : ℝ => √x + 1) (g := fun x => x / log x) ((isLittleO_mul_iff_isLittleO_div (tendsto_log_atTop.eventually_ne_atTop 0)).1 ?_)
  simp only [mul_add, mul_one]
  exact (((isLittleO_log_rpow_atTop one_half_pos).mul_isBigO (isBigO_refl sqrt _)).congr' .rfl
    ((eventually_ge_atTop 0).mono fun x h => by simp only [← sqrt_eq_rpow, mul_self_sqrt h])).add isLittleO_log_id_atTop

theorem usual_of_weight (h : Tendsto (primeWeight s 1) atTop (𝓝 0)) : ∀ᶠ p in usual, p ∉ s := by
  refine compl_mem_comk.2 (show primeCount s =o[atTop] fun x => x / log x from .of_bound fun ε pos => ?_)
  obtain ⟨X, b⟩ := eventually_atTop.1 <| (eventually_gt_atTop 2).and <| (tendsto_log_atTop.eventually_ge_atTop (4 * log 2)).and <|
    (h.comp (tendsto_log_atTop.comp (tendsto_id.atTop_div_const two_pos))).eventually_le_const (show 0 < ε / 8 by positivity)
  have k (n : ℕ) (x : ℝ) (one : 1 < x) (le : x ≤ n) : primeCount s ⌊x⌋₊ ≤ primeCount s ⌊X⌋₊ + ε / 2 * (x / log x) := by
    induction n generalizing x with
    | zero => push_cast at le; linarith
    | succ n ih =>
    have := log_pos one
    obtain c | c := le_total x X
    · exact le_add_of_le_of_nonneg (Nat.cast_le.2 (ncard_le_ncard (fun p m => ⟨m.1, m.2.1, m.2.2.trans (Nat.floor_mono c)⟩) (finite_primes ..))) (by positivity)
    obtain ⟨two, a, w⟩ := b x c
    have : 0 < log (x / 2) := log_pos (by linarith)
    dsimp at w; push_cast at le
    grw [count_le two, ih _ (by linarith) (by linarith), w, add_assoc, add_le_add_iff_left]
    field_simp; linarith [log_div (x := x) (by linarith) two_ne_zero]
  filter_upwards [eventually_gt_atTop 1, (isLittleO_sqrt.const_mul_left (primeCount s ⌊X⌋₊)).bound (half_pos pos)] with x one b
  have a := k x x (mod_cast one) le_rfl
  rw [Nat.floor_natCast] at a
  rw [norm_of_nonneg (r := x / log x) (by positivity)] at b ⊢
  rw [norm_of_nonneg count_nonneg]
  linarith [(le_norm_self _).trans b, mul_nonneg (count_nonneg (s := s) (x := ⌊X⌋₊)) (sqrt_nonneg x)]

section
variable {k : IntermediateField ℚ Qbar} [NumberField k] (u : Set (HeightOneSpectrum (𝓞 k)))

theorem finite_ideals (x) : {𝔭 ∈ u | normOf 𝔭 ≤ x}.Finite :=
  ((Ideal.finite_setOfPred_absNorm_le x).preimage HeightOneSpectrum.asIdeal_injective.injOn).subset fun _ m => m.2

theorem count_ideals : primeCount (normOf '' u) =O[atTop] (fun x => ({𝔭 ∈ u | normOf 𝔭 ≤ x}.ncard : ℝ)) ∧
    (fun x => ({𝔭 ∈ u | normOf 𝔭 ≤ x}.ncard : ℝ)) =O[atTop] fun x : ℕ => primeCount (normOf '' u) x + (√x + 1) := by
  refine ⟨isBigO_of_le _ fun x => ?_, isBigO_of_le' _ (c := Module.finrank ℚ k) fun x => ?_⟩
  · simp only [primeCount, Real.norm_natCast, Nat.cast_le]
    exact (ncard_le_ncard (by rintro _ ⟨⟨𝔭, m, rfl⟩, -, l⟩; exact ⟨𝔭, ⟨m, l⟩, rfl⟩) ((finite_ideals u x).image normOf)).trans (ncard_image_le (finite_ideals u x))
  grw [Real.norm_natCast, ← le_norm_self, ← nat_sqrt_le_real_sqrt, primeCount]
  norm_cast
  let F := (finite_primes (normOf '' u) x).toFinset ∪ .Iic x.sqrt
  refine (ncard_le_ncard (s := {𝔭 ∈ u | normOf 𝔭 ≤ x}) (t := F.biUnion (idealsOver k)) fun 𝔭 ⟨m, l⟩ => Finset.mem_biUnion.2 ⟨_, ?_, (mem_idealsOver 𝔭).2 rfl⟩).trans ?_
  · obtain ⟨q, d, e, -⟩ := residue 𝔭
    rw [Finset.mem_union, Finite.mem_toFinset, Finset.mem_Iic, Nat.le_sqrt']
    obtain d | d : degOf 𝔭 = 1 ∨ 2 ≤ degOf 𝔭 := by omega
    · rw [d, pow_one] at e; exact .inl ⟨⟨𝔭, m, e⟩, q, e ▸ l⟩
    · exact .inr ((Nat.pow_le_pow_right q.pos d).trans (e ▸ l))
  grw [ncard_coe_finset, F.card_biUnion_le_card_mul _ (Module.finrank ℚ k) fun p _ => ?_, mul_comm, Finset.card_union_le, Nat.card_Iic, ← ncard_eq_toFinset_card _ (finite_primes ..)]
  exact (Finset.card_eq_sum_ones _).trans_le ((Finset.sum_le_sum fun 𝔭 _ => (residue 𝔭).2.1).trans (Ideals.sum_degOf_le p))

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {U : Set GalQ}

theorem window_eq (s : Set ℕ) : window D l P {ω | ω.1.1 ∈ s} = .ofReal (primeWeight s l P) := by
  rw [Integers.window_apply, primeWeight, ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by split_ifs with h <;> simp [h]

theorem most_iff {Q : ℕ → Prop} : HoldsForMostPlaces D (fun ω => Q ω.1) ↔ ∀ᶠ p in usual, Q p := by
  have e l P := window_eq (D := D) (l := l) (P := P) {p | ¬Q p}
  simp only [mem_ofPred_eq] at e
  simp only [HoldsForMostPlaces, e]
  refine ⟨fun h => (usual_of_weight (s := {p | ¬Q p}) ?_).mono (by simp), fun h l => by simpa using ENNReal.tendsto_ofReal (tendsto_weight (by simpa) l)⟩
  simpa [Function.comp_def, weight_nonneg] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h 1)

theorem exists_galois (σ : GalQ) (ξ : ℝ) : ∃ z, T.galois z = σ ∧ Z.pos z = ξ := by
  obtain ⟨z, rfl⟩ := T.surjective σ
  exact ⟨Z.real (ξ - Z.pos z) * z, by simpa using TotallyDisconnectedSpace.eq_of_continuous _ (T.galois.continuous.comp Z.continuous_real) _ 0, by simp⟩

theorem le_window (o : IsOpen U) (n : U.Nonempty) {Q : Integers.PrimePlace L → Prop} (h : ∀ᶠ ω in most D, Q ω) :
    ∃ c > 0, ∀ᶠ P in atTop, .ofReal c ≤ window D 1 P {ω | Q ω ∧ T.galois (T.θ ω) ∈ U} := by
  obtain ⟨σ, m⟩ := n
  obtain ⟨z, rfl, e⟩ := exists_galois T σ (1 / 2)
  obtain ⟨f, one, zero, c, b⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := z))
    ((o.preimage (map_continuous T.galois)).inter ((isOpen_Ioo (a := 0) (b := 1)).preimage Z.continuous_pos)).isClosed_compl (by norm_num [e, m])
  have pos := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := z) c (fun z => (b z).1) (by simp [one rfl])
  refine ⟨(∫ z, f z) / 3, by positivity, ?_⟩
  filter_upwards [(T.equidistributed f f.2 c).eventually_const_le (u := (∫ z, f z) / 3 + (∫ z, f z) / 3) (by linarith),
    (Integers.most_iff.2 h 1).eventually_le_const (ENNReal.ofReal_pos.2 (div_pos pos three_pos))] with P a h
  have zero ω (k : ¬(T.galois (T.θ ω) ∈ U ∧ ω.1 ∈ primesIn 1 P)) : f (Z.real (-P) * T.θ ω) = 0 := zero fun ⟨i, j⟩ => by
    have : T.galois (Z.real (-P)) = 1 := by simpa using TotallyDisconnectedSpace.eq_of_continuous _ (T.galois.continuous.comp Z.continuous_real) _ 0
    simp only [mem_preimage, Z.pos_mul, Z.pos_real, T.pos_θ, mem_Ioo] at j
    exact k ⟨by simpa [this] using i, mem_primesIn.2 ⟨by linarith, by linarith⟩⟩
  rw [tsum_eq_sum (s := primesIn 1 P) fun p m => by simp only [zero (p, _) (mt And.right m), integral_zero, mul_zero]] at a
  refine ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top (r := (∫ z, f z) / 3)) (le_trans (b := window D 1 P {ω | T.galois (T.θ ω) ∈ U}) ?_ ?_)
  · grw [← ENNReal.ofReal_add (by positivity) (by positivity), a, Integers.window_apply,
      ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (weight_pos p).le (integral_nonneg fun _ => (b _).1)]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [ENNReal.ofReal_mul (weight_pos p).le]; gcongr
    exact integral_le_measure (fun _ _ => (b _).2) fun v m => (zero _ (mt And.left m)).le
  · grw [← h, ← measure_union_le]; exact measure_mono fun ω m => (em (Q ω)).imp_left (⟨·, m⟩)

include T in
theorem le_count (o : IsOpen U) (n : U.Nonempty) : (fun x : ℕ => x / log x) =O[atTop] primeCount {p | ∃ σ ∈ U, IsFrobenius p σ} := by
  obtain ⟨g, m⟩ := n
  obtain ⟨E, _, -, l⟩ := GalQ.exists_field ((o.preimage (continuous_const_mul g)).mem_nhds (by simpa))
  obtain ⟨c, pos, h⟩ := le_window T (E.fixingSubgroup_isOpen.preimage (continuous_const_mul g⁻¹)) ⟨g, by simp⟩ <| Integers.most_le_likely <|
    Integers.likely_of_ae (Q := fun ω => IsFrobMod ω.1 (T.galois (T.θ ω)) ∧ inertia ω.1 ≤ E.fixingSubgroup) <| by
      filter_upwards [eventually_primes_iff.2 (eventually_inertia_le E)] with p a
      exact (T.isFrobenius p).mono fun v h => ⟨h, a⟩
  refine .of_bound (exp 1 / c) ?_
  filter_upwards [(tendsto_atTop_add_const_right _ (-1) (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually h, eventually_gt_atTop 1] with x h one
  have : 0 < log x := log_pos (mod_cast one)
  replace h := (h.trans (measure_mono <| by
    rintro ω ⟨⟨⟨σ, f, i⟩, b⟩, (m : _ ∈ E.fixingSubgroup)⟩
    exact ⟨σ, by simpa [mul_assoc] using l (Subgroup.mul_mem _ m (inv_mem (b i))), f⟩)).trans_eq (window_eq {p | ∃ σ ∈ U, IsFrobenius p σ})
  have e := exp_log (x := x) (by positivity)
  replace h := ((ENNReal.ofReal_le_ofReal_iff weight_nonneg).1 h).trans (weight_le (x := x) (by simp [e]))
  rw [Function.comp_apply, exp_add, e, exp_neg] at h
  rw [norm_of_nonneg (by positivity), norm_of_nonneg count_nonneg]
  field_simp at h ⊢; linarith

include T in
theorem chebotarev {Q : ℕ → Prop} (h : ∀ᶠ p in usual, Q p) : Dense {σ | ∃ p, p.Prime ∧ Q p ∧ IsFrobenius p σ} := dense_iff_inter_open.2 fun U o n => by
  by_contra no
  refine isLittleO_irrefl ((eventually_gt_atTop 1).frequently.mono fun x (h : 1 < x) => (div_pos (by positivity) (log_pos (mod_cast h))).ne')
    (((le_count T o n).trans (isBigO_of_le _ fun x => ?_)).trans_isLittleO (mem_comk.1 h))
  simp only [primeCount, Real.norm_natCast, Nat.cast_le]
  exact ncard_le_ncard (fun p ⟨⟨σ, m, f⟩, q⟩ => ⟨fun k => no ⟨σ, m, p, q.1, k, f⟩, q⟩) (finite_primes ..)

include T in
theorem densityOne_iff {k : IntermediateField ℚ Qbar} [NumberField k] {u : Set (HeightOneSpectrum (𝓞 k))} :
    DensityOne u ↔ ∀ᶠ p in usual, ∀ 𝔭, normOf 𝔭 = p → 𝔭 ∈ u := by
  let N (u : Set (HeightOneSpectrum (𝓞 k))) x : ℝ := {𝔭 ∈ u | normOf 𝔭 ≤ x}.ncard
  have low : (fun x : ℕ => x / log x) =O[atTop] N univ := by
    refine ((le_count T k.fixingSubgroup_isOpen ⟨1, one_mem _⟩).trans (isBigO_of_le _ fun x => ?_)).trans (count_ideals univ).1
    simp only [primeCount, Real.norm_natCast, Nat.cast_le]
    refine ncard_le_ncard (fun p ⟨⟨σ, m, f⟩, q⟩ => ⟨?_, q⟩) (finite_primes ..)
    exact (exists_degree_one q.1 f m).imp fun _ h => ⟨trivial, h.1⟩
  have up : N univ =O[atTop] fun x : ℕ => x / log x := by
    refine (count_ideals univ).2.trans (.add (.of_bound (log 4 + 1) ?_) isLittleO_sqrt.isBigO)
    filter_upwards [(Chebyshev.eventually_primeCounting_le one_pos).natCast_atTop] with x h
    grw [norm_of_nonneg count_nonneg, ← le_norm_self, mul_div, ← h, primeCount, Nat.cast_le, Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting, ← ncard_coe_finset]
    exact ncard_le_ncard fun p m => Nat.mem_primesLE.2 m.2.symm
  have nz : ∀ᶠ x in atTop, N univ x ≠ 0 := (isLittleO_sqrt.isBigO.trans low).eq_zero_imp.mono fun x h => mt h (by positivity)
  trans N uᶜ =o[atTop] N univ
  · rw [isLittleO_iff_tendsto' (nz.mono fun _ n e => (n e).elim), DensityOne, ← tendsto_const_sub_iff 1, sub_self]
    refine tendsto_congr' (nz.mono fun x n => ?_)
    have : N u x + N uᶜ x = N univ x := by
      rw [← Nat.cast_add, ← ncard_union_eq (disjoint_compl_right.mono (sep_subset ..) (sep_subset ..)) (finite_ideals u x) (finite_ideals uᶜ x), ← sep_union]
      simp [N, em]
    simp only [N, sep_univ] at this n ⊢
    field_simp; linarith
  trans primeCount (normOf '' uᶜ) =o[atTop] fun x => x / log x
  · exact ⟨fun h => (count_ideals _).1.trans_isLittleO (h.trans_isBigO up), fun h => (count_ideals _).2.trans_isLittleO ((h.add isLittleO_sqrt).trans_isBigO low)⟩
  · rw [show normOf '' uᶜ = {p | ∀ 𝔭, normOf 𝔭 = p → 𝔭 ∈ u}ᶜ by ext; simp [and_comm]]; rfl

theorem identDistrib {φ : GalQ → ℂ} {p : Nat.Primes} (m : Measurable fun z => φ (T.galois z)) (i : inertia p ≤ kernel φ) (g) :
    ProbabilityTheory.IdentDistrib (fun v => conjugate g φ (T.galois (T.θ (p, v)))) (fun v => φ (T.galois (T.θ (p, v)))) (placesOver D p) (placesOver D p) := by
  obtain ⟨a, rfl, z⟩ := exists_galois T g 0
  have m' : Measurable fun z => conjugate (T.galois a) φ (T.galois z) := by simpa [conjugate, Function.comp_def] using m.comp (f := (a⁻¹ * · * a)) (by fun_prop)
  have t := T.measurable_θ.comp (measurable_prodMk_left (x := p))
  have law {φ : GalQ → ℂ} (m : Measurable fun z => φ (T.galois z)) (i : inertia p ≤ kernel φ) {B} (b : MeasurableSet B) :=
    (Measure.map_apply (m.comp t) b).trans (T.law p (m b) fun z h u k => by simpa [i (T.galois_inertia p u k) _] using h)
  refine ⟨(m'.comp t).aemeasurable, (m.comp t).aemeasurable, Measure.ext fun B b =>
    (law m' (IsGood.conjugate ⟨p.2, p.2.ne_zero, i⟩ _).3 b).trans (.trans (.trans (congrArg _ ?_) (measure_preimage_mul _ a⁻¹ _)) (law m i b).symm)⟩
  ext; simp [unitBand, z, conjugate, mul_assoc]

theorem integral_places {H : Subgroup GalQ} {p : Nat.Primes} {x τ} (o : IsOpen (H : Set GalQ)) (c : x ∈ classes ℂ H) (i : inertia p ≤ kernel x) (f : IsFrobMod p τ) :
    Integrable (fun v => x (T.galois (T.θ (p, v)))) (placesOver D p) ∧ ∫ v, x (T.galois (T.θ (p, v))) ∂placesOver D p = induce H ⊤ x τ / H.index := by
  have := finiteIndex_of_isOpen o
  have : CompactSpace (inertia p) := isCompact_iff_compactSpace.1 (isClosed_inertia p).isCompact
  let Φ (a : GalQ × inertia p) := a.1 * τ * a.1⁻¹ * a.2
  have r : range Φ = {σ | IsFrobMod p σ} := subset_antisymm (range_subset_iff.2 fun a => (f.conj _).mul a.2.2) fun σ h =>
    let ⟨g, m⟩ := f.exists_conj p.2 h; ⟨⟨g, _, m⟩, mul_inv_cancel_left ..⟩
  have l : IsLocallyConstant (x ∘ Φ) := (IsLocallyConstant.iff_exists_open _).2 fun a =>
    ⟨_, o.preimage (continuous_fst.mul_const a.1⁻¹), by simp, fun b m => (i b.2.2 _).trans
      (.trans (by simpa [conjugate, mul_assoc] using (congrFun (conjugate_of_mem c m) (b.1 * τ * b.1⁻¹)).symm) (i a.2.2 _).symm)⟩
  have cl B : MeasurableSet (T.galois ⁻¹' (x ⁻¹' B ∩ range Φ)) := by
    rw [← image_preimage_eq_inter_range]
    exact (((isOpen_compl_iff.1 (l Bᶜ)).isCompact.image (by fun_prop)).isClosed.preimage (map_continuous _)).measurableSet
  let φ := (range Φ).indicator x
  have m : Measurable fun z => φ (T.galois z) := fun B b => by
    change MeasurableSet (T.galois ⁻¹' (φ ⁻¹' B))
    rw [indicator_preimage]; exact (cl B).union ((measurable_const b).diff (by simpa using! cl univ))
  have k : inertia p ≤ kernel φ := fun u m σ => by
    have : IsFrobMod p (σ * u) ↔ IsFrobMod p σ := ⟨fun h => by simpa using h.mul (inv_mem m), (·.mul m)⟩
    by_cases h : IsFrobMod p σ <;> simp [φ, r, this, h, i m σ]
  have e {σ} (h : IsFrobMod p σ) : φ σ = x σ := indicator_of_mem (r ▸ h) x
  have ae : _ =ᵐ[placesOver D p] _ := (T.isFrobenius p).mono fun v => e
  obtain ⟨B, b⟩ := (isCompact_range l.continuous).isBounded.exists_norm_le
  have int : Integrable (fun v => φ (T.galois (T.θ (p, v)))) (placesOver D p) := .of_bound (identDistrib T m k 1).aemeasurable_snd.aestronglyMeasurable B <|
    (T.isFrobenius p).mono fun v h => b _ (by rw [e h, range_comp, r]; exact ⟨_, h, rfl⟩)
  refine ⟨int.congr ae, ?_⟩
  rw [← integral_congr_ae ae, eq_div_iff (mod_cast H.index_ne_zero_of_finite), mul_comm, ← nsmul_eq_mul, ← H.relIndex_top_right, ← card_reps (relIndex_ne_zero H ⊤),
    ← Finset.sum_eq_card_nsmul fun g _ => (identDistrib T m k g).integral_eq, ← integral_finsetSum _ fun g _ => (identDistrib T m k g).integrable_iff.2 int]
  refine integral_eq_const ((T.isFrobenius p).mono fun v (h : IsFrobMod ..) => ?_)
  have := (IsGood.induce ⟨p.2, p.2.ne_zero, i⟩).frob_pow (induce_mem_classes c le_top) h f 1
  rw [pow_one, pow_one, induce_apply] at this
  exact (Finset.sum_congr rfl fun g _ => e (by simpa using h.conj g⁻¹)).trans this

end Proof

open Proof in
theorem densities {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) : Densities where
  densityOne_iff := densityOne_iff T
  most_iff := most_iff
  chebotarev := chebotarev T
  dense_places T _ h := dense_iff_inter_open.2 fun _ o n => by
    obtain ⟨c, pos, h⟩ := le_window T o n (Integers.most_iff.1 h)
    obtain ⟨ω, q, m⟩ := nonempty_of_measure_ne_zero ((ENNReal.ofReal_pos.2 pos).trans_le h.exists.choose_spec).ne'
    exact ⟨_, m, ω, q, rfl⟩
  integral_places := integral_places

end GaussianFoundations.SlidingFunctions.Systems
