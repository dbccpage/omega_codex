import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Codes

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set GaussianFoundations.Flag
open Integers (placesOver primesIn mem_primesIn)
open Rules (mass)
variable {L : Lin} [World L]

structure IsFamily (E : ℝ → L.Sub Unit) : Prop where
  uniformContinuous : UniformContinuous E
  low : ∀ η > 0, ∀ᶠ ξ in atBot, ∃ Y, Bdl Y ∧ dist Y (E ξ) ≤ η ∧ ht Y ≤ η

namespace Values

theorem frequently_window {f : Nat.Primes → ℝ} {M M' ℓ : ℝ} (n : ∀ p, 0 ≤ f p) (h : ∃ᶠ t in atTop, M * t ≤ ∑ p ∈ primesIn t 0, f p) (l : M' < M) (q : 0 < ℓ) :
    ∃ᶠ t in atTop, M' * ℓ ≤ ∑ p ∈ primesIn ℓ t, f p := by
  classical
  by_contra! k
  obtain ⟨s, k⟩ := eventually_atTop.1 (k.and (eventually_ge_atTop 0))
  have s0 := (k s le_rfl).2
  have p := (Finset.sum_nonneg fun p _ => n p).trans (k s le_rfl).1.le
  have ind (j : ℕ) : ∑ p ∈ primesIn (s + j * ℓ) 0, f p ≤ ∑ p ∈ primesIn s 0, f p + j * (M' * ℓ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have j0 : 0 ≤ j * ℓ := by positivity
      rw [Nat.cast_succ, show primesIn (s + (j + 1) * ℓ) 0 = primesIn (s + j * ℓ) 0 ∪ primesIn ℓ (s + j * ℓ) by
        ext; simp only [Finset.mem_union, mem_primesIn, mem_Ico]; grind, Finset.sum_union (by simp only [Finset.disjoint_left, mem_primesIn, mem_Ico]; grind)]
      linarith [(k (s + j * ℓ) (by linarith)).1]
  obtain ⟨t, h, t0, big⟩ := (h.and_eventually ((eventually_ge_atTop 0).and
    ((tendsto_id.const_mul_atTop (sub_pos.2 l)).eventually_gt_atTop (∑ p ∈ primesIn s 0, f p + M' * ℓ)))).exists
  have c := (div_le_iff₀ q).1 (Nat.le_ceil (t / ℓ))
  grw [Finset.sum_le_sum_of_subset_of_nonneg (s := primesIn t 0) (t := primesIn (s + ⌈t / ℓ⌉₊ * ℓ) 0) (f := f)
    (fun p m => mem_primesIn.2 (Ico_subset_Ico_right (by linarith) (mem_primesIn.1 m))) fun p _ _ => n p, ind, (Nat.ceil_lt_add_one (by positivity)).le] at h
  rw [show (t / ℓ + 1) * (M' * ℓ) = M' * t + M' * ℓ by field_simp] at h
  dsimp at big; linarith

theorem riemann_sum {f : ℝ → ℝ} (a : Antitone f) {c : ℝ} (p : 0 ≤ c) (t) (N : ℕ) :
    c * ∑ j ∈ .range N, f (t + j * c) - ∫ x in t..t + N * c, f x ∈ Icc 0 (c * (f t - f (t + N * c))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, show t + (N + 1 : ℕ) * c = t + N * c + c by push_cast; ring]
    generalize t + N * c = u at *
    have l := le_add_of_nonneg_right (a := u) p
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => f (u + c)) l (by simp) a.intervalIntegrable fun _ m => a m.2
    have h2 := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => f u) l a.intervalIntegrable (by simp) fun _ m => a m.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := u) a.intervalIntegrable a.intervalIntegrable]
    constructor <;> linarith [ih.1, ih.2]

theorem grid_values {X : ℝ → L.Sub Unit} {y : L.SubspaceFlag} {K V : L.Sub Unit} {S c t e} {N : ℕ} (a : Antitone X) (k : On S K) (o : y.In (On Sᶜ ·)) (v : On Sᶜ V)
    (p : c ∈ Icc 0 e) (near : ∫ τ in t..t + N * c, dist (K ⊔ X τ) (K ⊔ y τ) ≤ e * (1 - rk K)) :
    |c * ∑ j ∈ .range N, exc (X (t + j * c)) (K ⊔ V) - (∫ τ in t..t + N * c, exc (y τ) V) * (1 - rk K)| ≤ 2 * e * (1 - rk K) := by
  have l : t ≤ t + N * c := le_add_of_nonneg_right (mul_nonneg N.cast_nonneg p.1)
  have aX : Antitone fun τ => exc (X τ) (K ⊔ V) := fun _ _ l => excess_mono₃ (a l) le_rfl
  have aY : Antitone fun τ => exc (y τ) V := fun _ _ l => excess_mono₃ (y.antitone l) le_rfl
  have h1 := riemann_sum aX p.1 t N
  have h2 := (intervalIntegral.norm_integral_le_of_norm_le (f := fun τ => exc (X τ) (K ⊔ V) - exc (y τ) V * (1 - rk K)) l (.of_forall fun τ _ => by
    have e : exc (K ⊔ y τ) (K ⊔ V) = exc (y τ) V * (1 - rk K) := by
      simpa [sup_comm] using excess_sup_pow₂ (On.indep_compl k (o τ)).symm (On.indep_compl k v).symm
    rw [← e, exc, exc, sub_sub_sub_cancel_right, ← sup_sup_distrib_left, sup_left_comm, ← sup_assoc, ← sup_assoc]
    exact (abs_rk_sub_le ..).trans ((dist_sup_sup ..).trans (by simp)))
    (intervalIntegrable_dist l (((antitone_const (c := K)).sup a).antitoneOn _) (((antitone_const (c := K)).sup y.antitone).antitoneOn _))).trans near
  rw [intervalIntegral.integral_sub aX.intervalIntegrable (aY.intervalIntegrable.mul_const _), intervalIntegral.integral_mul_const, Real.norm_eq_abs] at h2
  have h3 := mul_le_mul p.2 (exc_le_one_sub_rk (X t) (le_sup_left (a := K) (b := V))) (by simp) (p.1.trans p.2)
  rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, mul_nonneg p.1 (exc_nonneg (X (t + N * c)) (K ⊔ V))]

theorem abs_integral_excess_sub_le {y : L.SubspaceFlag} {s t e : ℝ} (h : y.LawSupportedIn (Icc (s - e) (t + e))) (l : s ≤ t) (p : 0 ≤ e) (V : L.Sub Unit) :
    |(∫ τ in s..t, exc (y τ) V) - (y.mean - y.meanOn V - s * (1 - rk V))| ≤ 3 * e := by
  have a : Antitone fun τ => exc (y τ) V := fun _ _ l => excess_mono₃ (y.antitone l) le_rfl
  have k := (((integrates_meanOn_sub y ⊤ (s - e)).sub (integrates_meanOn_sub y V (s - e))).on (g := fun τ => exc (y τ) V)
    (measurableSet_Ioc (a := s - e) (b := t + e)) fun τ => by
      rcases le_or_gt τ (s - e) with n | n
      · simp [n, n.not_gt, lawSupportedIn_Ici_iff.1 (h.mono fun _ k => n.trans k.1)]
      rcases le_or_gt τ (t + e) with m | m
      exacts [by simp [n, m, n.not_ge, excess_eq_rank_sub_rank_inf₂], by simp [n.not_ge, m.not_ge, (lawSupportedIn_Icc_iff.1 h).2 τ m]]).2
  rw [← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_add_adjacent_intervals (b := s) a.intervalIntegrable a.intervalIntegrable,
    ← intervalIntegral.integral_add_adjacent_intervals (a := s) (b := t) a.intervalIntegrable a.intervalIntegrable, meanOn_top, rk_top, Nat.card_unique, Nat.cast_one] at k
  have b {s t} (q : t - s = e) : |∫ τ in s..t, exc (y τ) V| ≤ e := by
    simpa [q, abs_of_nonneg p] using intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) fun τ _ =>
      (Real.norm_of_nonneg (exc_nonneg (y τ) V)).trans_le ((excess_le_rk₂ ..).trans (rk_le_one _))
  have ⟨b1, b2⟩ := And.intro (b (sub_sub_cancel s e)) (b (add_sub_cancel_left t e))
  rw [abs_le] at b1 b2 ⊢; constructor <;> nlinarith [rk_nonneg V, rk_le_one V]

theorem grid_bounds {X : ℝ → L.Sub Unit} {y : L.SubspaceFlag} {K V : L.Sub Unit} {S b r e ε M} {N : ℕ} (a : Antitone X) (k : On S K) (o : y.In (On Sᶜ ·)) (v : On Sᶜ V)
    (b0 : 0 < b) (N0 : (0 : ℝ) < N) (hr : r ∈ Icc 0 1) (z : y.mean = 0) (sc : y.LawSupportedIn (Icc (-b * r - e) (-b * r + b + e))) (fine : b / N ≤ e)
    (near : ∫ τ in -b..b, dist (K ⊔ X τ) (K ⊔ y τ) ≤ e * (1 - rk K)) (small : 20 * e ≤ ε * b) (big : b * (M - r * rk V - 3 * ε / 4) + 5 * e ≤ y.meanOn V) :
    N * (1 - rk K) * (r - ε / 4) ≤ ∑ j ∈ .range N, exc (X (-b * r + j * (b / N))) K ∧
      ∑ j ∈ .range N, exc (X (-b * r + j * (b / N))) (K ⊔ V) ≤ N * (1 - rk K) * (r - M + 3 * ε / 4) := by
  have c := div_pos b0 N0
  have eN := mul_div_cancel₀ b N0.ne'
  have r0 := sub_nonneg.2 (rk_le_one K)
  have h1 {V} (v : On Sᶜ V) := abs_le.1 <| grid_values (t := -b * r) (N := N) a k o v ⟨c.le, fine⟩ <| eN.symm ▸
    (intervalIntegral.integral_mono_interval (by nlinarith [hr.2]) (by linarith) (by nlinarith [hr.1]) (.of_forall fun _ => dist_nonneg)
      (intervalIntegrable_dist (neg_le_self b0.le) (((antitone_const (c := K)).sup a).antitoneOn _) (((antitone_const (c := K)).sup y.antitone).antitoneOn _))).trans near
  simp only [eN] at h1
  have h2 V := abs_le.1 (abs_integral_excess_sub_le sc (by linarith) (c.le.trans fine) V)
  constructor <;> refine le_of_mul_le_mul_left ?_ c <;> rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ N0.ne']
  · have ⟨h1, h2⟩ := And.intro (h1 (On _).bot).1 (mul_le_mul_of_nonneg_right (h2 ⊥).1 r0)
    simp only [sup_bot_eq, meanOn_bot, rk_bot, z] at h1 h2
    linarith [mul_le_mul_of_nonneg_right small r0]
  · linarith [(h1 v).2, mul_le_mul_of_nonneg_right (z ▸ (h2 V).2) r0, mul_le_mul_of_nonneg_right big r0]

variable [Sheaves L] [Places L] [Averages L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {E : ℝ → L.Sub Unit} {X : L.Sub Unit}
  {r h ε M : ℝ}

theorem le_rampPairing_of_small_defect_centred {v : L.Place} {a b : ℝ} (p : 0 < a) (l : a ≤ b) (Y X : L.Sub Unit) :
    rk (redAt v b Y ⊓ redAt v b X) ≤ response v a (centred Y) (ind X) + rk Y * rk X := by
  have q := p.trans_le l
  obtain ⟨ρ, r⟩ := exists_ramps v q one_half_pos
  have sc : ((ind Y).shift (-(1 / 2))).LawSupportedIn (Icc (-(1 / 2)) (1 / 2)) := lawSupportedIn_Icc_iff.2 ⟨by simp [ind_apply], fun t l => by
    rw [shift_apply, ind_apply, ite_eq_right, ite_eq_right] <;> linarith⟩
  have le := rk_mono (inf_le_inf_right (redAt v _ X) (r.le (N := redAt v _ Y) sc fun τ m => le_sup_of_le_left ((redAt v _).mono (by
    rw [shift_apply, ind_apply]; split_ifs; exacts [le_top, le_rfl, by linarith [m.2]]))))
  have e := r.response X sc
  generalize rk (ρ _ ⊓ _) = u at *
  rw [show 2 * (1 / 2) * b = b by ring] at le
  rw [rampPairing_shift_left, mean_ind] at e
  rw [centred, rampPairing_shift_left, mean_ind]; linarith [rampPairing_anti v (ind Y) (ind X) p l]

omit [Averages L] in
theorem fades_family (F : IsFamily E) (o : ∀ ξ, On C.sitesᶜ (E ξ)) : C.IsAsymptoticallyHeightZero₂ fun z => centred (E (Z.pos z)) := by
  refine ⟨(LipschitzWith.of_dist_le_mul (K := 2) dist_centred).uniformContinuous.comp (F.1.comp Z.lipschitz_pos.uniformContinuous), fun z η p => ?_⟩
  filter_upwards [(tendsto_atBot_add_const_left _ (Z.pos z) tendsto_neg_atTop_atBot).eventually (F.2 _ (half_pos p))] with t ⟨Y, b, d, h⟩
  obtain ⟨X, b, o, e, e'⟩ := exists_off (o (Z.pos z + -t)) b
  rw [Z.pos_mul, Z.pos_real]
  exact ⟨_, isMark_centred o, (dist_centred ..).trans (by linarith), fun τ => by rw [centred_apply]; split_ifs <;> simp [p.le, b, show ht X ≤ η by linarith]⟩

variable (D E X h) in
def overlap (p : Nat.Primes) : ℝ :=
  Real.log p / p * ∫ v, rk (redAt v (h * (Real.log p / p) * D.ord p v) (E (-Real.log p)) ⊓ redAt v _ X) ∂placesOver D p

omit [Averages L] in
theorem overlap_nonneg (p) : 0 ≤ overlap D E X h p := mul_nonneg (by positivity) (integral_nonneg fun _ => rk_nonneg _)

theorem sum_overlap_le {P s} (A : Avg D (primeWeightsAtThickness h P) s fun ω => centred (E (-Real.log ω.1))) (q : 0 < h) (l : s ≤ 1) (e : ∀ ξ, rk (E ξ) = r) (b : Bdl X) :
    h * ∑ p ∈ P, overlap D E X h p ≤
      (average D (primeWeightsAtThickness h P) s fun ω => centred (E (-Real.log ω.1))).meanOn X + ht X / s + (primeWeightsAtThickness h P).degree * (r * rk X) := by
  have i := (A.integrable (ind X)).add (integrable_const (r * rk X))
  grw [← A.integral_ind_le b, ← loads_real_univ (D := D) A.1, ← smul_eq_mul _ (r * _), ← integral_const, ← integral_add' (A.integrable _) (integrable_const _),
    integral_loads A.1 support_primeWeightsAtThickness i, Finset.mul_sum]
  refine Finset.sum_le_sum fun p m => ?_
  have u := mul_pos q (Integers.weight_pos p)
  rw [overlap, primeWeightsAtThickness_of_mem m, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun _ => rk_nonneg _) (integrable_loads.1 i p (by rwa [primeWeightsAtThickness_of_mem m]))
    ((ae_ord_pos D p).mono fun v o => ?_)) u.le
  simp only [Pi.add_apply, markOrder, primeWeightsAtThickness_of_mem m, ← e (-Real.log p)]
  exact le_rampPairing_of_small_defect_centred (mul_pos (mul_pos A.2 u) o) (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left u.le l) o.le) ..

variable [Averages.Quotients L] [PrimeWeights]

theorem exists_grid (F : IsFamily E) (e : ∀ ξ, rk (E ξ) = r) (o : ∀ ξ, On C.sitesᶜ (E ξ)) (bX : Bdl X) (oX : On C.sitesᶜ X) (q : 0 < h) (p : 0 < ε)
    (mean : ∃ᶠ t in atTop, M * t ≤ ∑ p ∈ primesIn t 0, overlap D E X h p) : ∃ (w N : ℕ) (η : ℝ) (α : Z → ℝ), 0 < w ∧ w ≤ 24 * (1 + ht X / ε) ∧ 0 < N ∧
      C.IsPoint η α ∧ Continuous α ∧ ∀ H > 0, ∃ Y : ℕ → L.Sub Unit, (∀ j, Bdl (Y j) ∧ ht (Y j) ≤ H) ∧
        N * (mass α / w) * (r - ε / 4) ≤ ∑ j ∈ .range N, exc (Y j) (C.K w α) ∧
          ∑ j ∈ .range N, exc (Y j) (C.K w α ⊔ X) ≤ N * (mass α / w) * (r - M + 3 * ε / 4) := by
  obtain ⟨δ, δ0, δ1⟩ := exists_between (by positivity : 0 < min (1 / 4) (ε / 30000))
  rw [lt_min_iff] at δ1
  have X0 := div_nonneg (ht_nonneg bX) p.le
  obtain ⟨n, n1, n2⟩ : ∃ n : ℕ, 8 * (ht X / ε) < n ∧ n ≤ 8 * (ht X / ε) + 1 :=
    ⟨⌊8 * (ht X / ε)⌋₊ + 1, by simpa using Nat.lt_floor_add_one (8 * (ht X / ε)), by simpa using Nat.floor_le (by positivity)⟩
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨N, N1⟩ := exists_nat_gt δ⁻¹
  have N0 := (inv_pos.2 δ0).trans N1
  have eh : n / h * h = n := div_mul_cancel₀ _ q.ne'
  have δn := mul_pos δ0 n0
  have sm : δ ^ 2 * n ≤ δ * n / 4 ∧ δ * n ≤ n / 4 := by constructor <;> nlinarith
  obtain ⟨η, val, hη⟩ := (((fades_family F o).exists_values (w := 3 * n) q (div_pos n0 q) ⟨δ0, δ1.1.le⟩ (by push_cast; linarith)).and
    (Ioc_mem_nhdsGT (b := 0) (a := 1 / 4) (by norm_num))).exists
  obtain ⟨α, -, P, -, cα, -⟩ := C.exists_points hη
  have w0 : 0 < 3 * n := by simpa using n0
  refine ⟨3 * n, N, η, α, w0, by push_cast; linarith, mod_cast N0, P, cα, fun H hH => ?_⟩
  obtain ⟨t, big, b, hb, Y, anti, tr, k⟩ := ((frequently_window overlap_nonneg mean (sub_lt_self M δ0) (div_pos n0 q)).and_eventually
    (val H hH {1} {α} (by simpa))).exists
  simp only [Finset.mem_singleton, forall_eq, Z.pos_one, add_zero, Flow.shift_one, eh, Nat.cast_mul, Nat.cast_ofNat, mem_Icc, abs_le] at hb k
  obtain ⟨deg, k⟩ := k
  have b0 : 0 < b := by linarith
  have ⟨r0, r1⟩ : 0 ≤ r ∧ r ≤ 1 := e 0 ▸ ⟨rk_nonneg _, rk_le_one _⟩
  have A : Avg D (primeWeightsAtThickness h (primesIn (n / h) t)) (Real.exp (-η / 2)) fun ω => centred (E (-Real.log ω.1)) :=
    ⟨fun p => (primeWeightsAtThickness_mem q.le p).1, Real.exp_pos _, .of_prime fun p : Nat.Primes => centred (E (-Real.log p))⟩
  have on := on_average A fun _ => (isMark_centred (o _)).3
  replace k := k _ _ ⟨A.3, fun _ => isMark_centred (o _), 0, by simp, by simp; positivity, .of_forall fun ω => (rampDist₁_le_dist ..).trans (by simp [C.pos_frob])⟩ on
    (by rw [dist_self]; positivity)
  have pair := sum_overlap_le A q (Real.exp_le_one_iff.2 (by linarith [hη.1])) e bX
  have sc := A.average_lawSupportedIn (a := -r) (b := 1 - r) (.of_forall fun ω => lawSupportedIn_Icc_iff.2 ⟨by simp [centred_apply, e], fun t l => by
    rw [centred_apply, e, ite_eq_right, ite_eq_right] <;> linarith⟩)
  have zero := (mean_average A).trans (integral_eq_zero_of_ae (.of_forall fun _ => (isMark_centred (o _)).2))
  generalize average D _ _ _ = y, (primeWeightsAtThickness h _).degree = d at *
  replace big : b * (M - δ) ≤ h * ∑ p ∈ primesIn (n / h) t, overlap D E X h p := by
    rcases le_total (M - δ) 0 with l | l
    · exact (mul_nonpos_of_nonneg_of_nonpos b0.le l).trans (mul_nonneg q.le (Finset.sum_nonneg fun p _ => overlap_nonneg p))
    · grw [← big, hb.2]; apply le_of_eq; field_simp
  have hX : ht X / Real.exp (-η / 2) ≤ ε * n / 4 := by
    rw [← mul_div_assoc, div_lt_iff₀ p] at n1
    grw [div_le_iff₀ A.2, ← (by linarith [Real.add_one_le_exp (-η / 2), hη.2] : 1 / 2 ≤ Real.exp (-η / 2))]; linarith
  exact ⟨fun j => Y (-b * r + j * (b / N)), fun j => ⟨(tr _).1, (tr _).ht_le hH.le⟩, P.1.one_sub_rank_eq_mass_div (P.1.mass_lt w0) () ▸
    grid_bounds (e := 483 * δ * n) anti (C.on_K ..) on oX b0 N0 ⟨r0, r1⟩ zero (sc.mono (Icc_subset_Icc (by nlinarith only [r0, r1, deg, hb, sm, δn])
      (by nlinarith only [r0, r1, deg, hb, sm, δn]))) (by grw [← N1, hb.2, div_inv_eq_mul]; linarith)
      (k.trans_eq (by rw [P.1.one_sub_rank_eq_mass_div (P.1.mass_lt w0) ()]; push_cast; field_simp; ring)) (by nlinarith only [δ1, hb, sm, p, n0]) (by
        have : (d - b) * (r * rk X) ≤ 2 * (δ * n) * 1 := mul_le_mul (by linarith) ((mul_le_of_le_one_right r0 (rk_le_one X)).trans r1) (mul_nonneg r0 (by simp)) (by positivity)
        nlinarith only [this, pair, big, hX, δ1, hb, sm, p, n0, δ0])⟩

end Values
end GaussianFoundations.Motives
