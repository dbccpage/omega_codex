import Gln.GaussianModel.Foundations.Laurent.Series.Basic

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology Metric
variable {F : Type} [OpField F] {ι : Type*} {g : Sym} {X Y E : Ser F} {x : F} {a b c r : ℝ} {m n : ℤ}

def rk (a : ℝ) (X : Ser F) : ℝ := infDist X (Val a : AddSubgroup (Ser F))

theorem rk_lt_iff : rk a X < r ↔ ∃ Y ∈ Val a, ‖X - Y‖ < r := by rw [rk, infDist_lt_iff ⟨0, zero_mem _⟩]; simp [dist_eq_norm]
theorem le_rk_iff : r ≤ rk a X ↔ ∀ Y ∈ Val a, r ≤ ‖X - Y‖ := by rw [← not_lt, rk_lt_iff]; simp
theorem rk_le (h : Y ∈ Val a) : rk a X ≤ ‖X - Y‖ := le_rk_iff.1 le_rfl Y h
theorem rk_le_of_sub (h : X - Y ∈ Val a) : rk a X ≤ ‖Y‖ := by simpa using rk_le (X := X) h
@[simp] theorem rk_nonneg (a) (X : Ser F) : 0 ≤ rk a X := infDist_nonneg
theorem rk_le_rank (a) (X : Ser F) : rk a X ≤ ‖X‖ := rk_le_of_sub (by simp)
theorem rk_le_one (a) (X : Ser F) : rk a X ≤ 1 := (rk_le_rank ..).trans (rank_le_one _)
@[simp] theorem rk_zero : rk a (0 : Ser F) = 0 := infDist_zero_of_mem (zero_mem _)
theorem Val.rk_eq_zero (h : X ∈ Val a) : rk a X = 0 := infDist_zero_of_mem h
@[simp] theorem rk_ceil (a : ℝ) (X : Ser F) : rk ⌈a⌉ X = rk a X := by simp [rk]
@[gcongr] theorem rk_mono (X : Ser F) (l : a ≤ b) : rk a X ≤ rk b X := le_rk_iff.2 fun _ h => rk_le (Val.mono h l)
@[fun_prop] theorem continuous_rk (a) : Continuous (rk (F := F) a) := continuous_infDist_pt _

theorem le_rk_add_rk (h : ∀ X' ∈ Val a, ∀ Y' ∈ Val b, r ≤ ‖X - X'‖ + ‖Y - Y'‖) : r ≤ rk a X + rk b Y :=
  sub_le_iff_le_add.1 <| le_rk_iff.2 fun X' p => sub_le_comm.1 <| le_rk_iff.2 fun Y' q => by linarith [h X' p Y' q]

theorem rk_add_le (a) (X Y : Ser F) : rk a (X + Y) ≤ rk a X + rk a Y :=
  le_rk_add_rk fun _ p _ q => (rk_le (add_mem p q)).trans (by rw [add_sub_add_comm]; exact norm_add_le ..)

theorem rk_mul_le (a b) (X Y : Ser F) : rk (a + b) (X * Y) ≤ rk a X + rk b Y := le_rk_add_rk fun _ p _ q => (rk_le (Val.mul p q)).trans (rank_mul_sub_le ..)

theorem rk_val_mul (h : X ∈ Val a) (l : c ≤ a + b := by linarith) : rk c (X * Y) ≤ rk b Y := by grw [l, rk_mul_le, Val.rk_eq_zero h, zero_add]
theorem rk_mul_val (h : Y ∈ Val b) (l : c ≤ a + b := by linarith) : rk c (X * Y) ≤ rk a X := by grw [l, rk_mul_le, Val.rk_eq_zero h, add_zero]

@[simp] theorem rk_neg : rk a (-X) = rk a X :=
  have k (X : Ser F) : rk a (-1 * X) ≤ rk a X := rk_val_mul (neg_mem Val.one)
  le_antisymm (by simpa using k X) (by simpa using k (-X))

theorem rk_sub_comm (a) (X Y : Ser F) : rk a (X - Y) = rk a (Y - X) := by rw [← rk_neg, neg_sub]
theorem rk_sub_le (a) (X Y : Ser F) : rk a (X - Y) ≤ rk a X + rk a Y := by simpa [sub_eq_add_neg] using rk_add_le a X (-Y)
theorem rk_le_add_rk (a) (X Y : Ser F) : rk a X ≤ rk a Y + rk a (X - Y) := by simpa using rk_add_le a Y (X - Y)
theorem rk_le_add_rank (a) (X Y : Ser F) : rk a X ≤ rk a Y + ‖X - Y‖ := by grw [← rk_le_rank a]; exact rk_le_add_rk ..
theorem abs_rk_sub_le (a) (X Y : Ser F) : |rk a X - rk a Y| ≤ ‖X - Y‖ := by have := rk_le_add_rank a X Y; have := rk_le_add_rank a Y X; have := norm_sub_rev X Y; grind
theorem rk_sum_le (a) (s : Finset ι) (X : ι → Ser F) : rk a (∑ i ∈ s, X i) ≤ ∑ i ∈ s, rk a (X i) := Finset.le_sum_of_subadditive _ rk_zero.le (rk_add_le a) ..

theorem rk_congr (h : X - Y ∈ Val a) : rk a X = rk a Y := by
  linarith [rk_le_add_rk a X Y, rk_le_add_rk a Y X, rk_sub_comm a X Y, Val.rk_eq_zero h]

@[simp] theorem rk_copy : rk a (g • X) = rk a X :=
  have k (g : Sym) (X : Ser F) : rk a (g • X) ≤ rk a X := le_rk_iff.2 fun Y h => (rk_le (Val.copy (g := g) h)).trans (by simp [← smul_sub])
  (k g X).antisymm (by simpa using k g⁻¹ (g • X))

theorem rk_of (a) (P : LaurentSeries F) : rk a (of P) = Formal.rk ⌈a⌉ P := by
  refine le_antisymm ?_ (le_rk_iff.2 fun Y h => ?_)
  · obtain ⟨A, f, B, m, l⟩ := Formal.factors ⌈a⌉ P
    rw [← of_mem_val, map_sub] at m
    grw [rk_le_of_sub m, map_mul, map_mul, rank_mul_le_mid, ← C_def, C.rank_map, l]
  · obtain ⟨Q, rfl⟩ := Val.series h
    rw [← map_sub, rank_of]
    exact (Formal.rk_le_of_sub (by simpa [of_mem_val] using h)).trans (Formal.rk_le_rank ..)

theorem tendsto_rk_atTop (X : Ser F) : Tendsto (rk · X) atTop (𝓝 ‖X‖) := by
  refine tendsto_order.2 ⟨fun r l => ?_, fun _ l => .of_forall fun _ => (rk_le_rank ..).trans_lt l⟩
  obtain ⟨_, ⟨P, rfl⟩, d⟩ := exists_series X (half_pos (sub_pos.2 l))
  have := norm_sub_norm_le X (of P)
  rw [rank_of] at this
  filter_upwards [((Formal.tendsto_rk P).comp (tendsto_ceil_atTop (α := ℝ))).eventually_const_lt (show (‖X‖ + r) / 2 < _ by linarith)] with a h
  rw [comp_apply, ← rk_of] at h
  linarith [abs_le.1 (abs_rk_sub_le a X (of P))]

theorem tendsto_rk_atBot (X : Ser F) : Tendsto (rk · X) atBot (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (rk_nonneg ..), fun r l => ?_⟩
  obtain ⟨Y, h, d⟩ := exists_series X l
  obtain ⟨n, h⟩ := exists_val h
  exact (eventually_le_atBot _).mono fun _ l => rk_lt_iff.2 ⟨Y, Val.mono h l, d⟩

theorem rk_idem (i : E * E = E) (p : 0 < a) : rk a E = ‖E‖ := (rk_le_rank ..).antisymm <| le_rk_iff.2 fun Y h => by
  obtain ⟨Z, -, -, e⟩ := exists_inverse (X := 1 - Y) (by simpa using Val.one_of_pos h p)
  convert rank_mul_le_mid E (E - Y) Z using 2
  linear_combination (norm := noncomm_ring) -E * e - i * Z

theorem Val.idem_eq_zero (h : E ∈ Val a) (i : E * E = E) (p : 0 < a) : E = 0 := by rw [← norm_eq_zero, ← rk_idem i p, Val.rk_eq_zero h]

theorem rank_coeff_le (h : X ∈ Val b) (l : n < a) : ‖coeff n X‖ ≤ (n + 1 - ⌈b⌉).toNat * rk a X := by
  obtain ⟨P, rfl⟩ := Val.series h
  rw [coeff_of, rk_of]; exact Formal.rank_coeff_le (of_mem_val.1 h) (Int.lt_ceil.2 l)

theorem rank_monomial (n : ℤ) (x : F) : ‖t F ^ n • C x‖ = ‖x‖ := by rw [← of_single, rank_of, Formal.rank_single]

theorem rk_le_sum_coeff (h : X ∈ Val b) (a : ℝ) : rk a X ≤ ∑ n ∈ .Ico ⌈b⌉ ⌈a⌉, ‖coeff n X‖ := by
  grw [← rk_ceil, rk_le_of_sub (Val.sub_sum (m := ⌈b⌉) (by simpa) _), norm_sum_le]; simp only [rank_monomial, le_rfl]

theorem rk_succ (h : X ∈ Val n) : rk (n + 1) X = ‖coeff n X‖ :=
  le_antisymm (by simpa [Finset.Ico_add_one_right_eq_Icc] using rk_le_sum_coeff h (n + 1)) (by simpa using rank_coeff_le h (lt_add_one (n : ℝ)))

theorem rk_one (h : X ∈ Val 0) : rk 1 X = ‖coeff 0 X‖ := by simpa using rk_succ (n := 0) (by simpa using h)

theorem rk_C (p : 0 < a) : rk a (C x) = ‖x‖ := le_antisymm (by simpa using rk_le_rank a (C x)) <| by
  simpa [rk_one] using rk_mono (C x) (show (1 : ℝ) ≤ ⌈a⌉ from mod_cast Int.one_le_ceil_iff.2 p)

theorem rank_idem_le (i : E * E = E) (h : E ∈ Val b) : ‖E‖ ≤ ∑ n ∈ .Icc ⌈b⌉ 0, ‖coeff n E‖ := by
  simpa [rk_idem i, ← Finset.Ico_add_one_right_eq_Icc] using rk_le_sum_coeff h 1

theorem lipschitzOnWith_coeff (n : ℤ) (a : ℝ) : LipschitzOnWith (n + 1 - ⌈a⌉).toNat (coeff (F := F) n) (Val (F := F) a) :=
  .of_dist_le_mul fun X h Y k => by
    grw [dist_eq_norm, dist_eq_norm, ← map_sub, rank_coeff_le (sub_mem h k) (lt_add_one (n : ℝ)), rk_le_rank]; rfl

theorem continuousOn_coeff (n : ℤ) (a : ℝ) : ContinuousOn (coeff (F := F) n) (Val (F := F) a) := (lipschitzOnWith_coeff n a).continuousOn

theorem isClosed_val (a : ℝ) : IsClosed (Val (F := F) a : Set (Ser F)) := IsSeqClosed.isClosed fun X Y h l => by
  have c (n) : CauchySeq fun i => coeff n (X i) := (lipschitzOnWith_coeff n a).cauchySeq_comp l.cauchySeq (range_subset_iff.2 h)
  choose f s using fun n => cauchySeq_tendsto_of_complete (c n)
  have m : mk ⌈a⌉ f ∈ Val a := val_ceil (F := F) a ▸ mk_mem_val
  have k (b) : rk b (Y - mk ⌈a⌉ f) ≤ ∑ n ∈ .Ico ⌈a⌉ ⌈b⌉, ‖f n - f n‖ :=
    le_of_tendsto_of_tendsto' (((continuous_rk b).tendsto _).comp (l.sub_const _)) (tendsto_finsetSum _ fun n _ => ((s n).sub_const _).norm) fun i =>
      (rk_le_sum_coeff (sub_mem (h i) m) b).trans_eq (Finset.sum_congr rfl (by simp +contextual))
  rwa [sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_tendsto' (tendsto_rk_atTop (Y - mk ⌈a⌉ f)) (by simpa using k)))]

theorem Val.of_tendsto {l : Filter ι} [l.NeBot] {X : ι → Ser F} (s : Tendsto X l (𝓝 Y)) (h : ∀ᶠ i in l, X i ∈ Val a) : Y ∈ Val a :=
  (isClosed_val a).mem_of_tendsto s h

theorem tendsto_coeff {l : Filter ι} {X : ι → Ser F} (s : Tendsto X l (𝓝 Y)) (h : ∀ᶠ i in l, X i ∈ Val a) (n) :
    Tendsto (fun i => coeff n (X i)) l (𝓝 (coeff n Y)) := by
  obtain rfl | _ := l.eq_or_neBot
  exacts [tendsto_bot, (continuousOn_coeff n a Y (Val.of_tendsto s h)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨s, h⟩)]

@[simp] theorem rk_eq_zero : rk a X = 0 ↔ X ∈ Val a := ((isClosed_val a).mem_iff_infDist_zero ⟨0, zero_mem _⟩).symm
@[simp] theorem rk_le_zero : rk a X ≤ 0 ↔ X ∈ Val a := by rw [← rk_eq_zero]; have := rk_nonneg a X; grind
@[simp] theorem rk_pos : 0 < rk a X ↔ X ∉ Val a := by rw [← not_le, rk_le_zero]

theorem Val.of_approx (h : ∀ ε > 0, ∃ Y ∈ Val a, ‖X - Y‖ < ε) : X ∈ Val a := rk_le_zero.1 (le_of_forall_gt fun ε p => rk_lt_iff.2 (h ε p))

end GaussianFoundations.Laurent.Ser
