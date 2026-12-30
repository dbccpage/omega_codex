import Gln.GaussianModel.Foundations.RiemannRoch.Regular
import Gln.GaussianModel.Foundations.MovingDivisors.Vanishing
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Convergence

namespace GaussianFoundations.Integers.Minimal
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
open scoped ENNReal

theorem exists_subseq {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : ℕ → α → ℝ} (i : ∀ n, Integrable (u n) μ) (p : ∀ n, 0 ≤ᵐ[μ] u n)
    (t : Tendsto (fun n => ∫ v, u n v ∂μ) atTop (𝓝 0)) : ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ᵐ v ∂μ, Tendsto (fun n => u (f n) v) atTop (𝓝 0) := by
  refine (tendstoInMeasure_of_tendsto_eLpNorm (g := 0) one_ne_zero ?_).exists_seq_tendsto_ae
  refine (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal t).congr fun n => ?_
  rw [sub_zero, eLpNorm_one_eq_lintegral_enorm (i n).1, ofReal_integral_eq_lintegral_ofReal (i n) (p n), lintegral_enorm_of_ae_nonneg (p n)]

variable {L : Lin} [World L] [Sheaves L] [Places L] {α : Type} {C : Constants L} {A : α → L.Sub Unit} {J J' : L.Place → ℝ}

theorem exists_tails (h : C.Regular A J) : ∃ I : ℕ → L.Sheaf Unit, (∀ n, C.sheaves A (I n)) ∧ Tendsto (fun n => sheafCorank (I n)) atTop (𝓝 0) ∧
    ∀ᵐ v, ∀ a ≥ 0, (a < J v → Tendsto (fun n => tail (I n) v a) atTop (𝓝 1)) ∧ (J v < a → Tendsto (fun n => tail (I n) v a) atTop (𝓝 0)) := by
  obtain ⟨I, s, t⟩ := h
  have i n := integrable_lenTo (I n) t.integrable
  have i' n := (integrable_locLen (I n)).sub (t.integrable.const_mul (rk (sat (I n))))
  have ae := ae_all_iff.2 fun n => ae_rk_mul_le (I n)
  obtain ⟨f, m, l⟩ := exists_subseq (u := fun n v => 2 * lenTo (I n) v (J v) + (locLen (I n) v - rk (sat (I n)) * J v))
    (fun n => ((i n).const_mul 2).add (i' n))
    (fun n => ae.mono fun v h => by dsimp; linarith [h n (J v), lenTo_nonneg (I n) v (J v)]) (by
      convert (t.waste.sub t.hid).add t.lenMod using 2 with n
      · rw [integral_add ((i n).const_mul 2) (by exact i' n), integral_sub (integrable_locLen _) (t.integrable.const_mul _), integral_locLen,
          integral_const_mul, integral_const_mul, waste, lenMod]; ring
      · simp)
  have c := t.cork.comp m.tendsto_atTop
  refine ⟨fun n => I (f n), fun _ => s _, c, ?_⟩
  filter_upwards [l, ae, t.nonneg] with v l ae (p : 0 ≤ J v) a a0
  constructor <;> intro lt
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (l.div_const (J v - a)).const_sub 1) tendsto_const_nhds (fun n => ?_) fun _ => by simp
    dsimp; rw [sub_le_comm, le_div_iff₀ (sub_pos.2 lt)]
    have := le_lenTo_sub (I (f n)) v a0 lt.le
    simp only [Nat.card_unique, Nat.cast_one] at this
    linarith [ae (f n) (J v), lenTo_nonneg (I (f n)) v a]
  · refine squeeze_zero (by simp) (fun n => ?_) (by simpa using (l.div_const (a - J v)).add c)
    rw [← sub_le_iff_le_add, le_div_iff₀ (sub_pos.2 lt), sheafCorank_unit]
    have := lenTo_sub_le (I (f n)) v p lt.le
    simp only [Nat.card_unique, Nat.cast_one] at this
    linarith [ae (f n) a, lenTo_nonneg (I (f n)) v (J v)]

theorem prod_lt (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a) :
    (μ.prod ν).real {e | e.1 < e.2} - (ν.real (Ioi a) - μ.real (Ioi a)) ∈ Icc (0 : ℝ) 1 := by
  have key {s t u : Set (ℝ≥0∞ × ℝ≥0∞)} (h : s ⊆ t ∪ u) := (measureReal_mono (μ := μ.prod ν) h).trans (measureReal_union_le t u)
  have h := key (s := univ ×ˢ Ioi a) (t := Ioi a ×ˢ univ) (u := {e | e.1 < e.2}) fun e => by simp; grind
  have h' := key (s := Ioi a ×ˢ univ) (t := univ ×ˢ Ioi a) (u := {e | e.1 < e.2}ᶜ) fun e => by simp; grind
  rw [probReal_compl_eq_one_sub (measurableSet_lt measurable_fst measurable_snd)] at h'
  simp only [measureReal_prod_prod, probReal_univ] at h h'
  constructor <;> linarith

variable [RegularDivisors L]

theorem exists_compare {I I' : L.Sheaf Unit} (h : C.sheaves A I) (h' : C.sheaves A I') (c : sheafCorank I' < 1 / 2) : ∃ J, C.Regular A J ∧
    ∀ᵐ v, ∀ a, (1 / 2 < tail I' v a - tail I v a → 0 < J v) ∧ (1 / 2 < tail I v a - tail I' v a → ¬0 < J v) := by
  obtain ⟨κ, _, Y, f, r, b, rfl⟩ := h
  obtain ⟨g, ap⟩ := exists_apart (sheaf Y) I'
  have lt : sheafCorank (sheaf Y ⊓ (move g I').comap f) < Nat.card κ - rk Y + 1 / 2 := by
    have : sheafCorank ((move g I').comap f) ≤ sheafCorank I' := by
      rw [← sheafCorank_move g I', sheafCorank_unit, sheafCorank, Hom.map_comap, rk_comap, exc]; linarith [rk_le_one (Lin.Sub.map f ⊤ ⊔ sat (move g I'))]
    linarith [cork_sup_add_cork_inf (sheaf Y) ((move g I').comap f), sheafCorank_nonneg (sheaf Y ⊔ (move g I').comap f), sheafCorank_sheaf b]
  refine ⟨_, C.regularLaws.quantile (Class.inf _ (C.sheaves_sheaf r) (Class.comap _ (C.sheaves_move g h'))) lt, ?_⟩
  filter_upwards [ae_lt_quantile_iff (sheaf Y ⊓ (move g I').comap f), tail_inf_comap f b ap.symm] with v q e a
  rw [q _ lt 0 le_rfl, e, law_move]
  obtain ⟨x, y⟩ := prod_lt (law ((sheaf Y).map f) v) (law I' v) (.ofReal a)
  unfold tail; constructor <;> intro <;> linarith

theorem regular_of_tendsto {u : ℕ → L.Place → ℝ} (i : Integrable J) (i' : Integrable J') (r : ∀ n, C.Regular A (u n)) (b : ∀ n, u n ≤ᵐ[volume] J)
    (t : ∀ᵐ v, ∀ᶠ n in atTop, u n v = J' v) : C.Regular A J' := by
  have := tendsto_integral_of_dominated_convergence (F := fun n v => |J' v - u n v|) (f := 0) (fun v => |J' v| + J v)
    (fun n => (i'.sub (r n).integrable).abs.1) (i'.abs.add i) (fun n => by
      filter_upwards [b n, (r n).nonneg] with v a (p : 0 ≤ u n v)
      rw [Real.norm_eq_abs, abs_abs]; linarith [abs_sub (J' v) (u n v), abs_of_nonneg p])
    (t.mono fun v h => tendsto_nhds_of_eventually_eq (h.mono (by simp +contextual)))
  refine C.regularLaws.closed i' fun ε e => ?_
  obtain ⟨n, h⟩ := (this.eventually_lt_const (u := ε) (by simpa)).exists
  exact ⟨_, r n, h⟩

theorem regular_support (h : C.Regular A J) (h' : C.Regular A J') : C.Regular A ({v | 0 < J' v}.indicator J) := by
  have r (n : ℕ) : C.Regular A (n • J') := by
    induction n with
    | zero => simpa using C.regularLaws.zero
    | succ n ih => rw [succ_nsmul]; exact C.regularLaws.add ih h'
  refine regular_of_tendsto h.integrable (h.integrable.indicator₀ (nullMeasurableSet_lt aemeasurable_const h'.integrable.aemeasurable))
    (fun n => C.regularLaws.inf h (r n)) (fun _ => .of_forall fun _ => inf_le_left) ?_
  filter_upwards [h.nonneg, h'.nonneg] with v (a : 0 ≤ J v) (b : 0 ≤ J' v)
  obtain e | p := b.eq_or_lt
  · simp [← e, a]
  · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop (J v)] with n l using by simpa [p]

theorem regular_compl {s : Set L.Place} (h : C.Regular A J) (h' : C.Regular A (s.indicator J)) : C.Regular A (sᶜ.indicator J) := by
  obtain ⟨I, m, -, t⟩ := exists_tails (C.regularLaws.add h' h')
  obtain ⟨I', m', c, t'⟩ := exists_tails h
  obtain ⟨k, c⟩ := eventually_atTop.1 (c.eventually_lt_const one_half_pos)
  choose q r e using fun n => exists_compare (m (n + k)) (m' (n + k)) (c _ le_add_self)
  refine regular_of_tendsto h.integrable (indicator_compl s J ▸ h.integrable.sub h'.integrable) (fun n => regular_support h (r n))
    (fun _ => h.nonneg.mono fun v p => indicator_apply_le' (fun _ => le_rfl) fun _ => p) ?_
  have half {a b : ℕ → ℝ} (x : Tendsto a atTop (𝓝 1)) (y : Tendsto b atTop (𝓝 0)) : ∀ᶠ n in atTop, 1 / 2 < a (n + k) - b (n + k) :=
    (tendsto_add_atTop_nat k).eventually ((x.sub y).eventually_const_lt (by norm_num))
  filter_upwards [t, t', ae_all_iff.2 e, h.nonneg] with v t t' e (p : 0 ≤ J v)
  obtain z | p := p.eq_or_lt
  · simp [indicator, ← z]
  by_cases i : v ∈ s
  · filter_upwards [half ((t (3 / 2 * J v) (by positivity)).1 (by simp [i]; linarith)) ((t' (3 / 2 * J v) (by positivity)).2 (by linarith))] with n l
    simp [i, (e n _).2 l]
  · filter_upwards [half ((t' (J v / 2) (by positivity)).1 (by linarith)) ((t (J v / 2) (by positivity)).2 (by simp [i, p]))] with n l
    simp [i, (e n _).1 l]

end GaussianFoundations.Integers.Minimal
