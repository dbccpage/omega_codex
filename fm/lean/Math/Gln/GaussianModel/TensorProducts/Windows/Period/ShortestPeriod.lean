import Gln.GaussianModel.TensorProducts.Windows.Period.Exponent
import Gln.GaussianModel.TensorProducts.Windows.Period.Limits

noncomputable section
namespace GaussianTensorProducts.Window.Period
open Grand Set Filter Topology

def Bends (f : ℝ → ℝ) (h : ℝ → ℤ) (x ε : ℝ) : Prop := f x ≤ f (x - ε) → f x ≤ f (x + ε) →
  (if f x < f (x - ε) then 1 else 0) + (if f x < f (x + ε) then 1 else 0) ≤ h (x + ε) - h (x - ε)

theorem small_lt {f g : ℝ → ℝ} (h : f 0 < g 0) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) : ∀ᶠ ε in 𝓝[>] 0, f ε < g ε :=
  nhdsWithin_le_nhds (a.continuousAt.eventually_lt b.continuousAt h)

theorem jumps {f : ℝ → ℝ} {h : ℝ → ℤ} {a r b : ℝ} (c : Continuous f) (m : Monotone h) (mem : r ∈ Ioo a b) (left : f r < f a) (right : f r ≤ f b)
    (bend : ∀ x > a, f x ≤ f r → ∀ᶠ ε in 𝓝[>] 0, Bends f h x ε) : 1 + (if f r < f b then 1 else 0) ≤ h b - h a := by
  have R := Ioo_subset_Icc_self mem
  obtain ⟨t, T, least⟩ := isCompact_Icc.exists_isMinOn ⟨r, R⟩ c.continuousOn
  rw [isMinOn_iff] at least
  have K : IsCompact (Icc a b ∩ {x | f x = f t}) := isCompact_Icc.inter_right (isClosed_eq c continuous_const)
  obtain ⟨x, ⟨X, ex : f x = _⟩, first⟩ := K.exists_isLeast ⟨t, T, rfl⟩
  obtain ⟨y, ⟨Y, ey : f y = _⟩, last⟩ := K.exists_isGreatest ⟨t, T, rfl⟩
  have out (u) (p : a ≤ u) (q : u ≤ b) : f t ≤ f u ∧ (f u = f t → x ≤ u ∧ u ≤ y) := ⟨least u ⟨p, q⟩, fun e => ⟨first ⟨⟨p, q⟩, e⟩, last ⟨⟨p, q⟩, e⟩⟩⟩
  have tr := out r R.1 R.2
  have xy := first ⟨Y, ey⟩
  clear K least first last
  have ax : a < x := X.1.lt_of_ne fun e => by subst e; linarith [tr.1]
  have xb : x < b := X.2.lt_of_ne fun e => by subst e; linarith [(tr.2 (by linarith [tr.1])).1, mem.2]
  have near (u) (p : a < u) (q : u < b) (e : f u = f t) : ∀ᶠ ε in 𝓝[>] 0, 0 < ε ∧ a < u - ε ∧ u + ε < b ∧ Bends f h u ε :=
    eventually_mem_nhdsWithin.and ((small_lt (by simpa)).and ((small_lt (by simpa)).and (bend u p (e ▸ tr.1))))
  by_cases two : x < y ∧ y < b
  · obtain ⟨ε, ⟨z, p, q, B⟩, ⟨-, p', q', B'⟩, l⟩ := ((near x ax xb ex).and ((near y (ax.trans two.1) two.2 ey).and
      (small_lt (f := (x + ·)) (g := (y - ·)) (by simpa using two.1)))).exists
    have := out (x - ε) p.le (by linarith); have := out (x + ε) (by linarith) q.le
    have := out (y - ε) p'.le (by linarith); have := out (y + ε) (by linarith) q'.le
    have := m p.le; have := m q'.le; have := m l.le
    clear out near bend; unfold Bends at B B'; grind
  obtain ⟨ε, z, p, q, B⟩ := (near x ax xb ex).exists
  have := out (x - ε) p.le (by linarith); have := out (x + ε) (by linarith) q.le
  have := m p.le; have := m q.le; have := Y.2.eq_or_lt
  clear out near bend; unfold Bends at B; grind

variable {n p j : ℕ} {c : Chain n} {a b r s x l ε L : ℝ} {γ h : ℝ → ℤ} {i : Fin n}

def Long (c : Chain n) (j : ℕ) (i : Fin n) (l : ℝ) : Prop := ∃ a b, Pi.single i 1 ∈ ball c a ∧ Entire c j i b ∧ l < timeOfRadius c b - timeOfRadius c a

def Holds (c : Chain n) (p j : ℕ) (i : Fin n) : Prop := ∀ a, Pi.single i 1 ∉ ball c a → Entire c j i (next c p a)

variable [pr : Fact p.Prime]

theorem Rate.bends (R : Rate c p γ (x - ε) (x + ε)) (z : 0 < ε) (strict : StrictMonoOn (timeOfRadius c) (Icc (x - ε) (x + ε))) (m : Monotone h)
    (anti : ∀ u v, x - ε ≤ u → u ≤ v → v ≤ x + ε → γ v - γ u ≤ h v - h u) : Bends (per c p) h x ε := fun left right => by
  have two : (2 : ℝ) ≤ p := mod_cast pr.out.two_le
  have mono {a b : ℤ} (l : a ≤ b) := zpow_le_zpow_right₀ (one_le_two.trans two) l
  have A : x - ε < x := by linarith
  have B : x < x + ε := by linarith
  have := strict ⟨le_rfl, (A.trans B).le⟩ ⟨A.le, B.le⟩ A
  have := strict ⟨A.le, B.le⟩ ⟨(A.trans B).le, le_rfl⟩ B
  obtain ⟨u, U, a⟩ : ∃ u ∈ Icc (x - ε) x, γ u ≤ -if per c p x < per c p (x - ε) then 1 else 0 := by
    by_contra! no
    split at no <;> unfold per at *
    · linarith [R (-1) (-1) le_rfl A.le B.le fun r o => by simpa using mono (a := 0) (no r o)]
    linarith [R (-1) (-2) le_rfl A.le B.le fun r o => by simpa using two.trans (by simpa using mono (a := 1) (no r o))]
  obtain ⟨v, V, b⟩ : ∃ v ∈ Icc x (x + ε), (if per c p x < per c p (x + ε) then 1 else 0) ≤ γ v := by
    by_contra! no
    split at no <;> unfold per at *
    · linarith [R 1 1 A.le B.le le_rfl fun r o => by simpa using mono (Int.le_sub_one_of_lt (no r o))]
    linarith [R 1 2⁻¹ A.le B.le le_rfl fun r o => le_trans (by simpa using mono (Int.le_sub_one_of_lt (no r o))) (inv_anti₀ two_pos two)]
  linarith [anti u v U.1 (U.2.trans V.1) V.2, m U.1, m V.2]

namespace Std
variable (S : Std c j r s L)
include S

theorem eventually_bends_period (m : Monotone h) (late : r < x) (short : per c p x < L) : ∀ᶠ ε in 𝓝[>] 0, Bends (per c p) h x ε := by
  filter_upwards [self_mem_nhdsWithin, small_lt (f := fun _ => r) (g := (x - ·)) (by simpa),
    small_lt (f := fun ε => timeOfRadius c (next c p (x + ε)) - timeOfRadius c (x - ε)) (g := fun _ => L) (by simpa),
    small_lt (f := fun ε => timeOfRadius c (x + ε) - timeOfRadius c (x - ε)) (g := fun _ => L) (by simpa using S.pos)] with ε z a b d
  obtain ⟨k, -, born, alive⟩ := S.later a.le (b := max (x + ε) (next c p (x + ε))) (by rw [max_def]; split <;> assumption)
  refine Rate.bends (born.rate (alive.mono (le_max_left ..)) (alive.mono (le_max_right ..)) S.sharp) z
    (fun u U v V => (born.mono U.1).clock_lt_clock_of_lt (alive.mono (le_max_of_le_left V.2)) (S.sharp _)) m fun u v _ l _ => ?_
  have := m l; have := Submodule.finrank_mono (addr_mono (p := p) (c := c) (k := k) l)
  omega

open Classical in
theorem early_bends (w : ∀ k : Fin n, k < j → Long c j k l ∨ k = i ∧ Holds c p j i) (early : x < s) (short : per c p x ≤ l) (deep : l < L) :
    Monotone h → (∀ a, h a = if Pi.single i 1 ∈ ball c a then 1 else 0) → ∀ᶠ ε in 𝓝[>] 0, Bends (per c p) h x ε := fun m e => by
  unfold per at short
  have (k : Fin n) : ∀ᶠ ε in 𝓝[>] 0, Long c j k l → Pi.single k 1 ∈ ball c (x - ε) ∨ Entire c j k (next c p (x + ε)) := by
    refine eventually_imp_distrib_left.2 fun ⟨a, b, A, B, lt⟩ => (lt_or_ge a x).elim (fun o => ?_) fun o => ?_
    · exact (small_lt (f := fun _ => a) (g := (x - ·)) (by simpa)).mono fun _ o => .inl (ball_mono o.le A)
    exact (small_lt (f := fun ε => next c p (x + ε)) (g := fun _ => b) (lt_of_clock_lt_clock (c := c) (by rw [add_zero]; linarith [timeOfRadius_mono c o]))).mono
      fun _ o => .inr (B.mono o.le)
  filter_upwards [self_mem_nhdsWithin, small_lt (f := (x + ·)) (g := fun _ => s) (by simpa), eventually_all.2 this,
    small_lt (f := fun ε => timeOfRadius c (next c p (x + ε)) - timeOfRadius c s) (g := fun _ => L) (by rw [add_zero]; linarith [timeOfRadius_mono c early.le])] with ε z a long b
  refine Rate.bends (S.rate a (S.first b)) z (fun u _ v V => born_zero.clock_lt_clock_of_lt (S.hasIntegralTailCovectors_zero (V.2.trans_lt a)) (S.sharp _)) m fun u v U le V => ?_
  replace long (k o) := (long k o).imp (ball_mono U ·) (·.mono ((next c p).monotone V))
  by_cases o : Pi.single i 1 ∉ ball c u ∧ Pi.single i 1 ∈ ball c v
  · have := S.rise (p := p) le {i} fun k lt no => long k ((w k lt).resolve_right fun e => no (by simp [e.1]))
    simp only [e, o, ite_true, ite_false, Finset.card_singleton] at this ⊢; omega
  have := S.rise (p := p) le ∅ fun k lt _ => (w k lt).elim (long k) fun ⟨e, H⟩ => e ▸ or_iff_not_imp_left.2 fun no => H v fun y => o ⟨no, y⟩
  have := m le
  rw [Finset.card_empty] at *; omega

theorem le_per (z : c.z = 0) (w : ∀ k : Fin n, k < j → Long c j k l ∨ k = i ∧ Holds c p j i) (deep : l < L) (short : per c p x ≤ l) :
    min (c.anomaly p) (c.mirror.anomaly p) ≤ per c p x := by
  classical
  by_contra! lt
  rw [lt_min_iff] at lt
  obtain ⟨a, ax, A⟩ := ((eventually_lt_atBot x).and (((S.hasIntegralTailCovectors_zero S.lt).tendsto_per z (S.atomic S.lt)).eventually_const_lt lt.1)).exists
  obtain ⟨b, xb, B⟩ := ((eventually_gt_atTop x).and (S.full.choose_spec.tendsto_per.eventually_const_lt lt.2)).exists
  have m : Monotone fun a => if Pi.single i 1 ∈ ball c a then (1 : ℤ) else 0 := fun a b l => by have := @ball_mono n c a b l (Pi.single i 1); grind
  have := jumps continuous_per m ⟨ax, xb⟩ A B.le fun y _ le => (lt_or_ge y s).elim (fun o => S.early_bends w o (le.trans short) deep m fun _ => rfl)
    fun o => S.eventually_bends_period m (S.lt.trans_le o) (by linarith)
  simp only [B, ite_true] at this; split_ifs at this <;> omega

theorem lt_next (z : c.z = 0) (pos : 0 < min (c.anomaly p) (c.mirror.anomaly p)) (x) : x < next c p x := by
  obtain ⟨b, lo, hi⟩ := exists_between S.lt
  refine lt_of_clock_lt_clock (c := c) (sub_pos.1 (not_le.1 fun le => (pos.trans_le (S.le_per (i := ⟨0, c.dim_ne_zero.bot_lt⟩) z (fun k o => ?_) S.pos le)).not_ge le))
  exact .inl ⟨r, b, S.born k o, S.before k hi, sub_pos.2 (born_zero.clock_lt_clock_of_lt (S.hasIntegralTailCovectors_zero hi) (S.sharp _) lo)⟩

theorem per_le (deep : c.mirror.anomaly p < L) (late : r ≤ a) : per c p a ≤ c.mirror.anomaly p := by
  obtain ⟨t, born⟩ := S.full
  obtain ⟨x, tx, ax⟩ := ((eventually_ge_atTop t).and (eventually_gt_atTop a)).exists
  have mono (b) (l : x ≤ b) : per c p x ≤ per c p b := by
    have := (born.mono tx).rate (p := p) (b := b) hasIntegralTailCovectors_of_le hasIntegralTailCovectors_of_le S.sharp (-1) (-1) le_rfl l le_rfl fun r _ => by
      simpa using one_le_zpow₀ (a := (p : ℝ)) (mod_cast pr.out.pos) (n := n - Module.finrank (ZMod p) (addr p c n r)) (by simpa using (addr p c n r).finrank_le)
    unfold per; linarith
  have le := ge_of_tendsto (born.tendsto_per (p := p)) (eventually_atTop.2 ⟨x, mono⟩)
  by_contra! lt
  have := jumps (h := fun _ => 0) continuous_per monotone_const ⟨ax, lt_add_one x⟩ (le.trans_lt lt) (mono _ (lt_add_one x).le)
    fun y o l => S.eventually_bends_period monotone_const (late.trans_lt o) (by linarith)
  split_ifs at this <;> omega

theorem mem_of_closed (no : ¬Entire c j i b) (l : b ≤ next c p a) (lt : i < j)
    (w : ∀ k : Fin n, k < j → k ≠ i → Pi.single k 1 ∈ ball c a ∨ Entire c j k b) : Pi.single i 1 ∈ ball c a := by
  obtain o | early := le_or_gt s a
  · exact S.born.mono (S.lt.le.trans o) le_rfl i lt
  have born := S.born.mono ((S.lt.le.trans (not_lt.1 (mt (S.before i) no))).trans l)
  simp only [Entire, not_forall] at no
  obtain ⟨u, mem, low, no⟩ := no
  have pu := smul_mem_ball (ball_mono l mem)
  have int (k) := S.before k early _ pu fun k o => by simp [low k o]
  have rest : ∑ k ∈ Finset.univ.erase i, Pi.single k ((p • u) k) ∈ ball c a := sum_mem fun k ne => by
    obtain o | o := le_or_gt j k
    · simp [low k o]
    obtain m | m := w k o (Finset.ne_of_mem_erase ne)
    · obtain ⟨z, e⟩ := int k
      rw [e, single_eq]; exact zsmul_mem m _
    obtain ⟨z, e⟩ := m u mem low
    rw [Pi.smul_apply, Pi.single_smul, e, single_eq]; exact smul_mem_ball (zsmul_mem (born k o) _)
  obtain ⟨z, e⟩ := int i
  have m := sub_mem pu rest
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.univ_sum_single, sub_sub_cancel, e, single_eq] at m
  obtain ⟨α, β, one⟩ : IsCoprime (p : ℤ) z := (Nat.prime_iff_prime_int.1 pr.out).coprime_iff_not_dvd.2 fun ⟨t, d⟩ =>
    no ⟨t, by simpa [d, NeZero.ne p] using e⟩
  have := add_mem (zsmul_mem (smul_mem_ball (born i lt)) α) (zsmul_mem m β)
  rwa [← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul] at this

theorem holds (lt : i < j) (short : ¬Long c j i l) (long : ∀ k : Fin n, k < j → k ≠ i → Long c j k l) : Holds c p j i ∧ ∃ o, per c p o ≤ l := by
  have le {a b} (A B) : timeOfRadius c b - timeOfRadius c a ≤ l := not_lt.1 fun h => short ⟨a, b, A, B, h⟩
  obtain ⟨a₀, no⟩ := exists_unborn c i
  have ne : {a | Pi.single i 1 ∈ ball c a}.Nonempty := ⟨r, S.born i lt⟩
  have bd : BddBelow {a | Pi.single i 1 ∈ ball c a} := ⟨a₀, fun a m => not_lt.1 fun l => no (ball_mono l.le m)⟩
  set o := sInf {a | Pi.single i 1 ∈ ball c a}
  have unborn {a} (l : a < o) : Pi.single i 1 ∉ ball c a := fun m => (csInf_le bd m).not_gt l
  replace le {b} (B : Entire c j i b) : timeOfRadius c b - timeOfRadius c o ≤ l :=
    closure_minimal (t := {a | timeOfRadius c b - timeOfRadius c a ≤ l}) (fun _ A => le A B) (isClosed_le (by fun_prop) continuous_const) (csInf_mem_closure ne bd)
  have H : Holds c p j i := fun a no => by_contra fun closed => by
    have (k : Fin n) : ∀ᶠ t in 𝓝 l, Long c j k l → Long c j k t :=
      eventually_imp_distrib_left.2 fun ⟨a, b, A, B, h⟩ => (eventually_lt_nhds h).mono fun _ h => ⟨a, b, A, B, h⟩
    obtain ⟨t, lt', long'⟩ := (eventually_all.2 this).exists_gt
    obtain ⟨u, uo, near⟩ := ((continuous_timeOfRadius (c := c).tendsto o).eventually_const_lt (sub_lt_self _ (sub_pos.2 lt'))).exists_lt
    have := timeOfRadius_mono c (le_max_right a u)
    have := timeOfRadius_mono c (csInf_le bd (S.born i lt))
    have := le (S.before i S.lt)
    obtain ⟨b, e⟩ := mem_range_of_exists_le_of_exists_ge (c := timeOfRadius c (max a u) + t) (continuous_timeOfRadius (c := c)) ⟨max a u, by linarith⟩
      (S.full.choose_spec.tendsto_clock_atTop.eventually_ge_atTop _).exists
    refine max_rec' (Pi.single i 1 ∉ ball c ·) no (unborn uo) (S.mem_of_closed (p := p) (min_rec' (¬Entire c j i ·) (b := b) closed fun B => by linarith [le B])
      (min_le_of_left_le ((next c p).monotone (le_max_left ..))) lt fun k x y => ?_)
    obtain ⟨a', b', A, B, h⟩ := long' k (long k x y)
    exact (le_total a' (max a u)).imp (ball_mono · A) fun l => B.mono (min_le_of_right_le (lt_of_clock_lt_clock (c := c) (by linarith [timeOfRadius_mono c l])).le)
  exact ⟨H, o, le_of_tendsto (f := fun a => timeOfRadius c (next c p a) - timeOfRadius c o) (x := 𝓝[<] o) (Continuous.continuousWithinAt (by fun_prop))
    (eventually_nhdsWithin_of_forall fun a l => le (H a (unborn l)))⟩

end Std

theorem atomic_of_lt_next (h : ∀ x, x < next c p x) (r) : c.Atomic r := by_contra fun no => by
  have bd : BddAbove {a | c.Atomic a} := ⟨r, fun a A => not_lt.1 fun l => no (A.out.mono l.le)⟩
  obtain ⟨e, eq⟩ := (next c p).surjective (sSup {a | c.Atomic a})
  obtain ⟨a, A, l⟩ := exists_lt_of_lt_csSup c.exists_atomic ((h e).trans_eq eq)
  exact (le_csSup bd ((c.carries_scale (inv_ne_zero (NeZero.ne (p : ℚ)))).atomic.2 A)).not_gt (eq ▸ (next c p).strictMono l)

end GaussianTensorProducts.Window.Period
