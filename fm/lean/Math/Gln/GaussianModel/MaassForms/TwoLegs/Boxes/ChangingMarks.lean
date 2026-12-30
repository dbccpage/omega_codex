import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Basic

noncomputable section
namespace Maass.Legs.Box
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Finset MeasureTheory
open scoped Classical BigOperators

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} {X X' X'' : Marked F L}
  {s δ e e' D D' : ℝ} {a c : F} {Q : F → Prop} {u : Dial L}

@[simps] def keep (X : Marked F L) (Q : F → Prop) : Marked F L where
  toFun a := if Q a then X a else ⊤
  finite := X.finite.subset fun a h e => h (by simp [e])
  neutral a := by split; exacts [X.neutral a, Class.top _]

def Differ (X X' : Marked F L) (e : ℝ) : Prop := ∃ E : Finset F, #E ≤ e ∧ ∀ a ∉ E, X a = X' a

theorem support_keep : (keep X Q).support = X.support.filter Q := by ext; simp [and_comm]
theorem support_keep_subset : (keep X Q).support ⊆ X.support := support_keep.trans_le (filter_subset ..)
theorem keep_eq_top (h : X a = ⊤) : keep X Q a = ⊤ := by simp [h]
theorem class_keep {C : Class L} (h : ∀ a, C (X a)) (a) : C (keep X Q a) := by rw [keep_toFun]; split; exacts [h a, C.top]

theorem card_mul_mean (X : Marked F L) : #X.support * X.mean = ∑ a ∈ X.support, rk (X a) := card_mul_expect ..
theorem mean_nonneg (X : Marked F L) : 0 ≤ X.mean := expect_nonneg fun _ _ => rk_nonneg _
theorem mean_le_one (X : Marked F L) : X.mean ≤ 1 := by
  obtain h | h := X.support.eq_empty_or_nonempty
  exacts [by simp [Marked.mean, h], expect_le h fun _ _ => rk_le_one _]

theorem mean_keep (X : Marked F L) (Q) : #(keep X Q).support * (keep X Q).mean ≤ #X.support * X.mean := by
  rw [card_mul_mean, card_mul_mean, support_keep, sum_filter]
  exact sum_le_sum fun a _ => by by_cases h : Q a <;> simp [h]

theorem Differ.symm : Differ X X' e → Differ X' X e := fun ⟨E, l, h⟩ => ⟨E, l, fun a n => (h a n).symm⟩
theorem Differ.mono (h : Differ X X' e) (l : e ≤ e') : Differ X X' e' := h.imp fun _ h => ⟨h.1.trans l, h.2⟩
theorem Differ.trans : Differ X X' e → Differ X' X'' e' → Differ X X'' (e + e') := fun ⟨E, l, h⟩ ⟨E', l', h'⟩ =>
  ⟨E ∪ E', by grw [card_union_le, Nat.cast_add, l, l'], by grind⟩

theorem card_le_keep (X : Marked F L) (E : Finset F) : (#X.support : ℝ) ≤ #(keep X (· ∉ E)).support + #E :=
  mod_cast (card_le_card fun a h => by by_cases k : a ∈ E <;> simp_all).trans (card_union_le ..)

theorem Differ.exists_keep : Differ X X' e → ∃ Q, keep X Q = keep X' Q ∧ #X.support ≤ #(keep X Q).support + e ∧ #X'.support ≤ #(keep X' Q).support + e :=
  fun ⟨E, l, h⟩ => ⟨(· ∉ E), Marked.ext (funext fun a => by by_cases k : a ∈ E <;> simp [k, h]),
    by linarith [card_le_keep X E], by linarith [card_le_keep X' E]⟩

theorem monotone_step (X : Marked F L) (s a) : Monotone (step 𝓜 X s a) := fun _ _ l =>
  sSup_le_sSup fun _ ⟨T, η, p, w, h⟩ => ⟨T, η, p, w.trans l, h⟩

theorem step_le_keep : step 𝓜 X s a D ≤ step 𝓜 (keep X Q) s a D :=
  sSup_le_sSup fun _ ⟨T, η, p, w, o, y, h⟩ => ⟨T, η, p, w, class_keep o, y, h.trans <| sup_le_sup_right (inf_le_inf_left _ <|
    Finset.le_inf fun b m => (inf_le (support_keep_subset m)).trans <| by rw [support_keep, mem_filter] at m; simp [m.2]) _⟩

theorem integrable_step (X : Marked F L) (s a D D') : IntervalIntegrable (fun t => rk (step 𝓜 X s a t)) volume D D' :=
  Monotone.intervalIntegrable fun _ _ l => rk_mono (monotone_step X s a l)

theorem exists_unmarked (X : Marked F L) : ∃ a, X a = ⊤ := by simpa using X.support.exists_notMem

variable (H : ExactLine 𝓜) (p : 0 < s)
include H p

theorem count_sub (m : X a = ⊤) : count 𝓜 X s D' - count 𝓜 X s D = ∫ t in D..D', rk (step 𝓜 X s a t) := by
  rw [← H.integral_step D p m, ← H.integral_step D' p m, intervalIntegral.integral_interval_sub_left (integrable_step ..) (integrable_step ..)]

theorem count_mono (l : D ≤ D') : count 𝓜 X s D ≤ count 𝓜 X s D' := (exists_unmarked X).elim fun _ m =>
  sub_nonneg.1 ((intervalIntegral.integral_nonneg l fun _ _ => rk_nonneg _).trans (count_sub H p m).ge)

theorem abs_count_sub : |count 𝓜 X s D' - count 𝓜 X s D| ≤ |D' - D| := (exists_unmarked X).elim fun a m => by
  rw [count_sub H p m, ← one_mul |D' - D|, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => (Real.norm_of_nonneg (rk_nonneg _)).trans_le (rk_le_one _)

theorem count_of_nonpos (l : D ≤ 0) : count 𝓜 X s D = 0 := (exists_unmarked X).elim fun a m =>
  le_antisymm ((count_mono H p l).trans (by simp [← H.integral_step 0 p m])) (Real.iSup_nonneg fun _ => div_nonneg (rk_nonneg _) (H.unit_pos _).le)

theorem count_nonneg : 0 ≤ count 𝓜 X s D := (count_of_nonpos H p (min_le_right D 0)).ge.trans (count_mono H p (min_le_left ..))

theorem count_affine (n : c ≠ 0) (h : ∀ b, X' b = X (a + c * b)) : count 𝓜 X' s D = count 𝓜 X s D := by
  obtain ⟨b, m⟩ := exists_unmarked X'
  let Y : Marked F L := ⟨fun t => X' (b + t), X'.finite.preimage (f := (b + ·)) (add_right_injective b).injOn, fun _ => X'.neutral _⟩
  have m' := (h b).symm.trans m
  rw [← H.integral_step D p m, ← H.integral_step D p m', ← H.step_affine (X' := Y) p m one_ne_zero (by simp [Y]),
    ← H.step_affine (X' := Y) p m' n (by simp [Y, h, mul_add, add_assoc])]

theorem count_keep_mono (X : Marked F L) (Q) (l : D ≤ D') :
    count 𝓜 X s D' - count 𝓜 X s D ≤ count 𝓜 (keep X Q) s D' - count 𝓜 (keep X Q) s D := (exists_unmarked X).elim fun a m => by
  rw [count_sub H p m, count_sub H p (keep_eq_top m)]
  exact intervalIntegral.integral_mono l (integrable_step ..) (integrable_step ..) fun _ => rk_mono step_le_keep

theorem count_le_keep (X : Marked F L) (Q D) : count 𝓜 X s D ≤ count 𝓜 (keep X Q) s D := by
  simpa [count_of_nonpos H p] using count_keep_mono H p X Q (min_le_left D 0)

theorem count_keep_le (l : #X.support ≤ #(keep X Q).support + e) : count 𝓜 (keep X Q) s D ≤ count 𝓜 X s D + s * e := by
  have := count_keep_mono H p X Q (le_max_left D (s * #X.support))
  rw [H.count_eq p (le_max_right ..), H.count_eq (D := max _ _) p (le_max_of_le_right (by grw [support_keep_subset]))] at this
  linear_combination this + s * l + s * mean_keep X Q

theorem Differ.count_le (h : Differ X X' e) : count 𝓜 X s D ≤ count 𝓜 X' s D + s * e := by
  obtain ⟨Q, k, -, l⟩ := h.exists_keep
  exact (count_le_keep H p X Q D).trans (k ▸ count_keep_le H p l)

theorem hasIntegral_step (m : X a = ⊤) (o : ∀ b, On u.sitesᶜ (X b)) (d : 0 ≤ D) :
    u.HasIntegral (fun t => step 𝓜 X s a (t * D)) (u.integral fun t => step 𝓜 X s a (t * D)) :=
  Label.hasIntegral_of_monotone (fun _ _ l => monotone_step X s a (by gcongr)) fun _ => u.on.off (H.on_step p m o)

theorem dist_value_keep (m : X a = ⊤) (o : ∀ b, On u.sitesᶜ (X b)) (d : 0 ≤ δ) (l : #X.support ≤ #(keep X Q).support + δ * #X.support) :
    dist (value 𝓜 u X s a) (value 𝓜 u (keep X Q) s a) ≤ 3 * δ := by
  have : exc (value 𝓜 u X s a) (value 𝓜 u (keep X Q) s a) ≤ 0 + δ * Nat.card Unit :=
    u.uniform.excess_le_of_shift_of_monotone (hasIntegral_step H p m o (by positivity)) (hasIntegral_step H p (keep_eq_top m) (class_keep o) (by positivity))
      (fun _ _ l => monotone_step _ s a (by gcongr)) d le_rfl fun t t0 t1 => (excess_eq_zero₂.2 <| step_le_keep.trans <| monotone_step _ s a <| by
        linear_combination s * (t + δ) * l + s * δ * #X.support * t1.le).le
  have k : (keep X Q).mean ≤ X.mean + δ := by
    obtain h | h := X.support.eq_empty_or_nonempty
    · simp [Marked.mean, support_keep, h, d]
    have := mean_nonneg (keep X Q)
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 h.card_pos)
    linear_combination mean_keep X Q + (keep X Q).mean * l + δ * #X.support * mean_le_one (keep X Q)
  rw [dist_eq_two_mul_excess, H.rk_value u p m o, H.rk_value u p (keep_eq_top m) (class_keep o)]
  rw [Nat.card_unique, Nat.cast_one] at this; linarith

theorem Differ.dist_value_le (h : Differ X X' (δ * #X.support)) (m : X a = ⊤) (m' : X' a = ⊤) (o : ∀ b, On u.sitesᶜ (X b))
    (o' : ∀ b, On u.sitesᶜ (X' b)) (d : 0 ≤ δ) : dist (value 𝓜 u X s a) (value 𝓜 u X' s a) ≤ 9 * δ := by
  obtain big | small := le_total 2⁻¹ δ
  · rw [dist_eq_rk]; grw [rk_le_one, ← rk_nonneg]; linarith
  obtain ⟨Q, k, l, l'⟩ := h.exists_keep
  have c : (#(keep X Q).support : ℝ) ≤ #X'.support := by grw [k, support_keep_subset]
  have n : (#X.support : ℝ) ≤ 2 * #X'.support := by linear_combination 2 * l + 2 * c + 2 * (#X.support : ℝ) * small
  grw [dist_triangle_right _ _ (value 𝓜 u (keep X Q) s a), dist_value_keep H p m o d l, k,
    dist_value_keep (δ := 2 * δ) H p m' o' (by positivity) (by linear_combination l' + δ * n)]
  linarith

end Maass.Legs.Box
