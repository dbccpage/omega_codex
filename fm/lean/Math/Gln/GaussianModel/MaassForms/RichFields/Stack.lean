import Gln.GaussianModel.MaassForms.RichFields.DirectIntegral
import Gln.GaussianModel.Foundations.Flag.Finite

noncomputable section
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Filter Topology Set
variable {L L' : Lin} [Tensor L] [Tensor L'] {ι : Type} [Finite ι] {A B : ℝ → L.Sub ι} {X Y Z : L.Sub ι} {δ ε s t : ℝ} {S : Set Site}

namespace Maass

theorem integral_excess_le_of_shift_right (b : Monotone B) (e0 : 0 ≤ ε) (d0 : 0 ≤ δ) (z : ∀ t, A t ≤ Z) (z' : ∀ t, B t ≤ Z)
    (h : ∀ t, 0 < t → t + ε < 1 → exc (A t) (B (t + ε)) ≤ δ) : ∫ t in 0..1, exc (A t) (B t) ≤ δ + ε * rk Z := by
  let f t := if t < 1 then rk (B t) else rk Z
  have m : Monotone f := fun s t l => by
    simp only [f]; split_ifs
    exacts [rk_mono (b l), rk_mono (z' s), by linarith, le_rfl]
  have i x y : IntervalIntegrable f volume x y := m.intervalIntegrable
  have j : IntervalIntegrable (fun t => f (t + ε)) volume 0 1 := (m.comp (monotone_id.add_const ε)).intervalIntegrable
  have l : ∫ t in 0..1, exc (A t) (B t) ≤ ∫ t in 0..1, (δ + (f (t + ε) - f t)) := by
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_mono_of_nonneg (.of_forall fun _ => exc_nonneg ..)
      ((intervalIntegrable_const.add (j.sub (i 0 1))).1.mono_set Ioo_subset_Ioc_self) (ae_restrict_of_forall_mem measurableSet_Ioo fun t k => ?_)
    simp only [f, k.2, ite_true]; split_ifs with l
    · linarith [excess_triangle₄ (A t) (B (t + ε)) (B t), h t k.1 l, excess_of_ge₂ (b (le_add_of_nonneg_right e0) : B t ≤ _)]
    · linarith [excess_mono₃ (z t) (le_refl (B t)), excess_of_ge₂ (z' t)]
  rw [intervalIntegral.integral_add intervalIntegrable_const (j.sub (i 0 1)), intervalIntegral.integral_sub j (i 0 1),
    intervalIntegral.integral_comp_add_right, zero_add, intervalIntegral.integral_interval_sub_interval_comm' (i ..) (i ..) (i ..)] at l
  have p : 0 ≤ ∫ t in 0..ε, f t := intervalIntegral.integral_nonneg e0 fun t _ => by simp only [f]; split_ifs <;> simp
  rw [intervalIntegral.integral_congr (a := 1) (g := fun _ => rk Z) fun t k => ite_eq_right (uIcc_of_le (le_add_of_nonneg_right e0) ▸ k).1.not_gt] at l
  simp only [intervalIntegral.integral_const, smul_eq_mul] at l
  linarith

theorem integral_excess_le_of_shift_left (b : Antitone B) (e0 : 0 ≤ ε) (d0 : 0 ≤ δ) (z : ∀ t, A t ≤ Z) (z' : ∀ t, B t ≤ Z)
    (h : ∀ t, 0 < t → t + ε < 1 → exc (A (t + ε)) (B t) ≤ δ) : ∫ t in 0..1, exc (A t) (B t) ≤ δ + ε * rk Z := by
  have := integral_excess_le_of_shift_right (A := fun t => A (1 - t)) (B := fun t => B (1 - t)) (fun s t l => b (by linarith)) e0 d0 (fun _ => z _)
    (fun _ => z' _) fun t l l' => by convert h (1 - (t + ε)) (by linarith) (by linarith) using 3; ring
  simpa [intervalIntegral.integral_comp_sub_left fun t => exc (A t) (B t)] using this

end Maass

namespace GaussianFoundations.Galois.Label
open Maass
variable {u v : Label L ℝ} {y z : GaussianFoundations.Flag (L.Sub ι)}

def IsUniform (u : Label L ℝ) : Prop := u.law = volume.restrict (Ioc 0 1)

theorem hasIntegral_of_monotone (m : Monotone A) (o : ∀ t, u.Off (A t)) : u.HasIntegral A (u.integral A) := hasIntegral_of_off m.stronglyMeasurable o
theorem hasIntegral_of_antitone (m : Antitone A) (o : ∀ t, u.Off (A t)) : u.HasIntegral A (u.integral A) := hasIntegral_of_off m.stronglyMeasurable o
theorem hasIntegral_flag (o : ∀ t, u.Off (y t)) : u.HasIntegral y (u.integral y) := hasIntegral_of_antitone y.antitone o

theorem _root_.GaussianFoundations.Galois.SubField.HasPackings.exists_isUniform [Complete L] {k : SubField L} (p : k.HasPackings) (c : S.Countable) :
    ∃ (u : Label L ℝ) (T : Set Site), u.IsUniform ∧ u.In k.toClass ∧ T.Countable ∧ Disjoint S T ∧ u.In (On T) :=
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  p.exists_label _ c

namespace IsUniform
variable (w : u.IsUniform)
include w

protected theorem image (φ : Emb L L') : (u.image φ).IsUniform := w
protected theorem value {C P : Class L} (ξ : PPoint C P L') (h : u.In C) : (u.value ξ h).IsUniform := w

theorem integral_eq (f : ℝ → ℝ) : ∫ t, f t ∂u.law = ∫ t in 0..1, f t := by rw [w, intervalIntegral.integral_of_le zero_le_one]
theorem ae_mem : ∀ᵐ t ∂u.law, t ∈ Ioo (0 : ℝ) 1 := by rw [w, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact ae_restrict_mem measurableSet_Ioo

theorem integral_eq_of_vanishes {f g : ℝ → ℝ} (e : ∀ t > 0, f t = g t) (l : ∀ t ≤ 0, g t = 0) (r : ∀ t > 1, f t = 0) :
    ∫ t, f t ∂u.law = ∫ t, g t := by
  rw [w, setIntegral_congr_fun measurableSet_Ioc fun t k => e t k.1]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t n => by grind

variable [Complete L]

theorem rk_eq (h : u.HasIntegral A X) : rk X = ∫ t in 0..1, rk (A t) := h.rk_eq.trans (w.integral_eq _)
theorem exc_eq_intervalIntegral (h : u.HasIntegral A X) (k : u.HasIntegral B Y) : exc X Y = ∫ t in 0..1, exc (A t) (B t) := (h.exc_eq_integral k).trans (w.integral_eq _)
theorem dist_eq (h : u.HasIntegral A X) (k : u.HasIntegral B Y) : dist X Y = ∫ t in 0..1, dist (A t) (B t) := (h.dist_eq k).trans (w.integral_eq _)

theorem le (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (l : ∀ t ∈ Ioo 0 1, A t ≤ B t) : X ≤ Y := (h.le_iff k).2 (w.ae_mem.mono l)
theorem eq (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (l : ∀ t ∈ Ioo 0 1, A t = B t) : X = Y := (h.eq_iff k).2 (w.ae_mem.mono l)

theorem excess_le_of_shift_of_monotone (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (b : Monotone B) (e0 : 0 ≤ ε) (d0 : 0 ≤ δ)
    (l : ∀ t, 0 < t → t + ε < 1 → exc (A t) (B (t + ε)) ≤ δ) : exc X Y ≤ δ + ε * Nat.card ι := by
  rw [w.exc_eq_intervalIntegral h k, ← rk_top (L := L)]; exact integral_excess_le_of_shift_right b e0 d0 (fun _ => le_top) (fun _ => le_top) l

theorem excess_le_of_shift_of_antitone (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (b : Antitone B) (e0 : 0 ≤ ε) (d0 : 0 ≤ δ)
    (l : ∀ t, 0 < t → t + ε < 1 → exc (A (t + ε)) (B t) ≤ δ) : exc X Y ≤ δ + ε * Nat.card ι := by
  rw [w.exc_eq_intervalIntegral h k, ← rk_top (L := L)]; exact integral_excess_le_of_shift_left b e0 d0 (fun _ => le_top) (fun _ => le_top) l

theorem dist_le_of_shift (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (a : Monotone A) (b : Monotone B) (e0 : 0 ≤ ε)
    (l : ∀ t, 0 < t → t + ε < 1 → A t ≤ B (t + ε) ∧ B t ≤ A (t + ε)) : dist X Y ≤ 2 * ε * Nat.card ι := by
  linarith [dist_eq_excess_add_excess X Y, w.excess_le_of_shift_of_monotone h k b e0 le_rfl fun t p q => (excess_eq_zero₂.2 (l t p q).1).le,
    w.excess_le_of_shift_of_monotone k h a e0 le_rfl fun t p q => (excess_eq_zero₂.2 (l t p q).2).le]

theorem dist_le_of_shift' (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (a : Antitone A) (b : Antitone B) (e0 : 0 ≤ ε)
    (l : ∀ t, 0 < t → t + ε < 1 → A (t + ε) ≤ B t ∧ B (t + ε) ≤ A t) : dist X Y ≤ 2 * ε * Nat.card ι := by
  linarith [dist_eq_excess_add_excess X Y, w.excess_le_of_shift_of_antitone h k b e0 le_rfl fun t p q => (excess_eq_zero₂.2 (l t p q).1).le,
    w.excess_le_of_shift_of_antitone k h a e0 le_rfl fun t p q => (excess_eq_zero₂.2 (l t p q).2).le]

theorem mul_le_excess (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (s0 : 0 ≤ s) (l : s ≤ t) (t1 : t ≤ 1)
    (e : ∀ r ∈ Icc s t, δ ≤ exc (A r) (B r)) : (t - s) * δ ≤ exc X Y := by
  have i : IntegrableOn (fun t => exc (A t) (B t)) (Ioc 0 1) := integrable_excess₃ h.measurable k.measurable
  rw [h.exc_eq_integral k, w]
  refine le_trans ?_ (setIntegral_mono_set (s := Ioc s t) i (.of_forall fun _ => exc_nonneg ..) (Ioc_subset_Ioc s0 t1).eventuallyLE)
  simpa [l] using setIntegral_mono_on (integrable_const δ) (i.mono_set (Ioc_subset_Ioc s0 t1)) measurableSet_Ioc fun r m => e r ⟨m.1.le, m.2⟩

theorem mul_excess_le₄ (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (a : Monotone A) (b : Monotone B) (s0 : 0 ≤ s) (l : s ≤ t) (t1 : t ≤ 1) :
    (t - s) * exc (A s) (B t) ≤ exc X Y := w.mul_le_excess h k s0 l t1 fun _ m => excess_mono₃ (a m.1) (b m.2)

theorem mul_excess_le_of_antitone (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (a : Antitone A) (b : Antitone B) (s0 : 0 ≤ s) (l : s ≤ t) (t1 : t ≤ 1) :
    (t - s) * exc (A t) (B s) ≤ exc X Y := w.mul_le_excess h k s0 l t1 fun _ m => excess_mono₃ (a m.2) (b m.1)

theorem rk_inf_eq_meanOn (h : u.HasIntegral y X) (b : y.LawSupportedIn (Icc 0 1)) (o : u.Off Z) : rk (X ⊓ Z) = y.meanOn Z := by
  obtain ⟨b0, b1⟩ := GaussianFoundations.Flag.lawSupportedIn_Icc_iff.1 b
  exact (h.rk_inf o).trans (w.integral_eq_of_vanishes (fun t l => by simp [l.not_ge])
    (fun t l => by simp [l, top_unique (b0 ▸ y.antitone l)]) fun t l => by simp [b1 t l])

theorem rk_eq_mean (h : u.HasIntegral y X) (b : y.LawSupportedIn (Icc 0 1)) : rk X = y.mean := by
  simpa [GaussianFoundations.Flag.meanOn_top] using w.rk_inf_eq_meanOn h b u.Off.top

theorem dist_eq_dist (h : u.HasIntegral y X) (k : u.HasIntegral z Y) (a : y.LawSupportedIn (Icc 0 1)) (b : z.LawSupportedIn (Icc 0 1)) :
    dist X Y = dist y z := by
  obtain ⟨a0, a1⟩ := GaussianFoundations.Flag.lawSupportedIn_Icc_iff.1 a
  obtain ⟨b0, b1⟩ := GaussianFoundations.Flag.lawSupportedIn_Icc_iff.1 b
  rw [h.dist_eq k, ← (y.integrates_dist z).2]
  exact w.integral_eq_of_vanishes (fun _ _ => rfl) (fun t l => by simp [top_unique (a0 ▸ y.antitone l), top_unique (b0 ▸ z.antitone l)])
    fun t l => by simp [a1 t l, b1 t l]

theorem rk_inf_eq_pair (w' : v.IsUniform) (h : u.HasIntegral y X) (k : v.HasIntegral z Y) (a : y.LawSupportedIn (Icc 0 1)) (b : z.LawSupportedIn (Icc 0 1))
    (o : ∀ t, u.Off (z t)) (o' : v.Off X) : rk (X ⊓ Y) = y.pair z := by
  obtain ⟨b0, b1⟩ := GaussianFoundations.Flag.lawSupportedIn_Icc_iff.1 b
  rw [((hasIntegral_const o').inf k).rk_eq, ← (y.integrates_pair z).2]
  exact w'.integral_eq_of_vanishes (fun t l => by simp [l.not_ge, w.rk_inf_eq_meanOn h a (o t)])
    (fun t l => by simp [l, top_unique (b0 ▸ z.antitone l), GaussianFoundations.Flag.meanOn_top]) fun t l => by simp [b1 t l]

end IsUniform
end GaussianFoundations.Galois.Label
