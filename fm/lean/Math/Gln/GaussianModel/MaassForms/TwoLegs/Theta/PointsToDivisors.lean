import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Defs
import Gln.GaussianModel.MaassForms.Line.Interpolation.CellLists
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Maass.Legs.Theta
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Line

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} (E : ExactLine 𝓜)
  (T : Polys 𝓜) {d e : F →₀ ℝ} {S Y Y' : L.Sub Unit} {X : Marked F L} {s c : ℝ}
include E

theorem K_anti (h : d ≤ e) : T.K e ≤ T.K d := by rw [← sup_eq_right.2 h, E.K_sup]; exact inf_le_left

theorem inf_le_K (p : 0 ≤ d) : T.K 0 ⊓ (d.support.inf fun a => T.K (.single a (d a))) ≤ T.K d := by
  classical
  have (I : Finset F) : ∃ e : F →₀ ℝ, 0 ≤ e ∧ (∀ a ∈ I, d a ≤ e a) ∧ T.K 0 ⊓ (I.inf fun a => T.K (.single a (d a))) = T.K e := by
    induction I using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert a I _ h =>
      obtain ⟨e, p, l, h⟩ := h
      exact ⟨.single a (d a) ⊔ e, le_sup_of_le_right p, by simp +contextual [l], by rw [E.K_sup, ← h, inf_insert, inf_left_comm]⟩
  obtain ⟨e, q, l, h⟩ := this d.support
  exact h ▸ K_anti E T fun a => if z : d a = 0 then z.trans_le (q a) else l a (by simpa)

theorem excess_le_sum_support (p : 0 ≤ d) (l : S ≤ T.K 0) (y : On T.sitesᶜ Y) :
    exc S (T.K d ⊔ Y) ≤ ∑ a ∈ d.support, exc S (T.K (.single a (d a)) ⊔ Y) := by
  have o := E.on_K T
  grw [← inf_le_K E T p, inf_sup_indep (by sites) (by sites), excess_inf_le₂, finsetInf_sup_indep (fun _ => o _) y, excess_finsetInf_le₇,
    excess_eq_zero₂.2 (le_sup_of_le_left l), zero_add]

theorem excess_mark_single_le (a : F) {η : ℝ} (p : 0 ≤ η) (l : S ≤ T.K 0) (y : On T.sitesᶜ Y) (y' : On T.sitesᶜ Y') :
    exc S (T.K (.single a η) ⊔ Y') ≤ exc S (T.K (.single a η) ⊔ Y) + T.unit * η * exc Y Y' := by
  have n : 0 ≤ Finsupp.single a η := by simpa
  have k := K_anti E T n
  have b : exc (T.K 0) (T.K (.single a η)) ≤ T.unit * η := by
    rw [excess_of_ge₂ k, E.rk_K T n, E.rk_K T le_rfl, ← mul_sub]
    gcongr
    · exact (E.unit_pos T).le
    · simp [T.width_pos.le]; linarith [le_max_left (T.width - η) 0]
  refine (excess_triangle₄ _ (T.K (.single a η) ⊔ Y ⊓ T.K 0) _).trans (add_le_add ?_ ?_)
  · grw [← sup_inf_assoc_of_le _ k, excess_inf_le₂, excess_eq_zero₂.2 l, add_zero]
  · grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, zero_add, inf_comm, excess_product₂ (E.on_K ..) (E.on_K ..) y y']
    exact mul_le_mul_of_nonneg_right b (exc_nonneg ..)

theorem sols_le (p : 0 ≤ d) (y : On T.sitesᶜ Y) (h : ∀ a, d a ≠ 0 → d a ≤ s ∧ X a = Y) : T.sols X s ≤ T.K d ⊔ Y := by
  refine excess_eq_zero₂.1 (le_antisymm ((excess_le_sum_support E T p inf_le_left y).trans (sum_eq_zero fun a m => excess_eq_zero₂.2 ?_).le) (exc_nonneg ..))
  obtain ⟨l, rfl⟩ := h a (by simpa using m)
  by_cases t : X a = ⊤
  · simp [t]
  · exact inf_le_of_right_le ((inf_le (X.mem_support.2 t)).trans (sup_le_sup_right (K_anti E T (by simpa)) _))

theorem count_sub (p : 0 < s) {a b : ℝ} (l : a ≤ b) : count 𝓜 X s b - count 𝓜 X s a ∈ Set.Icc 0 (b - a) := by
  obtain ⟨x, n⟩ := X.support.exists_notMem
  replace n : X x = ⊤ := by simpa using n
  have m : Monotone fun t => rk (step 𝓜 X s x t) := fun _ _ l =>
    rk_mono (sSup_le_sSup fun _ ⟨T, η, a, b, c⟩ => ⟨T, η, a, b.trans l, c⟩)
  rw [← E.integral_step a p n, ← E.integral_step b p n, intervalIntegral.integral_interval_sub_left m.intervalIntegrable m.intervalIntegrable]
  exact ⟨intervalIntegral.integral_nonneg l (by simp), by
    simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) l m.intervalIntegrable intervalIntegrable_const fun _ _ => rk_le_one _⟩

theorem count_zero (p : 0 < s) : count 𝓜 X s 0 = 0 := by
  obtain ⟨x, n⟩ := X.support.exists_notMem
  simp [← E.integral_step (a := x) 0 p (show X x = ⊤ by simpa using n)]

theorem le_integral_count (p : 0 < s) (c0 : 0 ≤ c) (m : X.mean = 1 / 2) (h : c * (s * #X.support) ≤ count 𝓜 X s (s * #X.support / 2)) :
    s * #X.support * (1 / 4 + c ^ 2) ≤ 2 * ∫ t in 0..1, count 𝓜 X s (t * (s * #X.support)) := by
  have top := E.count_eq (X := X) p le_rfl
  have M0 : 0 < s * #X.support := mul_pos p (mod_cast card_pos.2 (nonempty_iff_ne_empty.2 fun e => by simp [Marked.mean, e] at m))
  generalize s * #X.support = M at *
  have sub {a b} (l : a ≤ b) := count_sub E (X := X) p (mul_le_mul_of_nonneg_right l M0.le)
  have z : count 𝓜 X s (0 * M) = 0 := by simp [count_zero E p]
  rw [show M / 2 = 1 / 2 * M by ring] at h
  have c1 : c ≤ 1 / 2 := by nlinarith [(@sub 0 (1 / 2) (by norm_num)).2]
  have i (a b) := Monotone.intervalIntegrable (μ := MeasureTheory.volume) (a := a) (b := b) (u := fun t => count 𝓜 X s (t * M))
    fun _ _ l => sub_nonneg.1 (sub l).1
  have ramp {a b : ℝ} (l : a ≤ b) (h : ∀ t ∈ Set.Icc a b, (t - a) * M ≤ count 𝓜 X s (t * M)) :
      (b - a) ^ 2 / 2 * M ≤ ∫ t in a..b, count 𝓜 X s (t * M) := by
    refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on l (Continuous.intervalIntegrable (by fun_prop) ..) (i ..) h)
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_right (fun t => t)]; simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 (1 / 2)) (i ..), ← intervalIntegral.integral_add_adjacent_intervals (i 0 (1 / 2 - c)) (i ..)]
  have a : 0 ≤ ∫ t in 0..1 / 2 - c, count 𝓜 X s (t * M) := intervalIntegral.integral_nonneg (by linarith) fun t l => by linarith [(sub l.1).1]
  have b := @ramp (1 / 2 - c) (1 / 2) (by linarith) fun t l => by linarith [(sub l.2).2]
  have d := @ramp (1 / 2) 1 (by norm_num) fun t l => by have := (sub l.2).2; rw [one_mul, top, m] at this; linarith
  linarith

end Maass.Legs.Theta
