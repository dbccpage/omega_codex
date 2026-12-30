import Gln.GaussianModel.RankTwo.Foundations.Weights.Cells

namespace RankTwoForms.Weight
open GaussianFoundations Filter MeasureTheory Topology Set

variable {P T : Type*} (w : Weight P)

def Controlled (f : P → T → ℝ) (s : Set T) : Prop := ∃ D : Set (P → ℝ), D.Countable ∧ (∀ u ∈ D, Bdd u) ∧ ∀ e : ℕ → P → P,
  (∀ u ∈ D, Tendsto (fun n => w.map (e n) u) atTop (𝓝 (w u))) → ∀ t ∈ s, Tendsto (fun n => w.map (e n) (f · t)) atTop (𝓝 (w (f · t)))

namespace Controlled
variable {w} {f g : P → T → ℝ} {s : Set T}

theorem mul (h : w.Controlled f s) (g : T → ℝ) : w.Controlled (fun z t => g t * f z t) s :=
  h.imp fun _ ⟨c, b, h⟩ => ⟨c, b, fun e k t m => by simpa only [const_mul] using (h e k t m).const_mul (g t)⟩

theorem add (h : w.Controlled f s) (k : w.Controlled g s) : w.Controlled (fun z t => f z t + g z t) s := by
  obtain ⟨⟨D, c, a, h⟩, E, d, b, k⟩ := And.intro h k
  exact ⟨_, c.union d, fun u => Or.rec (a u) (b u), fun e r t m => by
    simpa only [map_add] using (h e (fun u m => r u (.inl m)) t m).add (k e (fun u m => r u (.inr m)) t m)⟩

theorem neg (h : w.Controlled f s) : w.Controlled (fun z t => -f z t) s := by simpa using h.mul fun _ => -1
theorem sub (h : w.Controlled f s) (k : w.Controlled g s) : w.Controlled (fun z t => f z t - g z t) s := h.add k.neg

theorem integral [MeasurableSpace T] {ν : Measure T} {B : T → ℝ} (h : w.Controlled f s) (m : ∀ z, AEStronglyMeasurable (f z) ν) (int : Integrable B ν)
    (le : ∀ᵐ t ∂ν, t ∈ s ∧ ∀ z, |f z t| ≤ B t) : (w fun z => ∫ t, f z t ∂ν) = ∫ t, w (f · t) ∂ν := by
  obtain ⟨D, c, b, h⟩ := h
  let E := insert (fun z => ∫ t, f z t ∂ν) D
  have : Countable E := c.insert _
  have b : ∀ u ∈ E, Bdd u := forall_mem_insert.2 ⟨⟨_, fun z => norm_integral_le_of_norm_le (f := f z) int (le.mono fun _ h => h.2 z)⟩, b⟩
  obtain ⟨u, range⟩ := exists_surjective_nat E
  choose N c sur near using fun n : ℕ => Bdd.exists_cells (fun k : Iic n => b _ (u k).2) (Nat.one_div_pos_of_nat (n := n))
  choose y sur using sur
  have t : ∀ v ∈ E, Tendsto (fun n => w.map (y n ∘ c n) v) atTop (𝓝 (w v)) := fun v m => by
    obtain ⟨k, e⟩ := range ⟨v, m⟩
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ((eventually_ge_atTop k).mono fun n le => ?_)
      (mul_zero w.mass ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul w.mass))
    rw [map_apply, ← map_sub]
    exact w.abs_le_mass_mul fun z => by simpa only [e, Function.comp] using (near n _ z (sur ..) ⟨k, le⟩).le
  have e n v : w.map (y n ∘ c n) v = _ := w.apply_comp (c n) fun k => v (y n k)
  have j z : Integrable (f z) ν := int.mono' (m z) (le.mono fun _ h => h.2 z)
  refine tendsto_nhds_unique (t _ (mem_insert ..)) ((tendsto_integral_of_dominated_convergence _ (fun n => ?_) (int.const_mul w.mass)
    (fun n => le.mono fun _ h => (w.map _).abs_le_mass_mul h.2) (le.mono fun _ k => h _ (fun v m => t v (.inr m)) _ k.1)).congr fun n => ?_) <;> simp only [e]
  · exact (integrable_finsetSum _ fun k _ => (j _).const_mul _).1
  · simp only [integral_finsetSum _ fun k _ => (j _).const_mul _, integral_const_mul]

end Controlled

theorem exists_countable_cofinal [LinearOrder T] [TopologicalSpace T] [OrderTopology T] [SecondCountableTopology T] (A : Set T) :
    ∃ D ⊆ A, D.Countable ∧ ∀ t ∈ A, ∃ d ∈ D, t ≤ d := by
  by_cases! h : ∃ a ∈ A, ∀ t ∈ A, t ≤ a
  · exact let ⟨a, m, h⟩ := h; ⟨{a}, by simpa, by simpa⟩
  obtain ⟨D, s, c, e⟩ := TopologicalSpace.isOpen_biUnion_countable A Iio fun _ _ => isOpen_Iio
  refine ⟨D, s, c, fun t m => ?_⟩
  obtain ⟨d, m, lt⟩ := mem_iUnion₂.1 (e.ge (by simpa using h t m : t ∈ ⋃ a ∈ A, Iio a))
  exact ⟨d, m, le_of_lt lt⟩

theorem controlled_of_equicontinuous [TopologicalSpace T] [TopologicalSpace.SeparableSpace T] {f : P → T → ℝ} (h : Equicontinuous f)
    (b : ∀ t, Bdd (f · t)) : w.Controlled f univ := by
  obtain ⟨D, c, d⟩ := TopologicalSpace.exists_countable_dense T
  refine ⟨_, c.image fun t => (f · t), forall_mem_image.2 fun t _ => b t, fun e r t _ => ?_⟩
  have k : EquicontinuousAt (fun (e : P → P) t => w.map e (f · t)) t := Metric.equicontinuousAt_iff_right.2 fun ε p => by
    obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt p w.mass
    refine (Metric.equicontinuousAt_iff_right.1 (h t) δ d).mono fun s h e => lt_of_le_of_lt ?_ lt
    rw [Real.dist_eq, ← map_sub]; exact (w.map e).abs_le_mass_mul fun z => (h z).le
  exact (k.comp e).tendsto_of_mem_closure (k.continuousAt id).continuousWithinAt (forall_mem_image.1 r) (d t)

variable {f : P → ℝ → ℝ} {s : Set ℝ} {a b : ℝ}

theorem controlled_of_monotoneOn (h : ∀ z, MonotoneOn (f z) s) (b : ∀ t ∈ s, Bdd (f · t)) : w.Controlled f s := by
  choose U u cu up using fun q : ℚ => exists_countable_cofinal {t ∈ s | w (f · t) < q}
  choose D d cd down using fun q : ℚ => (exists_countable_cofinal (T := ℝᵒᵈ) {t ∈ s | q < w (f · t)} :
    ∃ D ⊆ {t ∈ s | q < w (f · t)}, D.Countable ∧ ∀ t ∈ {t ∈ s | q < w (f · t)}, ∃ d ∈ D, d ≤ t)
  refine ⟨_, (countable_iUnion fun q => (cu q).union (cd q)).image fun t => (f · t),
    forall_mem_image.2 fun t m => b t (let ⟨q, m⟩ := mem_iUnion.1 m; m.elim (u q · |>.1) (d q · |>.1)), fun e r t m => tendsto_order.2 ⟨?_, ?_⟩⟩ <;>
    intro a lt <;> obtain ⟨q, l₁, l₂⟩ := exists_rat_btwn lt
  · obtain ⟨x, k, le⟩ := down q t ⟨m, l₂⟩
    exact ((r _ ⟨x, mem_iUnion.2 ⟨q, .inr k⟩, rfl⟩).eventually_const_lt (l₁.trans (d q k).2)).mono fun n lt =>
      lt.trans_le (mono _ (fun z => h z (d q k).1 m le) (b _ (d q k).1) (b t m))
  · obtain ⟨x, k, le⟩ := up q t ⟨m, l₁⟩
    exact ((r _ ⟨x, mem_iUnion.2 ⟨q, .inl k⟩, rfl⟩).eventually_lt_const ((u q k).2.trans l₂)).mono fun n =>
      (mono _ (fun z => h z m (u q k).1 le) (b t m) (b _ (u q k).1)).trans_lt

theorem controlled_of_antitoneOn (h : ∀ z, AntitoneOn (f z) s) (b : ∀ t ∈ s, Bdd (f · t)) : w.Controlled f s := by
  simpa using (w.controlled_of_monotoneOn (h · |>.neg) (b · · |>.neg)).neg

theorem setIntegral_of_monotoneOn {ν : Measure ℝ} {B : ℝ → ℝ} (h : ∀ z, MonotoneOn (f z) s) (m : MeasurableSet s) (int : IntegrableOn B s ν)
    (le : ∀ t ∈ s, ∀ z, |f z t| ≤ B t) : (w fun z => ∫ t in s, f z t ∂ν) = ∫ t in s, w (f · t) ∂ν :=
  (w.controlled_of_monotoneOn h fun t m => ⟨_, le t m⟩).integral (fun z => (aemeasurable_restrict_of_monotoneOn m (h z)).aestronglyMeasurable) int
    (ae_restrict_of_forall_mem m fun t m => ⟨m, le t m⟩)

theorem setIntegral_of_antitoneOn {ν : Measure ℝ} {B : ℝ → ℝ} (h : ∀ z, AntitoneOn (f z) s) (m : MeasurableSet s) (int : IntegrableOn B s ν)
    (le : ∀ t ∈ s, ∀ z, |f z t| ≤ B t) : (w fun z => ∫ t in s, f z t ∂ν) = ∫ t in s, w (f · t) ∂ν := by
  simpa [integral_neg] using w.setIntegral_of_monotoneOn (h · |>.neg) m int (by simpa)

theorem integral_of_monotoneOn {C : ℝ} (ab : a ≤ b) (h : ∀ z, MonotoneOn (f z) (Ioo a b)) (le : ∀ t ∈ Ioo a b, ∀ z, |f z t| ≤ C) :
    (w fun z => ∫ t in a..b, f z t) = ∫ t in a..b, w (f · t) := by
  simp only [intervalIntegral.integral_of_le ab, integral_Ioc_eq_integral_Ioo]
  exact w.setIntegral_of_monotoneOn h measurableSet_Ioo (integrable_const C) le

theorem integral_of_antitoneOn {C : ℝ} (ab : a ≤ b) (h : ∀ z, AntitoneOn (f z) (Ioo a b)) (le : ∀ t ∈ Ioo a b, ∀ z, |f z t| ≤ C) :
    (w fun z => ∫ t in a..b, f z t) = ∫ t in a..b, w (f · t) := by
  simpa using w.integral_of_monotoneOn (C := C) ab (h · |>.neg) (by simpa only [abs_neg])

theorem integral_of_monotone (h : ∀ z, Monotone (f z)) (a b : ℝ) (k : ∀ t, Bdd (f · t) := by fun_prop) :
    (w fun z => ∫ t in a..b, f z t) = ∫ t in a..b, w (f · t) := by
  wlog ab : a ≤ b
  · simpa [intervalIntegral.integral_symm a b] using this w h b a k (le_of_not_ge ab)
  obtain ⟨C, k⟩ := (k a).abs.max (k b).abs
  exact w.integral_of_monotoneOn ab (h · |>.monotoneOn _) fun t m z => (abs_le_max_abs_abs (h z m.1.le) (h z m.2.le)).trans (le_of_abs_le (k z))

theorem integral_of_antitone (h : ∀ z, Antitone (f z)) (a b : ℝ) (k : ∀ t, Bdd (f · t) := by fun_prop) :
    (w fun z => ∫ t in a..b, f z t) = ∫ t in a..b, w (f · t) := by simpa using w.integral_of_monotone (h · |>.neg) a b (k · |>.neg)

end RankTwoForms.Weight
