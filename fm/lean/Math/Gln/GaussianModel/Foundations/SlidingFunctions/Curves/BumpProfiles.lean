import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Energy

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Rules Motives
open Zeros (Energy Spectrum)
open scoped ENNReal
variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {χ : Z → ℝ} {h ι : ℝ} {φ : ℝ → ℝ}

def cell {Γ : Type} (s : Z → Γ) (ξ ι : ℝ) (g : Γ) : Set Z := {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ s z = g}

theorem _root_.GaussianFoundations.SlidingFunctions.IsShortUnimodal.level (H : IsShortUnimodal φ) {a t : ℝ} (s : φ.support ⊆ Ioo a (a + 1 / 2)) (n : 0 ≤ t) (ne : {x | t < φ x}.Nonempty) :
    ∃ ξ ≤ a + 1 / 2, ∃ ι ∈ Ioc (0 : ℝ) (1 / 2), {x | t < φ x} = Ioo ξ (ξ + ι) := by
  have sub : {x | t < φ x} ⊆ Ioo a (a + 1 / 2) := fun x m => s (n.trans_lt m).ne'
  have c : IsConnected {x | t < φ x} := Convex.isConnected (by simpa using H.once.convex_gt t) ne
  have o : IsOpen {x | t < φ x} := H.lsc.isOpen_preimage t
  have e := (c.Ioo_csInf_csSup_subset (bddBelow_Ioo.mono sub) (bddAbove_Ioo.mono sub)).antisymm'
    ((interior_maximal (subset_Icc_csInf_csSup (bddBelow_Ioo.mono sub) (bddAbove_Ioo.mono sub)) o).trans interior_Icc.subset)
  have := nonempty_Ioo.1 (ne.mono e.subset)
  have := le_csInf ne fun _ m => (sub m).1.le; have := csSup_le ne fun _ m => (sub m).2.le
  exact ⟨sInf {x | t < φ x}, by linarith, sSup {x | t < φ x} - sInf {x | t < φ x}, ⟨by linarith, by linarith⟩, by rwa [add_sub_cancel]⟩

theorem _root_.GaussianFoundations.SlidingFunctions.IsShortUnimodal.isOpen (H : IsShortUnimodal φ) (c : Continuous χ) (b : ∀ z, χ z ∈ Icc 0 h) : IsOpenProfile fun z => χ z * φ (Z.pos z) := by
  obtain ⟨a, s⟩ := H.short
  refine ⟨fun z => mul_nonneg (b z).1 (H.mem _).1, fun z y l => ?_, ⟨h, forall_mem_range.2 fun z => (mul_le_of_le_one_right (b z).1 (H.mem _).2).trans (b z).2⟩,
    (Zeros.hasCompactSupport_comp_pos (.of_support_subset_isCompact isCompact_Icc (s.trans Ioo_subset_Icc_self))).mul_left⟩
  obtain ⟨t, lt, k⟩ := (((continuous_const_mul (χ z)).tendsto _).eventually_const_lt l).exists_lt
  filter_upwards [H.lsc.comp Z.continuous_pos z t lt, ((c.tendsto z).mul_const t).eventually_const_lt k] with x u v
  exact v.trans_le (mul_le_mul_of_nonneg_left u.le (b x).1)

variable (f : 𝓔.Fin ((Z.pos ⁻¹' Ioo 0 1).indicator χ)) (b : ∀ z, χ z ∈ Icc 0 h) (inv : ∀ t, ∃ u, Z.pos u = t ∧ ∀ z, χ (z * u⁻¹) = χ z)
include f b inv

theorem sum_cell_le : ∃ C ≥ (0 : ℝ), ∀ {Γ : Type} [Group Γ] [Fintype Γ] (s : Z →* Γ), ∀ K ≥ 1, ∀ ι ∈ Ioc (0 : ℝ) (1 / 2),
    (∀ ξ g, 𝓔.Fin (constIndicatorProfile h (cell s ξ ι g)) ∧ 𝓔.E (constIndicatorProfile h (cell s ξ ι g)) ≤ K * comass (constIndicatorProfile h (cell s ξ ι g))) →
      ∀ ξ, ∑ g, energy 𝓔 ((cell s ξ ι g).indicator χ) ≤ .ofReal (C * K * ι * Real.exp ξ) := by
  have h0 := (b 1).1.trans (b 1).2
  have B := (Local.isOpenProfile_constIndicatorProfile_Icc h0 ((isOpen_Ioo (a := 0) (b := 1)).preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)).profile
  have m := mass_nonneg B; have c := comass_nonneg B; have e := 𝓔.nonneg f
  set μ := mass (constIndicatorProfile h (Z.pos ⁻¹' Ioo 0 1)); set ν := comass (constIndicatorProfile h (Z.pos ⁻¹' Ioo 0 1)); set E := 𝓔.E ((Z.pos ⁻¹' Ioo 0 1).indicator χ)
  refine ⟨2 * (E + (1 + μ) * ν), by positivity, fun {Γ} _ _ s K k ι i H ξ => ?_⟩
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, 1 < (n + 1) * ι ∧ n * ι ≤ 1 :=
    ⟨⌊1 / ι⌋₊, (div_lt_iff₀ i.1).1 (Nat.lt_floor_add_one _), (le_div_iff₀ i.1).1 (Nat.floor_le (by simpa using i.1.le))⟩
  have step {a b : ℕ} (l : a < b) : a * ι + ι ≤ b * ι := by rw [← add_one_mul]; exact mul_le_mul_of_nonneg_right (mod_cast l) i.1.le
  have sub (j : Fin n) (g) : cell s (j * ι) ι g ⊆ Z.pos ⁻¹' Ioo 0 1 := fun z m =>
    Ioo_subset_Ioo (mul_nonneg j.1.cast_nonneg i.1.le) ((step j.2).trans hi) m.1
  have cut (j : Fin n) (g) : (Z.pos ⁻¹' Ioo 0 1).indicator χ ⊓ constIndicatorProfile h (cell s (j * ι) ι g) = (cell s (j * ι) ι g).indicator χ := funext fun z => by
    by_cases m : z ∈ cell s (j * ι) ι g
    · simp [constIndicatorProfile, m, indicator_of_mem (sub j g m), (b z).2]
    · simpa [constIndicatorProfile, m] using (𝓔.profile f).nonneg z
  have total : _ ≤ E + (K + μ) * ν := sum_inf_le (β := fun x : Fin n × Γ => constIndicatorProfile h (cell s (x.1 * ι) ι x.2)) f B (fun z => indicator_le_indicator (b z).2)
    (zero_le_one.trans k) (fun _ => H ..) (fun x => indicator_le_indicator_of_subset (sub _ _) fun _ => h0) fun z x y p q => by
      have p := mem_of_indicator_ne_zero p; have q := mem_of_indicator_ne_zero q
      exact Prod.ext (le_antisymm (not_lt.1 fun l => (q.1.2.trans_le (step l)).asymm p.1.1) (not_lt.1 fun l => (p.1.2.trans_le (step l)).asymm q.1.1)) (p.2.symm.trans q.2)
  simp only [cut, Fintype.sum_prod_type] at total
  have : NeZero n := ⟨by rintro rfl; simp at lo; linarith [i.2]⟩
  obtain ⟨j, -, small⟩ := Finset.exists_le_of_sum_le (g := fun _ => 2 * (E + (1 + μ) * ν) * K * ι) Finset.univ_nonempty <| total.trans <| by
    have : 0 ≤ (E + (1 + μ) * ν) * K * (2 * n * ι - 1) := mul_nonneg (by positivity) (by linarith [i.2])
    simp; nlinarith [mul_nonneg m c]
  obtain ⟨u, pos, same⟩ := inv (ξ - j * ι)
  have fin g := cut j g ▸ (𝓔.lattice f (H (j * ι) g).1).2.1
  have move g : (cell s ξ ι (g * s u)).indicator χ = Zeros.shift u ((cell s (j * ι) ι g).indicator χ) := funext fun z => by
    classical
    simp only [Zeros.shift, indicator_apply, same]
    exact if_congr (and_congr (by simp [pos]; grind) (by simp [mul_inv_eq_iff_eq_mul])) rfl rfl
  rw [← Equiv.sum_comp (Equiv.mulRight (s u))]
  simp only [Equiv.coe_mulRight, move, energy_eq (𝓔.shift u (fin _)).1, (𝓔.shift u (fin _)).2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => mul_nonneg (Z.exp_pos u).le (𝓔.nonneg (fin g)), ← Finset.mul_sum, mul_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul small (Real.exp_le_exp.2 (by simp [pos, i.1])) (Z.exp_pos u).le (by have := i.1; positivity))

theorem tsum_energy_part_le_of_hump (G : S.Gives 𝓔) (c : Continuous χ) (C₀ : ℝ) : ∃ C : ℝ, ∀ {Γ : Type} [Group Γ] [Finite Γ] (s : Z →* Γ), IsLocallyConstant s → ∀ K ≥ 1,
    (∀ ι ∈ Ioc (0 : ℝ) (1 / 2), ∀ ξ g, 𝓔.Fin (constIndicatorProfile h (cell s ξ ι g)) ∧ 𝓔.E (constIndicatorProfile h (cell s ξ ι g)) ≤ C₀ * comass (constIndicatorProfile h (cell s ξ ι g)) * (K + Real.log ι⁻¹)) →
    ∀ φ, IsShortUnimodal φ → ∑' g, energy 𝓔 (Trace.part s g fun z => χ z * φ (Z.pos z)) ≤ .ofReal (C * (K + Real.log (∫ ξ, φ ξ)⁻¹) * ∫ ξ, Real.exp ξ * φ ξ) := by
  classical
  obtain ⟨C, n, cells⟩ := sum_cell_le f b inv
  refine ⟨C * max C₀ 1 * Real.exp (1 / 2) * 2, fun {Γ} _ _ s loc K k H φ hump => ?_⟩
  have := Fintype.ofFinite Γ
  obtain ⟨a, supp⟩ := hump.short
  have meas := hump.lsc.measurable
  have le x : φ x ≤ (Ioo a (a + 1 / 2)).indicator 1 x := le_indicator_apply (fun _ => (hump.mem x).2) fun m => (not_not.1 (mt (@supp x) m)).le
  have one : Integrable ((Ioo a (a + 1 / 2)).indicator (1 : ℝ → ℝ)) := (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
  have int : Integrable φ := one.mono_nonneg meas.aestronglyMeasurable (.of_forall (hump.mem · |>.1)) (.of_forall le)
  set I := ∫ ξ, φ ξ
  have I0 : 0 ≤ I := integral_nonneg (hump.mem · |>.1)
  have log {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1 / 2) : 0 ≤ Real.log x⁻¹ := by simpa using Real.log_nonpos p (by linarith)
  have L0 := log I0 ((integral_mono int one le).trans (by simp))
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  let F g (t : ℝ) := {z | t < φ (Z.pos z) ∧ s z = g}.indicator χ
  set M := C * max C₀ 1 * Real.exp (a + 1 / 2) with eM
  have M0 : 0 ≤ M := by positivity
  have jensen g : energy 𝓔 (Trace.part s g fun z => χ z * φ (Z.pos z)) ≤ ∫⁻ t in Ioc 0 1, energy 𝓔 (F g t) := by
    have B := Local.isOpenProfile_constIndicatorProfile_Icc ((b 1).1.trans (b 1).2) ((isOpen_Ioo (a := a) (b := a + 1 / 2)).preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)
    refine energy_mean_le G (Trace.isOpenProfile_part loc (hump.isOpen c b) g) B
      (c.snd'.measurable.indicator ((measurableSet_lt measurable_fst (meas.comp (by fun_prop))).inter ((loc {g}).measurableSet.preimage measurable_snd)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t m => ?_) fun z => ?_
    · have up {z} (i : t < φ (Z.pos z)) : χ z ≤ constIndicatorProfile h (Z.pos ⁻¹' Ioo a (a + 1 / 2)) z := (b z).2.trans (indicator_of_mem (by exact supp (m.1.trans i).ne') fun _ => h).ge
      refine ⟨?_, indicator_le' (fun z i => up i.1) fun z _ => B.nonneg z⟩
      convert Trace.isOpenProfile_indicator (ψ := χ ⊓ constIndicatorProfile h (Z.pos ⁻¹' Ioo a (a + 1 / 2))) ⟨le_inf (b · |>.1) B.nonneg, c.lowerSemicontinuous.inf B.lsc,
        ⟨h, forall_mem_range.2 fun z => inf_le_left.trans (b z).2⟩, B.compact.mono fun z => mt fun e => by simpa only [Pi.inf_apply, e, inf_eq_right] using (b z).1⟩
        (((hump.lsc.isOpen_preimage t).preimage Z.continuous_pos).inter (loc {g})) using 1
      exact indicator_congr fun z i => (inf_of_le_left (up i.1)).symm
    obtain rfl | ne := eq_or_ne (s z) g; swap; simp [F, Trace.part_apply, ne]
    have e : Ioc 0 1 ∩ Iio (φ (Z.pos z)) = Ioo 0 (φ (Z.pos z)) := by have := (hump.mem (Z.pos z)).2; grind
    have := setIntegral_indicator (μ := volume) (s := Ioc 0 1) (f := fun _ => χ z) (measurableSet_Iio (a := φ (Z.pos z)))
    simpa [e, (hump.mem _).1, F, Trace.part_apply, indicator_apply, mul_comm] using this.symm
  have level t (m : t ∈ Ioc (0 : ℝ) 1) : ∑' g, energy 𝓔 (F g t) ≤ .ofReal (M * (K + Real.log I⁻¹)) * volume {x | t < φ x} + .ofReal (M * I) := by
    by_cases! ne : ∀ x, ¬t < φ x
    · simp [F, ne, ← Pi.zero_def, energy_eq (Zeros.Energy.Tame.zero (𝓔 := 𝓔)).1]
    obtain ⟨ξ, l, ι, i, e⟩ := hump.level supp m.1.le ne
    have p := i.1; have l0 := log p.le i.2
    have pos : 0 < I := (integral_pos_iff_support_of_nonneg (hump.mem · |>.1) int).2
      (lt_of_lt_of_le (by simpa [e]) (measure_mono (s := {x | t < φ x}) fun x j => (m.1.trans j).ne'))
    have := cells s (max C₀ 1 * (K + Real.log ι⁻¹)) (one_le_mul_of_one_le_of_one_le (le_max_right ..) (by linarith)) ι i (fun ξ g => ⟨(H ι i ξ g).1, by
      have := comass_nonneg (isOpen_of_fin (H ι i ξ g).1).profile
      grw [(H ι i ξ g).2, mul_right_comm, ← le_max_left C₀ 1]⟩) ξ
    simp only [cell, ← e] at this
    rw [tsum_fintype, e, Real.volume_Ioo, add_sub_cancel_left, ← ENNReal.ofReal_mul' p.le]
    refine this.trans ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le)
    have := (le_div_iff₀ p).1 (Real.log_le_self (div_pos pos p).le)
    rw [Real.log_div pos.ne' p.ne'] at this
    grw [l]; simp only [Real.log_inv]; linear_combination M * this
  refine (ENNReal.tsum_le_tsum jensen).trans ((tsum_lintegral_le ..).trans ((setLIntegral_mono' measurableSet_Ioc level).trans ?_))
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  grw [lintegral_mono_set Ioc_subset_Ioi_self]
  rw [← lintegral_eq_lintegral_meas_lt _ (.of_forall (hump.mem · |>.1)) meas.aemeasurable, ← ofReal_integral_eq_lintegral_ofReal int (.of_forall (hump.mem · |>.1)),
    ← ENNReal.ofReal_mul' I0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have low : Real.exp a * I ≤ ∫ ξ, Real.exp ξ * φ ξ := by
    have x x : Real.exp x * φ x ∈ Icc (Real.exp a * φ x) (Real.exp (a + 1 / 2) * φ x) := by
      obtain z | z := (hump.mem x).1.eq_or_lt
      exacts [by simp [← z], by simpa [z] using Ioo_subset_Icc_self (supp z.ne')]
    rw [← integral_const_mul]
    exact integral_mono (int.const_mul _) (integrable_of_le_of_le (by fun_prop) (.of_forall (x · |>.1)) (.of_forall (x · |>.2)) (int.const_mul _) (int.const_mul _)) (x · |>.1)
  refine ENNReal.ofReal_le_ofReal ?_
  grw [← low]
  have : 0 ≤ M * I * (K + Real.log I⁻¹ - 1) := mul_nonneg (by positivity) (by linarith)
  rw [eM, Real.exp_add] at this ⊢; linarith

end GaussianFoundations.SlidingFunctions.Curves
