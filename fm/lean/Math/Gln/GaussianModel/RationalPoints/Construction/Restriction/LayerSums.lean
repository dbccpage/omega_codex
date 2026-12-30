import Gln.GaussianModel.RationalPoints.TestFunctions.BumpFunctions
import Gln.GaussianModel.RationalPoints.TestFunctions.Energy
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.Analysis.Convex.Deriv

noncomputable section
namespace GaussianFoundations.Points.Construction.Cut
open Filter Topology MeasureTheory Set Rules
variable {Z : Flow} {D D' : (Z → ℝ) → ℝ} {φ ψ ρ β β' g g₀ g₁ b : Z → ℝ} {a a' ε : ℝ} {n : ℝ → ℝ}

theorem le_of_sides {h : ℝ → ℝ} (right : ∀ s ∈ Ico 0 1, ∀ ε > 0, ∀ᶠ t in 𝓝[>] 0, h s - h (s + t) ≤ t * ε)
    (left : ∀ s ∈ Ioc 0 1, ∀ ε > 0, ∀ᶠ t in 𝓝[>] 0, h (s - t) - h s ≤ t * ε) : h 0 ≤ h 1 := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  let A := {s ∈ Icc (0 : ℝ) 1 | h 0 ≤ h s + s * ε}
  have o : 0 ∈ A := by simp [A]
  obtain ⟨s, l⟩ := Real.exists_isLUB ⟨0, o⟩ ⟨1, fun _ m => m.1.2⟩
  have s₁ : s ≤ 1 := l.2 fun _ m => m.1.2
  have m : s ∈ A := by
    obtain rfl | s₀ := (l.1 o).eq_or_lt; exact o
    obtain ⟨δ, q, k⟩ := (nhdsGT_basis 0).eventually_iff.1 (left s ⟨s₀, s₁⟩ ε p)
    obtain ⟨u, m, a, b⟩ := l.exists_between (sub_lt_self s q)
    obtain rfl | b := b.eq_or_lt; exact m
    have := @k (s - u) ⟨by linarith, by linarith⟩
    rw [sub_sub_cancel] at this
    exact ⟨⟨s₀.le, s₁⟩, by linarith [m.2]⟩
  obtain rfl | s₁ := s₁.eq_or_lt; simpa using m.2
  obtain ⟨t, k, a, b⟩ := ((right s ⟨m.1.1, s₁⟩ ε p).and (Ioo_mem_nhdsGT (sub_pos.2 s₁))).exists
  linarith [@l.1 (s + t) ⟨⟨by linarith [m.1.1], by linarith⟩, by linarith [m.2]⟩]

theorem exists_partition_compact (lie : Z.Lie) (h : Smooth ψ) (k : HasCompactSupport ψ) (i : Integrable fun z => ψ z * g z) {U : Z → Set Z}
    (n : ∀ z, U z ∈ 𝓝 z) (p : 0 < ε) : ∃ (s : Finset Z) (F : Z → Z → ℝ), ∑ z ∈ s, F z = ψ ∧
      (∀ z, Smooth (F z) ∧ HasCompactSupport (F z) ∧ tsupport (F z) ⊆ U z) ∧ ∑ z ∈ s, mass (F z) * g z ≤ (∫ z, ψ z * g z) + ε := by
  let f (z) : NNReal := .mk (ψ z) (h.nonneg z)
  have mf : Measurable f := (h.continuous.subtype_mk _).measurable
  let μ : Measure Z := volume.withDensity fun z => f z
  have e (u : Z → ℝ) : Integrable u μ ↔ Integrable fun z => ψ z * u z := integrable_withDensity_iff_integrable_smul mf
  have e' (u : Z → ℝ) : ∫ z, u z ∂μ = ∫ z, ψ z * u z := integral_withDensity_eq_integral_smul mf u
  have : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure one_ne_zero).1 ((e fun _ => 1).2 (by simpa using h.test.integrable))
  obtain ⟨G, lt, lsc, iG, fin, le⟩ := exists_lt_lowerSemicontinuous_integral_lt g ((e g).2 i) p
  obtain ⟨s, F, -, sum, hF⟩ := h.exists_partition lie k fun z => inter_mem (n z) (lsc z _ (lt z))
  refine ⟨s, F, sum, fun z => ⟨(hF z).1, (hF z).2.1, (hF z).2.2.2.trans inter_subset_left⟩, ?_⟩
  rw [e', e'] at le
  have j (z) (_ : z ∈ s) := (hF z).1.test.integrable.mul_const (g z)
  simp only [mass, ← integral_mul_const, ← integral_finsetSum s j]
  refine (integral_mono_ae (integrable_finsetSum s j) ((e _).1 iG) ?_).trans le.le
  filter_upwards [(ae_withDensity_iff mf.coe_nnreal_ennreal).1 fin] with y fin
  rw [← sum, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  obtain o | q := ((hF z).1.nonneg y).eq_or_lt; simp [← o]
  have t := fin (by simpa [f, ← NNReal.coe_eq_zero] using (q.trans_le ((hF z).2.2.1 y)).ne')
  exact mul_le_mul_of_nonneg_left (EReal.toReal_le_toReal (le_of_lt ((hF z).2.2.2 (subset_tsupport _ q.ne')).2) (EReal.coe_ne_bot _) t.ne) q.le

theorem exists_partition (lie : Z.Lie) (h : Smooth ψ) (i : Integrable fun z => ψ z * g z) {U : Z → Set Z} (n : ∀ z, U z ∈ 𝓝 z) (p : 0 < ε) :
    ∃ (β : Z → ℝ) (s : Finset Z) (F : Z → Z → ℝ), β + ∑ z ∈ s, F z = ψ ∧ Smooth β ∧ mass β + comass β ≤ ε ∧
      (∀ z, Smooth (F z) ∧ HasCompactSupport (F z) ∧ tsupport (F z) ⊆ U z) ∧ ∑ z ∈ s, mass (F z) * g z ≤ (∫ z, ψ z * g z) + ε := by
  obtain ⟨G, -, conv, hG⟩ := h.exists_cutoffs
  have le (r z) : ‖G r z * g z‖ ≤ ‖ψ z * g z‖ := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg ((hG r).1.nonneg z), Real.norm_of_nonneg (h.nonneg z)]; gcongr; exact (hG r).2.2.1 z
  have m (r) : AEStronglyMeasurable (fun z => G r z * g z) volume :=
    (((hG r).1.continuous.measurable.div h.continuous.measurable).aestronglyMeasurable.mul i.1).congr <| .of_forall fun z => by
      by_cases o : ψ z = 0
      · simp [o, le_antisymm (((hG r).2.2.1 z).trans o.le) ((hG r).1.nonneg z)]
      · simp; field_simp
  have t := tendsto_integral_of_dominated_convergence _ m i.norm (fun r => .of_forall (le r)) (.of_forall fun z => (conv.tendsto z).mul_const _)
  obtain ⟨r, a, b⟩ := ((t.eventually_le_const (lt_add_of_pos_right _ (half_pos p))).and
    ((conv.tendsto_mass.add conv.tendsto_comass).eventually_const_le (sub_lt_self _ p))).exists
  obtain ⟨s, F, e, hF, l⟩ := exists_partition_compact lie (hG r).1 (hG r).2.1 (i.mono (m r) (.of_forall (le r))) n (half_pos p)
  refine ⟨ψ - G r, s, F, by simp [e], h.sub (hG r).1 (hG r).2.2.1, ?_, hF, by linarith⟩
  rw [h.test.mass_sub (hG r).1.test, h.test.comass_sub (hG r).1.test]; linarith

def Rate (D : (Z → ℝ) → ℝ) (φ ρ β : Z → ℝ) (a : ℝ) : Prop := ∀ a' > a, ∀ᶠ t : ℝ in 𝓝[>] 0, D (φ + t • ρ) - D (φ + t • ρ + t • β) ≤ t * a'

namespace Rate

theorem mono (h : Rate D φ ρ β a) (l : a ≤ a') : Rate D φ ρ β a' := fun _ k => h _ (l.trans_lt k)

theorem of_pos (h : ∀ ε > 0, Rate D φ ρ β (a + ε)) : Rate D φ ρ β a := fun a' l => h ((a' - a) / 2) (by linarith) a' (by linarith)

theorem add (h : Rate D φ ρ β a) (k : Rate D φ (ρ + β) β' a') : Rate D φ ρ (β + β') (a + a') := fun x l => by
  filter_upwards [h ((x + a - a') / 2) (by linarith), k ((x + a' - a) / 2) (by linarith)] with t h k
  simp only [smul_add, ← add_assoc] at k ⊢; linarith

theorem fun_add (h : Rate D φ ρ β a) (k : Rate D' φ ρ β a') : Rate (fun χ => D χ + D' χ) φ ρ β (a + a') := fun x l => by
  filter_upwards [h ((x + a - a') / 2) (by linarith), k ((x + a' - a) / 2) (by linarith)] with t h k; linarith

end Rate

theorem exists_side (h : ConvexOn ℝ univ n) (m κ : ℝ) : ∃ r, ∀ u, 0 ≤ κ * u → κ ≠ 0 → Tendsto (fun t => (n (m + t * u) - n m) / t) (𝓝[>] 0) (𝓝 (r * u)) := by
  have key {I r} (d : HasDerivWithinAt n r I m) (u) (k : ∀ t > 0, m + t * u ∈ I) : Tendsto (fun t => (n (m + t * u) - n m) / t) (𝓝[>] 0) (𝓝 (r * u)) := by
    have := d.comp_of_eq 0 (((hasDerivAt_id (0 : ℝ)).mul_const u).const_add m).hasDerivWithinAt (s := Ioi 0) k (by simp)
    simpa [hasDerivWithinAt_iff_tendsto_slope, slope_fun_def_field] using this
  obtain p | p := le_total 0 κ
  · exact ⟨_, fun u l o => key (h.hasDerivWithinAt_rightDeriv_of_mem_interior (x := m) (by simp)).Ici_of_Ioi u fun t q => by
      simpa using mul_nonneg q.le (nonneg_of_mul_nonneg_right l (p.lt_of_ne' o))⟩
  · exact ⟨_, fun u l o => key (h.hasDerivWithinAt_leftDeriv_of_mem_interior (x := m) (by simp)).Iic_of_Iio u fun t q => by
      simpa using mul_nonpos_of_nonneg_of_nonpos q.le (nonpos_of_mul_nonneg_right l (p.lt_of_ne o))⟩

def Loses (D : Z → (Z → ℝ) → ℝ) (φ₀ φ g : Z → ℝ) : Prop := ∀ z, ∀ ε > 0, ∃ U ∈ 𝓝 z, ∀ β ρ, Smooth β → HasCompactSupport β → tsupport β ⊆ U → Test ρ →
  (∀ᶠ t : ℝ in 𝓝[>] 0, φ₀ ≤ φ + t • ρ) → Rate (D z) φ ρ β (mass β * (g z + ε))

theorem Loses.rate {φ₀} (H : Loses (fun z χ => D χ + b z * n (mass χ)) φ₀ φ g) (lie : Z.Lie) (f : Test φ) (h : Smooth ψ) (conv : ConvexOn ℝ univ n)
    (ib : Integrable fun z => ψ z * b z) (zero : ∫ z, ψ z * b z = 0) (i : Integrable fun z => ψ z * g z) {κ C : ℝ} (side : κ = 0 ∨ κ = -1)
    (above : ∀ᶠ t : ℝ in 𝓝[>] 0, φ₀ ≤ φ + t • κ • ψ) (tail : ∀ β, Smooth β → β ≤ ψ → Rate D φ (κ • ψ) β (C * (mass β + comass β))) :
    Rate D φ (κ • ψ) ψ (∫ z, ψ z * g z) := by
  classical
  refine .of_pos fun η q => ?_
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt q (|C| + mass ψ + 1)
  obtain ⟨r, hr⟩ := exists_side conv (mass φ) (2 * κ + 1)
  choose U nU hU using fun z => H z ε p
  have e (z) : ψ z * (g z + ε + r * b z) = ψ z * g z + ψ z * ε + r * (ψ z * b z) := by ring
  have j := i.fun_add (h.test.integrable.mul_const ε)
  obtain ⟨β, s, F, sum, hβ, m, hF, le⟩ := exists_partition (g := fun z => g z + ε + r * b z) lie h (by simpa only [e] using j.fun_add (ib.const_mul r)) nU p
  simp only [e] at le
  rw [integral_add j (ib.const_mul r), integral_add i (h.test.integrable.mul_const ε), integral_const_mul, zero, integral_mul_const] at le
  have sm (u : Finset Z) : Smooth (β + ∑ z ∈ u, F z) := hβ.add (.sum fun z _ => (hF z).1)
  have key (u : Finset Z) (l : β + ∑ z ∈ u, F z ≤ ψ) :
      Rate D φ (κ • ψ) (β + ∑ z ∈ u, F z) (C * (mass β + comass β) + ∑ z ∈ u, mass (F z) * (g z + ε + r * b z)) := by
    induction u using Finset.induction with
    | empty => simpa using tail β hβ (by simpa using l)
    | insert z u new ih =>
      have lim {γ} (k : Smooth γ) (l : γ ≤ ψ) := hr (κ * mass ψ + mass γ)
        (by have := k.profile.mass_mono h.profile l; have := k.profile.mass_nonneg; obtain rfl | rfl := side <;> linarith) (by obtain rfl | rfl := side <;> norm_num)
      simp only [Finset.sum_insert new, add_comm (F z), add_comm (mass (F z) * _), ← add_assoc] at l ⊢
      have l' := (le_add_of_nonneg_right (hF z).1.nonneg).trans l
      refine (ih l').add ?_
      have k := sm u
      generalize β + ∑ z ∈ u, F z = γ at *
      have T := (h.test.smul κ).add k.test
      have A := hU z _ _ (hF z).1 (hF z).2.1 (hF z).2.2 T (by
        filter_upwards [above, self_mem_nhdsWithin] with t a (b : 0 < t)
        exact a.trans (by gcongr; exact le_add_of_nonneg_right k.nonneg))
      have B : Rate (fun χ => -(b z * n (mass χ))) φ (κ • ψ + γ) (F z) (mass (F z) * (r * b z)) := fun x o => by
        filter_upwards [(((lim (k.add (hF z).1) l).sub (lim k l')).const_mul (b z)).eventually_le_const (u := x)
          (by rw [k.test.mass_add (hF z).1.test]; linarith), self_mem_nhdsWithin] with t a (b : 0 < t)
        grw [← a, (f.add (T.smul t)).mass_add ((hF z).1.test.smul t), f.mass_add (T.smul t), mass_smul, mass_smul, (h.test.smul κ).mass_add k.test,
          mass_smul, k.test.mass_add (hF z).1.test]
        apply le_of_eq; field_simp; ring_nf
      simpa [mul_add] using A.fun_add B
  refine (sum ▸ key s sum.le).mono ?_
  have := mul_le_mul (le_abs_self C) m (add_nonneg hβ.profile.mass_nonneg hβ.profile.comass_nonneg) (abs_nonneg C)
  rw [mass] at small; linarith

theorem sum_layers (S : Zeros.Spectrum Z) (lie : Z.Lie) (f : Test φ) (h : Smooth ψ) (conv : ConvexOn ℝ univ n)
    (ib : Integrable fun z => ψ z * b z) (zero : ∫ z, ψ z * b z = 0) (i₀ : Integrable fun z => ψ z * g₀ z) (i₁ : Integrable fun z => ψ z * g₁ z)
    (H : ∀ s ∈ Icc (0 : ℝ) 1, Loses (fun z χ => D χ + b z * n (mass χ)) φ (φ + s • ψ) fun z => (1 - s) * g₀ z + s * g₁ z) {C : ℝ}
    (tail : ∀ s ∈ Icc (0 : ℝ) 1, ∀ β, Smooth β → s • ψ + β ≤ ψ → D (φ + s • ψ) - D (φ + s • ψ + β) ≤ C * (mass β + comass β + S.energy β)) :
    D φ - D (φ + ψ) ≤ ((∫ z, ψ z * g₀ z) + ∫ z, ψ z * g₁ z) / 2 := by
  set A := ∫ z, ψ z * g₀ z
  set B := ∫ z, ψ z * g₁ z
  have tiny (x : ℝ) {ε} (p : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t * x ≤ ε :=
    eventually_mem_nhdsWithin.and (((continuous_mul_const x).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds |>.eventually_le_const p)
  have key (s) (m : s ∈ Icc (0 : ℝ) 1) {κ : ℝ} (side : κ = 0 ∨ κ = -1) (k : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ s + t * κ ∧ s + t * κ + t ≤ 1) :
      Rate D (φ + s • ψ) (κ • ψ) ψ ((1 - s) * A + s * B) := by
    have e (z) : ψ z * ((1 - s) * g₀ z + s * g₁ z) = (1 - s) * (ψ z * g₀ z) + s * (ψ z * g₁ z) := by ring
    have e' (t : ℝ) : φ + s • ψ + t • κ • ψ = φ + (s + t * κ) • ψ := by module
    refine ((H s m).rate (C := C) lie (f.add (h.test.smul s)) h conv ib zero (by simpa only [e] using (i₀.const_mul _).fun_add (i₁.const_mul _)) side
      (k.mono fun t k => by simpa [e'] using (h.smul k.1).nonneg) fun β b l x o => ?_).mono ?_
    · filter_upwards [k, tiny (C * S.energy β) (sub_pos.2 o)] with t k ⟨p, q⟩
      grw [e', tail _ ⟨k.1, by linarith⟩ _ (b.smul p.le) fun z => by have : 0 ≤ ψ z := h.nonneg z; simp; nlinarith [l z]]
      rw [mass_smul, comass_smul, S.energy_smul]; nlinarith
    · simp only [e, integral_add (i₀.const_mul _) (i₁.const_mul _), integral_const_mul]; rfl
  have := le_of_sides (h := fun s => D (φ + s • ψ) + (s * A + s ^ 2 / 2 * (B - A))) (fun s m ε p => ?_) fun s m ε p => ?_
  · simp at this; linarith
  · filter_upwards [key s (Ico_subset_Icc_self m) (.inl rfl) (by filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 m.2)]; grind) _ (lt_add_of_pos_right _ (half_pos p)),
      tiny (A - B) p] with t k ⟨q, l⟩
    simp only [zero_smul, smul_zero, add_zero, add_smul, ← add_assoc] at k ⊢; nlinarith
  · filter_upwards [key s (Ioc_subset_Icc_self m) (.inr rfl) (by filter_upwards [Ioo_mem_nhdsGT m.1]; grind) _ (lt_add_of_pos_right _ (half_pos p)),
      tiny (B - A) p] with t k ⟨q, l⟩
    rw [show φ + s • ψ + t • (-1 : ℝ) • ψ + t • ψ = φ + s • ψ by module, show φ + s • ψ + t • (-1 : ℝ) • ψ = φ + (s - t) • ψ by module] at k
    nlinarith

end GaussianFoundations.Points.Construction.Cut
