import Gln.GaussianModel.LanglandsGroup.Profiles.CompactGroupLength
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.SmoothProfiles

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Rules MeasureTheory Set Metric
open Zeros (haar flowTestFunctions Energy Spectrum)
open SlidingFunctions.Curves
open scoped ContDiff

variable {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {ψ α : Z → ℝ} {r η A : ℝ}

theorem IsBump.smul (h : IsBump ψ) (p : 0 ≤ r) : IsBump (r • ψ) := ⟨smul_nonneg p h.1, h.2.const_smul r, h.3.smul_left (f := fun _ => r)⟩

theorem IsBump.shift (h : IsBump ψ) (u : Z) : IsBump (Z.shift u ψ) :=
  ⟨(h.profile.shift u).1, h.2.comp (continuous_mul_const _), (h.isOpen.shift u).compact⟩

theorem IsBump.comass_le (h : IsBump ψ) {c : ℝ} (l : ∀ z, ψ z ≠ 0 → Z.exp z ≤ c) : comass ψ ≤ c * mass ψ :=
  (integral_mono (h.profile.integrable_mul Z.continuous_exp) (h.profile.2.const_mul c) fun z => by
    by_cases k : ψ z = 0
    exacts [by simp [k], mul_le_mul_of_nonneg_right (l z k) (h.1 z)]).trans_eq (integral_const_mul ..)

namespace Profiles

theorem isBump_of_support_pos_mem_Ioo (n : 0 ≤ ψ) (c : Continuous ψ) {a b : ℝ} (h : ∀ z, ψ z ≠ 0 → Z.pos z ∈ Ioo a b) : IsBump ψ :=
  ⟨n, c, .intro (Z.isCompact_setOf_pos_mem_Icc a b) fun z m => of_not_not fun k => m ⟨(h z k).1.le, (h z k).2.le⟩⟩

def Smooth (f : Z → ℝ) : Prop := ∀ ⦃φ : ℝ → ℝ⦄, ContDiff ℝ ∞ φ → HasCompactSupport φ → (fun z => φ (Z.pos z) * f z) ∈ flowTestFunctions Z

theorem Smooth.const (c : ℝ) : Smooth fun _ : Z => c := fun _ d s => flowTestFunctions.comp_pos (d.mul contDiff_const) s.mul_right

theorem Smooth.add (h : Smooth ψ) (k : Smooth α) : Smooth fun z => ψ z + α z := fun _ d s => by simpa only [mul_add] using! add_mem (h d s) (k d s)

theorem Smooth.sub (h : Smooth ψ) (k : Smooth α) : Smooth fun z => ψ z - α z := fun _ d s => by simpa only [mul_sub] using! sub_mem (h d s) (k d s)

theorem Smooth.sq_mul (h : Smooth ψ) : Smooth fun z => Z.pos z ^ 2 * ψ z := fun _ d s => by
  simpa only [mul_assoc] using! h (d.mul (contDiff_id.pow 2)) s.mul_right

theorem exists_energy_le (G : S.Gives 𝓔) {f g : Z → ℝ} (sf : Smooth f) (sg : Smooth g) (nf : 0 ≤ f) (ng : 0 ≤ g) :
    ∃ K, ∀ t ∈ Icc (0 : ℝ) 1, ∀ ψ, IsBump ψ → (∀ z, ψ z ≠ 0 → |Z.pos z| ≤ 1) → (∀ z, ψ z = max (t * f z - g z) 0) → 𝓔.Fin ψ ∧ 𝓔.E ψ ≤ K := by
  let c : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let A z := c (Z.pos z) * f z
  let B z := c (Z.pos z) * g z
  have a : 𝓔.Fin A := (G.of_test (sf c.contDiff c.hasCompactSupport) fun z => mul_nonneg c.nonneg (nf z)).1
  have b : 𝓔.Fin B := (G.of_test (sg c.contDiff c.hasCompactSupport) fun z => mul_nonneg c.nonneg (ng z)).1
  let K := 1 + (𝓔.E A + 𝓔.E B + 2 * (mass (A ⊔ B) * comass (A ⊔ B))) + (1 + 𝓔.E B)
  refine ⟨K ^ 2 / 2, fun t ⟨p, l⟩ ψ h s e => (fin_of_dual G h.isOpen (r := K) fun k d => ?_).imp_right fun h => by linarith⟩
  obtain ⟨a', ea⟩ := 𝓔.smul a p
  have m := (𝓔.lattice a' b).1
  have eq z : ψ z = (t • A ⊔ B) z - B z := by
    trans c (Z.pos z) * ψ z
    · by_cases h : ψ z = 0
      exacts [by simp [h], by rw [c.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (s z h)), one_mul]]
    · simp only [e, Pi.sup_apply, ← max_sub_sub_right, mul_max_of_nonneg _ _ c.nonneg, Pi.smul_apply, smul_eq_mul, A, B]; congr 1 <;> ring
  have top := energy_sup_le a' b ((isOpen_of_fin a).sup (isOpen_of_fin b)).profile
    (sup_le_sup_right (fun z => mul_le_of_le_one_left ((𝓔.profile a).nonneg z) l) _)
  simp only [eq, mul_sub]
  grw [integral_sub ((isOpen_of_fin m).profile.integrable_mul d.1) ((isOpen_of_fin b).profile.integrable_mul d.1), abs_sub, d.2 _ m, d.2 _ b, top, ea,
    mul_le_of_le_one_left (𝓔.nonneg a) (pow_le_one₀ p l)]

namespace Gauge
variable (Q : Gauge Z)

theorem smooth : Smooth fun z => Q.q z ^ 2 := fun _ => Q.test

structure Thin (r : ℝ) (α : Z → ℝ) : Prop where
  bump : IsBump α
  le (z) : α z ≤ r
  pos {z} : α z ≠ 0 → |Z.pos z| < r
  near {z} : α z ≠ 0 → Q.q z < r

def cap (r : ℝ) (z : Z) : ℝ := max (r ^ 2 - (Z.pos z ^ 2 + Q.q z ^ 2)) 0

theorem of_cap (p : 0 < r) {z} (h : Q.cap r z ≠ 0) : |Z.pos z| < r ∧ Q.q z < r := by
  have : Z.pos z ^ 2 + Q.q z ^ 2 < r ^ 2 := by simpa [cap] using h
  exact ⟨abs_lt_of_sq_lt_sq (by nlinarith) p.le, lt_of_pow_lt_pow_left₀ 2 p.le (by nlinarith)⟩

theorem bump_cap (p : 0 < r) : IsBump (Q.cap r) :=
  isBump_of_support_pos_mem_Ioo (fun _ => le_max_right ..) (by have := Q.continuous; unfold cap; fun_prop) fun _ h => abs_lt.1 (Q.of_cap p h).1

theorem le_mass_cap : ∃ k : ℕ, ∀ r ∈ Ioc (0 : ℝ) (1 / 2), r ^ k ≤ mass (Q.cap r) := by
  obtain ⟨k, h⟩ := Q.ball
  refine ⟨4 * k + 4, fun r ⟨p, l⟩ => ?_⟩
  have m : MeasurableSet {g : Z.ker | Q.q g < r / 2} := (isOpen_lt (Q.continuous.comp continuous_subtype_val) continuous_const).measurableSet
  calc r ^ (4 * k + 4) = r * (r ^ 2 * r) * (r * r ^ 3) ^ k := by ring
    _ ≤ r * (r ^ 2 * (1 / 2)) * (r * (1 / 2) ^ 3) ^ k := by gcongr
    _ = r * (r ^ 2 / 2) * (r / 2 / 4) ^ k := by congr 2 <;> ring
    _ ≤ r * (r ^ 2 / 2) * (haar Z).real {g | Q.q g < r / 2} := by grw [h _ ⟨half_pos p, by linarith⟩]
    _ = ∫ z, (Metric.ball 0 (r / 2)).indicator (fun _ => r ^ 2 / 2) (Z.pos z) * {z | Q.q z < r / 2}.indicator 1 z := by
      rw [Zeros.integral_pos_mul _ (by simp [indicator, Q.real]), integral_indicator_const _ measurableSet_ball, ← integral_indicator_one m,
        Real.volume_real_ball (half_pos p).le, mul_div_cancel₀ _ two_ne_zero]; rfl
    _ ≤ _ := integral_mono_of_nonneg (.of_forall fun z => by simp only [indicator, Pi.zero_apply, Pi.one_apply]; positivity)
      (Q.bump_cap p).profile.integrable (.of_forall fun z => ?_)
  simp only [indicator, mem_ball_zero_iff, mem_ofPred_eq, Real.norm_eq_abs, Pi.one_apply]
  split_ifs with a b
  · exact le_max_of_le_left (by nlinarith [abs_lt.1 a, Q.nonneg z])
  all_goals simp [cap]

theorem exists_thin (G : S.Gives 𝓔) :
    ∃ k > 0, ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∀ b ∈ Ioc 0 (r ^ (k : ℕ)), ∃ α, Q.Thin r α ∧ mass α = b ∧ 𝓔.Fin α ∧ 𝓔.E α ≤ r * b := by
  obtain ⟨k, h⟩ := Q.le_mass_cap
  obtain ⟨K, H⟩ := exists_energy_le G (.const 1) ((Smooth.const 1).sq_mul.add Q.smooth) zero_le_one fun _ => by dsimp; positivity
  obtain ⟨j, big⟩ := pow_unbounded_of_one_lt K one_lt_two
  refine ⟨2 * k + j + 1, by positivity, fun r ⟨p, l⟩ b ⟨q, le⟩ => ?_⟩
  have l' : r ≤ 1 := by linarith
  obtain ⟨f, e⟩ := H (r ^ 2) ⟨by positivity, pow_le_one₀ p.le l'⟩ _ (Q.bump_cap p) (fun z h => (Q.of_cap p h).1.le.trans l') (by simp [cap])
  replace h := h r ⟨p, l⟩
  have m := (pow_pos p k).trans_le h
  obtain ⟨t, rfl⟩ : ∃ t, t * mass (Q.cap r) = b := ⟨_, div_mul_cancel₀ _ m.ne'⟩
  have n : 0 ≤ t := nonneg_of_mul_nonneg_left q.le m
  have s : t ≤ r * r ^ k * r ^ j := le_of_mul_le_mul_right (a := r ^ k) (((mul_le_mul_of_nonneg_left h n).trans le).trans_eq (by ring)) (by positivity)
  refine ⟨t • Q.cap r, ⟨(Q.bump_cap p).smul n, fun z => ?_, fun h => (Q.of_cap p (right_ne_zero_of_mul h)).1,
    fun h => (Q.of_cap p (right_ne_zero_of_mul h)).2⟩, mass_smul, (𝓔.smul f n).imp_right fun eq => ?_⟩
  · have : Q.cap r z ≤ 1 := max_le (by nlinarith) zero_le_one
    refine (mul_le_of_le_one_right n this).trans ?_
    grw [s, pow_le_one₀ p.le l', pow_le_one₀ p.le l', mul_one, mul_one]
  · calc _ ≤ t * t * 2 ^ j := by grw [eq, e, big, sq]
      _ ≤ t * (r * mass (Q.cap r) * (1 / 2) ^ j) * 2 ^ j := by gcongr; exact s.trans (by gcongr)
      _ = _ := by rw [one_div_pow]; field_simp

structure Gentle (A : ℝ) (ψ : Z → ℝ) : Prop where
  bump : IsBump ψ
  pos {z} : ψ z ≠ 0 → Z.pos z ∈ Ioo 0 1
  central (z u) : ψ (z * u) = ψ (u * z)
  le (z) : ψ z ≤ A
  lipschitz (u z) : ψ z ≤ ψ (u * z) + A * (|Z.pos u| + Q.q u)

variable {Q} in
theorem Gentle.mono (h : Q.Gentle A ψ) {B} (l : A ≤ B) : Q.Gentle B ψ :=
  { h with le z := (h.le z).trans l, lipschitz u z := (h.lipschitz u z).trans (by have := Q.nonneg u; gcongr) }

theorem _root_.LanglandsGroupTheory.Profiles.exp_le_of_abs {x : ℝ} (h : |x| < r) (l : r ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * r := by
  linarith [(abs_le.1 (Real.abs_exp_sub_one_le (x := x) (by linarith))).2]

variable {Q} in
theorem Gentle.exists_margin (h : Q.Gentle A ψ) (t : Q.Thin r α) (a : 1 ≤ A) (l : r ≤ 1 / 2) (s : 5 * r * A ≤ η) :
    ∃ χ, IsBump χ ∧ χ ≤ ψ ∧ mass ψ - η ≤ mass χ ∧ Composes α χ ψ ∧ Composes χ (Z.adj α) ψ := by
  have p : 0 ≤ r := (t.bump.1 1).trans (t.le 1)
  have n : 0 ≤ η := le_trans (by positivity) s
  let χ z := max (ψ z - η) 0
  have le : χ ≤ ψ := fun z => max_le (sub_le_self _ n) (h.bump.1 z)
  have pos {z} (k : χ z ≠ 0) := h.pos (((le_max_right ..).lt_of_ne' k).trans_le (le z)).ne'
  have b : IsBump χ := isBump_of_support_pos_mem_Ioo (fun _ => le_max_right ..) (by have := h.bump.2; fun_prop) @pos
  have eq {z} (k : 0 < χ z) : χ z = ψ z - η := max_eq_left (by simp [χ] at k; linarith)
  have lip {u} (k : |Z.pos u| < r) (j : Q.q u < r) z : ψ z ≤ ψ (u * z) + A * (r + r) := (h.lipschitz u z).trans (by gcongr)
  have ra := le_mul_of_one_le_right p a
  refine ⟨χ, b, le, ?_, fun σ τ x y => ?_, fun σ τ x y => ?_⟩
  · rw [sub_le_comm, ← mass_sub h.bump.profile b.profile]
    refine (integral_mono (h.bump.profile.2.sub b.profile.2) (Zeros.integrable_comp_pos (φ := (Ioo 0 1).indicator fun _ => η)
      ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo)) fun z => ?_).trans (by simp [Zeros.integral_comp_pos])
    by_cases m : Z.pos z ∈ Ioo 0 1
    exacts [(sub_le_comm.1 (le_max_left ..)).trans (indicator_of_mem m fun _ => η).ge, by simp [m, χ, not_imp_comm.1 h.pos m]]
  · have e : (Z.exp σ)⁻¹ ≤ 1 + 2 * r := Real.exp_neg _ ▸ exp_le_of_abs (by simpa using t.pos x.ne') l
    grw [div_eq_mul_inv, e, t.le]
    linarith [lip (t.pos x.ne') (t.near x.ne') τ, eq y, mul_le_mul_of_nonneg_left ((le τ).trans (h.le τ)) p]
  · have z : α τ⁻¹ ≠ 0 := right_ne_zero_of_mul y.ne'
    have e : Z.adj α τ ≤ 2 * r := mul_le_mul (Z.exp_inv τ ▸ (exp_le_of_abs (t.pos z) l).trans (by linarith)) (t.le _) (t.bump.1 _) zero_le_two
    grw [div_le_self (b := Z.exp σ) y.le (Real.one_le_exp (pos x.ne').1.le), h.central]
    linarith [lip (u := τ) (by simpa using t.pos z) (Q.inv τ ▸ t.near z) σ, eq x]

end Gauge
end Profiles
end LanglandsGroupTheory
