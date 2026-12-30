import Gln.GaussianModel.RankTwo.Lattices.Hecke

noncomputable section
namespace Automorphic.Forms
open MeasureTheory RankTwoForms RankTwoForms.Lattices Filter Topology
local notation "Lat" => Lattices.Lat
variable {ε C : ℝ} {ψ : Lat → ℝ}

def tentFunction₆ (ε : ℝ) (g : G) : ℝ := max (ε - move g) 0

@[fun_prop] theorem continuous_tentFunction₃ : Continuous (tentFunction₆ ε) := by unfold tentFunction₆; fun_prop

theorem isCompact_move_le (ε : ℝ) : IsCompact {g : G | move g ≤ ε} :=
  (isCompact_size_le (ε + 2)).of_isClosed_subset (isClosed_le continuous_move continuous_const) fun g (m : move g ≤ ε) => by
    have : size g ≤ move g + size 1 := by simpa [size, move] using nrm_add_le (g.1 - 1) 1
    exact this.trans (by simpa)

theorem integrable_tentFunction_mul {u : G → ℝ} (c : Continuous u) : Integrable fun g => tentFunction₆ ε g * u g :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (.intro (isCompact_move_le ε) fun g (m : ¬move g ≤ ε) => by simp [tentFunction₆, le_of_not_ge m])

theorem tent_sub_tent_mul_le_indicator (p : 0 ≤ ε) (g h : G) : tentFunction₆ ε g - tentFunction₆ ε (g * h) ≤ {g | move g ≤ ε}.indicator (fun _ => (1 + ε) * move h) g := by
  have := move_mul_le g h
  have := move_nonneg h
  have : ε - _ ≤ tentFunction₆ ε (g * h) := le_max_left ..
  have : 0 ≤ tentFunction₆ ε (g * h) := le_max_right ..
  by_cases m : move g ≤ ε
  · rw [Set.indicator_of_mem (by exact m), tentFunction₆, max_eq_left (sub_nonneg.2 m)]; nlinarith
  · rw [Set.indicator_of_notMem (by exact m), tentFunction₆, max_eq_right] <;> linarith

def smear (ε : ℝ) (ψ : Lat → ℝ) (Λ : Lat) : ℝ := ∫ g : G, tentFunction₆ ε g * ψ (g • Λ)

theorem lipschitz_smear (p : 0 ≤ ε) (c : Continuous ψ) (b : ∀ Λ, |ψ Λ| ≤ C) : ∃ D, Lipschitz D (smear ε ψ) := by
  refine ⟨max (∫ g, tentFunction₆ ε g * C) (2 * volume.real {g | move g ≤ ε} * (1 + ε) * C), fun Λ => le_max_of_le_left ?_, fun h Λ => ?_⟩
  · refine norm_integral_le_of_norm_le (f := fun g : G => tentFunction₆ ε g * ψ (g • Λ)) (integrable_tentFunction_mul continuous_const) (.of_forall fun g => ?_)
    rw [norm_mul, Real.norm_of_nonneg (r := tentFunction₆ ε g) (le_max_right ..)]
    exact mul_le_mul_of_nonneg_left (b _) (le_max_right ..)
  have k := isCompact_move_le ε
  set u := {g | move g ≤ ε}.indicator fun _ => (1 + ε) * move h
  have i : Integrable u := (integrableOn_const k.measure_ne_top).integrable_indicator k.measurableSet
  have := move_nonneg h
  have n g : 0 ≤ u g := Set.indicator_nonneg (fun _ _ => by positivity) g
  have j := (integrable_tentFunction_mul (ε := ε) (u := fun g => ψ (g • Λ)) (by fun_prop)).comp_mul_right h
  grw [← le_max_right, smear, smear, ← integral_mul_right_eq_self (fun g => tentFunction₆ ε g * ψ (g • Λ)) h, ← integral_sub (integrable_tentFunction_mul (by fun_prop)) j,
    ← Real.norm_eq_abs, norm_integral_le_of_norm_le (g := fun g => (u g + u (g * h)) * C) ((i.add (i.comp_mul_right h)).mul_const C)]
  · rw [integral_mul_const, integral_add i (i.comp_mul_right h), integral_mul_right_eq_self u, integral_indicator_const _ k.measurableSet]
    exact le_of_eq (by simp only [smul_eq_mul]; ring)
  refine .of_forall fun g => ?_
  have x : _ ≤ u g := tent_sub_tent_mul_le_indicator p g h
  have y : _ ≤ u (g * h) := move_inv h ▸ tent_sub_tent_mul_le_indicator p (g * h) h⁻¹
  rw [mul_inv_cancel_right] at y
  rw [mul_smul, ← sub_mul, norm_mul]
  refine mul_le_mul (abs_sub_le_iff.2 ⟨?_, ?_⟩) (b _) (norm_nonneg _) ?_ <;> linarith [n g, n (g * h)]

theorem hecke_smear (c : Continuous ψ) {p a} (e : ∀ Λ, hecke p ψ Λ = a * ψ Λ) (Λ) : hecke p (smear ε ψ) Λ = a * smear ε ψ Λ := by
  simp only [hecke, smear]
  rw [← integral_finsetSum _ fun _ _ => integrable_tentFunction_mul (by fun_prop), ← integral_const_mul]
  congr! 2 with g
  rw [← Finset.mul_sum, mul_left_comm, ← e, hecke_smul, hecke]

theorem exists_smear_lt (c : Continuous ψ) {Λ Λ'} (l : ψ Λ < ψ Λ') : ∃ ε > 0, smear ε ψ Λ < smear ε ψ Λ' := by
  obtain ⟨ε, p, h⟩ := nhds_one_basis.mem_iff.1 ((isOpen_lt (f := fun g : G => ψ (g • Λ)) (g := fun g => ψ (g • Λ')) (by fun_prop) (by fun_prop)).mem_nhds (by simpa))
  refine ⟨ε, p, ?_⟩
  rw [← sub_pos, smear, smear, ← integral_sub (integrable_tentFunction_mul (by fun_prop)) (integrable_tentFunction_mul (by fun_prop))]
  simp only [← mul_sub]
  refine integral_pos_of_integrable_nonneg_nonzero (x := 1) (by fun_prop) (integrable_tentFunction_mul (by fun_prop)) (fun g => ?_) (by simp [tentFunction₆, p, sub_eq_zero, l.ne'])
  obtain m | m := le_total (move g) ε
  exacts [mul_nonneg (le_max_right ..) (sub_nonneg.2 (h m).le), by simp [tentFunction₆, m]]

theorem integral_sq_pos (c : Continuous ψ) (m : MemLp ψ 2) {Λ} (n : ψ Λ ≠ 0) : 0 < ∫ Λ, ψ Λ ^ 2 :=
  integral_pos_of_integrable_nonneg_nonzero (c.pow 2) m.integrable_sq (fun _ => sq_nonneg _) (pow_ne_zero 2 n)

theorem form_of_real (c : Continuous ψ) (b : ∀ Λ, |ψ Λ| ≤ C) {Λ Λ'} (l : ψ Λ ≠ ψ Λ') {a : RayPrime → ℝ}
    (e : ∀ p Λ, hecke p ψ Λ = a p * √p.1 * ψ Λ) : ∃ φ : Form, φ.a = a := by
  wlog k : ψ Λ < ψ Λ'
  · exact this c b l.symm e (l.lt_or_gt.resolve_left k)
  obtain ⟨ε, p, l⟩ := exists_smear_lt c k
  obtain ⟨D, L⟩ := lipschitz_smear p.le c b
  replace e p := hecke_smear (ε := ε) c (e p)
  generalize smear ε ψ = u at l L e
  have z p := integral_hecke p L.integrable
  simp only [e, integral_const_mul, smul_eq_mul] at z
  set m := ∫ Λ, u Λ
  obtain ⟨_, n⟩ : ∃ Λ, u Λ - m ≠ 0 := by by_contra! z; linarith [z Λ, z Λ']
  have q := integral_sq_pos (ψ := (u · - m)) (L.continuous.sub continuous_const) ((L.memLp 2).sub (memLp_const m)) n
  set r := (√(∫ Λ, (u Λ - m) ^ 2))⁻¹
  refine ⟨⟨fun Λ => r * (u Λ - m), a, ⟨|r| * (D + |m|), fun Λ => ?_, fun g Λ => ?_⟩, ?_, ?_, fun p Λ => ?_⟩, rfl⟩
  · grw [abs_mul, abs_sub, L.abs_le]
  · have := move_nonneg g
    grw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, L.sub_le, ← abs_nonneg m, add_zero, mul_assoc]
  · rw [integral_const_mul, integral_sub L.integrable (integrable_const m)]; simp [m]
  · simp only [mul_pow, integral_const_mul]
    rw [inv_pow, Real.sq_sqrt q.le, inv_mul_cancel₀ q.ne']
  · have := e p Λ
    rw [hecke] at this ⊢
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, this, Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    linear_combination r * z p

theorem form_of_complex {ψ : Lat → ℂ} (c : Continuous ψ) (b : ∀ Λ, ‖ψ Λ‖ ≤ C) {Λ Λ'} (l : ψ Λ ≠ ψ Λ') {a : RayPrime → ℂ}
    (e : ∀ p Λ, hecke p ψ Λ = a p * √p.1 * ψ Λ) : ∃ φ : Form, ∀ p, φ.a p = a p := by
  let u (z : ℂ) Λ := (z * ψ Λ).re
  have B z Λ : |u z Λ| ≤ ‖z‖ * C := by grw [← b Λ, ← norm_mul]; exact Complex.abs_re_le_norm _
  have K z : Continuous (u z) := by fun_prop
  have M z : MemLp (u z) 2 := .of_bound (K z).aestronglyMeasurable _ (.of_forall (B z))
  have E z p Λ : hecke p (u z) Λ = (z * (a p * √p.1 * ψ Λ)).re := by rw [← e, hecke, hecke, Finset.mul_sum, Complex.re_sum]
  obtain ⟨z, n⟩ : ∃ z, u z Λ ≠ u z Λ' := by
    by_contra! h
    exact l (Complex.ext (by simpa [u] using h 1) (by simpa [u] using h .I))
  have r p : (a p).im = 0 := by
    obtain ⟨_, n⟩ : ∃ Λ, u z Λ ≠ 0 := by by_contra! h; simp [h] at n
    have s : (a p).im * √p.1 * ((∫ Λ, u z Λ ^ 2) + ∫ Λ, u (z * .I) Λ ^ 2) = 0 := by
      rw [← sub_eq_zero.2 (integral_hecke_mul p (M z) (M (z * .I))), ← integral_sub (by exact (memLp_hecke p (M z)).integrable_mul (M _))
        (by exact (M z).integrable_mul (memLp_hecke p (M _))), ← integral_add (M _).integrable_sq (M _).integrable_sq, ← integral_const_mul]
      congr! 2; rw [E, E]; simp [u]; ring
    simpa [p.2.ne_zero] using (mul_eq_zero.1 s).resolve_right
      (add_pos_of_pos_of_nonneg (integral_sq_pos (K z) (M z) n) (integral_nonneg fun _ => sq_nonneg _)).ne'
  refine (form_of_real (K z) (B z) n (a := fun p => (a p).re) fun p Λ => ?_).imp fun φ h p => by simp [h, Complex.ext_iff, r]
  rw [E]; simp [u, r]; ring

end Automorphic.Forms
