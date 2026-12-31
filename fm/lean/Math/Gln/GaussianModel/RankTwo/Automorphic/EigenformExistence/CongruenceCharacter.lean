import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.StandardCharacter
import Gln.GaussianModel.RankTwo.Automorphic.Adelic.Group
import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.Defs

noncomputable section
namespace Automorphic.Existence
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate
open Matrix.GeneralLinearGroup (upperRightHom)
attribute [-simp] Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_lt_one_iff Valued.toNormedField.norm_le_iff
variable {F : Type} [Field F] [NumberField F] {v : Place F}

theorem exists_addChar (v : Place F) : ∃ θ : AddChar (v.adicCompletion F) Circle, (∀ y, ‖y‖ ≤ absAt v v.asIdeal * absAt v v.asIdeal → θ y = 1) ∧
    ∃ y, ‖y‖ ≤ absAt v v.asIdeal ∧ θ y ≠ 1 := by
  have l := (absAt_le_one v _).lt_of_ne fun h => (absAt_eq_one_iff v.ne_bot).1 h dvd_rfl
  have p := absAt_pos v v.asIdeal
  obtain ⟨ϖ, -, e⟩ := exists_norm_eq_absAt v v.ne_bot
  generalize algebraMap F (v.adicCompletion F) ϖ = ϖ at e
  rw [← e] at l p ⊢
  have i (y) := psi_local_iff (v := v) (x := y / (ϖ * ϖ) / ev v (different F).1)
  simp only [mul_div_cancel₀ _ (norm_pos_iff.1 (norm_ev_pos v _)), norm_div, norm_mul, div_le_one (mul_pos p p)] at i
  refine ⟨⟨fun y => psi (adeleAt v (y / (ϖ * ϖ) / ev v (different F).1)), by simp, by simp [add_div, adeleAt_add, AddChar.map_add_eq_mul]⟩,
    fun y h => by simpa using (i y).2 h 1 norm_one.le, ?_⟩
  by_contra! h
  exact (mul_lt_of_lt_one_left p l).not_ge ((i ϖ).1 fun u m => by simpa [mul_div_assoc] using h (u * ϖ) (by grw [norm_mul, m, one_mul]))

theorem exists_unipotent {L : Type} [NormedField L] {ε y : L} {R : ℝ} (h : ∀ c d, ‖c * c‖ ≤ ‖d ^ 2 - ε * c ^ 2‖ ∧ ‖d * d‖ ≤ ‖d ^ 2 - ε * c ^ 2‖)
    (l : ‖y‖ ≤ R) (g : GL (Fin 2) L) : ∃ s k, Forms.Near R k ∧ g * k = upperRightHom s * g ∧ k.1 0 1 + ε * k.1 1 0 = y := by
  obtain ⟨a, b, c, d, e⟩ : ∃ a b c d, g.1 = !![a, b; c, d] := ⟨_, _, _, _, g.1.eta_fin_two⟩
  obtain ⟨p, q⟩ := h c d
  generalize hQ : d ^ 2 - ε * c ^ 2 = Q at p q
  have r : ‖c * d‖ ≤ ‖Q‖ := by rw [norm_mul] at p q ⊢; nlinarith [sq_nonneg (‖c‖ - ‖d‖)]
  have n : Q ≠ 0 := by
    rintro rfl
    rw [norm_zero, norm_le_zero_iff, mul_self_eq_zero] at p q
    simpa [e, p, q] using g.det_ne_zero
  choose k conj using fun t => mul_left_surjective g (upperRightHom (t * (a * d - b * c)) * g)
  have key (t) : (k t).1 = 1 + t • !![c * d, d * d; -(c * c), -(c * d)] := by
    refine g.mul_right_inj.1 ((congrArg Units.val (conj t)).trans ?_)
    simp [e, Matrix.one_fin_two]; and_intros <;> ring
  have small {t} (h : ‖t‖ = ‖y / Q‖) (i j) : ‖((k t).1 - 1) i j‖ ≤ R := by
    rw [key, add_sub_cancel_left]
    exact (norm_mul_le_of_le (r₂ := ‖Q‖) h.le (by fin_cases i <;> fin_cases j <;> simp [-norm_mul, p, q, r])).trans (by simpa [n])
  refine ⟨_, _, ⟨small rfl, ?_⟩, conj _, by rw [key]; simp; field_simp; linear_combination y * hQ⟩
  rw [show (k (y / Q))⁻¹ = k (-(y / Q)) by simp only [eq_inv_mul_of_mul_eq (conj _), neg_mul, AddChar.map_neg_eq_inv, mul_inv_rev, inv_inv, mul_assoc]]
  exact small (norm_neg _)

variable (odd : 2 ∉ v.asIdeal)
include odd

theorem exists_nonsquare : ∃ ε : v.adicCompletion F, ‖ε‖ ≤ 1 ∧ ∀ x, 1 ≤ ‖x ^ 2 - ε‖ := by
  let := Ideal.Quotient.field v.asIdeal
  obtain ⟨ε, n⟩ := Ideal.Quotient.mk_surjective.exists.1 (FiniteField.exists_nonsquare (F := 𝓞 F ⧸ v.asIdeal) fun h =>
    odd (Ideal.Quotient.eq_zero_iff_mem.1 ((ringChar.spec _ 2).2 h.dvd)))
  refine ⟨_, norm_int_le v ε, fun x => not_lt.1 fun l => n ?_⟩
  have i : ‖x‖ ≤ 1 := by simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le l.le (norm_int_le v ε))
  obtain ⟨a, near⟩ := exists_int_near v i one_pos
  refine ⟨.mk _ a, Ideal.Quotient.eq.2 ((norm_int_lt_iff v (ε - a * a)).1 ?_)⟩
  simp only [map_sub, map_mul]
  refine norm_sub_lt ((norm_sub_rev ..).trans_lt l) ?_
  grw [norm_sub_rev, sq, mul_self_sub_mul_self, norm_mul, IsUltrametricDist.norm_add_le_max, i, norm_int_le, max_self, one_mul]
  exact near

theorem exists_anisotropic : ∃ ε : v.adicCompletion F, ‖ε‖ ≤ 1 ∧ ∀ c d, ‖c * c‖ ≤ ‖d ^ 2 - ε * c ^ 2‖ ∧ ‖d * d‖ ≤ ‖d ^ 2 - ε * c ^ 2‖ := by
  obtain ⟨ε, i, l⟩ := exists_nonsquare odd
  refine ⟨ε, i, fun c d => (and_iff_left_of_imp fun h => ?_).2 ?_⟩
  · simpa [sq] using (IsUltrametricDist.norm_add_le_max _ (ε * (c * c))).trans (max_le le_rfl ((norm_mul_le_of_le i h).trans_eq (one_mul _)))
  obtain rfl | n := eq_or_ne c 0
  · simp
  exact (le_mul_of_one_le_right (norm_nonneg _) (l (d / c))).trans_eq ((norm_mul ..).symm.trans (congrArg _ (by field_simp)))

theorem exists_character : ∃ χ : GAt v → Circle, Continuous χ ∧ (∀ k ∈ localLevel v v.asIdeal, ∀ l ∈ localLevel v v.asIdeal, χ (k * l) = χ k * χ l) ∧
    (∀ k, (∀ i j, i ≠ j → ‖k.1 i j‖ ≤ absAt v v.asIdeal * absAt v v.asIdeal) → χ k = 1) ∧
    ∀ g, ∃ s, ∃ k ∈ localLevel v v.asIdeal, g * k = upperRightHom s * g ∧ χ k ≠ 1 := by
  obtain ⟨θ, one, y, l, n⟩ := exists_addChar v
  obtain ⟨ε, i, h⟩ := exists_anisotropic odd
  have c : Continuous θ := continuous_iff_continuousAt.2 fun x => (continuousAt_const (y := θ x)).congr <| by
    filter_upwards [Metric.closedBall_mem_nhds x (mul_pos (absAt_pos v v.asIdeal) (absAt_pos v v.asIdeal))] with z m
    rw [← sub_add_cancel z x, AddChar.map_add_eq_mul, one _ (mem_closedBall_iff_norm.1 m), one_mul]
  have one {b c} (p : ‖b‖ ≤ _) (q : ‖c‖ ≤ _) := one (b + ε * c)
    ((IsUltrametricDist.norm_add_le_max ..).trans (max_le p ((norm_mul_le_of_le i q).trans_eq (one_mul _))))
  refine ⟨fun k => θ (k.1 0 1 + ε * k.1 1 0), c.comp ((Units.continuous_val.matrix_elem 0 1).add ((Units.continuous_val.matrix_elem 1 0).const_mul ε)),
    fun k a l b => ?_, fun k h => one (h 0 1 nofun) (h 1 0 nofun), fun g => (exists_unipotent h l g).imp fun s ⟨k, m, a, b⟩ => ⟨k, m, a, (congrArg θ b).trans_ne n⟩⟩
  have w := Forms.Within.mul (mem_localLevel.1 a).1 (mem_localLevel.1 b).1
  rw [← mul_one (θ _ * θ _), ← one (w 0 1) (w 1 0)]
  simp only [← AddChar.map_add_eq_mul]
  exact congrArg θ (by simp [Matrix.mul_apply]; ring)

end Automorphic.Existence
