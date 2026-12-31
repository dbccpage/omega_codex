import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.WeilFunctional

noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set ComplexConjugate
variable {Z : Flow} {𝓔 : Energy Z} {A B F : Z → ℝ} {κ : Measure Z} {c : Mode Z →₀ ℂ}

theorem Mode.tr_self (π : Mode Z) (a : IsBdd A) : π.tr (conv (transpose A) A) = π.sq A := by
  obtain ⟨σ, -, e⟩ := π.irr
  rw [tr, sq, ← e, σ.trace_transpose_conv _ a, σ.normSq_eq _ a]

theorem Mode.tr_swap (π : Mode Z) (a : IsBdd A) (b : IsBdd B) : π.tr (conv (transpose A) B) = conj (π.tr (conv (transpose B) A)) := by
  rw [← Irr.trace_transpose π.irr _ (b.transpose.conv a), transpose_conv, transpose_transpose]

theorem Mode.exists_pos (π : Mode Z) (𝓔 : Energy Z) : ∃ A, 𝓔.Tame A ∧ 0 < π.sq A := by
  obtain ⟨β, ⟨t, c, -⟩, n⟩ := π.exists_mollifierFilter 𝓔
  have n : π.tr (conv β β) ≠ 0 := π.tr_conv (bdd t) (bdd t) c ▸ mul_ne_zero n (left_ne_zero_of_mul n)
  exact ⟨β, t, (norm_pos_iff.2 n).trans_le ((Irr.norm_trace_conv_le π.irr _ (bdd t) (bdd t)).trans_eq
    (Real.mul_self_sqrt (Irr.normSq_nonneg π.irr _ (bdd t))))⟩

theorem HasTrigCoefficients.tame (h : HasTrigCoefficients c F) (p : 0 ≤ F) (b : 𝓔.Tame B) {L r w} (f : IsFlat L r w) : 𝓔.Tame (conv B (weightedProfile w F)) :=
  (smooth b.1 (h.isBdd f) (f.weightedProfile_nonneg p)).1

theorem HasTrigCoefficients.energy_le (h : HasTrigCoefficients c F) (p : 0 ≤ F) (b : 𝓔.Tame B) : ∃ C, ∀ᶠ w in flat, 𝓔.E (conv B (weightedProfile w F)) ≤ C := by
  refine ⟨((‖c (.plain 0)‖ + 1) * √(𝓔.E B)) ^ 2, ?_⟩
  filter_upwards [(h.tendsto_val (.plain 0)).norm.eventually_le_const (lt_add_one _), eventually_flat 0] with w l f
  refine (Real.sqrt_le_iff.1 ((smooth b.1 (h.isBdd f) (f.weightedProfile_nonneg p)).2.trans ?_)).2
  grw [← l, ← Complex.re_le_norm, halfMass_eq (f.weightedProfile_nonneg p), Mode.val, Mode.tr_eq]
  simp [Mode.char, Mode.plain, -Complex.ofReal_mul, integral_complex_ofReal]

namespace Weights
variable (J : Weights 𝓔 κ)

def m (π : Mode Z) : ℝ := (J.j π).re

theorem m_bar (π : Mode Z) : J.m π.bar = J.m π := by
  obtain ⟨A, a, p⟩ := π.exists_pos 𝓔
  have := tendsto_nhds_unique (J.tendsto π.bar a.transpose a) ((J.tendsto π a.transpose a).star.congr fun w => by simp [mean, ← integral_conj, π.bar_e])
  simpa [m, Mode.tr_self _ (bdd a), π.bar_sq, p.ne'] using congrArg Complex.re this

variable (h : HasTrigCoefficients c F) (p : 0 ≤ F) (a : 𝓔.Tame A) (b : 𝓔.Tame B)
include h a b

theorem tendsto_weil : Tendsto (fun w => weil κ (conv A (conv B (weightedProfile w F)))) far (𝓝 (∑ π ∈ c.support, c π * (J.j π * π.tr (conv A B))).re) := by
  refine ((Complex.continuous_re.tendsto _).comp (tendsto_finsetSum _ fun π _ => (J.tendsto π a b).const_mul (c π))).congr'
    (((eventually_flat 0).filter_mono far_le).mono fun w f => ?_)
  have t := tame_conv a b
  dsimp only [Function.comp]
  rw [← h.mean_eq f (Complex.continuous_ofReal.comp' (continuous_W J.crosses t)), ← conv_assoc (bdd a) (bdd b) (h.isBdd f), weil_conv J.crosses t (h.isBdd f)]
  simp [mean, ← Complex.ofReal_mul, integral_complex_ofReal, weightedProfile, mul_assoc, mul_left_comm (F _)]

include p

theorem eventually_energy_add_conv_wave_le {x : ℝ}
    (l : 𝓔.E A + (∑ π ∈ c.support, c π * (J.j π * π.tr (conv (transpose A) B))).re + (∑ π ∈ c.support, J.m π * ‖c π‖ ^ 2 * π.sq B) / 2 < x) :
    ∀ᶠ w in long, 𝓔.E (A + conv B (weightedProfile w F)) ≤ x := by
  obtain ⟨C, k⟩ := h.energy_le p b
  set y := (∑ π ∈ c.support, c π * (J.j π * π.tr (conv (transpose A) B))).re
  set z := ∑ π ∈ c.support, J.m π * ‖c π‖ ^ 2 * π.sq B
  refine (eventually_long (G := fun w => 𝓔.E (A + conv B (weightedProfile w F))) (a := y) (b := z) (C := C) (sub_pos.2 l) fun δ q => ?_).mono fun w => by simp
  let g (w) := (∑ π ∈ c.support, c π * (J.j π * (conj (π.val (weightedProfile w F)) * π.sq B))).re
  have t : Tendsto g flat (𝓝 z) := by
    refine ((Complex.continuous_re.tendsto' _ _ ?_).comp (tendsto_finsetSum _ fun π _ => (((h.tendsto_val π).star.mul_const _).const_mul _).const_mul _))
    exact (Complex.re_sum ..).trans (Finset.sum_congr rfl fun π _ => by simp [m, Complex.sq_norm, Complex.normSq_apply]; ring)
  obtain ⟨L, -, t⟩ := flat_basis.eventually_iff.1 (t.eventually_lt_const (lt_add_of_pos_right _ (half_pos q)))
  refine ⟨L, fun r w f l s o => ?_⟩
  have hom (s : ℝ) : g (s • w) = s * g w := by
    simp only [g, ← Complex.re_ofReal_mul, Finset.mul_sum]; congr 2; ext π; simp [weightedProfile_smul, Mode.val]; ring
  have le : g w ≤ r * (z + δ / 2) := by
    rcases f.mass_nonneg.eq_or_lt with rfl | n
    · simpa [f.eq_zero rfl] using (hom 0).le
    · rw [← inv_mul_le_iff₀ n, ← hom]; exact (t (inv_mul_cancel₀ n.ne' ▸ f.smul (inv_pos.2 n).le)).le
  have u := h.tame p b f
  have e : (∑ π ∈ c.support, c π * (J.j π * π.tr (conv (transpose (A + conv B (weightedProfile w F))) B))).re = y + g w := by
    have a := bdd a; have b := bdd b; have u := bdd u
    rw [← Complex.add_re, ← Finset.sum_add_distrib]; congr 2; ext π
    rw [transpose_add, add_conv a.transpose u.transpose b, Mode.tr, Irr.trace_add π.irr _ (a.transpose.conv b) (u.transpose.conv b), ← Mode.tr,
      π.tr_swap u b, ← conv_assoc b.transpose b (h.isBdd f), π.tr_conv (b.transpose.conv b) (h.isBdd f) (h.central_wave_function w), π.tr_self b]
    simp [mul_add]
  obtain ⟨r₁, b₁⟩ := exists_beyond (bdd (a.add u)).transpose
  obtain ⟨r₂, b₂⟩ := exists_beyond (bdd b)
  obtain ⟨M, big⟩ := exists_nat_ge (1 - r₁ - r₂)
  filter_upwards [(J.tendsto_weil h (a.add u).transpose b).eventually_le_const (u := y + r * z + δ) (by nlinarith),
    (k.and (eventually_flat M)).filter_mono far_le] with v l ⟨k, f⟩
  have v' := h.tame p b f
  have b₃ : Beyond M (weightedProfile v F) := fun z n => not_lt.1 (mt f.far (right_ne_zero_of_mul n))
  rw [weightedProfile_add, weightedProfile_smul, conv_add (bdd b) (h.isBdd ‹_›) ((h.isBdd f).smul s), conv_smul, ← add_assoc,
    cross J.crosses (a.add u) (v'.smul o.le) b₁ ((b₂.conv b₃).smul s) (by linarith), conv_smul, weil_smul, (𝓔.smul v'.1 o.le).2]
  grw [l, k]; linarith

theorem energy_add_trace_sum_add_sq_sum_nonneg :
    0 ≤ 𝓔.E A + (∑ π ∈ c.support, c π * (J.j π * π.tr (conv (transpose A) B))).re + (∑ π ∈ c.support, J.m π * ‖c π‖ ^ 2 * π.sq B) / 2 :=
  le_of_forall_gt_imp_ge_of_dense fun _ l =>
    have ⟨_, l, f⟩ := ((J.eventually_energy_add_conv_wave_le h p a b l).and ((eventually_flat 0).filter_mono long_le)).exists
    (𝓔.nonneg (a.add (h.tame p b f)).1).trans l

omit h p a b in
theorem m_one_nonneg : 0 ≤ J.m (.plain 0) := by
  obtain ⟨B, b, p⟩ := (Mode.plain 0).exists_pos 𝓔
  have := J.energy_add_trace_sum_add_sq_sum_nonneg (.const 1) zero_le_one .zero b
  simp at this; nlinarith

end Weights
end GaussianFoundations.Zeros.Formula
