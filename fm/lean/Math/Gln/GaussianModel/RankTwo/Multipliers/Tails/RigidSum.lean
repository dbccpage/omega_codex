import Gln.GaussianModel.RankTwo.Multipliers.Tails.AxisTransports

noncomputable section
namespace RankTwoForms.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Real

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}

structure Points.Ready (φ : Points 𝓕) (𝓛 : Submonoid (∀ n, Sys (Ω n))) (f : Fin 2 → ∀ n, Sys (Ω n)) (ε M : ℝ) : Prop where
  pos : 0 < ε
  small : 2000 * ε ≤ 1
  large : 3 ≤ M
  good : ∀ X ∈ 𝓛, φ.Good X
  block (a : Fin 2) : ∃ w t Z G H, Supplies 𝓕 𝓛 f a ε M w t G H ∧ φ.Rigid Z G H ∧ Z ∈ 𝓛

theorem IsBlock.mono {a ε M M' w t G H} (h : IsBlock 𝓕 a ε M w t G H) (l : M ≤ M') : IsBlock 𝓕 a ε M' w t G H :=
  { h with width := h.width.trans l, upper i m := (h.upper i m).trans (by gcongr), cut d := h.cut (l.trans d) }

namespace Points.Ready
variable {φ : Points 𝓕} {𝓛 : Submonoid (∀ n, Sys (Ω n))} {f : Fin 2 → ∀ n, Sys (Ω n)} {X : ∀ n, Sys (Ω n)} {ε M K x : ℝ} {q : Fin 2 → ℝ} {i : Fin 2}
  (h : φ.Ready 𝓛 f ε M)
include h

theorem mem (x : Within 𝓕 𝓛 f q X) : X ∈ 𝓛 := let ⟨_, _, _, _, _, s, _⟩ := h.block 0; x.mem s.axis

theorem const_large : 1 ≤ ε * phaseConst ε M ∧ 64 ≤ phaseConst ε M := by
  have ⟨_, _, _, _, _⟩ := h
  have := le_self_pow₀ (a := 4 * M / ε) ((one_le_div h.pos).2 (by linarith)) four_ne_zero
  rw [div_le_iff₀ h.pos] at this
  unfold phaseConst
  constructor <;> nlinarith

theorem upper_le (k : 1 ≤ K) (b : ∀ x, 1 ≤ x → ∀ X, Within 𝓕 𝓛 f (fun _ => x) X → 𝓕.deg (φ.jets X) i ≤ K * x ^ 2) (x1 : 1 ≤ x) (m : ∀ k, q k ∈ Set.Icc 0 x)
    (w : Within 𝓕 𝓛 f q X) : 𝓕.upper (φ.jets X) i (q i + 6 * (15 * ε) * x) ≤ (1000 * phaseConst ε M) ^ 3 * K * √x := by
  have e0 := h.pos
  have ⟨c₁, c₂⟩ := h.const_large
  have r {q X} (w : Within 𝓕 𝓛 f q X) := (h.good _ (h.mem w)).rational
  refine Rules.sharp (P := fun q u y => ∀ X, Within 𝓕 𝓛 f q X → 𝓕.upper (φ.jets X) i u ≤ y) ⟨?_, ?_, ?_⟩ ⟨by positivity, by linarith [h.small]⟩ c₂ (by linarith) k
    (by simpa using b) x1 m X w
  · exact fun p u0 l l' l'' X w => ((r w).upper_anti i u0 l').trans ((p X (w.mono l)).trans l'')
  · exact fun p u0 X w => by grw [upper_zero, (r w).deg_le_upper i u0, p X w]
  intro a x y u B z q large hq hy u0 deg tail X w
  obtain ⟨_, _, _, _, _, s, rigid, mZ⟩ := h.block a
  obtain ⟨Y, Y', P, wY, wY', p, pay, le⟩ := s.phase h.good rigid mZ e0 (by linarith [h.small]) h.large large hq hy w i
  have y0 := hy.1
  have x0 := y0.trans hy.2
  rw [add_assoc u]
  have v0 : 0 ≤ (Pi.single a y : Fin 2 → ℝ) i + 15 * ε * x := by rw [Pi.single_apply]; positivity
  simp only [upper_zero] at deg
  linear_combination le _ (add_nonneg u0 v0) + pay + 2 * ((r wY).upper_mul p i u0 v0 + tail Y wY) + (h.good _ (one_mem _)).rational.upper_nonneg i (add_nonneg u0 v0) +
    phaseConst ε M / √x * (deg Y' wY' + 𝓕.deg_nonneg (φ.jets 1) i)

theorem deg_le (k : 1 ≤ K) (b : ∀ x, 1 ≤ x → ∀ X, Within 𝓕 𝓛 f (fun _ => x) X → 𝓕.deg (φ.jets X) i ≤ 𝓕.deg (φ.jets 1) i + K * x ^ 2) (x1 : 1 ≤ x)
    (w : Within 𝓕 𝓛 f (fun _ => x) X) : 𝓕.deg (φ.jets X) i ≤ 𝓕.deg (φ.jets 1) i + 16 * x + (1000 * phaseConst ε M) ^ 3 * K * √x := by
  have ⟨e0, small, _, _, _⟩ := h
  have c := h.const_large.2
  let D (q y) := ∀ X, Within 𝓕 𝓛 f q X → 𝓕.deg (φ.jets X) i ≤ 𝓕.deg (φ.jets 1) i + y
  have mono {q q' y y'} (d : D q y) (l : ∀ k, q' k ≤ q k) (l' : y ≤ y') : D q' y' := fun X w => by linarith [d X (w.mono l)]
  have exp_decay_of_contraction : JetDegreeRecursion (phaseConst ε M) (fun x => D fun _ => x) fun x y => D (fun _ => x) (16 * x + y) := by
    refine ⟨c, fun d _ _ => mono d (fun _ => le_rfl) (by linarith), fun d _ => mono d fun _ => le_rfl, fun {x B z y} large deg d le => ?_⟩
    have x0 : 0 ≤ x := by linarith
    have := mul_nonneg e0.le x0
    have := mul_le_of_le_one_left x0 small
    have phase (a) {q z} (hq : ∀ k, q k ∈ Set.Icc 0 (2 * x)) (d : D (fun k => q k + 15 * ε * x) z) :
        D (q + Pi.single a x) (2 * z + 4 * x + phaseConst ε M * (√x + B / √x)) := fun X w => by
      obtain ⟨_, _, _, _, _, s, rigid, mZ⟩ := h.block a
      obtain ⟨Y, Y', P, wY, wY', p, pay, le⟩ := s.phase h.good rigid mZ e0 (by linarith) h.large large hq ⟨x0, le_rfl⟩ w i
      have two := p.deg_le_upper i (show 0 ≤ (Pi.single a x : Fin 2 → ℝ) i + 15 * ε * x by rw [Pi.single_apply]; positivity)
      have three : (Pi.single a x : Fin 2 → ℝ) i + 15 * ε * x ≤ 2 * x := by rw [Pi.single_apply]; split_ifs <;> linarith
      have one := le 0 le_rfl
      simp only [upper_zero, deg_mul (h.good _ (h.mem wY)).rational p] at one
      linear_combination one + pay + 2 * (two + three + d Y wY) + phaseConst ε M / √x * deg Y' wY'
    have first := phase 0 (q := fun _ => 15 * ε * x) (fun _ => ⟨by linarith, by linarith⟩) (mono d (fun _ => by linarith) le_rfl)
    exact mono (phase 1 (q := Pi.single 0 x) (by simp [x0, two_mul]) (mono first (fun _ => (add_comm ..).le) le_rfl)) (by simp) (by linarith)
  linarith [(exp_decay_of_contraction.linear k b x1).2 X w, show 0 ≤ phaseConst ε M ^ 3 * K * √x by positivity]

end Points.Ready
end RankTwoForms.Tails
