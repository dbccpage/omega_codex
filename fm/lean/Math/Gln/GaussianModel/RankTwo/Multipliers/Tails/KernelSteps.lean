import Gln.GaussianModel.RankTwo.TameSystems.Norm.SubspaceTails
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace RankTwoForms.Tails
open GaussianFoundations GaussianFoundations.Rules Maass Maass.Norms Lin.Sub Filter Topology

variable {L : Lin} [World L] {A A' B B' N Q E : L.Sub Unit} {u v w : ℝ}

structure IsStep (u v : ℝ) (A B : L.Sub Unit) : Prop where
  nonneg : 0 ≤ u
  nonneg' : 0 ≤ v
  bdl : Bdl B
  le : ht B + u * exc B A + v * exc A B ≤ skewHt u v A

theorem exists_isStep (p : 0 ≤ u) (q : 0 ≤ v) (n : Neutral N) (l : A ≤ N) : ∃ B, IsStep u v A B ∧ B ≤ N ∧ ∀ S, On S N → On S A → On S B := by
  have b := subbundle_smoothing (u + v) A v
  refine ⟨smoothing (u + v) A v ⊓ N, ⟨p, q, Bdl.inf b n.1, le_skewHt fun X x => ?_⟩, inf_le_right, fun S o a => (On S).inf (on_smoothing a ..) o⟩
  have h := le_hp x (u + v) A v
  rw [hp_eq, abs_of_nonneg (by positivity)] at h
  have e := excess_inf_right_le A (smoothing (u + v) A v) N
  rw [inf_eq_left.2 l] at e
  grw [e, ht_inf_neutral b n, excess_mono₃ (inf_le_left (b := N)) (le_refl A), excess_swap₂ _ A, excess_swap₂ X A]
  linarith

namespace IsStep
variable (h : IsStep u v A B)
include h

theorem tangent (p : 0 ≤ w) : skewHt w v A ≤ skewHt u v A + (w - u) * exc B A := by linarith [h.le, skewHt_le p h.nonneg' h.bdl A]

theorem sup (h' : IsStep u v A' B') (l : A ≤ A') : IsStep u v A' (B ⊔ B') := by
  refine ⟨h.1, h.2, Bdl.sup h.bdl h'.bdl, ?_⟩
  have a := h.le.trans (skewHt_le h.1 h.2 (Bdl.inf h.bdl h'.bdl) A)
  have b := h'.le
  have s : exc (B ⊔ B') A' + exc (B ⊓ B') A ≤ exc B A + exc B' A' := by
    unfold exc
    linarith [rk_sup_add_inf (B ⊔ A) (B' ⊔ A'), rk_mono (show B ⊔ B' ⊔ A' ≤ B ⊔ A ⊔ (B' ⊔ A') by order),
      rk_mono (show B ⊓ B' ⊔ A ≤ (B ⊔ A) ⊓ (B' ⊔ A') by order)]
  rw [excess_swap₂ B A, excess_swap₂ (B ⊓ B') A] at a
  rw [excess_swap₂ _ A'] at b ⊢
  linarith [ht_sup_add_inf h.bdl h'.bdl, mul_le_mul_of_nonneg_left s (add_nonneg h.1 h.2), congr(v * $(rk_sup_add_inf B B'))]

theorem inf (n : Neutral Q) (e : Neutral E) (c : IsCompl Q E) (i : Indep A Q) (j : Indep A E) (b : Indep B Q) : IsStep u v (A ⊓ Q) (B ⊓ Q) := by
  refine ⟨h.1, h.2, Bdl.inf h.bdl n.1, ?_⟩
  have p : Q.pow Unit = Q := by ext; simp
  have t := ht_inf_pow h.bdl n.1 b
  have x := excess_inf_pow₃ i b
  have y := excess_inf_pow₃ b i
  rw [p] at t x y
  rw [skewHt_inf h.1 h.2 n e c i j, t, x, y, n.2]
  linarith [mul_le_mul_of_nonneg_left h.le (rk_nonneg Q)]

end IsStep

theorem tail_le_of_steps {A₀ A₁ : L.Sub Unit} {a b c : ℝ} (p : 0 ≤ u) (l : u ≤ v) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (h : ∀ w, 0 ≤ w → ∃ B B₁ B₀, IsStep w v A B ∧ IsStep w v A₁ B₁ ∧ IsStep w v A₀ B₀ ∧ a * exc B₁ A₁ + b * exc B₀ A₀ ≤ exc B A + c) :
    a * (tiltHt v A₁ - skewHt u v A₁) + b * (tiltHt v A₀ - skewHt u v A₀) ≤ tiltHt v A - skewHt u v A + c * (v - u) := by
  choose! B B₁ B₀ s s₁ s₀ le using h
  let f (w) := skewHt w v A - a * skewHt w v A₁ - b * skewHt w v A₀ + c * w
  have key {δ : ℝ} (d : 0 ≤ δ) (j : ℕ) : f u - δ ≤ f (u + j * δ) - δ * exc (B (u + j * δ)) A := by
    induction j with
    | zero => simp only [Nat.cast_zero, zero_mul, add_zero]; linarith [mul_le_of_le_one_right d ((excess_le_rk₂ _ A).trans (rk_le_one (B u)))]
    | succ j ih =>
      have x : 0 ≤ u + j * δ := by positivity
      have y : 0 ≤ u + (j + 1 : ℕ) * δ := by positivity
      have := add_le_add (add_le_add ((s _ y).tangent x) (mul_le_mul_of_nonneg_left ((s₁ _ x).tangent y) a0))
        (add_le_add (mul_le_mul_of_nonneg_left ((s₀ _ x).tangent y) b0) (mul_le_mul_of_nonneg_left (le _ x) d))
      simp only [f, Nat.cast_succ] at ih this ⊢
      linarith
  have : f u - f v ≤ 0 := ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (v - u)) <| (eventually_gt_atTop 0).mono fun j z => by
    have d : 0 ≤ (v - u) / j := div_nonneg (sub_nonneg.2 l) j.cast_nonneg
    have := key d j
    rw [show u + j * ((v - u) / j) = v by field_simp; ring] at this
    linarith [mul_nonneg d (exc_nonneg (B v) A)]
  simp only [f, skewHt_self] at this
  linarith

end RankTwoForms.Tails
