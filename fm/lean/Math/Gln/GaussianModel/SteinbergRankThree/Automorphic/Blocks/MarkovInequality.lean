import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open NumberField Finset MeasureTheory Filter Topology
open scoped ENNReal

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {B Q K M : ℝ} {P P₁ P₂ : Hecke F → ℝ → Prop}

theorem share_nonneg : 0 ≤ share S B Q P := by unfold share; positivity

theorem volume_ne_top (B : ℝ) (p : ℝ → Prop) : volume {t | |t| ≤ B ∧ p t} ≠ ⊤ :=
  measure_ne_top_of_subset (s := Set.Icc (-B) B) (fun _ h => abs_le.1 h.1) (by simp)

theorem share_le_add (h : ∀ ψ ∈ chars S B Q, ∀ t, |t| ≤ B → P ψ t → P₁ ψ t ∨ P₂ ψ t) : share S B Q P ≤ share S B Q P₁ + share S B Q P₂ := by
  simp only [share, ← add_div, ← sum_add_distrib]; gcongr with ψ m
  exact (measureReal_mono (fun t k => by have := h ψ m t k.1 k.2; grind) (measure_union_ne_top (volume_ne_top B (P₁ ψ)) (volume_ne_top B (P₂ ψ)))).trans
    (measureReal_union_le ..)

variable (S B) in
def likely : Filter (ℝ × Hecke F × ℝ) where
  sets := {s | Tendsto (fun Q => share S B Q fun ψ t => (Q, ψ, t) ∉ s) atTop (𝓝 0)}
  univ_sets := by simp [share]
  sets_of_superset h l := squeeze_zero (fun _ => share_nonneg) (fun _ => share_le_add (by grind)) (add_zero (0 : ℝ) ▸ Tendsto.add h h)
  inter_sets h k := squeeze_zero (fun _ => share_nonneg) (fun _ => share_le_add (by grind)) (add_zero (0 : ℝ) ▸ Tendsto.add h k)

theorem likely_iff {p : ℝ × Hecke F × ℝ → Prop} : (∀ᶠ x in likely S B, p x) ↔ Tendsto (fun Q => share S B Q fun ψ t => ¬p (Q, ψ, t)) atTop (𝓝 0) := .rfl

theorem likely_of_le {p : ℝ × Hecke F × ℝ → Prop} {g : ℝ → ℝ} (t : Tendsto g atTop (𝓝 0))
    (h : ∀ᶠ Q in atTop, share S B Q (fun ψ t => ¬p (Q, ψ, t)) ≤ g Q) : ∀ᶠ x in likely S B, p x := squeeze_zero' (.of_forall fun _ => share_nonneg) h t

theorem likely_of_eventually {p : ℝ → Prop} (h : ∀ᶠ Q in atTop, p Q) : ∀ᶠ x in likely S B, p x.1 ∧ InFamily S B x.1 x.2.1 ∧ |x.2.2| ≤ B :=
  likely_of_le tendsto_const_nhds <| h.mono fun Q h =>
    (share_le_add (P₁ := ⊥) (P₂ := ⊥) fun ψ m t l n => (n ⟨h, inFamily_of_mem m, l⟩).elim).trans (by simp [share])

theorem markov {g : Hecke F → ℝ → ℝ≥0∞} (q : 0 < Q) (k : 0 < K) (z : 0 ≤ M) (m : ∀ ψ ∈ chars S B Q, Measurable (g ψ))
    (h : ∑ ψ ∈ chars S B Q, ∫⁻ t in Set.Icc (-B) B, g ψ t ≤ .ofReal (Q ^ 2 * M)) (l : ∀ ψ ∈ chars S B Q, ∀ t, P ψ t → .ofReal K ≤ g ψ t) :
    share S B Q P ≤ M / K := by
  rw [share, div_le_div_iff₀ (by positivity) k, mul_comm M, ← ENNReal.ofReal_le_ofReal_iff (by positivity), sum_mul,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine (sum_le_sum fun ψ n => le_trans ?_ (mul_meas_ge_le_lintegral (m ψ n) (.ofReal K))).trans h
  rw [mul_comm, ENNReal.ofReal_mul k.le, ofReal_measureReal (volume_ne_top _ _), Measure.restrict_apply' measurableSet_Icc]
  gcongr; exact fun t h => ⟨l ψ n t h.2, abs_le.1 h.1⟩

theorem sum_lintegral {g : Hecke F → ℝ → ℝ} (c : ∀ ψ ∈ chars S B Q, Continuous (g ψ)) (p : ∀ ψ t, 0 ≤ g ψ t)
    (h : ∑ ψ ∈ chars S B Q, ∫ t in Set.Icc (-B) B, g ψ t ≤ M) : 0 ≤ M ∧ ∑ ψ ∈ chars S B Q, ∫⁻ t in Set.Icc (-B) B, .ofReal (g ψ t) ≤ .ofReal M := by
  refine ⟨(sum_nonneg fun ψ _ => integral_nonneg (p ψ)).trans h, ?_⟩
  grw [← h, ENNReal.ofReal_sum_of_nonneg fun ψ _ => integral_nonneg (p ψ)]
  exact sum_le_sum fun ψ m => (ofReal_integral_eq_lintegral_ofReal (c ψ m).integrableOn_Icc (.of_forall (p ψ))).ge

theorem share_large {g : Hecke F → ℝ → ℝ} (q : 0 < Q) (k : 0 < K) (c : ∀ ψ ∈ chars S B Q, Continuous (g ψ)) (p : ∀ ψ t, 0 ≤ g ψ t)
    (h : ∑ ψ ∈ chars S B Q, ∫ t in Set.Icc (-B) B, g ψ t ≤ Q ^ 2 * M) (l : ∀ ψ t, P ψ t → K ≤ g ψ t) : share S B Q P ≤ M / K :=
  have s := sum_lintegral c p h
  markov q k (nonneg_of_mul_nonneg_right s.1 (by positivity)) (fun ψ m => (c ψ m).measurable.ennreal_ofReal) s.2
    fun ψ _ t h => ENNReal.ofReal_le_ofReal (l ψ t h)

theorem share_integral {G : Hecke F → ℝ → ℝ → ℝ} {m : ℝ → ℝ} (q : 0 < Q) (k : 0 < K) (i : Integrable m)
    (c : ∀ ψ ∈ chars S B Q, Continuous fun x : ℝ × ℝ => G ψ x.1 x.2) (p : ∀ ψ t ξ, 0 ≤ G ψ t ξ)
    (h : ∀ ξ, ∑ ψ ∈ chars S B Q, ∫ t in Set.Icc (-B) B, G ψ t ξ ≤ Q ^ 2 * m ξ)
    (l : ∀ ψ ∈ chars S B Q, ∀ t, Integrable (G ψ t) → ∫ ξ, G ψ t ξ ≤ K → P ψ t) : share S B Q (fun ψ t => ¬P ψ t) ≤ (∫ ξ, m ξ) / K := by
  have s (ξ) := sum_lintegral (g := fun ψ t => G ψ t ξ) (fun ψ m => (c ψ m).comp (.prodMk_left ξ)) (p · · ξ) (h ξ)
  have w (ψ n) := (c ψ n).measurable.ennreal_ofReal
  refine markov q k (integral_nonneg fun ξ => nonneg_of_mul_nonneg_right (s ξ).1 (by positivity))
    (fun ψ n => (w ψ n).lintegral_prod_right' (ν := volume)) ?_ fun ψ n t e => le_of_not_gt fun u => e ?_
  · rw [sum_congr rfl fun ψ n => lintegral_lintegral_swap (w ψ n).aemeasurable, ← lintegral_finsetSum _ fun ψ n => (w ψ n).lintegral_prod_left',
      ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (i.const_mul _) (.of_forall fun ξ => (s ξ).1)]
    exact lintegral_mono fun ξ => (s ξ).2
  have j : Integrable (G ψ t) := ⟨((c ψ n).comp (.prodMk_right t)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall (p ψ t))).2 (u.trans ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal j (.of_forall (p ψ t)), ENNReal.ofReal_lt_ofReal_iff k] at u
  exact l ψ n t j u.le

theorem sum_integral_le {g : Hecke F → ℝ → ℝ} (b : 0 ≤ B) (c : ∀ ψ, Continuous (g ψ)) (h : ∀ t, ∑ ψ ∈ chars S B Q, g ψ t ≤ M) :
    ∑ ψ ∈ chars S B Q, ∫ t in Set.Icc (-B) B, g ψ t ≤ 2 * B * M := by
  rw [← integral_finsetSum _ fun ψ _ => (c ψ).integrableOn_Icc]
  exact (integral_mono (Continuous.integrableOn_Icc (by fun_prop)) (integrable_const M) h).trans (by simp [b, two_mul])

end SteinbergRankThree.Analysis.Blocks
