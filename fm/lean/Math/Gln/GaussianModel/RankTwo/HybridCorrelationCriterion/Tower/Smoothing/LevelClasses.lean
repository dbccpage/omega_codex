import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Smoothing.SlopeVariance
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.TermClasses
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.SubsheafHeights
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.ChernClassIndependence

noncomputable section
namespace RankTwoForms.Hybrid.Smoothing
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Norms Maass.Gauss Lin.Sub Surf Filter Topology Nagata

variable {K : Ground} {X Y : (Fun K.k).Sub Unit} {a b : ℝ} {u : ℕ → ℕ}

theorem chern_eq_of_height (h : ∀ α : K.S.V.family.Cl, Varieties.Nef α → height α X = a * height α Y) : K.S.chern X = a • K.S.chern Y := by
  have e (ξ) (n : Nef ξ) : dot ξ (K.S.chern X) = dot ξ (a • K.S.chern Y) := n.induction (isClosed_eq (by fun_prop) (by fun_prop)) fun Z _ => by
    simpa [chern, dot_cls, height, Varieties.chern, ← Varieties.dot_apply] using h _ (.cls fun _ => Z)
  exact IsNefLe.antisymm (.ofNef fun ξ n => (e ξ n).le) (.ofNef fun ξ n => (e ξ n).ge)

theorem chern_sorted {g : ℕ → Equiv.Perm Site} (y : K.S.V.Subsheaf Y) (r : rk Y < 1) (ind : Pairwise fun a b => Indep (perm (g a) Y) (perm (g b) Y)) (d i : ℕ) :
    K.S.chern (sorted (fun a => perm (g a) Y) d (i + 1)) = ((d - i) * (binTail (rk Y) d i - binTail (rk Y) d (i + 1))) • K.S.cls (sys ⊤ Y) := by
  replace r := (sub_pos.2 r).ne'
  rw [← div_mul_cancel₀ (_ * _) r, mul_smul]
  refine chern_eq_of_height fun α nef => ?_
  rw [div_mul_eq_mul_div, eq_div_iff r]
  have c (a) := Gauss.subsheaf_perm y (g a)
  induction d generalizing i with
  | zero => cases i <;> simp
  | succ d h =>
    have s (j) : K.S.V.Subsheaf (sorted (fun a => perm (g a) Y) d j) := Class.sorted _ fun a _ => c a
    have k (j) : Indep (sorted (fun a => perm (g a) Y) d j) (perm (g d) Y) := .sorted fun a l => ind l.ne
    have l := sorted_antitone (fun a => perm (g a) Y) d (i.le_add_right 1)
    have m := Class.inf _ (s i) (c d)
    have up := height_submodular nef (s (i + 1)) m
    have down := height_submodular nef (Class.sup _ (s (i + 1)) m) (c d)
    have mod := height_modular (α := α) (s (i + 1)) (c d) (k _)
    rw [← inf_assoc, inf_of_le_left l] at up
    simp only [step_eq l, height_inf (s _) (c d) (k _), rk_sorted ind (p := rk Y) (by simp), height_perm, Emb.rk_eq] at up down mod
    rw [sorted_succ, eq_sub_of_add_eq (up.antisymm (by linarith))]
    obtain _ | i := i <;> simp only [binTail_succ, binTail_zero, sorted_zero, height_top]
    · linear_combination (norm := (simp; ring)) (1 - rk Y) * h 0
    · linear_combination (norm := (push_cast; ring)) (1 - rk Y) * h (i + 1) + rk Y * h i

theorem deg_sub_tilt (y : K.S.Fixed (sys ⊤ Y)) (i) (Λ : ℝ) :
    K.S.V.family.deg (fun _ => sys ⊤ Y) i - (K.S.V.height i).tilt (sys ⊤ Y) Λ = saving ((K.S.V.height i).emb Y) Λ / (1 - rk Y) := by
  rw [← y.cls_fst, y.cls_fst_sys, Height.tilt_sys _ (Class.top _) (fixed_sys.1 y).2.1]
  simp [saving, exc, sub_div]

theorem normLe_of_terms {X : ℕ → Sys (Fun K.k)} (pos : ∀ n, 0 < u n) (p : 0 ≤ b)
    (h : ∀ᶠ n in 𝒩, K.S.Fixed (X n) ∧ ∀ i, Above (fun Λ => K.S.V.family.deg (fun _ => X n) i - (K.S.V.height i).tilt (X n) Λ) 0 ((b * u n) ^ 2 / 2)) :
    (fam K u).Converges X ∧ (fam K u).NormLe X b := by
  have unit (n) : (fam K u).unit n = u n := by simpa using! pos n
  have o : (fam K u).Over X := h.mono fun _ h => h.1.isOver
  have tilt (i) {Λ} (l : 0 ≤ Λ) : Tendsto (fun n => (K.S.V.height i).tilt (X n) (Λ * u n) / u n) 𝒩 (𝓝 ((fam K u).tilt X i Λ)) := by
    simpa only [unit] using! o.tendsto_tilt i l
  have term (i) : ∀ᶠ n in 𝒩, Above (fun Λ => K.S.V.family.deg (fun _ => X n) i / u n - (K.S.V.height i).tilt (X n) (Λ * u n) / u n) 0 (b ^ 2 / 2) := h.mono fun n h => by
    have u0 : (0 : ℝ) < u n := mod_cast pos n
    have := Above.scale (y := 0) (by rw [zero_mul]; exact h.2 i) u0
    exact ((this.add this).mono (by field_simp; linarith)).of_le le_rfl fun _ _ => le_of_eq (by ring)
  have limit (i : Fin 2) : ∃ a, Tendsto (fun n => K.S.V.family.deg (fun _ => X n) i / u n) 𝒩 (𝓝 a) := by
    refine ((isCompact_Icc (a := 0) (b := (fam K u).tilt X i 1 + 1 + b ^ 2 / 4)).ultrafilter_le_nhds' ((hyperfilter ℕ).map _) (mem_map.2 ?_)).imp fun _ h => h.2
    filter_upwards [term i, (tilt i zero_le_one).eventually_le_const (lt_add_one _)] with n h l
    have := h 1 one_pos 1
    exact ⟨div_nonneg (Varieties.deg_nonneg ..) (by simp), by simp [riemannLowerSum] at this l ⊢; linarith⟩
  choose a t using limit
  obtain ⟨r, le, -⟩ := o.rational_of_terms (a := a) (h.mono fun _ h => h.1) fun i c l => ((t i).eventually_le_const l).mono fun n l =>
    unit n ▸ (div_le_iff₀ (mod_cast pos n)).1 l
  have lim (i) : Above (fun Λ => a i - (fam K u).tilt X i Λ) 0 (b ^ 2 / 2) := fun δ d k =>
    le_of_tendsto (tendsto_riemannSum d.le fun _ l => (t i).sub (tilt i l)) ((term i).mono fun _ h => h δ d k)
  obtain rfl : (fam K u).deg X = a := le_antisymm le fun i => sub_nonpos.1 <|
    ge_of_tendsto (tendsto_id.const_div_atTop (b ^ 2 / 4)) <| (eventually_gt_atTop 0).mono fun Λ l => (le_div_iff₀ l).2 <| by
      have := lim i Λ l 1
      simp [riemannLowerSum] at this
      nlinarith [(r.upper_nonneg i l.le).trans (r.upper_le_sub i l.le)]
  refine ⟨⟨r, h.mono fun _ h => h.1, by simpa only [unit]⟩, r.normLe p (r.isTail_tail.squaresLe_iff.2 ?_)⟩
  exact (((lim 0).add (lim 1)).mono (by simp)).of_le le_rfl fun _ _ => (Fin.sum_univ_two _).le

theorem tendsto_sub_terms {ξ : (fam K u).Cl} {f g} (top : Tendsto u 𝒩 atTop) (x : HasTerms ξ f) (y : HasTerms ξ g) : Tendsto (fun n => f n - g n) 𝒩 (𝓝 0) := by
  have z := sub_self ξ ▸ x.sub y
  refine .prodMk_nhds (tendsto_pi_nhds.2 fun i => by simpa using z.fst top i) (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
  have := (((z.fst top 0).mul (z.fst top 1)).sub ((z.dot top z).div_const 2)).sqrt
  simp only [dot_self] at this
  simpa using this

end RankTwoForms.Hybrid.Smoothing
