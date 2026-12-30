import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.RuzsaInequality

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Heights Heights.Space Set
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} {U : Set P} {θ μ τ e s : ℝ} {R R' A B : K.Sub Unit} {N D : Space K P} {X I J J' : K.Mod Unit}

def depthOn (θ : ℝ) (U : Set P) : P → ℝ := U.indicator fun _ => θ

theorem depthOn_mem (p : 0 < θ) (U : Set P) (z) : depthOn θ U z ∈ Icc 0 θ := by by_cases h : z ∈ U <;> simp [depthOn, h, p.le]

@[fun_prop] theorem bdd_depthOn : Bdd (depthOn θ U) := (Bdd.const θ).indicator U

@[simp] theorem mean_depthOn : v (depthOn θ U) = θ * v.prob U := by rw [depthOn, ← Weight.restrict_apply, Weight.const, mul_comm, Weight.mass_restrict]

theorem share_depthOn (x : X ≤ N.lat) : N.share v (depthOn θ U) X = N.share (v.restrict U) (fun _ => θ) X := by
  simp only [Space.share, Weight.lenShare, Weight.restrict_apply]
  congr 2; ext z
  by_cases h : z ∈ U <;> simp [depthOn, h, ValuedField.vanish, len_of_le (le_sup_of_le_left x)]

theorem share_depthOn_add_share_depthOn_compl (v : Weight P) (θ U) (x : X ≤ N.lat) : N.share v (depthOn θ U) X + N.share v (depthOn θ Uᶜ) X = N.share v (fun _ => θ) X := by
  rw [share_depthOn x, share_depthOn x]; simp only [Space.share, ← add_div, Weight.lenShare_restrict_add]

theorem prob_add_prob_compl₂ (v : Weight P) [v.IsMean] (U) : v.prob U + v.prob Uᶜ = 1 := by simp [Weight.prob, ← v.map_add, indicator_self_add_compl_apply]

abbrev modulo (θ : ℝ) (R : K.Sub Unit) : K.Mod Unit := sub R ⊔ ball θ

theorem inf_modulo_le (θ : ℝ) (l : R ≤ A) (i : Indep B A) : sub A ⊓ modulo θ (R ⊔ B) ≤ sub (R ⊔ B) ⊔ twist θ (lat A) := by
  rw [modulo, Hom.map_sup, sup_assoc, inf_comm, sup_inf_assoc_of_le _ (sub.mono l), ← mul_lat, sup_mul_eq, sup_assoc, sub_mul_eq, ball_mul_eq]
  exact sup_le_sup_left (sup_le_sup_right (sub.mono inf_le_left) _) _

theorem len_modulo (l : R ≤ N.source) (x : X ≤ N.lat) (p : 0 ≤ θ := by positivity) : len X (modulo θ R) = len X (N.zero θ R) := by
  refine len_congr_right (le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left _ (sup_le_sup inf_le_right (by simp [twist_lat]))))
  rw [zero, inf_sup_assoc_of_le _ (twist_le _ p)]
  exact le_inf (inf_le_of_left_le x) ((inf_le_inf_right _ (x.trans inf_le_left)).trans (by simpa using inf_modulo_le θ l (B := ⊥) (by sites)))

structure Splits (N : Space K P) (v : Weight P) (U : Set P) (θ μ e : ℝ) (J : K.Mod Unit) : Prop extends Full N J where
  share : N.share v (depthOn θ U) J ≤ θ * e
  length : len N.lat J ≤ μ * N.rank * θ * (v.prob U + e)

variable [v.IsMean]

theorem exists_splits (n : N.Valid) (i : Full D I) (d : Disjoint D.sites N.sites) (b : N.toSample₂.BalancedAt v θ e μ) (r : (D * N).IsRel v R e μ)
    (hi : D.share v (depthOn θ U) I ≤ θ * e) (lo : θ * (v.prob Uᶜ - e) ≤ D.share v (fun _ => θ) I) (small : 9 * e ≤ τ ^ 2) (t1 : τ ≤ 1)
    (p : 0 < θ := by positivity) (m0 : 0 < μ := by positivity) (t0 : 0 < τ := by positivity) (e0 : 0 ≤ e := by positivity) : ∃ J, Splits N v U θ μ τ J := by
  have f := i.valid; have := n.rank_pos; have := f.rank_pos; have := n.lies; have := f.lies; have := n.kernel_on
  have k := depthOn_mem p U; have z := Full.zero r θ; have x := i.times n d; have y := x.sup z.toPart
  have h₁ := v.mul_lenHull_le_of_lenShare (Z := D.lat) (M := N.lat) (B := N.vanish (depthOn θ U)) (C := (D * N).vanish (depthOn θ U)) (y := D.rank) (ε := 0)
    n.countable (2 * μ / τ) (fun z => by
      simp only [Space.vanish, ValuedField.vanish, ← mul_eq_smul]
      rw [mul_sup_eq, mul_twist, mul_sub_eq, Space.lat_mul f n d]
      exact sup_le_sup_left (sub.mono (inf_le_of_right_le le_sup_right)) _)
    (fun J l o => by rw [← mul_eq_smul, n.lenShare_eq, r.valid.lenShare_eq, share_mul_left f n d v _ (by sites), mul_rank]; linarith)
    (b := fun z => Class.sup _ (by sites) (by sites))
  rw [← mul_eq_smul, ← Space.lat_mul f n d] at h₁
  have h₂ := v.lenHull_le (2 * μ / τ) ((D * N).vanish (depthOn θ U)) y.le y.within
  have h₃ := r.valid.share_sup_le v (depthOn θ U) _ _ y.le.within
  have h₄ := len_eq_of_le_left x.le _ z.within
  have h₅ := r.len_zero θ
  rw [r.valid.lenShare_eq] at h₂; rw [i.share_times n d] at h₃; rw [mul_rank] at h₂ h₅
  have m := v.isLenMinimiser (2 * μ / τ) N.lat (N.vanish (depthOn θ U))
  have o : Lies N.sites (v.lenMinimiser (2 * μ / τ) N.lat (N.vanish (depthOn θ U))) :=
    v.lies_lenMinimiser (B := N.vanish (depthOn θ U)) (2 * μ / τ) n.countable n.lies fun z => Class.sup _ (by sites) (by sites)
  generalize v.lenMinimiser (2 * μ / τ) N.lat _ = J at m o
  have h₆ := m.eq
  rw [n.lenShare_eq] at h₆
  have key : len N.lat J + 2 * μ / τ * (N.rank * N.share v (depthOn θ U) J) ≤ μ * N.rank * θ * (v.prob U + τ) := by
    have a : e / τ ≤ τ / 9 := (div_le_iff₀ t0).2 (by linarith)
    refine le_of_mul_le_mul_left ?_ f.rank_pos
    linear_combination D.rank * h₆ + h₁ + h₂ - h₄ + h₅ + le_len_mul f n d b (fun _ => ⟨p.le, le_rfl⟩) i.le i.within i.lies z.le z.within +
      μ * D.rank * N.rank * (lo + r.share_zero (fun _ => le_refl θ) + θ * (4 * a + 4 / 9 * (small + τ * t1) + t0 / 9 - prob_add_prob_compl₂ v U) +
        2 / τ * (h₃ + hi + r.share_zero fun z => (k z).2))
  have s := n.share_nonneg v (depthOn θ U) J m.le.within
  refine ⟨J, ⟨⟨n, m.le, o⟩, m.within⟩, le_of_mul_le_mul_left (a := 2 * μ / τ * N.rank) ?_ (by positivity), by linear_combination key + 2 * μ / τ * N.rank * s⟩
  linear_combination key + len_nonneg N.lat J + μ * N.rank * θ * (t1 + v.prob_le_one U - 2 * div_self t0.ne')

variable (r : N.IsRel v R e μ) (b : N.toSample₂.BalancedAt v θ e μ) (x : X ≤ N.lat) (j : Full N J)
include r b x j

theorem le_len_add_share (i : I ≤ X) (w : X ≲ I) (U) (p : 0 < θ := by positivity) (m0 : 0 ≤ μ := by positivity) :
    len (X ⊓ J) (N.zero θ R) ≤ len X I + μ * N.rank * (N.share v (depthOn θ U) I + N.share v (depthOn θ Uᶜ) J + 3 * (θ * e)) := by
  have n := r.valid; have := n.rank_pos; have := j.le
  have l : I ⊓ J ≤ N.lat := inf_le_of_right_le j.le
  linear_combination len_triangle (X ⊓ J) (I ⊓ J) (N.zero θ R) + len_inf_right X I J + len_zero_le r b l + μ * N.rank *
    (n.share_mono v (inf_le_left (a := I) (b := J)) (fun z => le_refl (depthOn θ U z)) +
      n.share_mono v (inf_le_right (a := I) (b := J)) (fun z => le_refl (depthOn θ Uᶜ z)) - share_depthOn_add_share_depthOn_compl v θ U l)

theorem len_add_len_le (j' : Full N J') (U) (p : 0 < θ := by positivity) (m0 : 0 ≤ μ := by positivity) : len (X ⊓ J) (N.zero θ R) + len (X ⊓ J') (N.zero θ R) ≤
    len X (N.zero θ R) + μ * N.rank * (N.share v (depthOn θ Uᶜ) J + N.share v (depthOn θ U) J' + 4 * (θ * e)) := by
  have n := r.valid; have := n.rank_pos; have := j.le
  have h := le_len_add_share r b x j' (I := X ⊓ (J ⊔ N.zero θ R)) inf_le_left (by within) Uᶜ
  rw [compl_compl, len_inf] at h
  linear_combination h - len_eq_of_le_right X (le_sup_right (a := J) (b := N.zero θ R)) +
    len_mono_left (inf_le_inf_left X (le_sup_left (a := J) (b := N.zero θ R))) (N.zero θ R) +
    μ * N.rank * (n.share_mono v (inf_le_right (a := X) (b := J ⊔ N.zero θ R)) (fun z => le_refl (depthOn θ Uᶜ z)) +
      n.share_sup_le v (depthOn θ Uᶜ) J (N.zero θ R) + r.share_zero fun z => (depthOn_mem p Uᶜ z).2)

end RankTwoForms.Lift.Near
