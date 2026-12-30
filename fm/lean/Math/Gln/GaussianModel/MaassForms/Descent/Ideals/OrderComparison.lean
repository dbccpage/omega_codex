import Gln.GaussianModel.Foundations.Places.Values
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Convergence

namespace Maass.Descent.Ideals
open GaussianFoundations Lin.Sub Sheaf Places MeasureTheory Filter Topology Set

variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {ι κ : Type} [Finite ι] [Finite κ] {X : Ω.Sub ι} {Y : Ω.Sub κ} {J r : Ω.Place → ℝ}
  {F I : Ω.Sheaf Unit}

noncomputable def fibreProd (X : Ω.Sub ι) (f : Mat ι Unit) (Y : Ω.Sub κ) (h : Mat κ Unit) : Ω.Sub (κ ⊕ ι) := Y.prod X ⊓ ker (f.comp .snd - h.comp .fst)

theorem ae_fibre_rank (f : Mat ι Unit) (h : Mat κ Unit) (b : Bdl X) (b' : Bdl Y) (i : Indep X Y) : ∀ᵐ p : Ω.Place, ∀ a,
    rk Y - rk ((val p (fibreProd X f Y h)).map .fst) - (tail ((sheaf X).map f) p a - tail ((sheaf Y).map h) p a) ∈ Icc 0 1 := by
  have e : (sheaf (fibreProd X f Y h)).map .fst = sheaf Y ⊓ ((sheaf X).map f).comap h := by
    rw [fibreProd, sheaf_inf (by in_class) (by in_class), sheaf_prod b' b, sheaf_ker]
    ext x; simp only [Lin.Sub.mem_map, mem_inf, Lin.Sub.mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
    exact ⟨fun ⟨z, k, e⟩ => e ▸ ⟨k.1.1, _, k.1.2, k.2⟩, fun ⟨k, z, k', e⟩ => ⟨Sum.elim x z, by simp [*]⟩⟩
  have s := apart_sheaf i
  filter_upwards [tail_inf_comap h (I := (sheaf X).map f) b' (by apart), ae_tail_zero ((sheaf (fibreProd X f Y h)).map .fst)] with p t z a
  rw [share_map p _ (by unfold fibreProd; in_class), e, t] at z
  generalize (sheaf X).map f = F, (sheaf Y).map h = I at z ⊢
  let μ := (law I p).prod (law F p)
  have tI : tail I p a = μ.real (Ioi (.ofReal a) ×ˢ univ) := by simp [μ, tail]
  have tF : tail F p a = μ.real (univ ×ˢ Ioi (.ofReal a)) := by simp [μ, tail]
  have key {A B C} (l : A ⊆ B ∪ C) : μ.real A ≤ μ.real B + μ.real C := (measureReal_mono l).trans (measureReal_union_le ..)
  have h₁ := @key (univ ×ˢ Ioi (.ofReal a)) (Ioi (.ofReal a) ×ˢ univ) {e | e.1 < e.2} fun e => by simp; grind
  have h₂ := @key {e | e.1 < e.2} (Ioi (.ofReal a) ×ˢ univ)ᶜ (univ ×ˢ Ioi (.ofReal a)) fun e => by simp; grind
  rw [probReal_compl_eq_one_sub (measurableSet_Ioi.prod .univ)] at h₂
  constructor <;> linarith

theorem integral_fibre_rank_le (i : Integrable J) (n : 0 ≤ᵐ[volume] J) (h : ∀ᵐ p, r p - (tail F p (J p) - tail I p (J p)) ≤ 1) :
    ∫ p, J p * max (r p - sheafCorank F) 0 ≤ lenMod (J + J) I + height F := by
  refine (integral_mono_of_nonneg (n.mono fun p n => mul_nonneg n (le_max_right ..)) ((integrable_lenTo I (i.add i)).add (integrable_locLen F)) ?_).trans ?_
  · filter_upwards [n, h, ae_mul_tail_le F] with p (n : 0 ≤ J p) h m
    have := le_lenTo_sub I p n (le_add_of_nonneg_right n)
    simp only [Nat.card_unique, Nat.cast_one] at this
    simp only [Pi.add_apply, mul_max_of_nonneg _ _ n]
    exact max_le (by nlinarith [m _ n, lenTo_nonneg I p (J p)]) (by simp [add_nonneg])
  · rw [integral_add' (integrable_lenTo I (i.add i)) (integrable_locLen F), integral_locLen, lenMod]; linarith [hiddenDegree_nonneg F]

theorem lintegral_tail_le (i : Integrable J) {a : ℝ} (q : 0 < a) {s : Set Ω.Place} (z : ∀ᵐ p ∂volume.restrict s, J p = 0) :
    ∫⁻ p in s, .ofReal (tail I p a - sheafCorank I) ≤ .ofReal (waste J I / a) := by
  have j := (integrable_lenTo I i).fun_add (integrable_locLen I)
  calc
    _ ≤ ∫⁻ p in s, .ofReal ((lenTo I p (J p) + locLen I p - rk (sat I) * J p) / a) := lintegral_mono_ae <| by
      filter_upwards [z, ae_restrict_of_ae (ae_mul_tail_le I)] with p z m
      exact ENNReal.ofReal_le_ofReal (by simpa [z, le_div_iff₀' q] using m a q.le)
    _ ≤ _ := setLIntegral_le_lintegral ..
    _ = _ := (ofReal_integral_eq_lintegral_ofReal ((j.sub (i.const_mul _)).div_const a)
      ((ae_rk_mul_le I).mono fun p h => div_nonneg (sub_nonneg.2 (h _)) q.le)).symm
    _ ≤ _ := by
      rw [integral_div, integral_sub' j (i.const_mul _), integral_add (integrable_lenTo I i) (integrable_locLen I), integral_locLen, integral_const_mul]
      gcongr; rw [waste, lenMod]; linarith [hiddenDegree_nonneg I]

theorem measure_tail_lt_top {t a : ℝ} (l : sheafCorank F < t) (q : 0 < a) : volume {p | t < tail F p a} < ⊤ :=
  (measure_mono_ae ((ae_mul_tail_le F).mono fun p m (h : t < _) => show a * (t - sheafCorank F) ≤ locLen F p by nlinarith [m a q.le])).trans_lt
    ((integrable_locLen F).measure_ge_lt_top (mul_pos q (sub_pos.2 l)))

theorem exists_multiple {J' : Ω.Place → ℝ} (i : Integrable J) (n : 0 ≤ᵐ[volume] J) (i' : Integrable J') (n' : 0 ≤ᵐ[volume] J')
    (s : ∀ᵐ p, J p = 0 ∨ 0 < J' p) {ε : ℝ} (q : 0 < ε) : ∃ N : ℕ, ∫ p, max (J p - N * J' p) 0 ≤ ε := by
  refine ((tendsto_integral_of_dominated_convergence (f := 0) J (fun N : ℕ => (i.sub (i'.const_mul N)).pos_part.1) i (fun N => ?_) ?_).eventually_le_const
    (by simpa)).exists
  · filter_upwards [n, n'] with p a b
    rw [Real.norm_of_nonneg (le_max_right ..)]; exact max_le (sub_le_self _ (mul_nonneg N.cast_nonneg b)) a
  · filter_upwards [s, n'] with p s b
    refine tendsto_nhds_of_eventually_eq (Eventually.mono (p := fun N : ℕ => J p ≤ N * J' p) ?_ fun N l => max_eq_right (sub_nonpos.2 l))
    obtain z | o := s
    exacts [.of_forall fun N => z ▸ mul_nonneg N.cast_nonneg b, (tendsto_natCast_atTop_atTop.atTop_mul_const o).eventually_ge_atTop _]

end Maass.Descent.Ideals
