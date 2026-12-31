import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Span
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.Quotient

namespace Maass.Varieties.TwoHeights
open GaussianFoundations GaussianFoundations.Galois Filter Topology
open Growth (Small small_box exists_small_pad_hullIn_lt)
noncomputable section

section Term
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {P K K' T : Sys Ω} {W B Y : Ω.Sub Unit} {e e' Λ : ℝ}

theorem exists_valued [Complete Ω] (p : P.Over k F) (y : 0 < exc ⊤ Y) (l : 0 ≤ Λ) (B) : ∃ K e, 0 ≤ e ∧ K.size ≤ P.size ∧ Sys.Valued k e P K ⊤ B Y ∧
    P.size - K.size + Λ * e * P.rank = (P * sys ⊤ Y).hull k Λ * (P.rank * exc ⊤ Y) := by
  obtain ⟨S, s, b, o⟩ := Sys.exists_sites B Y
  obtain ⟨N, A, U, -, d, n, a, rfl⟩ := P.exists_off s
  simp only [Sys.rank_sys, Sys.size_sys, Sys.over_sys] at *
  have m := isMinimiser p.1 l (A ⊔ Y)
  generalize minimiser k Λ N (A ⊔ Y) = C at m
  refine ⟨sys C (A ⊔ B), exc C (A ⊔ Y) / exc N A, div_nonneg (by simp) p.2.2.le, by simpa using rk_mono m.le,
    ⟨N, A, C, S, ⟨Class.top _, b, o⟩, On.compl n d, On.compl a d, m.mem, le_inf m.le le_top, (div_mul_cancel₀ _ p.2.2.ne').ge, rfl, rfl⟩, ?_⟩
  rw [sys_mul n a (Class.top _) (On.compl o d.symm), Sys.hull_sys, excess_inf_sup_of_on_compl₂ n a (Class.top _) (On.compl o d.symm), mul_assoc,
    div_mul_cancel₀ _ p.2.2.ne', div_mul_cancel₀ _ (mul_pos p.2.2 y).ne', inf_top_eq, m.eq, excess_of_ge₂ m.le, Sys.size_sys]

theorem valued_all (p : P.Over k F) (B Y) : Sys.Valued k (exc ⊤ Y) P (P * sys ⊤ B) ⊤ B Y := by
  obtain ⟨S, s, b, o⟩ := Sys.exists_sites B Y
  obtain ⟨N, A, U, -, d, n, a, rfl⟩ := P.exists_off s
  exact ⟨N, A, N ⊓ ⊤, S, ⟨Class.top _, b, o⟩, On.compl n d, On.compl a d, by simpa using (Sys.over_sys.1 p).1, le_rfl,
    by rw [excess_inf_sup_of_on_compl₂ n a (Class.top _) (On.compl o d.symm), mul_comm], rfl, (sys_mul n a (Class.top _) (On.compl b d.symm)).symm⟩

end Term

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {Z Z' : ∀ n, (Ω n).Sub Unit} {P K : ∀ n, Sys (Ω n)} {c e ε σ u Λ : ℝ}

variable (𝓕) in
structure Part (Z Z' : ∀ n, (Ω n).Sub Unit) (P K : ∀ n, Sys (Ω n)) (σ e : ℝ) : Prop where
  left : 𝓕.Rational P
  right : 𝓕.Rational (quot Z)
  valued : ∀ᶠ n in 𝓕.𝒰, Sys.Valued (𝓕.const n) e (P n) (K n) ⊤ (Z n) (Z' n)
  share : Tendsto (fun n => (K n).rank / (P n).rank) 𝓕.𝒰 (𝓝 σ)

omit [∀ n, Complete (Ω n)] in
theorem exists_share (p : 𝓕.Rational P) (z : 𝓕.Rational (quot Z)) (v : ∀ᶠ n in 𝓕.𝒰, Sys.Valued (𝓕.const n) e (P n) (K n) ⊤ (Z n) (Z' n)) :
    ∃ σ, Part 𝓕 Z Z' P K σ e := ⟨_, p, z, v, 𝓕.tendsto_lim (a := 0) (b := 1) <| v.mono fun n v => by
  refine ⟨div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _), div_le_one_of_le₀ ?_ (Sys.rank_nonneg _)⟩
  obtain ⟨C, N, A, -, l, a, b⟩ := v.isSub
  have := excess_mono₃ l (le_refl A)
  rw [← Sys.rank_sys, ← Sys.rank_sys, a, b, Sys.rank_mul] at this
  exact this.trans (mul_le_of_le_one_right (Sys.rank_nonneg _) ((Sys.rank_le_size _).trans (Sys.size_le_one _)))⟩

omit [∀ n, Complete (Ω n)] in
theorem Part.nonneg (f : Part 𝓕 Z Z' P K σ e) : 0 ≤ σ := ge_of_tendsto' f.share fun _ => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)

omit [∀ n, Complete (Ω n)] in
theorem Part.rational (f : Part 𝓕 Z Z' P K σ e) (s : 0 < σ) : 𝓕.Rational K := ((f.left.mul f.right).of_share (half_pos s) <| by
  filter_upwards [f.valued, f.share.eventually_const_le (half_lt_self s), f.left.over] with n v l o
  refine ⟨v.isSub, le_trans ?_ ((le_div_iff₀ o.pos).1 l)⟩
  rw [Pi.mul_apply, Sys.rank_mul]
  gcongr
  exact mul_le_of_le_one_right o.pos.le ((Sys.rank_le_size _).trans (Sys.size_le_one _))).1

theorem exists_part (p : 𝓕.Rational P) (z : 𝓕.Subsheaf Z) (z' : 𝓕.Subsheaf Z') (w : 0 < 𝓕.corank Z) (l : 0 < Λ) (u0 : 0 ≤ u) (ε0 : 0 < ε)
    (h : 𝓕.corank Z' * 𝓕.hull (P * quot Z') Λ < c) :
    ∃ T K σ, Small 𝓕 ε T ∧ Part 𝓕 Z Z' (T * P) K σ (c / Λ) ∧ 𝓕.corank Z * 𝓕.hull (P * quot Z) u ≤ σ * 𝓕.hull K u + c := by
  have q := z.rational w
  have t (Y) : Tendsto (fun n => exc ⊤ (Y n)) 𝓕.𝒰 (𝓝 (𝓕.corank Y)) := by simpa only [Sheaf.excess_top_eq_one_sub_rank] using tendsto_corank Y
  obtain w' | w' := (corank_nonneg (𝓕 := 𝓕) Z').eq_or_lt
  · rw [← w', zero_mul] at h
    refine ⟨1, P * quot Z, 𝓕.corank Z, small_box .one fun _ => ε0.le, ?_, by linarith⟩
    rw [one_mul]
    refine ⟨p, q, ?_, (t Z).congr' (Eventually.mono p.over fun n o => by simp [o.pos.ne'])⟩
    filter_upwards [p.over, (t Z').eventually_le_const (w' ▸ div_pos h l)] with n o using (valued_all o _ _).mono
  have q' := (z'.rational w').over
  obtain ⟨T, small, lt⟩ := exists_small_pad_hullIn_lt (p.over.mul q') l.le ((lt_div_iff₀' w').2 h) ε0
  have o := T.over.mul p.over
  obtain ⟨K, k⟩ : ∃ K : ∀ n, Sys (Ω n), ∀ᶠ n in 𝓕.𝒰, Sys.Valued (𝓕.const n) (c / Λ) ((T.sys * P) n) (K n) ⊤ (Z n) (Z' n) ∧
      ((T.sys * P) n).size - (K n).size ≤ c / 𝓕.corank Z * exc ⊤ (Z n) * T.κ n * ((T.sys * P) n).rank := by
    have a := (tendsto_hullIn (T.over.mul (p.over.mul q')) T.κ_pos l.le).mul (t Z')
    rw [lt_div_iff₀ w'] at lt
    refine (skolem (P := fun n K => Sys.Valued _ _ _ K ⊤ (Z n) (Z' n) ∧ _ - K.size ≤ _)).1 ?_
    filter_upwards [o, q', a.eventually_lt_const lt, a.eventually_lt ((t Z).const_mul (c / 𝓕.corank Z)) (by rwa [div_mul_cancel₀ _ w.ne'])] with n o q' a b
    have κ := T.κ_pos n
    have r := o.pos
    obtain ⟨K, e, e0, le, v, eq⟩ := exists_valued o (Sys.over_sys.1 q').2.2 (mul_pos l κ).le (Z n)
    rw [div_mul_eq_mul_div, div_lt_iff₀ κ] at a b
    simp only [Pi.mul_apply, ← mul_assoc (T.sys n), quot] at a b eq le r v ⊢
    refine ⟨K, v.mono ((le_div_iff₀ l).2 (le_of_mul_le_mul_left ?_ (mul_pos κ r))), ?_⟩
    · linarith [mul_lt_mul_of_pos_left a r]
    · linarith [mul_lt_mul_of_pos_left b r, show 0 ≤ Λ * T.κ n * e * (T.sys n * P n).rank by positivity]
  obtain ⟨σ, f⟩ := exists_share (T.rational.mul p) q (k.mono fun _ => And.left)
  refine ⟨T.sys, K, σ, small, f, ?_⟩
  have := T.isPad.hull_le_sub (K := K) (c := c / 𝓕.corank Z) (p.over.mul q.over) u0 (k.mono fun n k => ?_)
    ((f.share.div (t Z) w.ne').congr (by simp [div_div, mul_assoc]))
  · rwa [div_mul_eq_mul_div, ← add_div, le_div_iff₀' w] at this
  simp only [Pi.mul_apply, ← mul_assoc (T.sys n)] at k ⊢
  refine ⟨k.1.isSub, ?_⟩
  rw [Sys.size_mul, Sys.rank_mul, Sys.rank_sys, show (quot Z n).size = 1 by simp]
  linarith [k.2]

theorem Part.trim (f : Part 𝓕 Z Z' P K σ e) (l : 0 ≤ Λ) (u0 : 0 ≤ u) (ε0 : 0 < ε) : ∃ T X s, Small 𝓕 ε T ∧ Part 𝓕 Z Z' (T * P) X s e ∧
    s * (Λ - 𝓕.hull X Λ) ≤ ε ∧ σ * (𝓕.hull K u - 𝓕.hull K Λ) ≤ s * (𝓕.hull X u - Λ) + ε := by
  obtain rfl | s0 := f.nonneg.eq_or_lt
  · exact ⟨1, K, 0, small_box .one fun _ => ε0.le, by simpa, by simp [ε0.le]⟩
  have k := (f.rational s0).over
  obtain ⟨T, small, lt⟩ := exists_small_pad_hullIn_lt k l (lt_add_of_pos_right _ (div_pos ε0 s0)) ε0
  obtain ⟨X, s, m⟩ := T.exists_minimises .univ k l
  have g : Part 𝓕 Z Z' (T.sys * P) X (σ * s) e := by
    refine ⟨T.rational.mul f.left, f.right, ?_, (f.share.mul m.share).congr' ?_⟩
    · filter_upwards [f.valued, m.isSub, T.over] with n a b c using (a.mul c.source).sub b
    · filter_upwards [k] with n k
      have := k.pos
      simp only [Pi.mul_apply, Sys.rank_mul]; field_simp
  have univ {u} (l : 0 ≤ u) : s * 𝓕.hullOver .univ X u = s * 𝓕.hull X u := by
    obtain z | p := g.nonneg.eq_or_lt
    · simp [(mul_eq_zero.1 z.symm).resolve_left s0.ne']
    rw [hullOver_univ (g.rational p).over l]
  have a := m.deficit_le k l
  have b := m.hullOver_le k l u0
  rw [mul_sub, univ l, hullOver_univ k l, Pad.unit_univ] at a
  rw [univ u0, hullOver_univ k u0, Pad.unit_univ] at b
  have c := mul_div_cancel₀ ε s0.ne'
  exact ⟨_, X, _, small, g, by linear_combination σ * (a + lt.le) + c, by linear_combination σ * (b + lt.le) + c⟩

end
end Maass.Varieties.TwoHeights
