import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.DegreeUpperBound
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Monomials
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Defs
import Gln.GaussianModel.RankTwo.Leaf.Columns.NearlyConstantIncrement

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Congruence Rows Column Setting Filter Topology MeasureTheory Finset
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A E : G × Pt → K.Sub Unit}
  {M N : K.Mod Unit} {U : Set Lattices.Lat} {t : ℚ} {d n x B H δ ε : ℝ}

theorem Exponent.copy (e : Exponent T A U H ε M) (g) : Exponent T (fun z => perm g (A z)) U H ε (move g M) := by
  obtain ⟨l, e⟩ := e
  rw [← gap_move g, ← gap_move g M] at e
  exact ⟨by simpa, by simpa only [Hom.map_sup, move_ball] using e⟩

theorem HasSection.exponent [HasLim A] (s : HasSection (level T T.ρ) (sampledSystem₂ ⊤ A) (quadric T ⁻¹' U) H ε) (h : T.Rebased A x n) :
    ∃ M, rk (span M) ≤ x + ε * x ∧ Exponent T A U H (ε * x) M := by
  obtain ⟨g, e, e'⟩ := Samp.exists_perm ⊤ A
  simp only [HasSection, h.rank_eq, e, e', Lax.map_top, lat_top, top_inf_eq] at s
  obtain ⟨Y, l, r, s⟩ := s
  exact ⟨move g⁻¹ Y, by simpa [add_mul] using r, by simpa using Exponent.copy (T := T) (A := fun z => perm g (A z)) (U := U) ⟨l, s⟩ g⁻¹⟩

theorem HasSection.exists_mul [HasLim A] {X Y} (s : HasSection (level T T.ρ) X (quadric T ⁻¹' U) H ε) (p : Based T n X) (q : Based T d Y) (e : sampledSystem₂ ⊤ A = X * Y) :
    ∃ M, Exponent T A U H (ε * level T T.ρ (X * Y).rank) M := by
  obtain ⟨I, x, _, p, rfl⟩ := p
  obtain ⟨E, y, _, q, rfl⟩ := q
  obtain ⟨M, -, m, h⟩ := s.exponent p
  obtain ⟨g, S, -, o, l, o', -, f⟩ := exists_apart I E (fun _ : Unit => M) fun _ => M
  obtain ⟨k, rfl⟩ := exists_perm_of_eq (f.trans e.symm)
  have u U := (q.target T.ρ U).copy g
  refine ⟨_, Exponent.copy ⟨m, ?_⟩ k⟩
  rw [(u U).gap_sup o' o (lies_ball _ 0) (by sites [l ()]) (by within), (u _).gap_sup o' o (l ()) (lies_ball _ H), p.rank_mul, q.rank_eq]
  nlinarith [(u U).pos]

theorem HasSection.exists [HasLim A] (s : HasSection (level T T.ρ) (sampledSystem₂ ⊤ A) (quadric T ⁻¹' U) H ε) (h : T.Rebased A x n) (H₀ : 0 ≤ H) (ε₀ : 0 ≤ ε) :
    ∃ M, rk (span M) = x ∧ Exponent T A U H ((1 + H) * ε * x) M := by
  obtain ⟨Y, r, l, s⟩ := s.exponent h
  have x₀ := (h.target 0 U).pos
  obtain ⟨M, m, r, k⟩ := exists_rank_eq l r ⟨x₀.le, h.le_one⟩ (by positivity) H₀
  have m₀ := m.trans (sup_le l (ball_le_ball H₀))
  refine ⟨M, r, m₀, ?_⟩
  grw [gap_triangle _ A (ball 0) (Y ⊔ ball H) (M ⊔ ball H), gap_mono m (le_refl (ball H)), gap_sup_of_le le_rfl, gap_sup_of_le (le_sup_right (a := M)),
    gap_le_len (by simp) A Y (M ⊔ ball H), k]
  linarith

variable (T) in
structure Suits (U : Set Lattices.Lat) (d B H : ℝ) (t : ℚ) (δ : ℝ) : Prop where
  outer : T.Outer t δ
  pos : 0 < H
  eq : H * (1 - volume.real U) = d
  mixed : T.Mixed U (δ ^ 2 / H)
  bounds : 0 ≤ d ∧ d ≤ B ∧ 1 ≤ B * volume.real U ∧ 1 ≤ B * (1 - volume.real U)

namespace Suits
variable (s : Suits T U d B H t δ) (h : T.Rebased A x (d * volume.real U + δ ^ 2))
include s h

theorem rises (l : N ≤ M) (m : M ≤ ball 0) (n : ball H ≤ N) (a : gap (part T T.ρ U) A M N ≤ δ ^ 2 * x) (b : (d - δ ^ 2) * x ≤ gap (part T T.ρ Uᶜ) A M N) :
    (d * δ * volume.real U - 72 * B ^ 2 * δ ^ 2) * x ≤ gap (part T t U) A M (N ⊔ twist (d * δ) M) ∧
    gap (part T t U) A M N ≤ (d * δ * volume.real U + 50 * B ^ 2 * δ ^ 2) * x := by
  obtain ⟨C, Λ, β, c, -, u, eq⟩ := h.exists_up
  simp only [gap_part, ← eq _ M N (by within), ← eq _ M (N ⊔ twist (d * δ) M) (by within)] at a b ⊢
  have e : T.Extremal C (β.up M) (β.up N) U x B d H δ :=
    ⟨c, u _ (by within), β.up_mono l, by rw [← β.up_twist]; grw [m, ← n]; simp, s.pos, s.eq, s.mixed, s.bounds, a, b⟩
  refine ⟨by simpa [β.up_sup] using e.constant s.outer, ?_⟩
  have := c.tame_len t _ _ (β.up_within (show M ≲ N by within)); have := c.tame_rank
  have k := le_of_abs_le ((Weight.abs_le _ (Tame.bdd (by fun_prop))).trans (e.rises s.outer).1)
  have r := c.above_mul U fun _ => 1
  simp only [mul_one, Weight.const, T.mass_above s.mixed.measurable] at r
  rw [Weight.map_sub, Weight.const_mul, r] at k; linarith

theorem monomials {C : ℝ} (m : Exponent T A .univ H (δ ^ 2 * x / 2) M) (n : Exponent T A U H (δ ^ 2 * x / 2) N) (r : rk (span M) = x) (r' : rk (span N) = x)
    (d₀ : 0 < d) (C₁ : 1 ≤ C) (le : C * (d * δ) ≤ H) :
    Monomial (part T t U) A x (C * (d * δ)) 0 (200 * C * B ^ 2 * δ ^ 2) M ∧ Monomial (part T t U) A x (C * (d * δ)) (d * δ) (200 * C * B ^ 2 * δ ^ 2) N := by
  obtain ⟨⟨m₀, m⟩, n₀, n⟩ := And.intro m n
  have u := h.target t U; have δ₀ := s.outer.pos; have x₀ := u.pos
  have e₀ : 0 < d * δ := by positivity
  have e₁ := le_mul_of_one_le_left e₀.le C₁
  have n₁ := sup_le n₀ (ball_le_ball s.pos.le)
  have all := (h.target T.ρ Uᶜ).ball s.pos.le
  rw [mass_part _ _ s.mixed.measurable.compl, measureReal_compl s.mixed.measurable, probReal_univ, sub_zero, mul_left_comm, s.eq, gap_split _ A n₀ (ball H)] at all
  have p := gap_nonneg (part T T.ρ U) A (ball 0) (N ⊔ ball H); have q := gap_nonneg (part T T.ρ Uᶜ) A N (ball H)
  obtain ⟨a₁, a₂⟩ := s.rises h n₁ le_rfl le_sup_right (by linarith) (by linarith)
  have split w := gap_split w A (sup_le m₀ n₁) (N ⊔ ball H)
  simp only [sup_of_le_left (le_sup_right (a := M))] at split
  have b : _ ≤ gap (part T t U) A (M ⊔ (N ⊔ ball H)) (N ⊔ ball H) := (s.rises h (le_sup_right (a := M)) (sup_le m₀ n₁) le_sup_right
    (by linarith [split (part T T.ρ U), gap_nonneg (part T T.ρ U) A (ball 0) (M ⊔ (N ⊔ ball H))]) (by
      have : gap (part T T.ρ Uᶜ) A (ball 0) (M ⊔ (N ⊔ ball H)) ≤ gap (part T T.ρ .univ) A (ball 0) (M ⊔ ball H) :=
        (gap_mono le_rfl (sup_le_sup_left le_sup_right M)).trans (Weight.apply_le (by unfold part; gcongr; simp) (fun _ => len_nonneg _ _) (bdd_len ..))
      linarith [split (part T T.ρ Uᶜ), gap_nonneg (part T T.ρ .univᶜ) A M (ball H)])).1.trans (gap_mono le_rfl le_sup_left)
  have all := u.ball e₀.le
  have i : (ball H : K.Mod Unit) ⊔ ball (d * δ) = ball (d * δ) := sup_of_le_right (ball_le_ball (e₁.trans le))
  rw [mass_part _ _ s.mixed.measurable, gap_split _ A n₀ (ball (d * δ))] at all
  rw [twist_ball, add_zero, sup_assoc, i] at a₁
  have above : gap (part T t U) A N (ball (d * δ)) ≤ 72 * B ^ 2 * δ ^ 2 * x := by linarith
  have z : 0 ≤ B ^ 2 * δ ^ 2 * x := by positivity
  have c := mul_le_mul_of_nonneg_right C₁ z
  refine ⟨⟨m₀, r, by rw [gap_of_le m₀]; positivity, (gap_spans M e₀ e₁).trans ?_⟩, n₀, r', by linarith, ?_⟩
  · have : gap (part T t U) A (M ⊔ (N ⊔ ball H)) (M ⊔ ball (d * δ)) ≤ gap (part T t U) A N (ball (d * δ)) := by
      rw [sup_comm M, gap_sup_of_le le_sup_left, gap_sup_of_le (le_sup_of_le_right (sup_eq_right.1 i))]; exact gap_mono le_rfl le_sup_right
    have : gap (part T t U) A (ball 0) (M ⊔ ball (d * δ)) ≤ 200 * B ^ 2 * δ ^ 2 * x := by
      linarith [split (part T t U), gap_triangle (part T t U) A (ball 0) (M ⊔ (N ⊔ ball H)) (M ⊔ ball (d * δ))]
    grw [mul_div_cancel_right₀ _ e₀.ne', this]; linarith
  · have := gap_split (part T t U) A (ball_le_ball e₀.le) (N ⊔ ball H)
    rw [sup_comm (ball (d * δ)), sup_assoc, i] at this
    exact (gap_mono le_rfl (sup_le_sup_left (ball_le_ball le) N)).trans (by linarith)

end Suits
end RankTwoForms.Leaf.Near
