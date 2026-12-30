import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SubmodularFunction

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g : Point} {W : Stage F}
  {I J A A' Y Z : W.Part} {B γ γ' : ℝ} {u : W.Endo e} {𝒟 : Family W} {T : Point → W.Part → ℝ}

namespace Family

open Stage

local notation "𝐞" => Dir.by Dir.one 1

theorem NoLowSlopeAbove.mono (h : 𝒟.NoLowSlopeAbove g I γ) (l : γ ≤ γ') : 𝒟.NoLowSlopeAbove g I γ' := fun _ a b => by linarith [h a b]

theorem firm_top_zero : 𝒟.NoLowSlopeAbove g ⊤ 0 := fun _ _ l => by simp [top_unique l]

theorem Slopes.noLowSlopeAbove_bot (h : 𝒟.Slopes F.first) : 𝒟.NoLowSlopeAbove g 𝒟.bot 0 := fun J a _ => by rw [span_bot]; linarith [(h a).1, excess_nonneg₃ g J 𝒟.bot]

def _root_.FormsAsCovers.Summit.Products.Lat.Stage.skew (g : Point) (A Y Z A' : W.Part) : ℝ := exc g (Y ⊓ Z) A + exc g A' (Y ⊔ Z)

theorem NoLowSlopeAbove.compl (h : 𝒟.NoLowSlopeAbove g A γ) (k : 𝒟.NoLowSlopeAbove g A' γ') (z : 𝒟.Def g Z) (b : 𝒟.Def g A') (l : A ≤ Y ⊓ Z) (m : Y ⊔ Z ≤ A') :
    𝒟.NoLowSlopeAbove g Y (γ + γ' + skew g A Y Z A' + 4 * (d + 1) * skew (g + 𝐞) (𝒟.span 𝐞 A) (𝒟.span 𝐞 Y) (𝒟.span 𝐞 Z) (𝒟.span 𝐞 A')) := fun J j y => by
  have ⟨l₁, l₂⟩ := le_inf_iff.1 l
  have ⟨m₁, m₂⟩ := sup_le_iff.1 m
  have n := le_inf (l₁.trans y) l₂
  have s := 𝒟.span_mono 𝐞
  have first : exc g J Y ≤ exc g (J ⊓ Z) A + exc g (J ⊔ A') A' + skew g A Y Z A' := by
    rw [skew, excess_eq_size_sub_size_of_le y, excess_eq_size_sub_size_of_le n, excess_eq_size_sub_size_of_le (le_sup_right (a := J)), excess_eq_size_sub_size_of_le l, excess_eq_size_sub_size_of_le m]
    linarith [size_mod g J Z, size_mod g Y Z, size_mono g (sup_le_sup_left m₂ J), size_mono g l]
  have last : exc (g + 𝐞) (𝒟.span 𝐞 (J ⊓ Z)) (𝒟.span 𝐞 A) + exc (g + 𝐞) (𝒟.span 𝐞 (J ⊔ A')) (𝒟.span 𝐞 A') ≤
      exc (g + 𝐞) (𝒟.span 𝐞 J) (𝒟.span 𝐞 Y) + skew (g + 𝐞) (𝒟.span 𝐞 A) (𝒟.span 𝐞 Y) (𝒟.span 𝐞 Z) (𝒟.span 𝐞 A') := by
    rw [skew, excess_eq_size_sub_size_of_le (s y), excess_eq_size_sub_size_of_le (s n), excess_eq_size_sub_size_of_le (s (le_sup_right (a := J))), excess_eq_size_sub_size_of_le (le_inf (s l₁) (s l₂)), span_sup]
    linarith [size_mod (g + 𝐞) (𝒟.span 𝐞 J) (𝒟.span 𝐞 A'), size_mod (g + 𝐞) (𝒟.span 𝐞 Y) (𝒟.span 𝐞 (J ⊓ Z)), excess_nonneg₃ (g + 𝐞) (𝒟.span 𝐞 A') (𝒟.span 𝐞 Y ⊔ 𝒟.span 𝐞 Z),
      size_mono (g + 𝐞) (inf_le_inf_left (𝒟.span 𝐞 Y) (s (inf_le_right (a := J) (b := Z)))),
      size_mono (g + 𝐞) (sup_le (le_inf (s y) (s m₁)) (le_inf (s (inf_le_left (a := J) (b := Z))) (s (inf_le_right.trans m₂))))]
  linarith [h (j.inf z) n, k (j.sup b) le_sup_right, mul_le_mul_of_nonneg_left last (a := (4 * (d + 1) : ℝ)) (by positivity)]

theorem defect_one (g t) (A Y Z A' : W.Part) : 𝒟.defect (Scalar.one W).endo g t A Y Z A' = skew (g + t) (𝒟.span t A) (𝒟.span t Y) (𝒟.span t Z) (𝒟.span t A') := by
  have a I : (Scalar.one W).endo.map I = I := (Scalar.map_le ..).antisymm fun N m => ⟨N, m, (Scalar.push_one N).ge⟩
  have b I : (Scalar.one W).endo.comap I = I := eq_of_forall_le_iff fun _ => by rw [← Endo.gc, a]
  simp only [defect, a, b, add_zero, skew]

namespace IsTest

variable (τ : 𝒟.IsTest T B)
include τ

theorem abs_value_sub_le_defect (z : e .slow = 0) (op : 𝒟.Op u) (a : 𝒟.Def g A) (y : 𝒟.Def g Y) (x : 𝒟.Def (g + e) Z) (b : 𝒟.Def (g + e) A') (l : A ≤ Y) (m : Z ≤ A')
    (p : u.map A ≤ Z) (q : u.map Y ≤ A') : |𝒟.saturatedValue T B (g + e) A' - 𝒟.saturatedValue T B (g + e) Z - (𝒟.saturatedValue T B g Y - 𝒟.saturatedValue T B g A)| ≤
      B * (𝒟.lack g A + 𝒟.lack g Y + 𝒟.lack (g + e) Z + 𝒟.lack (g + e) A' + 2 * 𝒟.defect u g 0 A Y Z A' + (8 * d + 10) * 𝒟.defect u g 𝐞 A Y Z A') := by
  have key t (h : t .slow = 0) : |_| ≤ 𝒟.defect u g t A Y Z A' := y.index_span τ.fine x op h l m p q ▸
    (abs_sub ..).trans_eq (congrArg₂ _ (abs_of_nonneg (excess_nonneg₃ ..)) (abs_of_nonneg (excess_nonneg₃ ..)))
  have i₀ := key 0 rfl
  simp only [add_zero, a.span_zero τ.fine, y.span_zero τ.fine, x.span_zero τ.fine, b.span_zero τ.fine, abs_le] at i₀
  have i₁ := abs_le.1 (key 𝐞 (by simp))
  have main := abs_le.1 (τ.le z op a y x b l m p q)
  have c : 0 ≤ (8 * d + 9) * B := mul_nonneg (by positivity) τ.pos.le
  rw [a.saturatedValue_sub τ.fine l, x.saturatedValue_sub τ.fine m]
  exact abs_le.2 ⟨by linarith [main.1, mul_le_mul_of_nonneg_left i₀.1 τ.pos.le, mul_le_mul_of_nonneg_left i₁.2 c],
    by linarith [main.2, mul_le_mul_of_nonneg_left i₀.2 τ.pos.le, mul_le_mul_of_nonneg_left i₁.1 c]⟩

theorem hull_compl (a : 𝒟.Def g A) (y : 𝒟.Def g Y) (z : 𝒟.Def g Z) (b : 𝒟.Def g A') (h : 𝒟.NoLowSlopeAbove g A γ) (k : 𝒟.NoLowSlopeAbove g A' γ') (l : A ≤ Y ⊓ Z) (m : Y ⊔ Z ≤ A') :
    𝒟.hull T B g Y + 𝒟.hull T B g Z ≤ 𝒟.hull T B g A + 𝒟.hull T B g A' +
      B * (14 * (γ + γ') + 10 * skew g A Y Z A' + (40 * d + 42) * skew (g + 𝐞) (𝒟.span 𝐞 A) (𝒟.span 𝐞 Y) (𝒟.span 𝐞 Z) (𝒟.span 𝐞 A')) := by
  have ⟨l₁, l₂⟩ := le_inf_iff.1 l
  have ⟨m₁, m₂⟩ := sup_le_iff.1 m
  have main := (abs_le.1 (τ.abs_value_sub_le_defect rfl (τ.fine.scalar (.one W)) a y ((add_zero g).symm ▸ z) ((add_zero g).symm ▸ b) l₁ m₂ ((Scalar.map_le _ A).trans l₂)
    ((Scalar.map_le _ Y).trans m₁))).1
  simp only [defect_one, add_zero, a.span_zero τ.fine, y.span_zero τ.fine, z.span_zero τ.fine, b.span_zero τ.fine] at main
  have s g (A Y Z A' : W.Part) : skew g A Z Y A' = skew g A Y Z A' := by simp only [skew, inf_comm, sup_comm]
  have p := (h.compl k z b l m).lack_le τ.fine y
  have q := (h.compl k y b (le_inf l₂ l₁) (sup_le m₂ m₁)).lack_le τ.fine z
  rw [s g, s (g + _)] at q
  have c := τ.pos.le
  linarith [τ.hull_le y le_rfl, τ.hull_le z le_rfl, (abs_le.1 (τ.abs_hull_sub_saturatedValue_le a h)).1, (abs_le.1 (τ.abs_hull_sub_saturatedValue_le b k)).1, mul_le_mul_of_nonneg_left p c, mul_le_mul_of_nonneg_left q c,
    mul_le_mul_of_nonneg_left (h.lack_le τ.fine a) c, mul_le_mul_of_nonneg_left (k.lack_le τ.fine b) c]

end IsTest

end Family

end FormsAsCovers.Summit.Products.Lat
