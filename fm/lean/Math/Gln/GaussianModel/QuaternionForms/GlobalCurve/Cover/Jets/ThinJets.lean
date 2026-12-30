import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Jets.JetRank

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub Filter Topology Model
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X : Λ.Sub ι}
  {k w : ℕ} {M : Model N}

namespace Jets

theorem excess_map₆ (f : Mat ι κ) (X : Λ.Sub ι) (Y) : exc (X.map f) Y = exc X (Y.comap f) := by
  have := rk_exact f (X ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

theorem comap_sup {K : Λ.Sub κ} (i : Indep K X) (f : Mat μ κ) : (K.left ι ⊔ X.right κ).comap (f.left ι) = (K.comap f).left ι ⊔ X.right μ := by
  refine (eq_of_le_of_rk_le (sup_le (by grw [left_comap, ← le_sup_left]) (by grw [← le_sup_right, ← right_le_comap])) ?_).symm
  rw [rk_comap, exc, ← left_top, ← left_map, ← sup_assoc, ← left_sup, rk_left_sup_right i, rk_left_sup_right (by indep), rk_left_sup_right (by indep),
    rk_comap, exc, Nat.card_prod]
  push_cast; linarith

theorem exc_map_widen_eq (o : M.Off X) (l : k ≤ w) (S : Λ.Sub (Fin k × ι)) (P) :
    exc (S.map ((Mat.widen l).left ι)) ((M.K w P).left ι ⊔ X.right _) = exc S ((M.K k P).left ι ⊔ X.right _) := by
  rw [excess_map₆, comap_sup (On.indep_compl (M.on_K ..) o), M.comap_K]

theorem exists_sections (x : M.tame X) (o : M.Off X) : ∃ h, ∀ k, ∃ S : Λ.Sub (Fin k × ι), Neutral S ∧ M.Values S X ∧ k * rk X - h ≤ rk S := by
  obtain ⟨κ, _, Y, f, g, y, rfl⟩ := Tame.exists_on x (Set.countable_range _) o
  refine ⟨ht Y, fun k => ?_⟩
  obtain ⟨n, v, r⟩ := g.sections y k
  have b := g.bdl
  refine ⟨_, Class.map _ n, v.map f, ?_⟩
  have z : M.Values (M.Γ k Y ⊓ ker (f.right _)) (Y ⊓ ker f) :=
    (v.mono inf_le_left le_rfl).inf (.of_le (by simp [right_comap])) y (by in_class)
  have := (z.rk_le (by in_class) (by in_class) (by in_class)).trans (h0_bot_le (by in_class) k.cast_nonneg)
  have l := le_h0 (isSubbundlePair_bot b) b bot_le le_rfl k
  rw [ht_bot, rk_bot, ← rk_exact f Y] at l
  linarith [rk_exact (f.right _) (M.Γ k Y)]

theorem tendsto_share (r h m : ℝ) : Tendsto (fun k : ℕ => (k * r - h) / (k + m)) atTop (𝓝 r) := by
  simpa [neg_add_eq_sub, mul_comm, add_comm m] using tendsto_add_mul_div_add_mul_atTop_nhds (-h) m r one_ne_zero

theorem excess_inf_le₄ [Large Λ] (x : M.tame X) (o : M.Off X) {f : Mat ι κ} (i : X ⊓ ker f = ⊥) (P : Profile Z) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k in atTop, ∀ S : Λ.Sub (Fin k × ι), Neutral S → M.Values S X → exc (S ⊓ ((M.K k P).left κ).comap (f.right _)) ((M.K k P).left ι) ≤ ε := by
  obtain ⟨h, s⟩ := exists_sections x o
  have := P.mass_nonneg
  filter_upwards [((tendsto_share (rk X) h P.mass).mul_const P.mass).eventually_const_le (sub_lt_self _ p), eventually_gt_atTop 0] with k l p S n v
  obtain ⟨T, m, u, r⟩ := s k
  grw [le_sup_left (a := S) (b := T)]; grw [le_sup_right (a := S) (b := T)] at r
  replace m := Neutral.sup n m; replace u := v.sup u
  generalize S ⊔ T = T at m u r
  have z := ((u.mono inf_le_left le_rfl).inf (S := T ⊓ ker (f.right _)) (Y := ker f) (.of_le (by simp [right_comap])) o (by in_class)).rk_le (by in_class)
  simp only [i, Class.bot, h0_self, forall_const] at z
  have a := excess_le_rank_mul_mass u m (Tame.isBundle_of_tame x) o P
  have b : (k * rk X - h) / (k + P.mass) * P.mass ≤ exc T (((M.K k P).left κ).comap (f.right _)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity), ← excess_map₆]
    grw [← rank_mul_mass_le_excess M (Class.map _ m)]; gcongr; linarith [rk_exact (f.right _) T]
  rw [excess_eq_rank_sub_rank_inf₂] at a b ⊢
  rw [inf_assoc, inf_of_le_right (left_le_comap (M.K k P) f)]; linarith

end Jets
open Jets

variable (M) in
theorem Model.thin_values [Large Λ] (x : M.tame X) (o : M.Off X) {ε : ℝ} (h : 0 < ε) : ∀ᶠ β : Profile Z in Profile.thin 1, ∀ k (S : Λ.Sub (Fin k × ι)),
    Neutral S → M.Values S X → exc S ((M.K k β).left ι ⊔ X.right (Fin k)) ≤ ε * β.mass := by
  obtain ⟨c, s⟩ := exists_sections x o
  obtain ⟨j, l⟩ := ((tendsto_share (rk X) c 1).eventually_const_le (sub_lt_self _ (half_pos h))).exists
  obtain ⟨T, m, u, r⟩ := s j
  filter_upwards [u _ (half_pos h), (tendsto_nhds_of_tendsto_nhdsWithin (Profile.tendsto_mass_thin (1 : Z))).eventually_le_const one_pos]
    with β t small k S n v
  have := β.mass_nonneg; have := exc_nonneg T ((M.K j β).left ι)
  have b : (rk X - ε / 2) * β.mass ≤ exc T ((M.K j β).left ι) := by
    grw [l, r, div_mul_eq_mul_div, rank_mul_mass_le_excess M m, small, mul_div_cancel_left₀ _ (by positivity)]
  have a := excess_le_rank_mul_mass (((Values.widen_iff (le_max_left k j) o).2 v).sup ((Values.widen_iff (le_max_right k j) o).2 u)) (by in_class) (Tame.isBundle_of_tame x) o β
  have e := exc_map_widen_eq (M := M) (X := ⊥) (by simp) (le_max_right k j) T β
  simp only [right_bot, sup_bot_eq] at e
  rw [← exc_map_widen_eq o (le_max_right k j)] at t; rw [← e] at b; rw [← exc_map_widen_eq o (le_max_left k j)]
  generalize S.map ((Mat.widen (le_max_left k j)).left ι) = S, T.map ((Mat.widen (le_max_right k j)).left ι) = T,
    (M.K (max k j) β).left ι = K at a b t ⊢
  grw [excess_triangle₄ S (T ⊔ K), excess_sup_le₂, t, (excess_eq_zero₂ (a := K)).2 le_sup_left]
  simp only [exc, sup_assoc] at a b ⊢; linarith

end QuaternionForms.Global.Export
