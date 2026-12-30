import Gln.GaussianModel.Foundations.Galois.GeneralPosition.Main
import Gln.GaussianModel.Foundations.Classes.Main

namespace GaussianFoundations.Galois.SubField
open Lin.Sub Filter Topology
variable {L : Lin} [Tensor L] [Complete L] {ι : Type} [Finite ι] {k : SubField L} (p : k.HasPackings) (s : k.Swaps ⊤) {X Γ : L.Sub ι} {ε : ℝ}
include p s

theorem exists_isCompl_of_swaps (X : L.Sub ι) : ∃ C, k C ∧ IsCompl X C := by
  let φ C := rk (X ⊓ C) + exc ⊤ (X ⊔ C)
  have step (n : ℕ) (C : {C : L.Sub ι // k C}) : ∃ C' : {C : L.Sub ι // k C}, φ C'.1 ≤ 2⁻¹ ^ n ∧ dist C.1 C'.1 ≤ φ C.1 + 2⁻¹ ^ n := by
    obtain ⟨C, c⟩ := C
    obtain ⟨D, d, d₁, d₂⟩ := complement (X := X ⊓ C) (ε := 2⁻¹ ^ n / 8) le_top p s trivial (by positivity)
    obtain ⟨E, e, e₁, e₂⟩ := complement (X := X ⊔ C ⊓ D) (ε := 2⁻¹ ^ n / 8) le_top p s trivial (by positivity)
    have t := dist_triangle_left C (C ⊓ D ⊔ E) (C ⊓ D)
    rw [dist_of_le inf_le_left, dist_of_le le_sup_left] at t
    have := rk_sup_add_inf (X ⊓ C) D; have := rk_sup_add_inf (X ⊔ C ⊓ D) E
    simp only [φ, excess_of_ge₂ le_top, rk_top, inf_assoc, sup_assoc] at *
    refine ⟨⟨_, k.sup (k.inf c d) e⟩, ?_, ?_⟩ <;> linarith [rk_sup_add_inf X C, rk_sup_add_inf C D, rk_sup_add_inf X (C ⊓ D), rk_sup_le (C ⊓ D) E,
      rk_sup_add_inf X (C ⊓ D ⊔ E), rk_le_card (C ⊔ D), rk_le_card (X ⊔ (C ⊓ D ⊔ E)), rk_nonneg (X ⊓ (C ⊓ D))]
  choose next a b using step
  let C (n : ℕ) : {C : L.Sub ι // k C} := n.rec ⟨⊥, k.toClass.bot⟩ next
  obtain ⟨D, t⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (f := fun n => (C (n + 1)).1) 2⁻¹ (3 / 2) (by norm_num) fun n =>
    (b (n + 1) (C (n + 1))).trans ((add_le_add_left (a n (C n)) _).trans_eq (by ring))
  have z : φ D ≤ 0 := le_of_tendsto_of_tendsto' ((Continuous.tendsto (f := φ) (by fun_prop) D).comp t)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num) (by norm_num)) fun n => a n (C n)
  obtain ⟨x, y⟩ := (add_eq_zero_iff_of_nonneg (by simp) (by simp)).1 (z.antisymm (add_nonneg (by simp) (by simp)))
  exact ⟨D, (k.closed ι).mem_of_tendsto t (.of_forall fun n => (C (n + 1)).2), .of_le (rk_eq_zero.1 x).le (excess_eq_zero₂.1 y)⟩

theorem exists_map_into (g : k Γ) (X : L.Sub ι) (e : 0 < ε) (r : 1 - exc Γ X < ε) :
    ∃ f : L.Map Unit ι, k.HasMap f ∧ (∀ x, f x ∈ Γ) ∧ rk (f.preimage X) ≤ ε := by
  obtain ⟨Q, -, -, q⟩ := Class.Ample.exists_rk (P := k.toClass) ⟨⟨k.closed, k.perm_mem⟩, p⟩ (t := min 1 (exc Γ X)) Set.countable_empty (by simp) (by simp)
  obtain ⟨C₀, c, i⟩ := exists_isCompl_of_swaps p s ((⊥ : L.Sub Unit).prod Γ)
  have r₀ := rk_sup_add_inf ((⊥ : L.Sub Unit).prod Γ) C₀
  rw [i.inf_eq_bot, i.sup_eq_top] at r₀
  obtain ⟨C, c, v, r₁, small⟩ := exists_generic (X := Q.prod (Γ ⊓ X)) (ε := rk Q - (1 - ε)) le_top p s trivial c i.inf_eq_bot
    (by simp only [rk_prod, rk_bot, rk_top] at *; linarith [excess_eq_rank_sub_rank_inf₂ Γ X, min_le_right 1 (exc Γ X)]) (by rw [q, sub_pos]; apply lt_min <;> linarith)
  have top : (⊥ : L.Sub Unit).prod Γ ⊔ C = ⊤ := eq_of_le_of_rk_le le_top (by linarith [v ▸ rk_sup_add_inf ((⊥ : L.Sub Unit).prod Γ) C])
  obtain ⟨f, h⟩ : ∃ f : L.Map Unit ι, f.graph = C ⊓ Γ.comap .snd := by
    refine ⟨_, Lin.Map.graph_ofGraph _ (top_unique fun x _ => ?_) (le_bot_iff.1 fun y m => ?_)⟩
    · obtain ⟨a, m, b, n, e⟩ := mem_sup.1 (top.ge (x := Sum.elim x 0) trivial)
      obtain rfl := eq_sub_of_add_eq' e
      exact ⟨_, ⟨n, by simpa using neg_mem (mem_prod.1 m).2⟩, by simpa [funext_iff] using (mem_prod.1 m).1⟩
    · simpa [funext_iff] using v.le (x := Mat.inr.app y) ⟨by simpa using m.2, m.1⟩
  refine ⟨f, by rw [Class.HasMap, h]; exact k.inf c (k.comap g), fun x => by simpa using (h.le (Lin.Map.rel_graph.2 (rfl (a := f x)))).2, ?_⟩
  have : f.preimage X ≤ ((⊤ : L.Sub Unit).prod (Γ ⊓ X) ⊓ C).map .fst := fun x m =>
    have n := h.le (Lin.Map.rel_graph.2 (rfl (a := f x)))
    ⟨_, ⟨mem_prod.2 ⟨trivial, by simpa using n.2, Lin.Map.mem_preimage.1 m⟩, n.1⟩, by simp⟩
  grw [this, rk_map_le, rk_le_rk_add_excess _ (Q.prod (Γ ⊓ X) ⊓ C), excess_inf_right_le, small, excess_of_ge₂ fun x => by simp +contextual]
  simp

end GaussianFoundations.Galois.SubField
