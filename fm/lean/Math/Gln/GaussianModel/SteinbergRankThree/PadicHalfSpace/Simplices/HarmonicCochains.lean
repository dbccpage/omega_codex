import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Simplices.Units

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Pointwise
open Function Set Filter Hs

variable [Datum]

namespace Vertex

open Classical in
@[irreducible] def cochain {V : Type*} [AddCommGroup V] (f : GL (Fin 3) ℚ_[ℓ] → V) (u v w : Vertex) : V :=
  if h : ∃ s, corner s = ![u, v, w] then f h.choose else if h : ∃ s, corner s = ![v, u, w] then -f h.choose else 0

variable {u v w : Vertex} {s t : GL (Fin 3) ℚ_[ℓ]} {V : Type*} [AddCommGroup V] {f : GL (Fin 3) ℚ_[ℓ] → V}

theorem corner_eq_vec : corner s = ![u, v, w] ↔ corner s 0 = u ∧ corner s 1 = v ∧ corner s 2 = w := by
  simp [funext_iff, Fin.forall_fin_succ]

theorem isChamber_of_corner (e : corner s = ![u, v, w]) : IsChamber u v w := by simpa [e] using isChamber_corner s

theorem cochain_of_not (f : GL (Fin 3) ℚ_[ℓ] → V) (h : ¬IsChamber u v w) : cochain f u v w = 0 := by
  rw [cochain, dite_eq_right fun ⟨_, e⟩ => h (isChamber_of_corner e), dite_eq_right fun ⟨_, e⟩ => h (isChamber_of_corner e).swap]

theorem _root_.SteinbergRankThree.IsHarmonic.eq_of_corner (h : IsHarmonic f) (e : corner s = corner t) : f s = f t := by
  obtain ⟨k, m, c, rfl⟩ := corner_eq_iff.1 e
  rw [h.mul_scalar, h.iwahori _ _ m]

theorem cochain_of_corner (h : IsHarmonic f) (e : corner s = ![u, v, w]) : cochain f u v w = f s ∧ cochain f v u w = -f s := by
  have p : ∃ s, corner s = ![u, v, w] := ⟨s, e⟩
  have n : ¬∃ t, corner t = ![v, u, w] := fun ⟨t, k⟩ => corner_ne_swap (s := s) (t := t) (by simp [e, k]) (by simp [e, k])
  simp only [cochain, dite_eq_left p, dite_eq_right n, h.eq_of_corner (p.choose_spec.trans e.symm), and_self]

theorem cochain_corner (h : IsHarmonic f) (s) : cochain f (corner s 0) (corner s 1) (corner s 2) = f s :=
  (cochain_of_corner h (by simp [corner_eq_vec])).1

theorem cochain_swap (h : IsHarmonic f) (u v w) : cochain f v u w = -cochain f u v w := by
  by_cases c : IsChamber u v w
  · obtain ⟨s, e⟩ | ⟨s, e⟩ := c.exists_corner <;> simp [cochain_of_corner h e]
  · rw [cochain_of_not f c, cochain_of_not f (mt .swap c), neg_zero]

theorem cochain_rotate (h : IsHarmonic f) (u v w) : cochain f v w u = cochain f u v w := by
  by_cases c : IsChamber u v w
  · have r {s u v w} (e : corner s = ![u, v, w]) : corner (s * rotationAt ℓ) = ![v, w, u] := by simp [corner_eq_vec, corner_rotation, e]
    obtain ⟨s, e⟩ | ⟨s, e⟩ := c.exists_corner <;>
      simp [cochain_of_corner h e, cochain_of_corner h (r e), cochain_of_corner h (r (r e)), h.rotation]
  · rw [cochain_of_not f c, cochain_of_not f fun k => c k.rotate.rotate]

theorem cochain_smul (h : IsHarmonic f) (γ : GL (Fin 3) ℚ_[ℓ]) (u v w) :
    cochain f (γ • u) (γ • v) (γ • w) = cochain (fun s => f (γ * s)) u v w := by
  by_cases c : IsChamber u v w
  · have r {s u v w} (e : corner s = ![u, v, w]) : corner (γ * s) = ![γ • u, γ • v, γ • w] := by simp [corner_eq_vec, ← smul_corner, e]
    obtain ⟨s, e⟩ | ⟨s, e⟩ := c.exists_corner <;> simp [cochain_of_corner (h.mul_left γ) e, cochain_of_corner h (r e)]
  · rw [cochain_of_not _ c, cochain_of_not f (by simpa)]

theorem finsum_mem_cochain (h : IsHarmonic f) (u v) : ∑ᶠ w ∈ {w | IsChamber u v w}, cochain f u v w = 0 := by
  by_cases! c : ∀ w, ¬IsChamber u v w
  · simp [c]
  obtain ⟨w, c⟩ := c
  refine c.isSimplex_pair.edge_induction_on_standard_panel (fun u v e => ?_) (fun s => ?_) c.2.1
  · simpa only [isChamber_comm (u := u), cochain_swap h u v, finsum_neg_distrib, neg_eq_zero] using e
  have e (i) : cochain f (corner s 2) (corner s 0) (corner (s * side i) 1) = f (s * side i) := by
    rw [← cochain_rotate h, ← cochain_corner h, corner_side_zero, corner_side_two]
  rw [finsum_chambers, ← h.sum s, Finset.sum_range]
  simp only [e]; simp [side]

theorem finsum_cochain (h : IsHarmonic f) (u v) : ∑ᶠ w, cochain f u v w = 0 := by
  rw [← finsum_mem_cochain h u v, finsum_mem_def, indicator_eq_self.2]
  exact support_subset_iff'.2 fun _ => cochain_of_not f

theorem IsChamber.exists_cochain_eq (h : IsChamber u v w) :
    ∃ (s : GL (Fin 3) ℚ_[ℓ]) (ε : ℤˣ), ∀ f : GL (Fin 3) ℚ_[ℓ] → V, cochain f u v w = ε • f s := by
  by_cases p : ∃ s, corner s = ![u, v, w]
  · exact ⟨p.choose, 1, by simp [cochain, p]⟩
  · have q := h.exists_corner.resolve_left p
    exact ⟨q.choose, -1, by simp [cochain, p, q]⟩

theorem exists_affine_cochain {f : GL (Fin 3) ℚ_[ℓ] → ℝ} (h : IsHarmonic f) (u v) :
    ∃ φ ∈ Submodule.span ℝ {φ : Hs → ℝ | ∃ θ m, HasOrders θ m ∧ φ = fun z => Real.logb ℓ ‖θ z‖},
      ∀ z, 0 < hat u z → 0 < hat v z → affine (cochain f u v) z = φ z := by
  by_cases! c : ∀ w, ¬IsChamber u v w
  · exact ⟨0, zero_mem _, by simp [affine, cochain_of_not, c]⟩
  obtain ⟨w, c⟩ := c
  obtain ⟨d, m, e⟩ := exists_span_divisors c.isSimplex_pair c.2.1 (cochain f u v) (cochain_of_not _ (·.2.2.1 rfl)) (cochain_of_not _ (·.2.2.2 rfl))
    (finsum_mem_cochain h u v)
  refine ⟨affineLin d, (Submodule.span_le (p := .comap affineLin (.span ℝ _))).2 ?_ m,
    fun z a b => affine_congr fun w n => (e w (isSimplex_iff_hat.2 ⟨z, by simp [a, b, hat_ne_zero_iff.1 n]⟩)).symm⟩
  rintro _ ⟨d, ⟨θ, o⟩, rfl⟩
  exact Submodule.subset_span ⟨_, _, o.inv, by ext; simp [o.logb]⟩

end Vertex
end SteinbergRankThree.Half
