import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.NarrowFrame

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open Filling (Divisor)
open scoped NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K (m + 1) Γ G)

theorem exists_edges (two : 2 ≤ m) (A : Annulus) {μ : ℚ} (p : 0 < (μ : ℝ)) : ∃ V : Finset Rim, (V : Set Rim).Pairwise Rim.Apart ∧ (∀ c ∈ V, A.Holds μ c) ∧
    ∀ v W D, HasPoles W D → 0 ≤ Divisor.deg D → ∀ θ, ∃ d : Side → ℝ, (∀ k, 0 < d k) ∧ ∀ η > 0, ∀ᶠ X in L.long v V, ∀ Y, A.Inner (2 * μ) W Y →
      ∃ Y' θ', A.Inner 0 W Y' ∧ ∀ {T π} (R : X.Jets d T 1 π) (S : L.Fun), S.IsSection Y' θ' → S.IsBoundedByPow univ Y' (v.bound D 0) →
        (∀ j, ‖(R j).read S‖₊ ≤ pw θ * v.bound D 0 (X.point j).2) → S.IsBoundedByPow univ Y (pw (θ - η) * v.bound D 0 ·) := by
  obtain e | ⟨x, i⟩ := (A.set (2 * μ)).eq_empty_or_nonempty
  · exact ⟨∅, by simp, by simp, fun _ _ _ _ _ _ => ⟨1, by simp, fun _ _ => .of_forall fun _ Y ⟨_, _, _, l⟩ => ⟨∅, 0, Grids.inner_empty, fun _ _ _ _ _ =>
      (subset_empty_iff.1 fun _ i => e.le (l i).1 : Y = ∅) ▸ .empty⟩⟩⟩
  obtain ⟨V, β, -, hV, flat, -, a, h⟩ := Narrow.steep p zero_le_one i
  refine ⟨V, fun c i c' j n e => lt_of_not_ge fun l => n ?_, fun c i => (hV c i).1, fun v W D hW nef θ => ?_⟩
  · rw [← (hV c i).2, ← (hV c' j).2, Narrow.canon, Narrow.size_eq e l]; rfl
  have o : 0 < a := pos_of_ne_zero fun e => by simpa [e] using (h x (Grids.set_subset (by positivity) i)).1
  obtain ⟨s, s0, big⟩ := ((eventually_ge_atTop 0).and (eventually_ge_atTop (θ / μ))).exists
  obtain ⟨b, e⟩ := Narrow.exists_negPower_eq (c := (pw θ * a ^ s)⁻¹) (by have := negPower_pos θ; positivity)
  let w (z : Pt (m + 1)) := (a * β.prod (·.size z.base ^ ·)) ^ s
  have eq (z) : v.bound D (s • β) z = pw b * (pw θ * w z * v.bound D 0 z) := by
    have : (s • β).prod (·.size z.base ^ ·) = β.prod (·.size z.base ^ ·) ^ s := by
      rw [show s • β = β.mapRange (s * ·) (mul_zero s) from rfl, Finsupp.prod_mapRange_index (by simp)]
      simp [Finsupp.prod, mul_comm s, NNReal.rpow_mul, NNReal.finsetProd_rpow]
    have := negPower_pos θ
    simp only [Vertex.bound, *, w, NNReal.mul_rpow, Finsupp.prod_zero_index]; field_simp
  have one {z : Pt (m + 1)} (i : z.base ∈ A.set 0) : 1 ≤ w z := NNReal.one_le_rpow (h _ i).1 s0
  obtain ⟨d, d0, thick⟩ := ((eventually_gt_atTop 0).and ((sides V).eventually_all.2 fun k _ => eventually_gt_atTop (Sum.elim (Divisor.deg D) ⇑(s • β) k))).exists
  refine ⟨fun _ => d, fun _ => d0, fun η q => ?_⟩
  filter_upwards [eventually_into two p (fun c i => (hV c i).1) hW nef (fun c i => (flat c (by simp_all)).imp_right .inl) (fun _ => d0) thick q,
    eventually_generic fun c i => Grids.generic_set v (hV c i).1] with X into inside Y ⟨y, c, c0, l⟩
  obtain ⟨Y', θ', y, into⟩ := into Y ⟨y, c, c0, fun _ i => (l i).imp_left (Grids.set_subset (by positivity) ·)⟩ (pw (-θ))
  have ⟨_, _, _, l'⟩ := y
  refine ⟨Y', θ' - b, y, fun R S f g r => ?_⟩
  replace g := g.smul (Bop.power K b).1
  rw [Narrow.nn_power] at g
  have := (into R _ (by simp) (f.smul (by simp [Narrow.nn_power])) (g.mono (by simp) le_rfl fun z i => by grw [eq, ← one (l' i).1]; simp [← mul_assoc, ← pw_add])
    (g.mono (by simp) (fun _ => And.left) fun z i => by
      have : pw (-θ) ≤ w z := by unfold w; grw [← (h _ (l' i.1).1).2.2 i.2]; simpa [negPower_rpow, div_le_iff₀' p] using big
      grw [eq, ← this]; simp [← pw_add]) fun j => by
      grw [map_smul, op_smul_eq_mul, nnnorm_mul_le, r, eq, ← one (Grids.set_subset p.le (inside j _ (X.point_mem j).2)), Narrow.nn_power, mul_one, mul_comm]).smul
    (Bop.power K b)⁻¹.1
  rw [smul_smul, ← op_mul, Units.mul_inv, op_one, one_smul] at this
  refine this.mono (by simp) le_rfl fun z i => ?_
  have : w z ≤ 1 := NNReal.rpow_le_one ((h _ (Grids.set_subset (by positivity) (l i).1)).2.1 (l i).1) s0
  grw [Narrow.deep_iff.1 (.power_inv b), eq, this]
  simp only [mul_one, ← mul_assoc, ← pw_add]; gcongr; linarith

end SteinbergForms.Leaf.Setting
