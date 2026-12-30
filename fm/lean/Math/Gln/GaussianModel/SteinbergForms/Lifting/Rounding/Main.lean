import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.GeneratedDenseSubmodule

namespace SteinbergForms.Lifting
open CategoryTheory RamanujanBound Finset
open scoped ModuleCat.Algebra

theorem exists_rounding {r : ℕ} (l : 2 ≤ r) : ∃ (w : ℕ) (K : ℝ) (c : ℕ → ℝ), 0 < K ∧ ∑ j ∈ range w, c j = 1 ∧
    ∀ {J} (A : Levels J r) {C : LenCat ℚ} (N : A.Mod C), Nonempty (A.Rounding w K c N) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨w, K, M, c, l, pos, one, h⟩ := exists_tight (r + 1)
  refine ⟨w, 1 + |M| + |M| * |M| + 3 * K + 2 * ((((r + 2 : ℕ) + 3) * (|M| * |M|) + 3 * |M|) * ((r + 2 : ℕ) + 1) ^ w), (c · |>.re), by positivity,
    by simpa using one, fun {J} A {C} N => ?_⟩
  obtain ⟨E⟩ := nonempty_enlargement C
  obtain ⟨S, L, h⟩ := h E.R
  have f a : BigLength.finite E.R (.of _ (Levels.part .univ (N.map E.F) a)) :=
    finite_sub ((toFinite E).obj _).2
  rw [abs_of_nonneg L.pos]
  refine h.rounding (toFinite E) N ⟨fun γ => Levels.toRay f (P := (A.ray N γ).map (toFinite E)) (𝟙 _), fun {α β s} m => ?_⟩
    (fun γ => Levels.dense_toRay f _ trivial fun _ => Function.bijective_id) (by omega) pos (Levels.generated f)
  simp only [show s ∈ A.sec α β 0 from m]
  exact Degrees.Mod.hom_ext fun a => ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext (Levels.generate_act f (Levels.mem_hom m))

end SteinbergForms.Lifting
