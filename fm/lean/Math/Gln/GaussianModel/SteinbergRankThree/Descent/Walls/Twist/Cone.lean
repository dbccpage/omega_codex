import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Twist.WallBoundCriterion
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.LoweringClasses.ZariskiDecomposition
import Mathlib.Analysis.Convex.Cone.Dual

namespace SteinbergRankThree.Descent.Walls.Twist
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf Filter

theorem exists_near_multiple {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (G : AddSubmonoid V) {x : V} {ε : ℝ} (p : 0 < ε)
    (h : ∀ φ : V →L[ℝ] ℝ, (∀ g ∈ G, 0 ≤ φ g) → 0 ≤ φ x) : ∃ k > (0 : ℝ), ∃ g ∈ G, dist (k • x) g ≤ k * ε := by
  let C : PointedCone ℝ V := .span _ G
  have near {y} (m : y ∈ C) : ∃ c, ∀ k ≥ (0 : ℝ), ∃ g ∈ G, dist (k • y) g ≤ c := by
    induction m using Submodule.span_induction with
    | mem y m => exact ⟨‖y‖, fun k z => ⟨_, nsmul_mem m ⌊k⌋₊, by
        rw [← Nat.cast_smul_eq_nsmul ℝ, dist_eq_norm, ← sub_smul, norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (Nat.abs_sub_floor_le z)⟩⟩
    | zero => exact ⟨0, fun _ _ => ⟨0, by simp⟩⟩
    | add _ _ _ _ a b =>
      have ⟨c, a⟩ := a; have ⟨d, b⟩ := b
      exact ⟨c + d, fun k z => have ⟨_, m, a⟩ := a k z; have ⟨_, n, b⟩ := b k z; ⟨_, add_mem m n, by rw [smul_add]; exact dist_add_add_le_of_le a b⟩⟩
    | smul t _ _ a => exact a.imp fun _ a k z => by simpa [mul_smul] using a (k * t) (mul_nonneg z t.2)
  have m : x ∈ closure C := by_contra fun no =>
    have ⟨φ, a, b⟩ := ProperCone.hyperplane_separation_point (Submodule.closure C) no
    b.not_ge (h φ fun g m => a g (subset_closure (Submodule.subset_span m)))
  obtain ⟨y, m, d⟩ := Metric.mem_closure_iff.1 m _ (half_pos p)
  obtain ⟨c, a⟩ := near m
  obtain ⟨k, z, big⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (c / (ε / 2)))).exists
  obtain ⟨g, m, a⟩ := a k z.le
  refine ⟨k, z, g, m, ?_⟩
  grw [dist_triangle _ (k • y), dist_smul₀, Real.norm_of_nonneg z.le, d.le, a, (div_le_iff₀ (half_pos p)).1 big]
  linarith

variable {K F : RankTwoForms.Ground} {e : K.Hom F}

theorem exists_dot (φ : F.S.SystemClass₂ →L[ℝ] ℝ) : ∃ β, ∀ γ, φ γ = dot β γ := by
  refine ⟨(![φ (![0, 1], 0), φ (![1, 0], 0)], (-1 / 2 : ℝ) • (InnerProductSpace.toDual ℝ _).symm (φ ∘L .inr ..)), fun γ => ?_⟩
  nth_rw 1 [show γ = γ.1 0 • (![1, 0], 0) + γ.1 1 • (![0, 1], 0) + (0, γ.2) by simp [Prod.ext_iff, funext_iff]]
  simp only [map_add, map_smul]
  simp [dot, real_inner_smul_left]
  ring

variable (e) in
def pairs : AddSubmonoid (F.S.SystemClass₂ × ℝ) where
  carrier := {g | ∃ (M μ : ℝ) (X : _) (E : _), Wall e μ X ∧ 0 ≼ E ∧ g.1 + M • (1, 0) - E ≼ F.S.cls X ∧ μ + 2 * dot (1, 0) E ≤ g.2 + 2 * M}
  zero_mem' := ⟨0, 0, 1, 0, wall_one, by simp [-Prod.smul_mk]⟩
  add_mem' := fun ⟨M, _, _, _, x, a, l, u⟩ ⟨N, _, _, _, y, b, m, v⟩ => ⟨M + N, _, _, _, wall_mul x y, by simpa using a.add b,
    (l.add m).congr (by rw [cls_mul (wall_sloped x).2 (wall_sloped y).2, Prod.fst_add]; module), by rw [dot_add_right, Prod.snd_add]; linarith⟩

theorem exists_pair (h : ∀ α, Nef α → Safe e α → α = (1, 0)) (α : F.S.SystemClass₂) {ε : ℝ} (p : 0 < ε) :
    ∃ k > (0 : ℝ), ∃ g ∈ pairs e, dist (k • (α, dot (1, 0) α)) g ≤ k * ε := by
  refine exists_near_multiple _ p fun φ pos => ?_
  obtain ⟨β, s, eq⟩ : ∃ β s, ∀ γ t, φ (γ, t) = t * s - dot β γ := (exists_dot (-φ ∘L .inl ..)).imp fun β eq => ⟨φ (0, 1), fun γ t => by
    rw [← eq, ← smul_eq_mul, ← map_smul]; simp [← map_add]⟩
  have key (γ t) (m : (γ, t) ∈ pairs e) : dot β γ ≤ t * s := sub_nonneg.1 (eq γ t ▸ pos _ m)
  have free (M : ℝ) (γ t E) (a : 0 ≼ E) (b : γ + M • (1, 0) ≼ E) (c : 2 * dot (1, 0) E ≤ t + 2 * M) :=
    key γ t ⟨M, 0, 1, E, wall_one, a, b.congr (by simp), by rwa [zero_add]⟩
  have twist (M : ℝ) := free (-M) (M • (1, 0)) (2 * M) 0 (.refl _) (.of_eq (by module)) (by simp)
  simp only [dot_smul_right] at twist
  have s0 : 0 ≤ s := by simpa using free 0 0 1 0 (.refl _) (.of_eq (by module)) (by simp)
  have s1 : 0 < s + 1 := by positivity
  have one := F.S.nef_rulings zero_le_one
  have sq : dot ((1, 0) : F.S.SystemClass₂) (1, 0) = 2 := by norm_num
  have nef : Nef ((s + 1)⁻¹ • (β + (1, 0))) := .smul (.add (nef_of_effective fun E a => by
    simpa using free 0 (-E) 0 0 (.refl _) (a.congr (by module)) (by simp)) one) (by positivity)
  have fix := congrArg (dot · α) <| h _ ((nef.add (one.smul zero_le_two)).smul (by norm_num)) <| safe_of_bounds nef
    (nef_of_effective fun E a => by
      simp only [dot_sub_left, dot_smul_left, dot_add_left, sub_nonneg, inv_mul_le_iff₀ s1]
      linarith [free 0 E (2 * dot (1, 0) E) E a (.of_eq (by module)) (by simp), a.dot one, dot_zero_right ((1, 0) : F.S.SystemClass₂)])
    (by rw [dot_smul_left, dot_add_left, inv_mul_eq_iff_eq_mul₀ s1.ne']; linarith [twist 1, twist (-1)])
    fun μ X w => by
      rw [dot_smul_left, dot_add_left, inv_mul_le_iff₀ s1]
      linarith [bounds_one w, key (F.S.cls X) μ ⟨0, μ, X, 0, w, .refl _, .of_eq (by module), by simp⟩]
  simp only [dot_smul_left, dot_add_left] at fix
  field_simp at fix
  rw [eq]; linarith

end SteinbergRankThree.Descent.Walls.Twist
