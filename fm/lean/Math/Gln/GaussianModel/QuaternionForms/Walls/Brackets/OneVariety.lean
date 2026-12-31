import Gln.GaussianModel.QuaternionForms.Walls.Brackets.IntegrationByParts
import Gln.GaussianModel.QuaternionForms.Walls.Brackets.Energy

namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory Brackets
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ℝ≥0∞)} [Boxed H] {d : ℕ}
  {μ : Multiset (X → ℝ) → Measure X} {I : (X → ℝ) → Multiset (Form X) → ℝ} {φ f g : X → ℝ} {c : Multiset (Form X)}

theorem IsWalls.exists_brackets (W : IsWalls H d μ) : ∃ I, IsBrackets H d μ I := ⟨_, isBrackets W⟩

namespace Brackets

theorem parts (B : IsBrackets H d μ I) (W : IsWalls H d μ) (k : Carries H φ f) (G : SmoothOn H g (tsupport φ)) (h : AreHessians H c (tsupport φ)) :
    I f (.hess g ::ₘ c) = I (φ * g) (.hess f ::ₘ c) := by
  have t {g} (G : SmoothOn H g (tsupport φ)) : Tests H φ (.hess g ::ₘ c) := tests_cons_iff.2 ⟨G, tests_of_areHessians k.1 h⟩
  rw [B.unique (isBrackets W) ((testOn_carries k).tests_of_testOn_tsupport (t G)), B.unique (isBrackets W) ((t k.smooth).mul_smoothOn G), bracket_parts W k G h]

theorem hess_pow (C : IsCurrent H I) (t : Tests H φ c) (F : SmoothOn H f (tsupport φ)) (k n : ℕ) : I (φ * f ^ k) (.hess (f ^ (n + 2)) ::ₘ c) =
    (n + 2) * I (φ * f ^ (k + n + 1)) (.hess f ::ₘ c) + (n + 2) * (n + 1) * I (φ * f ^ (k + n)) (.sq f ::ₘ c) := by
  have u k : TestOn _ (φ * f ^ k) := (testOn_self t.1).mul ((continuousOn F).pow k)
  refine (C.hess_comp (Φ := (· ^ (n + 2))) ((u k).tests_of_testOn_tsupport t) (fun x h => F x ((u k).2 h)) isOpen_univ (by fun_prop) (by simp)).trans ?_
  rw [← apply_smul (isMeasureOn_of_tests C (c := .hess f ::ₘ c) (tests_cons_iff.2 ⟨F, t⟩)) (u _), ← apply_smul (isMeasureOn_of_tests C (testCondition_mul t F F)) (u _),
    show deriv (fun x : ℝ => x ^ (n + 2)) = fun x : ℝ => (n + 2) * x ^ (n + 1) by ext; simp]
  congr 2 <;> ext <;> simp <;> ring

theorem parallel (B : IsBrackets H d μ I) (W : IsWalls H d μ) (k : Carries H φ g) (F : SmoothOn H f (tsupport φ)) (h : AreHessians H c (tsupport φ)) :
    I g (.sq f ::ₘ .sq f ::ₘ c) = 0 := by
  have t := tests_of_areHessians k.1 h
  have u := testOn_carries k
  have S (n : ℕ) : SmoothOn H (f ^ n) (tsupport φ) := fun x i => (F x i).pow
  have P a b := (parts B W (c := .hess (f ^ b) ::ₘ c) k (S a) (Multiset.forall_mem_cons.2 ⟨S b, h⟩)).trans (congrArg _ (Multiset.cons_swap ..))
  have Q := hess_pow B.1 (c := .hess g ::ₘ c) (tests_cons_iff.2 ⟨k.smooth, t⟩) F
  have R q a := hess_pow B.1 (c := q ::ₘ c) (u.tests_of_testOn_tsupport (tests_cons_iff.2 ⟨a, t⟩)) fun x i => F x (u.2 i)
  have z := B.hess_affine (c := .hess (f ^ 4) ::ₘ c) (h := 1) (u.tests_of_testOn_tsupport (tests_cons_iff.2 ⟨S 4, t⟩)) fun _ _ => affineAt_const
  have e := And.intro (P 0 4) <| And.intro (P 2 2) <| And.intro (P 3 1) <| And.intro (Q 0 2) <| And.intro (Q 2 0) <|
    And.intro (R (.hess _) (S 2) 0 0) <| And.intro (R (.hess f) F 0 1) <| And.intro (R (.hess f) F 1 0) (R (.sq f) (fun x i => ⟨F x i, F x i⟩) 0 0)
  norm_num [Multiset.cons_swap (Form.hess f) (.sq f), Multiset.cons_swap (Form.hess f) (.hess (f ^ 2)),
    Multiset.cons_swap (Form.sq f) (.hess (f ^ 2))] at e
  linarith

end Brackets

theorem IsBrackets.rules (B : IsBrackets H d μ I) (W : IsWalls H d μ) : Rules H I := by
  refine ⟨B.1, B.nonneg, parts B W, fun {φ c f} t => ?_⟩
  obtain ⟨F, t⟩ := tests_cons_iff.1 t
  refine (eq_of_squares B.1 (B.1.const_mul 0) (φ := φ) (c := c) (e := {.sq f, .sq f}) (by simpa [t] using F) fun ψ h u _ a => ?_).trans (zero_mul _)
    |> (congrArg _ (by simp)).trans
  obtain ⟨ρ, χ, C, k, b, A, l⟩ := exists_cover u.1 a isRegion_smoothAt fun x i => (F x (u.2 i)).1
  have G : SmoothOn H f (tsupport χ) := b.tsupport_subset
  have := l (.sq f ::ₘ .sq f ::ₘ h.map .sq) B.1 B.nonneg (isCut_cons G (isCut_cons G (isCut_squares A)))
  simpa [parallel B W k G A] using this

end QuaternionForms.Walls
