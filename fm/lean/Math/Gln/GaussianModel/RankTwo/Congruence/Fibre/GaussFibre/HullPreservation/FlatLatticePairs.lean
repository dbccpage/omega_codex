import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.GaussValues
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.FlatLattices

namespace RankTwoForms.Congruence.Fibre.Keeps
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Heights.Complete Filter Topology Finset
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {X : Frame K P} {Y M : Fin 2 → K.Mod Unit} {ρ Λ : Fin 2 → ℝ}
  {m : Fin 2 → Level} {b k η δ θ e : ℝ}

theorem sup_two (M : Fin 2 → K.Mod Unit) : univ.sup M = M 0 ⊔ M 1 := by simp [Fin.univ_succ]

theorem le_two (M : Fin 2 → K.Mod Unit) (j) : M j ≤ M 0 ⊔ M 1 := sup_two M ▸ le_sup (mem_univ j)

theorem values_le {Y m'} (x : X.Valid) (h : ∀ j, Between 𝓢 X (m j) b 0 η (M j)) (y : Between 𝓢 X m' b 0 e Y) (j) :
    (𝓢.g fun z => len (M 0 ⊔ M 1) (Y ⊔ sub (X.kernel z)) + len Y (M j ⊔ sub (X.kernel z))) ≤ (3 * η + 2 * e) * X.rank := by
  have := (h 0).le; have := (h 1).le; have := (h j).within; have := y.le; have := y.within
  rw [← div_le_iff₀ x.rank_pos, Weight.map_add, add_div, ← excess, ← excess]
  linarith [excess_triangle 𝓢.g x.1 (M 0 ⊔ M 1) (twist b X.lat) Y, excess_triangle 𝓢.g x.1 Y (twist b X.lat) (M j), y.excess_le x, y.excess_twist_le x,
    excess_sup_le 𝓢.g x.1 (M 0) (M 1) (twist b X.lat), (h 0).excess_le x, (h 1).excess_le x, (h j).excess_twist_le x]

theorem flat (x : X.Valid) (h : ∀ j, Between 𝓢 X (m j) b 0 η (Y j)) (l : ∀ j, Λ j * (k - η) ≤ X.hull 𝓢 (b + k) (Λ j) (Y j)) (p : 0 ≤ k) (q : ∀ j, 0 ≤ Λ j)
    (r : ∀ j, 0 ≤ ρ j) (one : (ρ 0 * Λ 0 + ρ 1 * Λ 1) * X.κ = 1) (small : 4 * η * X.rank ≤ δ * k) : Integers.Frames.Flat 𝓢.g X.kernel ρ δ k Y := by
  simp only [Integers.Frames.Flat, sup_two, Fin.sum_univ_two]
  intro Z z
  have := (h 0).le; have := (h 1).le; have r0 := x.rank_pos; have u := x.unit_pos
  have a (j) : ρ j * Λ j * (excess 𝓢.g X.1 (Y 0 ⊔ Y 1) Z - 4 * η) * (X.κ * X.rank) ≤ ρ j * len (Y j) Z := by
    have := q j; have := r j
    rw [x.len_eq]
    linear_combination ρ j * (X.κ * X.rank) * ((h j).excess_le_len x (l j) p (q j) (le_two Y j) (sup_le (h 0).le (h 1).le) z +
      Λ j * (excess_sup_le 𝓢.g x.1 (Y 0) (Y 1) (twist b X.lat) + (h 0).excess_le x + (h 1).excess_le x))
  rw [← div_mul_cancel₀ (𝓢.g _) r0.ne', ← excess]
  linear_combination a 0 + a 1 + small - (excess 𝓢.g X.1 (Y 0 ⊔ Y 1) Z - 4 * η) * X.rank * one

theorem le_lenHull (x : X.Valid) (i : M 0 ⊔ M 1 ≤ X.lat) (v : X.lat ≲ M 0) (f : Integers.Frames.Flat 𝓢.g X.kernel ρ δ θ M) (p : 0 ≤ θ) (q : ∀ j, 0 ≤ Λ j)
    (r : ∀ j, 0 ≤ ρ j) (one : ∀ j, 1 ≤ ρ j * Λ j) :
    (X.rank - δ) * θ ≤ ∑ j, ρ j * 𝓢.g.lenHull (Λ j) (M j) (vanish (M 0 ⊔ M 1) X.kernel fun _ => θ) := by
  have le := le_two M
  replace v := v.trans_le (le 0)
  simp only [Integers.Frames.Flat, sup_two, Fin.sum_univ_two] at f ⊢
  generalize M 0 ⊔ M 1 = S at *
  have each (j) : ∃ J ≤ S, ∀ Z ≥ J, ρ j * len (M j) Z + X.rank * excess 𝓢.g X.1 J (twist θ S) ≤ ρ j * 𝓢.g.lenHull (Λ j) (M j) (vanish S X.kernel fun _ => θ) := by
    have := le j; have := q j; have := r j
    obtain ⟨J, ⟨l, w, e⟩, -⟩ := 𝓢.g.exists_isLenMinimiser (Λ j) (M j) (vanish S X.kernel fun _ => θ)
    refine ⟨J, l.trans (le j), fun Z z => ?_⟩
    have n := 𝓢.g.lenShare_nonneg (vanish S X.kernel fun _ => θ) J
    rw [← e, excess, mul_div_cancel₀ _ x.rank_pos.ne', mul_add, ← mul_assoc]
    exact add_le_add (by gcongr) (le_mul_of_one_le_left n (one j))
  obtain ⟨⟨I, l, a⟩, J, l', c⟩ := And.intro (each 0) (each 1)
  have f := f (I ⊔ J ⊔ twist θ S) le_sup_right
  have s := excess_sup 𝓢.g X.1 S (I ⊔ J) (twist θ S)
  have r0 := x.rank_pos
  rw [← div_mul_cancel₀ (𝓢.g _) r0.ne', ← excess] at f
  rw [sup_of_le_left (sup_le l l'), excess_self 𝓢.g x.1 S p] at s
  linear_combination f + a (I ⊔ J ⊔ twist θ S) (by order) + c (I ⊔ J ⊔ twist θ S) (by order) + X.rank * (s + excess_sup_le 𝓢.g x.1 I J (twist θ S))

theorem le_hulls (e0 : 0 < e) (e1 : e ≤ 1) : ∀ᶠ N : ℕ in atTop, ∀ {w : Weight P} {A : P → K.Res.Sub Unit} {Y R κ x F d}, 0 < κ → 0 < x → F ≤ 1 → 0 ≤ d →
    8 * (N + 1) * d ≤ e → w.hull ((N + 2) * κ) Y A ≤ (1 + d) * (κ * x) → w.hull ((N + 2) * κ) R A ≤ (1 + d) * (κ * x) →
    (N + 1 - F - 3 * (N + 1) * d) * (κ * x) ≤ w.hull ((N + 2) * κ) Y A + N * w.hull ((N + 1) / N * κ) R A →
    (∀ J ≤ Y, cube N (twoHull w A R J κ x) ≤ 3 + 1 / N) → (1 - F - e) * (κ * x) ≤ w.hull κ Y A ∧ (1 - e) * (κ * x) ≤ w.hull κ R A := by
  filter_upwards [hull_le_of_cube (half_pos e0), eventually_ge_atTop 1, (tendsto_const_div_atTop_nhds_zero_nat 3).eventually_le_const e0] with N H n1 n3
  intro w A Y R κ x F d k0 x0 f1 d0 de y r sum cubes
  replace n1 : (1 : ℝ) ≤ N := by exact_mod_cast n1
  have u : 0 < κ * x := by positivity
  have nd : 0 ≤ N * d := by positivity
  have flat : (1 - 3 / N) * (κ * x) ≤ w.hull κ R A := by
    have a := w.hull_mul_le κ R A (t := (N + 1) / N) ((one_le_div (by positivity)).2 (by linarith))
    rw [div_mul_eq_mul_div _ _ (w.hull ..), le_div_iff₀' (by positivity)] at a
    have : (N + 1) * (1 - 3 / N : ℝ) ≤ N - 2 := by field_simp; linarith
    exact le_of_mul_le_mul_left (a := (N + 1 : ℝ)) (by linear_combination a + sum + y + κ * x * (this + f1 + de + e1 + 5 * nd + 4 * d0)) (by positivity)
  refine ⟨?_, le_trans (by gcongr) flat⟩
  have m := w.isMinimiser_least κ Y A
  have a := H k0 x0 m (y.trans (by gcongr; linarith)) flat (cubes _ m.le)
  have c : w.hull ((N + 1) / N * κ) R A ≤ _ := le_trans (w.hull_mono_left _ (by gcongr; rw [div_le_iff₀ (by positivity)]; nlinarith) le_rfl) r
  linear_combination a + sum + (N : ℝ) * c + κ * x * (de / 2 + d0)

end RankTwoForms.Congruence.Fibre.Keeps
