import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.CoarseCuts

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Angles
open Filter Real Set Triangles Topology

variable {C : Type*} [Triangles C] {σ ρ : Angles C} {a b : ℝ}

theorem convex_of_local {f : ℝ → ℝ} {η : ℝ} (p : 0 < η) (q : η < π)
    (H : ∀ {a b c}, a ≤ b → b ≤ c → b ≤ a + η → c ≤ b + η → sin (c - a) * f b ≤ sin (c - b) * f a + sin (b - a) * f c) {c : ℝ}
    (i : a ≤ b) (j : b ≤ c) (l : c ≤ a + π) : sin (c - a) * f b ≤ sin (c - b) * f a + sin (b - a) * f c := by
  let D (a b c : ℝ) := sin (c - a) * f b ≤ sin (c - b) * f a + sin (b - a) * f c
  have four {a b c d} (i : a ≤ b) (e : c - b = η) (j : c ≤ d) (l : d ≤ a + π) (x : D a b c) (y : D b c d) : D a b d ∧ D a c d := by
    have s : 0 < sin (c - b) := e ▸ sin_pos_of_pos_of_lt_pi p q
    have mul {u v : ℝ} (x : u ≤ v) (t) (_ : 0 ≤ t) (_ : t ≤ π) := mul_le_mul_of_nonneg_left x (sin_nonneg_of_nonneg_of_le_pi ‹0 ≤ t› ‹t ≤ π›)
    have z := add_le_add (mul x (d - b) (by linarith) (by linarith)) (mul y (b - a) (by linarith) (by linarith))
    have w := add_le_add (mul x (d - c) (by linarith) (by linarith)) (mul y (c - a) (by linarith) (by linarith))
    constructor <;> refine le_of_mul_le_mul_left ?_ s <;> simp only [sin_sub] at z w ⊢
    · linear_combination z
    · linear_combination w
  have right (n : ℕ) : ∀ {a b c}, a ≤ b → b ≤ c → c ≤ a + π → b ≤ a + η → c ≤ b + n * η → D a b c := by
    induction n with intro a b c i j l u v <;> push_cast at v
    | zero => exact H i j u (by linarith)
    | succ n I =>
      obtain k | k := le_total c (b + η)
      · exact H i j u k
      · refine (four (c := b + η) i (by ring) k l (H i ?_ u le_rfl) (I ?_ k ?_ le_rfl ?_)).1 <;> linarith
  replace right {a b c} (i : a ≤ b) (j : b ≤ c) (l : c ≤ a + π) (u : b ≤ a + η) : D a b c := by
    obtain ⟨n, v⟩ := Archimedean.arch (c - b) p
    exact right n i j l u (by linarith [nsmul_eq_mul n η])
  obtain ⟨n, v⟩ := Archimedean.arch (b - a) p
  rw [nsmul_eq_mul] at v
  induction n generalizing b c with push_cast at v
  | zero => exact right i j l (by linarith)
  | succ n I =>
    obtain k | k := le_total b (a + η)
    · exact right i j l k
    · refine (four (b := b - η) ?_ (by ring) j l (I ?_ ?_ ?_ ?_) (right ?_ j ?_ ?_)).2 <;> linarith

namespace Coarse

variable (G : ρ.Coarse)

def hull : Angles C where
  Z := ρ.Z
  χ := G.best
  Z_add := ρ.Z_add
  χ_le := G.best_le_add
  χ_zero θ := ((G.best_le_χ θ _).trans_eq (ρ.χ_zero θ)).antisymm (G.best_nonneg (by simpa [mass_zero] using ρ.below_le_mass θ zero))
  χ_shift := G.best_shift
  convex E := convex_of_local (f := (G.best · E)) G.pos (by linarith [G.le, pi_pos]) (G.best_convex E)
  χ_atBot E := by
    filter_upwards [ρ.χ_atBot E, ρ.below_atBot E] with θ p q using ((G.best_le_χ θ E).trans_eq p).antisymm (G.best_nonneg q.le)
  χ_atTop E := by
    filter_upwards [ρ.χ_atTop E, ρ.above_atTop E] with θ p q using ((G.best_le_χ θ E).trans_eq p).antisymm (G.lin_le_best q.le)

theorem hull_le : G.hull ≤ ρ := ⟨fun _ => rfl, G.best_le_χ⟩

theorem hull_cuts : G.hull.HasCuts := by
  intro E θ δ d
  have := G.pos
  have := G.le
  have t : 0 ≤ tan ((π - G.η) / 2) := tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  obtain ⟨ε, p, k⟩ := exists_pos_mul_lt d (4 + 13 * tan ((π - G.η) / 2))
  obtain ⟨A, Q, T, l, u, e⟩ := G.exists_best θ E p
  have eh (t E) : G.hull.h t E = G.best t E + G.best (t + π) E := rfl
  refine ⟨A, Q, T, (G.hull.above_anti A (le_add_of_nonneg_right d.le)).trans ?_, (G.hull.below_mono Q (sub_le_self θ d.le)).trans ?_⟩
  · have x : G.best θ A ≤ ρ.lin θ A + 7 * ε := csSup_le G.values_nonempty fun x ⟨B, P, _, _, S, l', u', _⟩ => by
      obtain ⟨R, U, V⟩ := assoc S T
      have := le_best U l' (.mid V u' (u.mono _)) θ
      linarith
    have y (t) (i : θ + π - G.η ≤ t) : G.best t A ≤ ρ.lin t A + 2 * ε := by linarith [G.best_le_χ t A, le_of_abs_le (l.abs_le t)]
    have z : G.hull.h θ A + G.hull.h (θ + π - G.η) A ≤ 13 * ε := by
      rw [eh, eh]
      linarith [y (θ + π) (by linarith), y _ le_rfl, y (θ + π - G.η + π) (by linarith), ρ.lin_add_pi θ A, ρ.lin_add_pi (θ + π - G.η) A]
    have w := G.hull.above_le_tan A (θ := θ) (t := θ + π - G.η) (by linarith) (by linarith)
    rw [show θ + π - G.η - θ = π - G.η by ring] at w
    linear_combination w + tan ((π - G.η) / 2) * z + above_le_above G.hull_le (θ + π - G.η) A + l.above_le + k
  · have x : G.best θ Q ≤ 8 * ε := csSup_le G.values_nonempty fun x ⟨P, R, _, _, S, l', u', _⟩ => by
      obtain ⟨B, U, V⟩ := coassoc T S
      have := le_best V (.mid U (l.mono (θ + π)) l') u' θ
      linarith [ρ.lin_add U θ]
    have y (t) (i : t ≤ θ - π + G.η) : G.best t Q ≤ ε := (G.best_le_χ t Q).trans (le_of_abs_le (u.abs_le t))
    have z : G.hull.h (θ - π + G.η - π) Q + G.hull.h (θ - π) Q ≤ 13 * ε := by
      rw [eh, eh, sub_add_cancel, sub_add_cancel]
      linarith [y (θ - π) (by linarith), y _ le_rfl, y (θ - π + G.η - π) (by linarith)]
    have w := G.hull.above_le_tan Q (θ := θ - π + G.η - π) (t := θ - π) (by linarith) (by linarith)
    rw [show θ - π - (θ - π + G.η - π) = π - G.η by ring] at w
    have s (t) := G.hull.above_add_below (t - π) Q
    simp only [sub_add_cancel] at s
    linear_combination w + tan ((π - G.η) / 2) * z + below_le_below G.hull_le (θ - π + G.η) Q + u.below_le + k + s θ - s (θ - π + G.η) + 2 * p

end Coarse

theorem HasCuts.exists_le (H : σ.HasCuts) (m : Moves σ ρ a b) (l : b - a < π) : ∃ σ' ≤ ρ, σ'.HasCuts := by
  obtain ⟨η, p, q⟩ := exists_between (lt_min pi_div_two_pos (show 0 < (π - b + a) / 5 by linarith))
  obtain ⟨q, r⟩ := lt_min_iff.1 q
  obtain ⟨M, n, m⟩ := m η p
  suffices G : ρ.Coarse from ⟨_, G.hull_le, G.hull_cuts⟩
  refine ⟨η, p, q.le, fun E θ ε i => ?_⟩
  obtain ⟨A, Q, K⟩ := H.exists_isCut E (θ + 2 * η - a) (div_pos i n)
  exact ⟨A, Q, K.tri, ((m _ _ A).2 (by linarith)).trans ((le_div_iff₀' n).1 K.above_le),
    ((m _ _ Q).1 (by linarith)).trans ((le_div_iff₀' n).1 K.below_le)⟩

end SteinbergRankThree.Picard.Slices.Angles
