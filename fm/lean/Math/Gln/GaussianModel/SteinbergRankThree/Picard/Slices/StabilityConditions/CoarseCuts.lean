import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.SumsAndDistance

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Angles
open Filter Real Set Triangles

variable {C : Type*} [Triangles C] {ρ : Angles C} {A E Q : C} {θ x y ε δ : ℝ}

structure Coarse (ρ : Angles C) where
  η : ℝ
  pos : 0 < η
  le : η ≤ π / 2
  cut (E : C) (θ : ℝ) : ∀ ε > 0, ∃ A Q, Tri A E Q ∧ ρ.above (θ + π - η - η) A ≤ ε ∧ ρ.below (θ + η) Q ≤ ε

namespace Coarse

variable (G : ρ.Coarse)

def Low (θ : ℝ) (E : C) (ε : ℝ) : Prop := ρ.above (θ - G.η) E ≤ 2 * sin G.η * ε

def High (θ : ℝ) (E : C) (ε : ℝ) : Prop := ρ.below (θ + G.η) E ≤ 2 * sin G.η * ε

theorem sin_pos : 0 < 2 * sin G.η := mul_pos two_pos (sin_pos_of_pos_of_lt_pi G.pos (by linarith [G.le, pi_pos]))

theorem exists_cut (E θ) (p : 0 < ε) : ∃ A Q, Tri A E Q ∧ G.Low (θ + π - G.η) A ε ∧ G.High θ Q ε := G.cut E θ _ (mul_pos G.sin_pos p)

section
variable {G}

theorem Low.mono (l : G.Low x E ε) (θ) (i : x ≤ θ := by linarith) : G.Low θ E ε := le_trans (ρ.above_anti E (by linarith)) l
theorem High.mono (l : G.High x E ε) (θ) (i : θ ≤ x := by linarith) : G.High θ E ε := le_trans (ρ.below_mono E (by linarith)) l
theorem low_shift : G.Low θ (shift E) ε ↔ G.Low (θ + π) E ε := by rw [Low, Low, above_shift, add_sub_right_comm]
theorem high_shift : G.High θ (shift E) ε ↔ G.High (θ + π) E ε := by rw [High, High, below_shift, add_right_comm]

theorem Low.mid (T : Tri A E Q) (l : G.Low θ A ε) (u : G.Low θ Q δ) : G.Low θ E (ε + δ) := by
  unfold Low at *; linarith [ρ.above_le T (θ - G.η)]

theorem High.mid (T : Tri A E Q) (l : G.High θ A ε) (u : G.High θ Q δ) : G.High θ E (ε + δ) := by
  unfold High at *; linarith [ρ.below_le T (θ + G.η)]

theorem Low.right (T : Tri A E Q) (l : G.Low θ E ε) (u : G.Low (θ + π) A δ) : G.Low θ Q (ε + δ) := .mid T.next l (low_shift.2 u)

theorem High.left (T : Tri A E Q) (l : G.High (θ - π) Q ε) (u : G.High θ E δ) : G.High θ A (ε + δ) :=
  .mid T.prev (by rwa [High, below_unshift, add_sub_right_comm]) u

theorem Low.abs_le (l : G.Low x E ε) (θ) (i : x ≤ θ := by linarith) : |ρ.χ θ E - ρ.lin θ E| ≤ ε :=
  le_of_mul_le_mul_left ((ρ.abs_χ_sub_le_above E ⟨G.pos.le, G.le⟩ (by linarith)).trans l) G.sin_pos

theorem High.abs_le (l : G.High x E ε) (θ) (i : θ ≤ x := by linarith) : |ρ.χ θ E| ≤ ε :=
  le_of_mul_le_mul_left ((ρ.abs_χ_le_below E ⟨G.pos.le, G.le⟩ (by linarith)).trans l) G.sin_pos

theorem Low.above_le (l : G.Low θ E ε) : ρ.above θ E ≤ 2 * ε := by
  have := (abs_nonneg _).trans (l.abs_le θ)
  exact (ρ.above_anti E (sub_le_self θ G.pos.le)).trans (le_trans l (by nlinarith [sin_le_one G.η]))

theorem High.below_le (l : G.High θ E ε) : ρ.below θ E ≤ 2 * ε := by
  have := (abs_nonneg _).trans (l.abs_le θ)
  exact (ρ.below_mono E (le_add_of_nonneg_right G.pos.le)).trans (le_trans l (by nlinarith [sin_le_one G.η]))

theorem High.lin_le (l : G.High θ E ε) (u : G.Low (θ + π) E δ) : ρ.lin θ E ≤ ε + δ := by
  have : 0 ≤ ρ.χ θ E + ρ.χ (θ + π) E := ρ.h_nonneg θ E
  linarith [le_of_abs_le (l.abs_le θ), le_of_abs_le (u.abs_le (θ + π)), ρ.lin_add_pi θ E]

end

def values (θ : ℝ) (E : C) : Set ℝ := {x | ∃ A Q ε δ, Tri A E Q ∧ G.Low (θ + π) A ε ∧ G.High (θ - π) Q δ ∧ x + ε + δ = ρ.lin θ A}

def best (θ : ℝ) (E : C) : ℝ := sSup (G.values θ E)

theorem values_nonempty : (G.values θ E).Nonempty := by
  have := G.pos
  have := pi_pos
  obtain ⟨A, Q, T, l, u⟩ := G.exists_cut E θ one_pos
  exact ⟨ρ.lin θ A - 2, A, Q, 1, 1, T, l.mono _, u.mono _, by ring⟩

theorem le_χ : ∀ x ∈ G.values θ E, x ≤ ρ.χ θ E := fun x ⟨A, Q, ε, δ, T, l, u, e⟩ => by
  linarith [ρ.lin_le T θ, l.abs_le (θ + π), u.abs_le (θ - π)]

theorem best_le_χ (θ E) : G.best θ E ≤ ρ.χ θ E := csSup_le G.values_nonempty G.le_χ

variable {G} in
theorem le_best (T : Tri A E Q) (l : G.Low x A ε) (u : G.High y Q δ) (θ) (i : x ≤ θ + π := by linarith) (j : θ - π ≤ y := by linarith) :
    ρ.lin θ A - ε - δ ≤ G.best θ E := le_csSup ⟨_, G.le_χ⟩ ⟨A, Q, ε, δ, T, l.mono _, u.mono _, by ring⟩

theorem exists_best (θ E) (p : 0 < ε) :
    ∃ A Q, Tri A E Q ∧ G.Low (θ + π - G.η) A (ε + ε) ∧ G.High (θ - π + G.η) Q ε ∧ G.best θ E ≤ ρ.lin θ A + 6 * ε := by
  have := G.pos
  have := G.le
  obtain ⟨x, ⟨A, Q, a, q, T, l, u, e⟩, i⟩ := exists_lt_of_lt_csSup G.values_nonempty (sub_lt_self (G.best θ E) p)
  obtain ⟨A₁, P, T₁, l₁, u₁⟩ := G.exists_cut A θ p
  obtain ⟨R, S, S'⟩ := assoc T₁ T
  obtain ⟨P', Q', T₂, l₂, u₂⟩ := G.exists_cut R (θ - π + G.η) p
  obtain ⟨B, U, U'⟩ := coassoc S T₂
  have x₁ := u₁.lin_le (l.right T₁ (l₁.mono _))
  have x₂ := (High.left (θ := θ - π) T₂ (u₂.mono _) (.mid S' (u₁.mono _) u)).lin_le (l₂.mono _)
  exact ⟨B, Q', U', .mid U l₁ (l₂.mono _), u₂, by linarith [ρ.lin_add T₁ θ, ρ.lin_add U θ, ρ.lin_sub_pi θ P']⟩

theorem best_le_add (T : Tri A E Q) (θ) : G.best θ E ≤ G.best θ A + G.best θ Q := by
  have := G.pos
  have := G.le
  refine le_of_forall_pos_le_add fun ε p => ?_
  have p : 0 < ε / 13 := by positivity
  obtain ⟨B, P, S, l, u, e⟩ := G.exists_best θ E p
  obtain ⟨R, S₁, S₂⟩ := assoc S T.next
  obtain ⟨F, rfl⟩ := shift.surjective R
  obtain ⟨B₁, N, U, l₁, u₁⟩ := G.exists_cut F θ p
  obtain ⟨P₁, V, V'⟩ := assoc U (rotate.2 (rotate.2 S₂))
  obtain ⟨B₂, W, W'⟩ := assoc U (rotate.2 S₁)
  have x₁ := le_best V l₁ (.mid V' (u₁.mono _) u) θ
  have x₂ := le_best W'.next (l.right W (l₁.mono _)) (high_shift (θ := θ - π).2 (u₁.mono _)) θ
  linarith [ρ.lin_add W θ]

theorem best_shift (θ E) : G.best θ (shift E) = G.best (θ + π) E := by
  refine congrArg sSup (Set.ext fun x => shift.surjective.exists₂.trans ?_)
  simp only [values, mem_ofPred_eq, tri_shift, low_shift, high_shift, lin_shift, lin_add_pi, sub_add_cancel, add_sub_cancel_right]

theorem best_nonneg (e : ρ.below θ E ≤ 0) : 0 ≤ G.best θ E := by
  have := G.pos
  have := G.le
  have l : G.Low θ zero 0 := by simpa [Low, mass_zero] using ρ.above_le_mass (θ - G.η) zero
  have u : G.High (θ - G.η) E 0 := by simpa [High]
  simpa [lin, Z_zero] using le_best (tri_zero E) l u θ

theorem lin_le_best (e : ρ.above θ E ≤ 0) : ρ.lin θ E ≤ G.best θ E := by
  have := G.pos
  have := G.le
  have l : G.Low (θ + G.η) E 0 := by simpa [Low]
  have u : G.High θ (shift zero) 0 := by simpa [High, mass_shift, mass_zero] using ρ.below_le_mass (θ + G.η) (shift zero)
  simpa using le_best (tri_zero E).next l u θ

theorem best_convex (E) {a b c : ℝ} (i : a ≤ b) (j : b ≤ c) (l : b ≤ a + G.η) (u : c ≤ b + G.η) :
    sin (c - a) * G.best b E ≤ sin (c - b) * G.best a E + sin (b - a) * G.best c E := by
  have := G.pos
  have := G.le
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨A, Q, T, l, u, e⟩ := G.exists_best b E (show 0 < ε / 12 by positivity)
  have : 0 ≤ sin (c - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have : 0 ≤ sin (c - b) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have : 0 ≤ sin (b - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have x := le_best T l u a
  have y := le_best T l u c
  linear_combination sin (c - a) * e + sin (c - b) * x + sin (b - a) * y + ρ.lin_three A a b c +
    ε / 4 * (2 * sin_le_one (c - a) + sin_le_one (c - b) + sin_le_one (b - a))

end Coarse

end SteinbergRankThree.Picard.Slices.Angles
