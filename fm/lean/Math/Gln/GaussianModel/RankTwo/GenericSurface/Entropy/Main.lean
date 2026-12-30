import Gln.GaussianModel.RankTwo.GenericSurface.Entropy.Weights
import Gln.GaussianModel.RankTwo.GenericSurface.Entropy.FewRowsShortDirections

noncomputable section
namespace RankTwoForms.Planes.Rules
open GaussianFoundations Maass Lattices Finset
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W)

theorem entropy : ∃ C : ℕ, ∀ {α κ : Type} [Fintype α] [Finite κ] (m : α → Member) (D : Fin 2 → ℝ) (K : ℝ), 2 ≤ K → Fintype.card α ≤ K →
    (∀ i, 1 ≤ D i ∧ Real.log (D i) ≤ K) → (∀ a, size (m a).g ≤ K ∧ ∀ i, (m a).scale i ∈ Set.Icc 1 (D i)) →
    ∃ ξ > 0, ∀ {ω} {Φ : (α → Problem) → L.Sub κ}, Y.Weighted ω Φ → (∀ P, Nat.card κ - rk (Φ P) ≤ ω) → ∀ {n} (B : Fin n → G) {s w},
      (∀ j a, Y.ex ((m a).problem ⟨B j, s, w, 0⟩) ≤ ξ) →
      Nat.card κ - rk (univ.inf fun j => Φ fun a => (m a).problem ⟨B j, s, w, 0⟩) ≤ ω * (n / K + D 0 * D 1 * K ^ C) := by
  obtain ⟨N₀, beyond⟩ := Filter.eventually_atTop.1 Entropy.eventually_beyond
  obtain ⟨c, large⟩ := pow_unbounded_of_one_lt ((2179 + N₀) * Y.C) one_lt_two
  refine ⟨(c + 4) * (20 * fldDeg + 12), fun {α κ} _ _ m D K two card hD hm => ?_⟩
  have one := Y.one_le
  have := (hD 0).1
  have := (hD 1).1
  obtain ⟨η, o, e⟩ : ∃ η > 0, η = (33 * K ^ 2)⁻¹ := ⟨_, by positivity, rfl⟩
  refine ⟨2 * η ^ 2, by positivity, fun {ω Φ} weight cork n B s w ex => ?_⟩
  have := weight.pos
  obtain rfl | _ := eq_zero_or_neZero n
  · simp; positivity
  have l : K ≤ Y.C * K ^ 4 := by grw [← one, one_mul]; exact le_self_pow₀ (by linarith) (by simp)
  obtain ⟨N, lo, hi⟩ : ∃ N : ℕ, (2178 + N₀) * Y.C * K ^ 4 ≤ N ∧ N < (2178 + N₀) * Y.C * K ^ 4 + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  replace hi : N ≤ K ^ (c + 4) := by rw [pow_add]; nth_grw 1 [← two, ← large]; linarith
  have N0 := N₀.cast_nonneg (α := ℝ)
  specialize beyond N (Nat.cast_le.1 (by nlinarith : (N₀ : ℝ) ≤ N))
  replace lo : 2178 * Y.C * K ^ 4 ≤ N := by nlinarith
  have le : K ≤ N := by linarith
  have i := ((weight.isTest_inf (β := Fin n)).isCongruenceLipschitz_score o (e ▸ inv_le_one_of_one_le₀ (by nlinarith))).of_le (h' := (N : ℝ)⁻¹) (inv_pos.2 (by linarith))
    (by grw [← lo, e]; exact le_of_eq (by field))
  rw [zero_div] at i
  obtain ⟨J, _, Q, j, few, A⟩ := Entropy.exists_few_directions (c := ⟨B, s, w⟩) i (by linarith) (Nat.cast_le.1 (card.trans le)) (fun i => (hD i).imp_right le.trans')
    (fun a => (hm a).imp_left le.trans') beyond
  have rank : Nat.card κ - rk (univ.inf fun i => Φ (Q (j i))) ≤ D 0 * D 1 * K ^ ((c + 4) * (20 * fldDeg + 12)) * ω := by
    have := exc_finsetInf_le_sum₂ univ (fun _ => ⊤) fun j => Φ (Q j)
    simp only [inf_top, exc, top_sup_eq, rk_top] at this
    grw [← Finset.le_inf fun i _ => inf_le (f := fun j => Φ (Q j)) (mem_univ (j i)), this, cork, pow_mul, ← hi, ← few]
    simp
  have sum : ∑ z, Y.ex (Rows.array ⟨B, s, w⟩ (Entropy.table m) z) ≤ _ := sum_le_card_nsmul _ _ _ fun z _ => ex z.1 z.2
  have pos := sum_nonneg (s := univ) fun (z : Fin n × α) _ => Y.ex_nonneg (Q (j z.1) z.2)
  have cost : η * (17 * n * Fintype.card α + 16 * n + 16) ≤ n / K := by
    grw [card, e]; field_simp; nlinarith [(Nat.one_le_cast (α := ℝ)).2 (NeZero.pos n)]
  simp only [score, Rows.array, Entropy.table, Rows.problem_inr, Member.problem_mk, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul] at A sum ⊢
  linear_combination (norm := (apply le_of_eq; field)) ω * η * A + ω / (2 * η) * (sum + pos) + rank + ω * cost

theorem hasEntropy : Y.HasEntropy := by
  obtain ⟨C, H⟩ := Y.entropy
  refine ⟨4 * C + 3, fun α _ p m D K d two card hD hm n => ?_⟩
  have l : K ≤ K ^ 4 := le_self_pow₀ (by linarith) (by simp)
  obtain ⟨ξ, o, H⟩ := H (κ := Unit) m D _ (two.trans l) (card.trans l) (fun i => (hD i).imp_right l.trans') fun a => (hm a).imp_left l.trans'
  obtain ⟨w, r⟩ := Weighted.finsetSup (Y := Y) (q := 2⁻¹) (ω := 2) (Φ := fun a P => perm (p a) (Y.val (P a)))
    (fun a => by simpa using (Y.weighted_entry a).copy (p a)) (by norm_num [Y.rk_val]) (fun a _ => On.image (Y.on _) (p a)) d (by simp) two_pos univ
  refine ⟨ξ, o, fun B _ _ e => ?_⟩
  have := H w (fun P => by rw [Nat.card_unique, Nat.cast_one, r]; exact le_mul_of_one_le_right (by positivity) (by norm_cast; omega)) B e
  have k : (Fintype.card α + 1) * 2 ≤ K ^ 3 := by nlinarith [mul_le_mul two two (by simp) (by linarith)]
  rw [Nat.card_unique, Nat.cast_one, card_univ] at this
  refine this.trans ?_
  have := (hD 0).1
  have := (hD 1).1
  grw [k, inv_pow]
  exact le_of_eq (by field)

end RankTwoForms.Planes.Rules
