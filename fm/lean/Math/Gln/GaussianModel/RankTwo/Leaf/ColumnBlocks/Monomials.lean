import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.MonomialSection

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {P α : Type} {w : α → Weight P} {E : P → K.Sub Unit} {X Y : Samp K P} {σ : K.Mod Unit}
  {a b p q H : α → ℝ} {x y : ℝ}

theorem Monomial.copy {w a q H} (h : Monomial w E y H a q σ) (g) : Monomial w (fun z => perm g (E z)) y H a q (move g σ) :=
  ⟨by simpa using h.le, by simpa using h.rk_eq, by simpa using h.above, by simpa using (gap_move g ..).trans_le h.below⟩

theorem Monomial.mono {w a p q H} (h : Monomial w E y H a p σ) (l : p ≤ q) : Monomial w E y H a q σ :=
  have := mul_le_mul_of_nonneg_right l (h.rk_eq ▸ rk_nonneg _)
  ⟨h.le, h.rk_eq, h.above.trans this, h.below.trans this⟩

theorem exists_rank_eq {H : ℝ} (l : σ ≤ ball 0) (r : rk (span σ) ≤ y + x) (m : y ∈ Set.Icc 0 1) (x₀ : 0 ≤ x) (H₀ : 0 ≤ H) :
    ∃ τ ≤ σ ⊔ ball H, rk (span τ) = y ∧ len σ (τ ⊔ ball H) ≤ H * x := by
  obtain h | h := le_total (rk (span σ)) y
  · obtain ⟨B, -, i, -, e⟩ := rich_top.exists_between (N' := span σ) (N := ⊤) (by simp) (by simp) le_top h (by simpa using m.2)
    exact ⟨σ ⊔ twist H (lat B), by grw [lat_le_ball]; simp, by simpa [i], by rw [len_of_le (by order)]; positivity⟩
  · obtain ⟨B, -, -, i, e⟩ := rich_top.exists_between (N' := ⊥) (N := span σ) (by simp) (by simp) bot_le (by simpa using m.1) h
    refine ⟨σ ⊓ sub B, by order, by simpa [i], ?_⟩
    have := Column.len_twist_values σ B H₀
    rw [sup_comm, ← len_inf_sup_twist _ _ H₀, exc, sup_of_le_left i, inf_comm] at this
    exact (len_mono_right σ (sup_le_sup_left (by simpa using (twist H).mono l) _)).trans (this.trans_le (by gcongr; linarith))

def HasMonomial (w : α → Weight P) (X : Samp K P) (y : ℝ) (H a q : α → ℝ) : Prop :=
  ∃ (E : _) (_ : HasLim E), sampledSystem₂ ⊤ E = X ∧ ∃ σ, ∀ j, Target (w j) E y ∧ Monomial (w j) E y (H j) (a j) (q j) σ

namespace HasMonomial

theorem mul (h : HasMonomial w X x H a p) (k : HasMonomial w Y y H b q) (H₀ : 0 ≤ H) : HasMonomial w (X * Y) (x * y) H (a + b) (p + q) := by
  obtain ⟨⟨A, _, rfl, σ, h⟩, E, _, rfl, τ, k⟩ := And.intro h k
  obtain ⟨g, S, -, o, s, o', t, e⟩ := exists_apart A E (fun _ : Unit => σ) fun _ : Unit => τ
  refine ⟨_, inferInstance, e, σ * move g τ, fun j => ?_⟩
  obtain ⟨⟨u, l, r, h₁, h₂⟩, v, l', r', k₁, k₂⟩ := And.intro (h j) ((k j).imp (·.copy g) (·.copy g))
  specialize s (); specialize t ()
  generalize move g τ = τ at *
  have := u.pos; have := v.pos
  refine ⟨v.sup o' o u, by simpa using mul_le_ball l l', ?_, ?_, ?_⟩
  · rw [← r, ← r', ← fibreRank_eq₂ σ, ← fibreRank_eq₂ τ, ← fibreRank_mul σ τ, fibreRank_eq₂ _ (by within [mul_le_ball l l'])]
  · have := v.gap_mul o' o u σ (ball (a j)) τ (ball (b j))
    rw [ball_mul_eq, twist_ball] at this
    exact this.trans (by grw [h₁, k₁]; simp; linarith)
  · have := v.gap_mul o' o u (ball (a j)) (σ ⊔ ball (H j)) (ball (b j)) (τ ⊔ ball (H j))
    rw [ball_mul_eq, twist_ball] at this
    exact (gap_mono le_rfl (sup_mul_sup_le s t l l' (H₀ j)) (by within [ball_le_mul (I := σ ⊔ ball (H j)) (J := τ ⊔ ball (H j)) le_sup_right le_sup_right])).trans
      (this.trans (by grw [h₂, k₂]; simp; linarith))

theorem pow (h : HasMonomial w X x H a p) (H₀ : 0 ≤ H) : ∀ n : ℕ, HasMonomial w (X ^ n) (x ^ n) H (n • a) (n • p)
  | 0 => have ⟨_, _, _, _, h⟩ := h
    ⟨fun _ => ⊥, inferInstance, rfl, ball 0, fun j => ⟨⟨by simp, (h j).1.mass, by simp⟩, le_rfl, by simp, by simp, by exact (gap_of_le (le_sup_of_le_left (by simp))).trans_le (by simp)⟩⟩
  | n + 1 => (pow h H₀ n).mul h H₀

theorem all [HasLim E] {n : ℕ} (h : HasMonomial w X x H a p) (k : HasMonomial w X x H 0 p) (H₀ : 0 ≤ H) (e : sampledSystem₂ ⊤ E = X ^ n) (l : ℕ) :
    ∃ σ, ∀ j, Monomial (w j) E (x ^ n) (H j) ((min l n : ℕ) * a j) (n * p j) σ := by
  have := (h.pow H₀ (min l n)).mul (k.pow H₀ (n - min l n)) H₀
  simp only [← pow_add, ← add_smul, Nat.add_sub_cancel' (min_le_right l n), ← e] at this
  obtain ⟨A, _, e, σ, m⟩ := this
  obtain ⟨g, rfl⟩ := exists_perm_of_eq e
  exact ⟨_, fun j => by simpa using (m j).2.copy g⟩

end HasMonomial
end RankTwoForms.Leaf.Near
