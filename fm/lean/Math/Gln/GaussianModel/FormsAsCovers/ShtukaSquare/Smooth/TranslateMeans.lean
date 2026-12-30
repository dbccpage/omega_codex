import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Mixture

namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms
open scoped ENNReal

variable {𝔾 : Type} [Group 𝔾] {φ ψ : 𝔾 → ℝ≥0∞} {s t : ℝ≥0∞}

def InMean (φ : 𝔾 → ℝ≥0∞) (s : ℝ≥0∞) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (γ : I → 𝔾), ∀ g, ∑ i, φ (g * γ i) ≤ Fintype.card I * s

namespace InMean

theorem exists_le : InMean φ s → ∃ g, φ g ≤ s := fun ⟨_, _, _, _, h⟩ =>
  (ENNReal.exists_le_of_sum_le Finset.univ_nonempty (g := fun _ => s) ((h 1).trans (by simp))).elim fun _ h => ⟨_, h.2⟩

theorem mono : InMean φ s → (∀ g, ψ g ≤ φ g) → s ≤ t → InMean ψ t := fun ⟨I, _, n, γ, h⟩ a b =>
  ⟨I, _, n, γ, fun g => (Finset.sum_le_sum fun _ _ => a _).trans ((h g).trans (mul_le_mul_right b _))⟩

theorem mul (c : ℝ≥0∞) : InMean φ s → InMean (c * φ ·) (c * s) := fun ⟨I, _, n, γ, h⟩ =>
  ⟨I, ‹_›, n, γ, fun g => by grw [← Finset.mul_sum, h, mul_left_comm]⟩

theorem add_const (c : ℝ≥0∞) : InMean φ s → InMean (φ · + c) (s + c) := fun ⟨I, _, n, γ, h⟩ =>
  ⟨I, ‹_›, n, γ, fun g => by grw [Finset.sum_add_distrib, h]; simp [mul_add]⟩

end InMean

def Usually (φ : 𝔾 → ℝ≥0∞) (s : ℝ≥0∞) : Prop := ∀ ⦃I : Type⦄ [Fintype I] (γ : I → 𝔾), ∀ ε > 0, InMean (fun g => ∑ i, φ (g * γ i)) (Fintype.card I * s + ε)

namespace Usually

theorem exists_le (h : Usually φ s) {ε} (p : 0 < ε) : ∃ g, φ g ≤ s + ε := by simpa using (h (I := Unit) 1 ε p).exists_le

theorem const (s : ℝ≥0∞) : Usually (fun _ : 𝔾 => s) s := fun _ _ _ _ _ => ⟨Unit, inferInstance, inferInstance, 1, by simp⟩

theorem mono (h : Usually φ s) (l : s ≤ t) : Usually φ t := fun _ _ γ ε p => (h γ ε p).mono (fun _ => le_rfl) (by gcongr)

theorem add (h : Usually φ s) (k : Usually ψ t) : Usually (fun g => φ g + ψ g) (s + t) := fun I _ γ ε p => by
  obtain ⟨J, _, _, α, h⟩ := h γ _ (ENNReal.half_pos p.ne')
  obtain ⟨K, _, _, β, k⟩ := k (fun x : J × I => α x.1 * γ x.2) (Fintype.card J * (ε / 2)) (ENNReal.mul_pos (by simp) (ENNReal.half_pos p.ne').ne')
  refine ⟨K × J, inferInstance, inferInstance, fun x => β x.1 * α x.2, fun g => ?_⟩
  have a := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h (g * β x)
  have b := k g
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type, mul_assoc] at a b ⊢
  refine (add_le_add a b).trans_eq ?_
  conv_rhs => rw [← ENNReal.add_halves ε]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]; ring

end Usually

theorem Mixture.exists_mean {R ι : Type} [Sections R] [MulSemiringAction 𝔾 R] {p q : ι → R} {w : ι → ℝ} {Y : Space R} (sym : Y.Symmetric 𝔾) (h : Mixture 𝔾 p q)
    (m : ∀ i, p i ∈ sec R (w i)) : ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (γ : I → 𝔾), ∀ (g : 𝔾) {Y' : Space R} {T X}, Y'.Sources w T X →
      ∑ k, Y'.len (⨆ i, Y'.times ((g * γ k) • p i) (X i)) = Fintype.card I * Y'.len (⨆ i, Y'.times (g • q i) (X i)) := by
  induction h with
  | base g => exact ⟨Unit, inferInstance, inferInstance, fun _ => g, by simp [mul_smul]⟩
  | @mix E q q' h h' u a b i j =>
    obtain ⟨I, _, _, α, i⟩ := i; obtain ⟨J, _, _, β, j⟩ := j
    refine ⟨J × I ⊕ I × J, inferInstance, inferInstance, Sum.elim (α ·.2) (β ·.2), fun g Y' T X x => ?_⟩
    have e (i j) := sym.const g (u.const i j)
    have pass {s} (a : Passes E s) : Passes E (g • s) := fun i j => by simpa [e] using congrArg (g • ·) (a i j)
    have := congrArg ENNReal.toReal (Y'.len_mix u (pass <| a ·) (pass <| b ·) (x.kept · u)) |>.symm.trans
      (ENNReal.toReal_add (Y'.ne_top (x.iSup_le ((h.smul sym g).mem sym m))) (Y'.ne_top (x.iSup_le ((h'.smul sym g).mem sym m))))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← Space.len.eq_1] at this
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, i g x, j g x, smul_add, smul_mul', e]
    simp; linear_combination -(Fintype.card I * Fintype.card J : ℝ) * this

end FormsAsCovers.Blur
