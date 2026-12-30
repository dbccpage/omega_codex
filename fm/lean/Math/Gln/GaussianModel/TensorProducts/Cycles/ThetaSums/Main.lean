import Gln.GaussianModel.TensorProducts.Cycles.ThetaSums.Terms

namespace GaussianTensorProducts.Cycle
open Grand Grand.𝔸 Grand.Limit

theorem exists_waves (n : ℕ) : ∃ e : ℕ, ∀ {ι : Type} {R H α η : ι → ℝ} {N : ι → ℕ} {S} {W : ι → GL (Fin n) 𝔸 → ℂ}, Series R N S H α W → Bounded R H →
    (Bounded R fun i => (N i : ℝ)) → (Bounded R fun i => (η i)⁻¹) → (∀ i, N i ≠ 0 ∧ 0 ∉ S i ∧ 0 < η i) →
    ∃ (ρ : _) (ε : _) (s : ι → Finset ℕ) (a : ι → ℕ → FramedWhittakerWeight n), Nested n R η ρ ε ∧ (Bounded R fun i => ((s i).card : ℝ)) ∧
      (∀ i, ∀ b ∈ s i, (a i b).From (N i) (S i) ((N i * big (H i)) ^ e) (η i) (W i)) ∧
      (Bounded (fun x : Σ i, s i => R x.1) fun x => (a x.1 x.2).coeff) ∧
      Waves (fun x : Σ i, s i => R x.1) (fun x => 2 * N x.1) (fun x => ρ x.1) (fun j x => ε j x.1) (fun j x => (a x.1 x.2).m j) (fun j x => (a x.1 x.2).φ j) ∧
      ∀ B, Bounded R B → ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i g k, IsSmall (B i) g → |position (Chain.join g k) - α i| ≤ 1 / 3 →
        ‖poincare (W i) (Chain.join g k) - ∑ b ∈ s i, (a i b).eval (Chain.join g k)‖ ≤ δ i := by
  obtain ⟨e, le⟩ := exists_le_big_pow (2 * (n + 1) ^ 2)
  refine ⟨e + 2, fun {ι R H α η N S W} w high low fine ok => ?_⟩
  obtain ⟨ρ, ε, J, _, a, nested, few, point, size, waves, near⟩ := Sample.exists_terms (B := fun i => (N i * big (H i)) ^ (e + 2)) w high low fine ok fun i => by
    have := big_pos (H i)
    grw [le (H i), mul_pow, ← le_self_pow₀ (Nat.one_le_cast_iff_ne_zero.2 (ok i).1) (by simp)]; apply le_of_eq; ring
  let f i (b : Finset.range (Fintype.card (J i))) : J i := (Fintype.equivFin _).symm ⟨b, Finset.mem_range.1 b.2⟩
  obtain ⟨c, h⟩ : ∃ c : ι → ℕ → FramedWhittakerWeight n, ∀ i b, c i (Subtype.val b) = a i (f i b) :=
    ⟨fun i b => if m : _ then a i (f i ⟨b, m⟩) else ⟨0, 1, 1, 0, 0⟩, fun i b => dite_eq_left b.2⟩
  let g := Sigma.map id f
  have comp {M ρ} {φ : _ → Test (Fin n) ℝ} (h : Confined (fun x : Σ i, J i => R x.1) M ρ φ) : Confined (R ·.1) (M ∘ g) (ρ ∘ g) (φ ∘ g) :=
    ⟨fun _ => h.level _, fun k => (h.seminorm k).comp g, let ⟨_, x, y⟩ := h.tail; ⟨_, x.comp g, fun _ => y _⟩⟩
  refine ⟨ρ, ε, fun i => .range (Fintype.card (J i)), c, nested, by simpa, fun i b m => h i ⟨b, m⟩ ▸ point .., by simp only [h]; exact size.comp g, ?_,
    fun B b => (near B b).imp fun δ => .imp_right fun l i t k s p => ?_⟩
  · simp only [h]
    exact ⟨fun j => comp (waves.confined j), let ⟨_, x, y⟩ := waves.peak; ⟨_, x.comp g, fun j b => y j (g b)⟩,
      fun j p => let ⟨_, x, y⟩ := waves.major j p; ⟨_, comp x, fun b => y (g b)⟩⟩
  rw [Finset.sum_range, Fintype.sum_equiv (Fintype.equivFin _).symm _ (fun b => (a i b).eval (Chain.join t k)) fun b =>
    congrArg (FramedWhittakerWeight.eval · _) (h i ⟨b, Finset.mem_range.2 b.2⟩)]
  exact l i t k s p

end GaussianTensorProducts.Cycle
