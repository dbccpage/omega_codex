import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SubquotientRanks

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open QuaternionForms RamanujanBound Filter Topology Finset
open scoped ENNReal

section
variable {ι : Type} (𝒰 : Ultrafilter ι) {R V : ι → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] [∀ i, Gauged (R i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (R i) (V i)]
  (X₀ X₁ X : ∀ i, Submodule (R i) (V i)) {Y₀ Y₁ Y : ∀ i, Submodule (R i) (V i)}

structure Between : Prop where
  low : gap 𝒰 X₀ X = 0
  high : gap 𝒰 X X₁ = 0

variable {𝒰 X₀ X₁ X}

theorem gap_le_of_null (x : gap 𝒰 X X₁ = 0) (y : gap 𝒰 Y₀ Y = 0) : gap 𝒰 X Y ≤ gap 𝒰 X₁ Y₀ :=
  (gap_triangle X X₁ Y).trans (by simpa [x, y] using gap_triangle (𝒰 := 𝒰) X₁ Y₀ Y)

theorem Between.sup (h : Between 𝒰 X₀ X₁ X) (k : Between 𝒰 X₀ X₁ Y) : Between 𝒰 X₀ X₁ (X ⊔ Y) :=
  ⟨bot_unique ((gap_mono le_rfl le_sup_left).trans h.1.le), by simpa [h.2, k.2] using gap_sup_le (𝒰 := 𝒰) X X₁ Y⟩

theorem Between.mem (h : Between 𝒰 X₀ X₁ X) (k : Between 𝒰 Y₀ Y₁ Y) (fin : gap 𝒰 X₁ Y₀ ≠ ∞) :
    gap 𝒰 X Y ≠ ∞ ∧ (gap 𝒰 X Y).toReal ∈ Set.Icc (gap 𝒰 X₀ Y₁).toReal (gap 𝒰 X₁ Y₀).toReal :=
  have l := gap_le_of_null h.2 k.1
  have top := ne_top_of_le_ne_top fin l
  ⟨top, ENNReal.toReal_mono top (gap_le_of_null h.1 k.2), ENNReal.toReal_mono fin l⟩
end

namespace Subs
variable {ι : Type} {𝒰 : Ultrafilter ι} {r N : ℕ} {L : ι → Ranks.Stage r} [∀ i, Gauged (L i).c.R] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (L i).c.R (V i)]
  {φ : ∀ i, (L i).B →+* Module.End (L i).c.R (V i)} {A C A' C' : Subs φ} {σ : (∀ i, (L i).Mod) → ℝ} {δ : ℝ}

theorem rank_between (h : Ranks.IsRank 𝒰 N σ) (unit : ∀ i, (L i).κ.unit = ∅) (a : ∀ i, (A i).IsFinite) (a' : ∀ i, (A' i).IsFinite)
    (near : ∀ n ∈ Icc 1 N, ∃ X₀ X₁ Y₀ Y₁, gap 𝒰 X₁ Y₀ ≠ ∞ ∧ (gap 𝒰 X₁ Y₀).toReal ≤ (gap 𝒰 X₀ Y₁).toReal + δ ∧
      (Between 𝒰 X₀ X₁ (nth A n) ∧ Between 𝒰 Y₀ Y₁ (nth C n)) ∧ Between 𝒰 X₀ X₁ (nth A' n) ∧ Between 𝒰 Y₀ Y₁ (nth C' n)) :
    |σ (sp A C) - σ (sp A' C')| ≤ 4 * N ^ 2 * δ := by
  choose X₀ X₁ Y₀ Y₁ fin small x y using near
  have steady (A : Subs φ) : A.IsSteady := fun i => by simp [unit]
  have fit {A C : Subs φ} (a : ∀ i, (A i).IsFinite) (b : ∀ n m, Between 𝒰 (X₀ n m) (X₁ n m) (nth A n) ∧ Between 𝒰 (Y₀ n m) (Y₁ n m) (nth C n)) : Fit 𝒰 N A C :=
    ⟨steady _, steady _, a, fun n m => ((b n m).1.mem (b n m).2 (fin n m)).1⟩
  have join (n m) : Between 𝒰 (X₀ n m) (X₁ n m) (nth (A ⊔ A') n) ∧ Between 𝒰 (Y₀ n m) (Y₁ n m) (nth (C ⊔ C') n) := ⟨(x n m).1.sup (y n m).1, (x n m).2.sup (y n m).2⟩
  have key {B D : Subs φ} (f b) (l : B ≤ A ⊔ A') (k : D ≤ C ⊔ C') := (rank_near (u := fun _ => .id) h (fit (A := B) (C := D) f b) (fit (A := A ⊔ A') (fun i => (a i).sup (a' i)) join)
    (fun _ _ _ => rfl) (fun i D => (Submodule.map_id _).trans_le (l i D)) fun i D => (Submodule.map_id _).trans_le (k i D)).trans <|
    mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ (2 * δ) fun n m => by
      simp only [error, Submodule.map_id]
      linarith [small n m, ((b n m).1.mem (b n m).2 (fin n m)).2.2, ((join n m).1.mem (join n m).2 (fin n m)).2.2, ((b n m).1.mem (join n m).2 (fin n m)).2.1]) N.cast_nonneg
  refine (dist_triangle_right (α := ℝ) ..).trans ((add_le_add (key a x le_sup_left le_sup_left) (key a' y le_sup_right le_sup_right)).trans_eq ?_)
  simp; ring

end Subs
end FormsAsCovers.Summit.Robustness
