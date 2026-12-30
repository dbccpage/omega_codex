import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ApproximateEquations

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C₀ C ρ κ Λ c₁ c₂ : ℝ}

def HasFiniteCoveringDim {T : Type} [TopologicalSpace T] (E : Set T) : Prop := ∃ N₀, ∀ U : E → Set T, (∀ h, U h ∈ 𝓝 h.1) →
  ∃ (I : ℕ) (V : Fin (I + 1) → Set T) (colour : Fin (I + 1) → Fin N₀), IsColouring E V colour ∧ ∀ i, ∃ h, V i ⊆ U h

structure Loses (d : ℕ) (C Λ κ c₁ c₂ : ℝ) : Prop where
  error : (3 + 2 / C + (Λ + 1) / κ) ^ d < c₁ * (2 / C) ^ d + (3 + 2 / C + κ * (Λ + 1)) ^ d
  main : (5 + (1 + Λ / C) / κ) ^ d < c₂ * (Λ / C) ^ d

theorem eventually_loses (d : ℕ) (p : 0 < C) (p₁ : 0 < c₁) (p₂ : 1 < c₂) : ∀ᶠ Λ in atTop, ∀ᶠ κ in 𝓝 1, Loses d C Λ κ c₁ c₂ := by
  filter_upwards [eventually_gt_atTop 0, (((tendsto_id.const_div_atTop (6 * C)).add_const 1).pow d).eventually_lt_const (u := c₂) (by simpa)] with Λ pΛ h
  refine (Eventually.and (ContinuousAt.eventually_lt (by fun_prop (disch := simp)) (by fun_prop) (by simp; positivity))
    (ContinuousAt.eventually_lt (by fun_prop (disch := simp)) (by fun_prop) ?_)).mono fun _ h => ⟨h.1, h.2⟩
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right h (by positivity))
  rw [← mul_pow]; congr 1; dsimp; field_simp; ring

namespace Cells.Action
variable (a : 𝓒.Action S 𝔾)

structure Comes (y : Bool) (N : Space₂ S.sec) (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (m : ℝ≥0) (C t T μ : ℝ) : Prop where
  free : a.levels.IsFree y N Z m
  general {D₁ Dc D : ℝ × ℝ} (w : ℝ) : cond y D₁.2 D₁.1 ≤ w → Dc = bidegree y t (w + T / C) → D = bidegree y t (w + T) → a.levels.General N Z D₁ Dc D (.ofReal (μ / (T / C) ^ S.d))

def Carries (N : Space₂ S.sec) (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (m : ℝ≥0) (C Λ b μ : ℝ) : Prop := ∀ η > 0, ∃ ν, ∀ ε > 0, ∀ h : 𝓒.E, ∃ U ∈ 𝓝 h.1, ∃ δ > 0, ∃ Z₂ Z₃ X,
  N.RelationsFollowFrom Z Z₂ Z₃ X (b, 0) ∧ a.Comes false N Z₂ m C (5 * b) (Λ * b) μ ∧ a.Comes true N Z₃ m C (Λ * b) (4 * b) η ∧ a.levels.Like N X (𝓒.near S U δ ε (b, 2 * b)) ν m

theorem upper [IsDirectedOrder ℒ] (pure : S.IsPure) (small : 𝓒.IsSmall S C₀) (sharp : S.IsSharp K (𝓒.set ⊥) ρ κ) (thin : S.HasThinLayers K (𝓒.set ⊥))
    (dim : HasFiniteCoveringDim 𝓒.E) (pρ : 0 < ρ) (pC : 0 < C) (pΛ : 0 < Λ) (pκ : 0 < κ) (loss : Loses S.d C Λ κ c₁ c₂) (p₁ : 0 ≤ c₁) (p₂ : 0 ≤ c₂) :
    ∀ᶠ b in atTop, ∀ {N : Space₂ S.sec} {m Z Z₁} {μ₁ μ₂ : ℝ≥0}, N.IsSub Z → Z₁ ≤ Z → a.Comes true N Z₁ m C ((Λ + 1) * b) (2 * b) μ₁ → a.Carries N Z m C Λ b μ₂ → ∀ ε > 0,
      ∀ᶠ l in atTop, 𝓒.index l * N.colen Z (S.rels (𝓒.set l)) ((Λ + 1) * b, 5 * b) ≤ .ofReal (ρ * (c₂ * μ₂ + c₁ * μ₁) + ε) := by
  obtain ⟨N₀, dim⟩ := dim
  obtain ⟨r, big⟩ := exists_gt (ρ * (1 + 4 / C + Λ / κ) ^ S.d)
  have pr : 0 < r := big.trans' (by positivity)
  have ring := a.isRing pure small
  filter_upwards [eventually_gt_atTop 0, a.eventually_colength pure small sharp pΛ.le (by positivity) big,
    a.eventually_colength pure small sharp (by positivity) (by positivity) (mul_lt_mul_of_pos_left loss.main pρ),
    a.exists_layers pure small sharp thin (by positivity) (by positivity) pκ.le ((mul_lt_mul_of_pos_left loss.error pρ).trans_eq (mul_add ..))]
    with b pb len₃ len₂ layers N m Z Z₁ μ₁ μ₂ z le comes carry ε pε
  obtain ⟨η, pη, tiny⟩ := exists_pos_mul_lt pε (r / (4 / C) ^ S.d + 2 * m + 1)
  obtain ⟨ν, carry⟩ := carry η pη
  obtain ⟨L, total⟩ := (ring ((Λ + 1) * b, 5 * b)).finite
  obtain ⟨k, many⟩ := ENNReal.exists_nat_mul_gt (ENNReal.ofReal_pos.2 pη).ne' (b := L) (by simp)
  obtain ⟨ε', pε', layers⟩ := layers N₀ (k * ν)
  choose U nhds δ pδ Z₂ Z₃ X trade comes₂ comes₃ like using carry ε' pε'
  obtain ⟨I, V, _, col, sub⟩ := dim U nhds
  choose h sub using sub
  obtain ⟨i, least⟩ := Finite.exists_min (δ <| h ·)
  obtain ⟨J, _, _, 𝔪, piece, chain, few⟩ := layers col _ (pδ (h i))
  refine (Levels.eventually_le (𝒦 := fun j => 𝓒.near S (V (piece j)) (δ (h i)) ε' (b, 2 * b)) (E' := (b, 2 * b)) (n := k) (ν := ν) ring chain z le (trade <| h <| piece ·) comes.free
    (fun _ => (comes₂ _).free) (fun _ => (comes₃ _).free) (comes.general (3 * b) (show b + 2 * b ≤ _ by linarith) ?_ ?_) (fun _ => (comes₂ _).general b le_rfl ?_ ?_)
    (fun _ => (comes₃ _).general b le_rfl ?_ ?_) (fun _ => a.isLocal_near ..) (fun _ _ => Set.forall_mem_image.2 fun _ _ => ⟨⟨pb.le, by dsimp; positivity⟩, le_rfl⟩)
    (fun j g => (like _ g).mono fun l k 𝔞 x 𝔟 y D => (k 𝔞 x 𝔟 y D).imp fun _ k => ⟨⟨k.1.1.trans (Set.image_mono fun _ m =>
      ⟨m.1, (m.2.mono (least _) le_rfl).subset (𝓒.box_mono subset_rfl (sub _))⟩), k.1.2⟩, k.2⟩)
    (Real.toNNReal_pos.2 pη) (fun l => (total l).trans (many.le.trans (mul_le_mul_left le_self_add _))) (.of_forall (few _))
    (fun l => colength_eq (S := S) ▸ len₂ l) (fun l => colength_eq (S := S) ▸ len₃ l) (ENNReal.ofReal_pos.2 pη)).mono fun l k => k.trans ?_
  iterate 6 (simp only [bidegree, Bool.cond_true, Bool.cond_false]; ext <;> dsimp <;> ring1)
  rw [← ENNReal.ofReal.eq_1, ← ENNReal.ofReal_coe_nnreal (p := m)]
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (add_le_add le_rfl tiny.le))
  simp only [div_pow, mul_pow]; field_simp; ring

end Cells.Action
end FormsAsCovers.Blur.Diagonal
