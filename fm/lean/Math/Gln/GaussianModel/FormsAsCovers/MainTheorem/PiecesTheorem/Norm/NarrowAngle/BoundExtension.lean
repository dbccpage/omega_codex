import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.NarrowAngle.Cutting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Transport.Turned
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Transport.Frame
open Robustness.Hodge (quarter exists_quarterKernelsImages sum_rk_quarter mass_le_ranks)
open FormsAsCovers.Shear (tw twZero)
open FormsAsCovers.Rate (Moves)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {g h : G} {δ c C K : ℝ} {μ ν : 𝔸.Mod R → ℝ}

variable (σ K μ) in
structure IsLocal : Prop where
  cut (θ X) : μ (σ.lo θ X) + μ (σ.hi θ X) ≤ K * μ X
  sum ⦃J X⦄ : σ.mass X = ∑ k ∈ J, σ.mass (quarter σ k X) → ∑ k ∈ J, μ (quarter σ k X) ≤ K * μ X

namespace IsLocal
variable (m : IsLocal σ K μ)
include m

theorem add (n : IsLocal σ K ν) : IsLocal σ K fun X => μ X + ν X :=
  ⟨fun θ X => by linarith [m.1 θ X, n.1 θ X], fun _ _ e => by rw [sum_add_distrib]; linarith [m.2 e, n.2 e]⟩

theorem mul (p : 0 ≤ c) : IsLocal σ K (c * μ ·) :=
  ⟨fun θ X => by grw [← mul_add, m.1, mul_left_comm], fun _ _ e => by grw [← mul_sum, m.2 e, mul_left_comm]⟩

theorem abs_le (K0 : 0 ≤ K) {τ : 𝔸.Mod R → ℝ} (add : TriAdditive τ) {p : 𝔸.Mod R → Prop} (cut : ∀ θ ⦃X⦄, p X → p (σ.lo θ X) ∧ p (σ.hi θ X))
    (le : ∀ ⦃φ X⦄, σ.Between φ (φ + 1 / 5) X → p X → |τ X| ≤ μ X) {E} (e : p E) : |τ E| ≤ K ^ 3 * μ E := by
  have wide (n : ℕ) ⦃φ X⦄ (b : σ.Between φ (φ + 2 ^ n / 5) X) (x : p X) : |τ X| ≤ K ^ n * μ X := by
    induction n generalizing φ X with
    | zero => simpa using le (by simpa using b) x
    | succ n ih =>
      have t := σ.isExt (φ + 2 ^ n / 5) X
      have : (0 : ℝ) < 2 ^ n := by positivity
      rw [pow_succ] at b
      grw [add t, abs_add_le, ih (φ := φ) ⟨t.above₁ b.1 (σ.above_hi ..), σ.below_lo ..⟩ (cut _ x).1,
        ih ⟨σ.above_hi .., t.below₃ (σ.below_lo ..) b.2.mono⟩ (cut _ x).2, ← mul_add, m.1, pow_succ, mul_assoc]
  obtain ⟨J, quarters⟩ := exists_quarterKernelsImages σ E
  grw [quarters τ (fun _ => add.zero) (fun _ => add.iso) fun _ c => add c.1, abs_sum_le_sum_abs, pow_succ, mul_assoc,
    ← m.2 (quarters σ.mass (fun _ => σ.mass_zero) (fun _ => σ.mass_iso) fun _ => σ.mass_cuts), mul_sum]
  exact sum_le_sum fun k _ => wide 2 ⟨(σ.between_slice ..).1, (σ.between_slice ..).2.mono (by linarith [pi_lt_d2])⟩ (cut _ (cut _ e).1).2

end IsLocal

variable [Module ℝ G] {A : Rich 𝔸} {z : Fin (r + 1) → ℂ}

theorem isFrame_rotate (f : Transport.IsFrame A h C σ) (φ : ℝ) : IsFrame A h C (σ.rotate φ) where
  one_le := f.one_le
  mass_le X := by rw [Stability.mass_rotate]; exact f.mass_le X
  le_mass X := by rw [Stability.mass_rotate]; exact f.le_mass X
  turns p d := ⟨fun θ X (b : σ.below (θ - φ) X) => show σ.below (_ - φ) _ from ((f.turns p d).below b).mono,
    fun θ X (a : σ.above (θ - φ) X) => show σ.above (_ - φ) _ from ((f.turns p d).above a).mono⟩
  cut {X _ Z θ _ _} s t (lo : σ.below (θ + 2 * π / 3 - φ) X) (hi : σ.above (θ - φ) Z) := f.cut s t lo.mono hi
  moves p l d := by rw [Stability.mass_rotate]; exact le_of_eq_of_le (by simp [Stability.rotate, ← mul_sub, ← sub_mul, Complex.norm_exp]) (f.moves p l d)

variable (r C) in
noncomputable irreducible_def sliceCostConst : ℝ := 4 * cutCostErrorConstant r C + 1 + C ^ 2 * (65 + 8 * C ^ 2 * slope r)

variable (f : IsSharp A h C z σ) (M : Moves 𝒜 .univ)
include f

theorem sum_size_le {J X} (e : σ.mass X = ∑ k ∈ J, σ.mass (quarter σ k X)) : ∑ k ∈ J, size h (quarter σ k X) ≤ C * (C * size h X) := by
  have := f.one_le
  grw [sum_le_sum fun _ _ => f.le_mass _, ← mul_sum, ← e, f.mass_le]

omit f in
theorem sliceCostConst_pos (one : 1 ≤ C) : 0 < sliceCostConst r C := by
  have := slope_pos r; have : 0 ≤ cutCostErrorConstant r C := le_trans (by positivity) (mul_sq_le_cutConstant_for_cost one)
  rw [sliceCostConst_def]; positivity

include M

theorem isLocal_size : IsLocal σ (sliceCostConst r C) (size h) := by
  have := slope_pos r; have one := f.one_le; have : 0 ≤ cutCostErrorConstant r C := le_trans (by positivity) (mul_sq_le_cutConstant_for_cost one)
  refine ⟨fun θ X => ?_, fun J X e => ?_⟩ <;> have := size_nonneg h X
  · have k := f.cut M (σ.isExt θ X) (σ.below_lo ..).mono (σ.above_hi ..)
    grw [← one_mul (size h _), k.size, ← one_mul (size h (σ.hi θ X)), (k.third (σ.isExt θ X)).size, sliceCostConst_def, ← sub_nonneg]; ring_nf; positivity
  grw [sum_size_le f e, sliceCostConst_def, ← sub_nonneg]; ring_nf; positivity

theorem isLocal_loss (p : 0 ≤ δ) (small : δ ≤ (20 * C)⁻¹) (d : Dom A (δ • h) g) (s) : IsLocal σ (sliceCostConst r C) fun X => loss h g s X + δ * size h X := by
  have := slope_pos r; have one := f.one_le; have : 0 ≤ cutCostErrorConstant r C := le_trans (by positivity) (mul_sq_le_cutConstant_for_cost one)
  have l : δ ≤ 1 := small.trans (inv_le_one_of_one_le₀ (by linarith))
  refine ⟨fun θ X => ?_, fun J X e => ?_⟩ <;> have := size_nonneg h X <;> have := loss_nonneg h g s X
  · have k := f.cut M (σ.isExt θ X) (σ.below_lo ..).mono (σ.above_hi ..)
    have t := k.third (σ.isExt θ X)
    rw [sliceCostConst_def]
    linarith only [k.loss s p l d, t.loss s p l d, mul_le_mul_of_nonneg_left k.size p, mul_le_mul_of_nonneg_left t.size p,
      le_mul_of_one_le_left (show 0 ≤ δ * size h X by positivity) (one_le_pow₀ (n := 2) one),
      show 0 ≤ (2 * cutCostErrorConstant r C + C ^ 2) * loss h g s X + C ^ 2 * (64 + 8 * C ^ 2 * slope r) * (loss h g s X + δ * size h X) by positivity]
  obtain ⟨Θ, -, same, tri, ext⟩ := exists_cone (𝔸 := 𝔸) (R := R) M g s
  have T := turns_of_rk (f.rk_on M)
  have three := pi_gt_three
  have T' : σ.Turns σ.toSlicing _ (π / 48) := (f.turns p d).mono (by grw [small]; field_simp; linarith)
  have lo {θ X} (b : σ.below θ X) : σ.below (θ + π / 24) (Θ X) := (tri X).below₃ (T.below b) ((T.below (T'.below b)).of_iso (M.onTw g X)).mono
  have hi {θ X} (a : σ.above θ X) : σ.above (θ - π / 24 - π) (Θ X) := (tri X).above₃ (T.above a) ((T.above (T'.above a)).of_iso (M.onTw g X)).mono
  have pr (φ X) : |σ.proj φ (Θ X)| ≤ C * slope r * (δ * size h X) := by
    have add := σ.proj_additive φ
    rw [← sub_eq_of_eq_add' (add (tri X)), f.proj_on, f.proj_on, add.iso (twZero rfl X)]
    exact abs_tw_le f.ample add (by positivity) (fun X => (Rate.Fast.abs_proj ..).trans (f.mass_le X)) p l d X
  have key (θ) : letI S := σ.slice θ (θ + π / 4) X; loss h g s S ≤ C * (8 * (σ.rk (θ + (π / 24 - π / 2)) (Θ X) + σ.rk (θ + (π / 24 - π / 2 + 1 / 2)) (Θ X) +
      C * slope r * (δ * size h S))) := by
    have rank (φ) (a : θ + (π / 24 - π / 2) ≤ φ) (b : φ ≤ θ + (π / 24 - π / 2) + 1 / 2) : σ.rk φ (Θ (σ.slice θ (θ + π / 4) X)) ≤ σ.rk φ (Θ X) := by
      grw [σ.rk_le₂ (ext (σ.cuts_lo (a := θ) (b := θ + π / 4) (by linarith) X).1.rot) φ, σ.rk_of_below (lo ((σ.below_lo θ X).shift (θ := θ - π) 1)),
        σ.rk_le₁ (ext (σ.isExt (θ + π / 4) X)) φ, σ.rk_of_above (hi (σ.above_hi ..)), add_zero, add_zero]
    have b := σ.between_slice θ (θ + π / 4) X
    grw [← same, f.le_mass, ← add_assoc θ _ (1 / 2)]
    gcongr
    linarith only [mass_le_ranks (θ := θ + (π / 24 - π / 2)) ⟨(hi b.1).mono, (lo b.2).mono⟩, rank _ le_rfl (by simp), rank _ (by simp) le_rfl,
      (abs_le.1 (pr (θ + (π / 24 - π / 2)) (σ.slice θ (θ + π / 4) X))).1, (abs_le.1 (pr (θ + (π / 24 - π / 2) + 1 / 2) (σ.slice θ (θ + π / 4) X))).1]
  grw [sum_add_distrib, sum_le_sum fun (k : ℤ) _ => key (k * (π / 4))]
  simp only [← mul_sum, sum_add_distrib]
  grw [sum_rk_quarter, sum_rk_quarter, sum_size_le f e, f.mass_le, same, sliceCostConst_def, ← sub_nonneg]; ring_nf; positivity

end FormsAsCovers.Summit.Transport.Turned
