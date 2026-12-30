import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.SiegelLemma
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.LimitLaw

noncomputable section

namespace FormsAsCovers.Blur.Thick.Slides
open Grand GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 FormsAsCovers.Blur.Gauss Lines GaussianFoundations.Lin.Sub
open GaussianFoundations hiding Spot red
open Far hiding res
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {σ ι : Type} [Finite ι] [Fintype σ] [DecidableEq σ] [Nonempty σ] {β : Set (GL (Fin n) 𝔸)} {γ : GL (Fin n) 𝔸} {C R a h δ : ℝ}

local notation "m" => Fintype.card σ

set_option maxHeartbeats 800000 in
variable (ι) in
theorem eventually_box (θ : Pos) (C0 : 0 < C) (R0 : 0 < R) (a0 : 0 < a) (h0 : 0 < h) (d0 : 0 < δ) (d1 : δ ≤ 1 / 20) (small : 2 * C * (2 * R) ^ n * (m * a) ≤ δ ^ 3 * θ)
    {S : Set Site} (c : S.Countable) : ∀ᶠ b in batchFilter L σ β γ C R, ∃ T K D, ∃ G > (0 : ℕ), Disjoint T S ∧ D = a * ((b.S.p : ℕ) * (b.S.p : ℕ) ^ b.v.level) ∧
      h / ((b.S.p : ℕ) ^ b.v.level * b.S.X ^ n) ≤ G / D ∧ Thin (matrices L) T .univ ((G : ℝ)⁻¹ ^ m) (m * D) (m * (2 * G / D)) 0 K ∧ IsFree (matrices L) b.S.p T ((G : ℝ)⁻¹ ^ m) K ∧
      ∀ (A X : L.Sub ι) j, On S A → |Gauss.corank₃ A - 1| ≤ 1 / 16 → 𝔼 k, 𝔼 i, (b.v.depth θ).miss (A ⊔ (K (b.S.right b.v b.Λ j k i)).pow ι) X ≤
        𝔼 i, 𝔼 x : σ → ZMod b.S.p, (b.v.depth θ).miss (A ⊔ (K fun j => ((x j).val + (b.S.p : ℕ) * b.Λ.h i j : ℤ)).pow ι) X + 70 * m * δ * (G : ℝ)⁻¹ ^ m := by
  have far : Tendsto (fun b => b.S.X ^ n) (batchFilter L σ β γ C R) atTop := (tendsto_pow_atTop (NeZero.ne n)).comp tendsto_side
  let E : ℝ := 4 * Nat.card ι * m ^ 2 / δ ^ 2 + 1
  have E1 : 1 ≤ E := le_add_of_nonneg_left (by positivity)
  filter_upwards [eventually_error_le d0, (tendsto_ratio.const_mul_atTop (mul_pos h0 a0)).eventually_ge_atTop 1, far.eventually_ge_atTop (2 * (h * a)),
    far.eventually_ge_atTop ((C / R ^ n + 8 * E * h * a / δ ^ 4) / δ)] with b err one big bigger
  have p0 := b.S.p.2.pos; have := b.S.one_le; have := θ.2; have := b.v.ε.depth_pos; have := (b.S.root b.v).depth_pos
  obtain ⟨G, lo, hi⟩ : ∃ G : ℕ, h * a * ((b.S.p : ℕ) / b.S.X ^ n) ≤ G ∧ G ≤ 2 * (h * a * ((b.S.p : ℕ) / b.S.X ^ n)) := ⟨_, Nat.le_ceil _, Nat.ceil_le_two_mul (by linarith)⟩
  have G1 := one.trans lo
  have G0 : 0 < G := Nat.one_le_cast.1 G1
  obtain ⟨T, K, count, off, thin, free⟩ := exists_cells σ (matrices L) (p := b.S.p) c (D := a * ((b.S.p : ℕ) * (b.S.p : ℕ) ^ b.v.level)) (by positivity) G0
    (Nat.cast_le.1 (hi.trans (by grw [← mul_assoc, big]; exact le_of_eq (by field_simp))))
  refine ⟨T, K, _, G, G0, off, rfl, by grw [← lo]; exact le_of_eq (by field_simp), thin, free, fun A X j o rank => ?_⟩
  replace o := On.mono o off.subset_compl_left
  rw [abs_le] at rank
  have A0 : 0 < Gauss.corank₃ A := by linarith
  have room : b.S.B + 4 * (E * G) / δ ^ 4 ≤ δ * b.S.p := by
    have := b.S.box.2
    grw [← b.S.side.1, ← le_div_iff₀ (by positivity)] at this
    rw [div_le_iff₀ d0, ← div_le_iff₀' (by positivity)] at bigger
    grw [this, hi]; exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right bigger (by positivity))
  have fits : Fits (b.v.depth θ) (b.S.root b.v) b.S.B (m * (a * ((b.S.p : ℕ) * (b.S.p : ℕ) ^ b.v.level))) (E * G) δ := by
    refine ⟨by positivity, one_le_mul_of_one_le_of_one_le E1 G1, d0, d1, ?_, room.trans (mul_le_of_le_one_left (by positivity) (by linarith))⟩
    dsimp only [Spot.depth, Spot.unit]
    calc _ ≤ C * (2 * R) ^ n * (m * a) * b.S.B * (b.S.p : ℕ) ^ b.v.level * (b.S.X ^ n * (b.S.root b.v).depth) := by
          nth_grw 1 [b.S.box.1]; grw [b.S.side.2]; exact le_of_eq (by ring)
      _ ≤ _ := by
        grw [show C * (2 * R) ^ n * (m * a) ≤ δ ^ 3 * θ / 2 by linarith, show b.S.X ^ n * (b.S.root b.v).depth ≤ _ from (b.S.exists_root b.v).choose_spec.2]; exact le_of_eq (by ring)
  have ruled : (relax b.Λ err).Ruled (matrices L) (b.S.root b.v) _ _ (E * G) fun x => A ⊔ (K x).pow ι := fun _ _ _ _ => thin.isPencil_sup count o (by positivity) (by positivity) (by
    grw [← show 1 / 2 ≤ Gauss.corank₃ A by linarith, ← show 4 * Nat.card ι * m ^ 2 / δ ^ 2 ≤ E by simp [E]]; exact le_of_eq (by field_simp; ring)) ..
  have q0 : 0 < (G : ℝ)⁻¹ ^ m * Gauss.corank₃ A := by positivity
  have eq (x) : (b.v.depth θ).miss (A ⊔ (K x).pow ι) X = (G : ℝ)⁻¹ ^ m * Gauss.corank₃ A * (b.v.depth θ).defect ((G : ℝ)⁻¹ ^ m * Gauss.corank₃ A) (A ⊔ (K x).pow ι) X := by
    rw [Depth.defect, min_eq_left, mul_div_cancel₀ _ q0.ne']
    grw [div_le_one q0, Depth.miss_le, corank_sup_pow (On.indep_compl (thin.on _) o).symm, (thin.rank trivial).2]
  have sum := ruled.sum_le q0 fits X (le_of_add_le_of_nonneg_left room (by positivity)) (b.S.grid.box j)
  have zero (x i) : (b.S.root b.v).point ((relax b.Λ err).lift x i) 0 = fun j => (((x j).val + (b.S.p : ℕ) * b.Λ.h i j : ℤ) : Qbar) := by ext; simp [Root.point, Lifts.lift]
  have B0 := (box_pos b.S).1
  rw [← div_le_iff₀' (by positivity), show (b.S.B : ℝ) ^ m = Fintype.card (σ → Fin b.S.B) by simp, ← Fintype.expect_eq_sum_div_card] at sum
  simp only [zero] at sum; simp only [eq, ← mul_expect]
  refine (mul_le_mul_of_nonneg_left sum q0.le).trans ?_
  rw [mul_add, expect_comm, add_le_add_iff_left]
  nlinarith [show 0 ≤ m * δ * (G : ℝ)⁻¹ ^ m by positivity]

end FormsAsCovers.Blur.Thick.Slides
