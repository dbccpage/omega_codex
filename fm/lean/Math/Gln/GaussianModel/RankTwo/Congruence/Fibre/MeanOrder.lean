import Gln.GaussianModel.RankTwo.Leaf.Columns.KernelSystems
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Proportion

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Leaf Leaf.Column Rows
open Lattices hiding move Lat
variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Leaf.Line τ F} {𝓛 : Leaf 𝒜} {P : Type}

theorem exists_layer (w : Weight P) (A : P → K.Sub Unit) (Z : K.Sub Unit) {n : ℕ} (p : 0 < n) :
    ∃ k : ℝ, (w fun z => len (ball k) (lat Z ⊔ ball (k + 1) ⊔ sub (A z))) ≤ w fun z => exc ⊤ (A z) - excMod n Z (A z) := by
  have sum (z) (n : ℕ) : ∑ k ∈ .range n, len (ball k) (lat Z ⊔ ball (k + 1) ⊔ sub (A z)) = len (ball 0) (lat Z ⊔ ball n ⊔ sub (A z)) := by
    induction n with
    | zero => rw [Nat.cast_zero, Finset.sum_range_zero, sup_right_comm, ← len_inf, inf_of_le_left le_sup_right, len_self]
    | succ n h =>
      have l : (ball (n + 1) : K.Mod Unit) ≤ ball n := ball_le_ball (by linarith)
      have e : ball n ⊔ (lat Z ⊔ ball (n + 1) ⊔ sub (A z)) = lat Z ⊔ ball n ⊔ sub (A z) := by rw [← sup_assoc, sup_left_comm, sup_of_le_left l]
      rw [Finset.sum_range_succ, h, Nat.cast_succ, len_eq_of_le_left (ball_le_ball n.cast_nonneg) (lat Z ⊔ ball (n + 1) ⊔ sub (A z)), e]
  have all (z) : len (ball 0) (lat Z ⊔ ball n ⊔ sub (A z)) = n * (exc ⊤ (A z) - excMod n Z (A z)) := by
    have a := Tube.len_twist_values (ball 0) (A z) (n.cast_nonneg (α := ℝ))
    rw [twist_ball, add_zero, span_ball, len_eq_of_le_left (lat_le_ball Z) _] at a
    rw [excMod, mul_sub, mul_div_cancel₀ _ (by positivity), sup_assoc, sup_comm (sub _)]; linarith
  obtain ⟨k, -, h⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 p.ne')
    (f := fun k : ℕ => w fun z => len (ball k) (lat Z ⊔ ball (k + 1) ⊔ sub (A z))) (g := fun _ => w fun z => exc ⊤ (A z) - excMod n Z (A z))
    (by rw [← w.map_sum]; simp only [sum, all, Weight.const_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_rfl])
  exact ⟨k, h⟩

variable {T : Setting K 𝓛} {X : Marked 𝓛} {Z : F.Sub Unit} {r m η δ : ℝ} {ν o e : G → ℝ}

theorem typed (link : T.O.Linked) (sized : T.Sized X r ν) (tame : Tame o) (off : On 𝒜.sitesᶜ Z) (m0 : 0 ≤ m) (bdd : Bdd e) (e0 : ∀ g, 0 ≤ e g)
    (small : mean T.𝒰 e ≤ η * r) (short : ∀ g, X.shortOf Z m g ≤ r * (m - o g) + e g) (tν : Tame ν)
    (loss : ∀ᶠ θ in atTop, ((mean T.𝒰).prod (ultrafilterLimitMean (T.S.point T.ρ)) fun z => exc (T.V.emb Z) (T.V.tube X z) - excMod θ (T.V.emb Z) (T.V.tube X z)) ≤ δ)
    (gen : (m + 1) * (r - ((mean T.𝒰).prod (ultrafilterLimitMean (T.S.point T.ρ))).share (fun z => X.fn z.1 z.2) Z + δ) ≤ η * r) :
    T.Typed X r o η (lat (T.V.emb Z)) := by
  have sys := sized.system' tν
  refine ⟨by within, tame, Z, m, m0, by simp, ?_, ?_⟩
  · have t : Tame (T.order X Z m) := by simpa only [← Setting.orderOf_tube X 1, perm_one] using sys.tame_order Z m0
    refine ((mean T.𝒰).mono (g := fun g => m * |X.r g - r| + e g) fun g => max_le (by positivity [e0 g]) ?_).trans (by simpa [sized.rank])
    have := link.orders X g off m0
    simp only [Setting.order]; nlinarith [short g, neg_abs_le (X.r g - r)]
  obtain ⟨n, l, p⟩ := ((tendsto_natCast_atTop_atTop.eventually loss).and (eventually_gt_atTop 0)).exists
  obtain ⟨k, h⟩ := exists_layer ((mean T.𝒰).prod (ultrafilterLimitMean (T.S.point T.ρ))) (T.V.tube X) (T.V.emb Z) p
  have top : ((mean T.𝒰).prod (ultrafilterLimitMean (T.S.point T.ρ)) fun z => exc ⊤ (T.V.tube X z)) = r := by
    simp only [Weight.prod_apply, ultrafilterLimitMean_eq (sys.tendsto (T.generic T.ρ) _)]; simpa using sys.mean_mul fun _ => 1
  refine ⟨k, le_trans (mul_le_mul_of_nonneg_left (le_trans h ?_) (by positivity)) gen⟩
  rw [Weight.map_sub] at l ⊢
  have := Weight.share_emb ((mean T.𝒰).prod (ultrafilterLimitMean (T.S.point T.ρ))) T.V.emb.toEmb (fun z => X.fn z.1 z.2) Z
  rw [← this, top]; simp only [Weight.share, Place.tube] at l ⊢; linarith

end RankTwoForms.Congruence.Fibre
