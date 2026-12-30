import Gln.GaussianModel.RankTwo.Points.Grid.OrdinaryGridRing

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations Maass Filter Topology TensorProduct Function

variable {K : Lin} [Tensor K] [ValuedField K] {B : Base} {S S' : Set Site} {M n : ℕ}

abbrev Var.side (a : Var B M) (y : Fin n → B.J → ℕ) (j : B.J) : Side n := ⟨a.ℓ j, a.Q j / n, (y · j)⟩

theorem Var.eventually_good (a : Var B M) {y : Fin n → B.J → ℕ} (p : 0 < n) (h : ∀ᶠ j in B.𝒱, Injective fun r => (y r j : ZMod (B.p j))) :
    ∀ᶠ j in B.𝒱, (a.side y j).Good (B.nat (2 * (M / n)) j) (B.p j) := by
  have := a.pos
  filter_upwards [h, B.eventually_lt (a.ratio_order n) (B.ratio_nat (w := 2 * (M / n))) (lt_two_mul_self (by positivity))] with j h l
  exact ⟨a.level j, mod_cast (div_le_iff₀' (mod_cast a.level_pos j)).1 l.le, h⟩

variable (K B S S' M) in
structure Pair where
  (a b : Var B M)
  fst : Rep K B a.Block S
  snd : Rep K B b.Block S'
  both : Rep K B (fun j => a.Block j ⊗[LocalRingAtPrime (B.p j)] b.Block j) (S ∪ S')
  disjoint : Disjoint S S'
  isProd : both.IsProd fst snd

namespace Pair
variable (E : Pair K B S S' M) (y x : Fin n → B.J → ℕ)

protected abbrev Plot := Plot (fun j => E.a.Block j ⊗[LocalRingAtPrime (B.p j)] E.b.Block j) (E.a.side y) (E.b.side x) (M / n) ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)

variable {y x} in
theorem nonempty_plot (p : 0 < n) (h : ∀ᶠ j in B.𝒱, Injective fun k => ((Sum.elim y x k j : ℕ) : ZMod (B.p j))) : Nonempty (E.Plot y x) := by
  have : ∀ᶠ j in B.𝒱, ∃ Z : _ → _ → Submodule _ (E.a.Block j ⊗[LocalRingAtPrime (B.p j)] E.b.Block j),
      Nonempty (Net (B.nat (2 * (M / n)) j) (B.p j) (E.a.side y j) (E.b.side x j) Z) := by
    filter_upwards [h, E.a.eventually_good (y := y) p (h.mono fun _ h => h.comp Sum.inl_injective),
      E.b.eventually_good (y := x) p (h.mono fun _ h => h.comp Sum.inr_injective)] with j h a b
    exact exists_net a b (fun r c => h.ne (Sum.inl_ne_inr (a := r) (b := c))) (by simpa using Nat.mul_le_mul (Nat.mul_div_le ..) (Nat.mul_div_le ..))
  obtain ⟨Z, h⟩ := skolem.1 this; have := E.a.pos
  exact ⟨fun r c j => Z j r c, h, by positivity, E.a.ratio_order n, E.b.ratio_order n, by
    simpa [div_mul_div_comm] using (E.a.tendsto_order n).mul (E.b.tendsto_order n)⟩

end Pair
end RankTwoForms.Points.Grid
