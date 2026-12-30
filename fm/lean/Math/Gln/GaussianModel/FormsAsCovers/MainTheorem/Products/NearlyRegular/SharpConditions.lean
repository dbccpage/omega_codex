import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.ChangeOfAxes

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Transport.Frame

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw twAdd twZero)
open FormsAsCovers.Tests.Mods (raises_nsmul lowers_of_raises)
open Hall.Angles.Ordinary (ideal idealBound good_rotate action h₀ h₀_shift Computes centralSectionMatrices)
open Hall.Angles.Regular (jet speed speed_nonneg)

theorem sharp_of_uniform {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
    {𝔸 𝔸' : Axes 𝒜 r} [Ring R] [Algebra ℚ R] [BigLength R] [Same 𝔸 𝔸'] (A : Rich 𝔸) (A' : Rich 𝔸') (am : IsAmple A 𝔸'.h) {C K : ℝ}
    {τ : Stability (A'.divisible.setting R one_pos).D}
    (good : Hall.Angles.Regular.Good τ (ideal r) (idealBound r)) (mass : ∀ X : 𝔸'.Mod R, τ.mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * τ.mass X)
    (narrow : ∀ b (X : 𝔸'.Mod R), Lacks ⟨A', ⟨R⟩⟩ b K X → Side τ (-(2 * (r + 1) * π)) (1 / 10) X b)
    (computes : ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∀ ζ > 0, ∃ V : Hall.Angles.Ordinary.Short.Brief (centralSectionMatrices A'.divisible) ζ (4 * (r + 1)), ∃ N > (0 : ℝ),
      Computes τ θ ε fun X => h₀ ((action A'.divisible R).apply V X) / N) : ∃ h T z, IsSharp A h T z ((τ.rotate (2 * (r + 1) * π)).comap (switch 𝔸')) := by
  obtain ⟨ρ, big⟩ := exists_nat_gt (max K 0)
  obtain ⟨big, ρ0⟩ := max_lt_iff.1 big
  have v0 := speed_nonneg r (idealBound r)
  obtain ⟨T, ⟨one, fast⟩, l₁, l₂⟩ := (((Filter.eventually_ge_atTop (1 : ℝ)).and (Filter.eventually_ge_atTop (speed r (idealBound r) * (2 * ρ)))).and
    ((Filter.eventually_ge_atTop (|C| * scaleCostConstant r (ρ : ℝ)⁻¹)).and (Filter.eventually_ge_atTop (scaleCostConstant r ρ * |C|)))).exists
  obtain ⟨h, ample, e⟩ : ∃ h, IsAmple A h ∧ 𝔸'.h = (ρ : ℝ)⁻¹ • h := ⟨_, am.smul ρ0, (inv_smul_smul₀ ρ0.ne' _).symm⟩
  have fine := ample.smul (inv_pos.2 ρ0)
  suffices ∃ z, ∑ n, z n = 1 ∧ IsSharp A h T z ((τ.rotate (2 * (r + 1) * π)).comap (switch 𝔸')) from ⟨h, T, this.imp fun _ => And.right⟩
  refine ⟨_, sum_weights ρ0, ?_⟩
  have dom {a : ℚ} {x : ℝ} (l : |(a : ℝ)| ≤ x * ρ) : Dom A (x • h) (A'.divisible.deg a) := by
    rw [Rich.deg_eq, e, smul_smul]; exact .of_abs ample.nef (by rwa [abs_mul, abs_inv, Nat.abs_cast, mul_inv_le_iff₀ ρ0])
  replace good := good_rotate (s := A'.divisible.setting R one_pos) good (2 * (r + 1) * π)
  rw [Complex.exp_eq_one_iff.2 ⟨r + 1, by push_cast; ring⟩, one_smul] at good
  obtain ⟨up, turns⟩ := turns_of_multiples (σ := (τ.rotate (2 * (r + 1) * π)).comap (switch 𝔸')) A fine v0 fun a p θ X b => by
    have t : (τ.rotate _).Turns _ (tw 𝔸' R (A'.divisible.deg (1 * -a))).obj _ := good.speed (-a)
    rw [one_mul, map_neg, Rich.deg_eq, e, Rat.cast_neg, abs_neg, abs_of_nonneg (by positivity)] at t
    exact (t.below (E := (switch 𝔸').obj X) b).of_iso (switchTw _ X)
  have side b {X : 𝔸.Mod R} (z : ∀ g, Dom A h g → ∀ j ∈ cond b (Set.Ioi (0 : ℤ)) (Set.Iio 0), X.obj.hl g j = 0) :=
    narrow b ((switch 𝔸').obj X) fun a l j n => (Same.homologyLength_large_obj X.obj (A'.divisible.deg a) j).trans (z _ (one_smul ℝ h ▸ dom (by linarith only [l, big])) j n)
  have lo {X} z := Slicing.below.mono (θ := 1 / 10 - 2 * (r + 1) * π) (@side true X z) (by linarith only)
  have hi {X} z := Slicing.above.mono (θ := -(1 / 10) - 2 * (r + 1) * π) (@side false X z) (by linarith only)
  refine ⟨ample, one, Shear.isComplete_comap (switch 𝔸') good.complete, fun X => ?_, fun X => ?_, up,
    fun {δ g} p d => (turns (δ := δ * ρ) (by positivity) (by rwa [mul_smul, smul_inv_smul₀ ρ0.ne'])).mono (by nlinarith only [p, fast]), 
    fun {X} reg => ⟨hi fun _ d j n => reg d j (ne_of_lt n), lo fun _ d j n => reg d j (ne_of_gt n)⟩, fun X => ?_, fun {θ ε ξ} l pos ξ0 => ?_, lo, hi⟩
  · have := FinPart.norm_nonneg ((switch 𝔸').obj X); have := size_nonneg h X
    rw [Stability.mass_comap, Stability.mass_rotate]
    refine (mass _).1.trans (?_ : C * ‖(switch 𝔸').obj X‖ ≤ _)
    grw [le_abs_self C, (size_scale A A' ample ρ0 e X).1, ← mul_assoc, l₁]
  · have := τ.mass_nonneg ((switch 𝔸').obj X)
    grw [Stability.mass_comap, Stability.mass_rotate, (size_scale A A' ample ρ0 e X).2, ← l₂, ← le_abs_self C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mass _).2 (by positivity)
  · refine (good.Z ((switch 𝔸').obj X)).trans ((charge_eq A' ρ0 _).trans ?_)
    rw [e, smul_inv_smul₀ ρ0.ne']
    simp only [Large.chi, show ∀ a j, ((switch 𝔸').obj X).obj.hl a j = _ from Same.homologyLength_large_obj X.obj]
  obtain ⟨q, q0, lt⟩ := exists_pos_rat_lt (mul_pos ξ0 ρ0)
  obtain ⟨V, N, p, c⟩ := computes θ l ε pos q (mod_cast q0)
  exact nonempty_kernel A A' τ p V c (Set.image_subset_iff.2 fun a ⟨z, l⟩ => dom (by grw [abs_of_nonneg (by positivity), l, lt]))

end FormsAsCovers.Summit.Transport.Frame
