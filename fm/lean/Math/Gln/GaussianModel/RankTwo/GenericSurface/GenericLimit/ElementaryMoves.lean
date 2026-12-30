import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.Transfer
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.ArrayCongruences

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Finset Filter Topology Real
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α : Type} [Fintype α] {H h : ℝ} {f : (α → Problem) → ℝ} {P Q : α → Problem}

theorem exists_pos_le {θ : α → ℝ} (p : ∀ a, 0 < θ a) : ∃ δ > 0, ∀ a, δ ≤ θ a :=
  (eventually_all.2 fun a => eventually_le_nhds (p a)).exists_gt

namespace IsCongruenceLipschitz

theorem exists_deep (W : AllFields τ L) (k : 0 < h) (P : α → Problem) (o : ∀ a, (P a).α = 0 ∨ IsBoundedSheet (P a).sheet := by simp only [Rows.array, Rows.problem_α, Rows.on_α, true_or, implies_true]) :
    ∃ Δ, ∀ ⦃H f⦄, IsCongruenceLipschitz W h H f → ∀ (u : Leg) (V) (Q : α → Problem), Modulus W V → H + u * Δ ≤ ddeg V →
    (∀ a, Congruent W V h ((P a).scale u u) (Q a)) → f Q ≤ f (fun a => (P a).scale u u) + (Fintype.card α + 1) := by
  choose l z using fun a => (P a).exists_size (o a)
  refine ⟨∑ a, l a / h, fun H f s u V Q m big c => ?_⟩
  simpa using s.exists_le (S := {()}) (V := fun _ => V) (c := 1) (l := fun a => u * (l a / h)) (fun _ => Q) univ ⟨fun _ _ => m, by simp⟩ (by simp)
    (fun a => ((z a).scale u).mono (le_of_eq (by field))) (by simpa [mul_sum] using big) fun _ _ a _ => c a

theorem prime (W : AllFields τ L) (H) (k : 0 < h) (P : α → Problem) {θ : α → ℝ} (o : ∀ a, 0 < θ a)
    (z : ∀ a, (P a).α = 0 ∨ IsBoundedSheet (P a).sheet := by simp only [Rows.array, Rows.problem_α, Rows.on_α, true_or, implies_true]) :
    ∀ᶠ p in cofinite, ∀ ⦃f⦄, IsCongruenceLipschitz W h H f → ∀ Q : α → Problem, (∀ a, Congruent W (power W p (θ a)) h (P a) (Q a)) → f Q ≤ f P + (Fintype.card α + 1) := by
  obtain ⟨δ, o, l⟩ := exists_pos_le o
  obtain ⟨Δ, d⟩ := exists_deep W k P z
  filter_upwards [(tendsto_divisorDegree_power W o).eventually_ge_atTop (H + Δ)] with p big f s Q c
  simpa using d s 1 _ Q (modulus_power (p := p) o) (by simpa using big) fun a => by simpa using (c a).of_le (power_mono (l a))

theorem near (s : IsCongruenceLipschitz W h H f) (k : 0 < h) (n : ∀ a, Near h (P a) (Q a))
    (z : ∀ a, (P a).α = 0 ∨ IsBoundedSheet (P a).sheet := by simp only [Rows.array, Rows.problem_α, Rows.on_α, true_or, implies_true]) : f Q ≤ f P + (Fintype.card α + 1) :=
  let ⟨_, l⟩ := (prime W H k P (fun _ => one_pos) z).exists
  l s Q fun a => .near (n a)

theorem scale (s : IsCongruenceLipschitz W h 0 f) (k : 0 < h) (z : ∀ a, (P a).α = 0) (u : Leg) : f (fun a => (P a).scale u u) ≤ f P + 3 * (Fintype.card α + 1) := by
  obtain ⟨θ, pos, le⟩ := exists_pos_le fun a => mul_pos k (lt_min (P a).s.pos (P a).w.pos)
  have c (v : Leg) (q : RayPrime) a : Congruent W (power W q (v * θ)) h ((P a).scale v v) ((P a).scale (q.leg * v) (q.leg * v)) := by
    simp only [Problem.scale, z, mul_assoc]
    refine (Congruent.both_on W _ q k.le _).of_le (power_mono ?_)
    rw [Leg.coe_mul, Leg.coe_mul, ← mul_min_of_nonneg _ _ v.pos.le, mul_left_comm]; gcongr; exact le a
  obtain ⟨Δ, d⟩ := exists_deep W k P (.inl <| z ·)
  choose l size using fun a => (P a).exists_size
  have far : Tendsto (fun q : RayPrime => u * q.leg) cofinite (atTop.comap Leg.toReal) :=
    tendsto_comap_iff.2 (by simpa only [Function.comp_def, Leg.coe_mul, RayPrime.coe_leg] using tendsto_prime.const_mul_atTop u.pos)
  obtain ⟨S, ne, m, sum⟩ := exists_weight_bound₂ W (far.eventually (eventually_beside ((tendsto_divisorDegree_power W pos).eventually_ge_atTop Δ) k)) pos (∑ a, l a / h)
  obtain ⟨q, i, A⟩ := s.exists_le (c := 1) (l := fun a => l a / h) (fun (q : RayPrime) a => (P a).scale q.leg⁻¹ q.leg⁻¹) univ
    (moduli_power S fun q => div_pos pos (prime_pos q)) ne (fun a => (size a).mono (le_of_eq (by field))) (by rwa [zero_add, one_mul])
    fun q _ a _ => by simpa only [mul_inv_cancel, Problem.scale_one, Leg.coe_inv, q.coe_leg, inv_mul_eq_div] using (c q.leg⁻¹ q a).symm
  obtain ⟨r, deep, n⟩ := m q i
  have B := d s q.leg⁻¹ _ _ (modulus_power (mul_pos (Leg.pos _) pos)) (by grw [deep, ← smul_power, map_smul, zero_add, smul_eq_mul]) (c _ r)
  have C := s.near k (fun a => Near.scale_of_beside (P := (P a).scale q.leg⁻¹ q.leg⁻¹) n) (.inl <| z ·)
  simp only [Problem.scale_scale, mul_inv_cancel_right] at C
  rw [card_univ] at A
  linarith

end IsCongruenceLipschitz
end RankTwoForms.Planes
