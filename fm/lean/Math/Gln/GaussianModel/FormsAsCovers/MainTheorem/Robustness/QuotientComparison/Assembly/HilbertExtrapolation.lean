import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.DerivativeAlongLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays
open Robustness.Covers Robustness.Top
variable {P : Type} [Grand.Limit.Divisors P] {H : (convex P).Convex} {h a b : Deg H} {x y : ℝ}

namespace IsLow
theorem zero : IsLow h 0 0 := ⟨⟨.zero, Cvx.zero.congr⟩, le_rfl, by simp⟩
theorem self (cv : Cvx h) (pos : 0 ≤ h.1) : IsLow h h 1 := ⟨⟨cv, Cvx.zero.congr⟩, pos, by simp⟩

theorem add (p : IsLow h a x) (q : IsLow h b y) : IsLow h (a + b) (x + y) :=
  ⟨⟨p.1.1.add q.1.1, (p.1.2.add q.1.2).congr⟩, add_nonneg p.2.1 q.2.1, (add_le_add p.2.2 q.2.2).trans (add_smul ..).ge⟩

theorem smul (p : IsLow h a x) (z : 0 ≤ y) : IsLow h (y • a) (y * x) :=
  ⟨⟨p.1.1.smul z, (p.1.2.smul z).congr⟩, smul_nonneg z p.2.1, (smul_le_smul_of_nonneg_left p.2.2 z).trans (mul_smul ..).ge⟩

theorem nsmul (p : IsLow h a x) (k : ℕ) : IsLow h (k • a) (k * x) := Nat.cast_smul_eq_nsmul ℝ k a ▸ p.smul k.cast_nonneg

theorem rest (p : IsLow h a x) : IsLow h (x • h - a) x := ⟨⟨p.1.2, p.1.1.congr⟩, sub_nonneg.2 p.2.2, sub_le_self _ p.2.1⟩

theorem mono (p : IsLow h a x) (k : IsLow h h 1) (l : x ≤ y) : IsLow h a y := by simpa using p.add (k.rest.smul (sub_nonneg.2 l))
end IsLow

theorem eq_zero_of_diff : ∀ (n : ℕ) {f : ℤ → ℝ}, (fwdDiff 1)^[n] f = 0 → (∀ r < n, f r = 0) → f = 0
  | 0, _, e, _ => e
  | n + 1, f, e, z => by
    have k := eq_zero_of_diff n (f := fwdDiff 1 f) e fun r l => sub_eq_zero.2 ((z (r + 1) (by omega)).trans (z r (by omega)).symm)
    exact funext fun j => (by simpa using Function.Periodic.int_mul_eq (f := f) (c := 1) (fun j => sub_eq_zero.1 (congrFun k j)) j : f j = f 0).trans (z 0 n.succ_pos)

theorem exists_weights (n : ℕ) (k : ℤ) : ∃ c : Fin n → ℝ, ∀ {G : Type} [AddCommGroup G] {χ : G → ℝ} {u}, (fwdDiff u)^[n] χ = 0 → ∀ a, χ (a + k • u) = ∑ r, c r * χ (a + r.1 • u) := by
  let V : Submodule ℝ (ℤ → ℝ) := ⟨⟨⟨{f | (fwdDiff 1)^[n] f = 0}, fun (p : _ = _) (q : _ = _) => by simp [p, q]⟩, Function.iterate_fixed (fwdDiff_const ..) n⟩,
    fun c f (p : _ = _) => (fwdDiff_iter_const_smul ..).trans (by rw [p, smul_zero])⟩
  let value (j : ℤ) : V →ₗ[ℝ] ℝ := LinearMap.proj j ∘ₗ V.subtype
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (mem_span_of_iInf_ker_le_ker (L := fun r : Fin n => value r) (K := value k)
    fun f m => congrFun (eq_zero_of_diff n f.2 fun r l => (Submodule.mem_iInf _).1 m ⟨r, l⟩) k)
  refine ⟨c, fun {G _ χ u} z a => ?_⟩
  simpa [value] using (LinearMap.congr_fun e ⟨fun j => χ (a + j • u), funext fun j => by
    simpa [fwdDiff_iter_eq_sum_shift, add_smul, add_assoc] using congrFun z (a + j • u)⟩).symm

abbrev Rows (d l : ℕ) := Finset (Fin l) × Fin (d + 1) × Fin (d + 1)

theorem exists_spread (d l m k : ℕ) : ∃ c : Rows d l → ℝ, ∀ {P : Type} [Grand.Limit.Divisors P] {H : (convex P).Convex} {h g : Deg H} {u : Fin l → Deg H}, IsLow h h 1 →
    IsLow h (g + m • h) (2 * m) → (∀ s, IsLow h (∑ i ∈ s, u i) 1) → ∃ G : Rows d l → Deg H, (∀ p, IsLow h (G p) (d + 2 : ℕ)) ∧
    ∀ {Q : Type} [Grand.Limit.Divisors Q] {H' : (convex Q).Convex} (f : Deg H →ₗ[ℝ] Deg H') {C χ}, 1 ≤ C → (∀ v, Cvx v → (fwdDiff (f v))^[d + 1] χ = 0) → (∀ i, IsAffine (f (u i)) χ) →
      ∀ a, Fibres.derive H' C (∏ i, .X (k • f (u i)).1) (χ <| · + f g) a = ∑ p, c p * χ (a + f (G p)) := by
  obtain ⟨⟨x, out⟩, y, back⟩ := And.intro (exists_weights (d + 1) (2 * m * d + 1 : ℕ)) (exists_weights (d + 1) (-m))
  refine ⟨fun p => k ^ l * ((-1) ^ (l + p.1.card) * (x p.2.1 * y p.2.2)), fun {P _ H h g u} own low legs => ?_⟩
  have pos : (0 : ℝ) < 2 * m * d + 1 := by positivity
  have small := low.smul (inv_pos.2 pos).le
  have eq := smul_inv_smul₀ pos.ne' (g + m • h)
  generalize (2 * m * d + 1 : ℝ)⁻¹ • (g + m • h) = v at small eq
  refine ⟨fun p => ∑ i ∈ p.1, u i + p.2.1.1 • v + p.2.2.1 • h, fun p => (((legs _).add (small.nsmul _)).add (own.nsmul _)).mono own ?_, fun f C χ one poly affine a => ?_⟩
  · have : d * ((2 * m * d + 1 : ℝ)⁻¹ * (2 * m)) ≤ 1 := by rw [mul_left_comm, inv_mul_le_iff₀ pos]; linarith only
    grw [p.2.1.is_le, p.2.2.is_le, this]; push_cast; linarith only
  replace affine (i) : IsAffine (f (u i)) (χ <| · + f g) := fun a => by simpa only [add_right_comm _ (f g)] using affine i (a + f g)
  rw [derive_stretch one affine, derive_lines one affine, Pi.smul_apply, smul_eq_mul]
  simp only [Fintype.sum_prod_type, Finset.powerset_univ, Finset.card_fin, mul_assoc, ← Finset.mul_sum]
  refine congrArg _ <| Finset.sum_congr rfl fun s _ => congrArg _ (((congrArg χ ?_).trans (out (poly v small.1.1) (a + f (∑ i ∈ s, u i) + (-m : ℤ) • f h))).trans (Finset.sum_congr rfl fun r _ => ?_))
  · rw [eq_sub_of_add_eq eq.symm]; simp only [map_sub, map_sum, _root_.map_smul, map_nsmul]; module
  rw [add_right_comm, back (poly h own.1.1)]; simp only [map_add, map_nsmul, add_assoc]

end FormsAsCovers.Summit.Prime.Rays
