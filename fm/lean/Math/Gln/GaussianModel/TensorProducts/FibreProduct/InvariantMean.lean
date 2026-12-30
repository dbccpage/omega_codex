import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace GaussianTensorProducts.Product
open Finset
open scoped BigOperators

variable (G : Type) [AddCommGroup G]

def bounded : Submodule ℝ (G → ℝ) where
  carrier := {f | ∃ C, ∀ t, |f t| ≤ C}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨A, a⟩ ⟨B, b⟩ => ⟨A + B, fun t => (abs_add_le ..).trans (add_le_add (a t) (b t))⟩
  smul_mem' := fun c _ ⟨A, a⟩ => ⟨|c| * A, fun t => by simpa using mul_le_mul_of_nonneg_left (a t) (abs_nonneg c)⟩

def balanced : Submodule ℝ (G → ℝ) where
  carrier := {f | ∀ ε > 0, ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (s : ι → G), ∀ t, |𝔼 i, f (t + s i)| ≤ ε}
  zero_mem' ε e := ⟨Unit, inferInstance, inferInstance, 0, by simp [e.le]⟩
  add_mem' {f g} a b ε e := by
    obtain ⟨ι, _, _, s, a⟩ := a _ (half_pos e)
    obtain ⟨κ, _, _, u, b⟩ := b _ (half_pos e)
    refine ⟨ι × κ, inferInstance, inferInstance, fun x => s x.1 + u x.2, fun t => ?_⟩
    simp only [Pi.add_apply, expect_add_distrib, ← univ_product_univ, expect_product]
    refine (abs_add_le ..).trans ((add_le_add ?_ ?_).trans_eq (add_halves ε))
    · rw [expect_comm]
      exact (abs_expect_le ..).trans (expect_le univ_nonempty fun j _ => by simpa only [add_assoc, add_comm (u j)] using a (t + u j))
    · exact (abs_expect_le ..).trans (expect_le univ_nonempty fun i _ => by simpa only [add_assoc] using b (t + s i))
  smul_mem' c f a ε e := by
    obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e |c|
    obtain ⟨ι, _, _, s, a⟩ := a δ d
    exact ⟨ι, ‹_›, ‹_›, s, fun t => by simp only [Pi.smul_apply, smul_eq_mul, ← mul_expect, abs_mul]; grw [a t, l]⟩

variable {G} in
theorem sub_mem_balanced {f : G → ℝ} (s : G) (b : f ∈ bounded G) : (fun t => f (t + s) - f t) ∈ balanced G := fun ε e => by
  obtain ⟨C, h⟩ := b
  obtain ⟨k, l⟩ := exists_nat_gt ((C + C) / ε)
  refine ⟨Fin (k + 1), inferInstance, inferInstance, fun i => i.1 • s, fun t => ?_⟩
  have := sum_range_sub (fun i => f (t + i • s)) (k + 1)
  simp only [succ_nsmul, ← add_assoc, sum_range] at this
  rw [Fintype.expect_eq_sum_div_card, this, abs_div, Nat.abs_cast, Fintype.card_fin, div_le_iff₀ (by positivity)]
  grw [abs_sub, h, h, (div_lt_iff₀' e).1 l]; gcongr; omega

theorem exists_real_mean : ∃ M : (G → ℝ) →ₗ[ℝ] ℝ, ∀ f ∈ bounded G, (∀ c, (∀ t, f t ≤ c) → M f ≤ c) ∧ ∀ s, M (fun t => f (t + s)) = M f := by
  have le (f : bounded G) (t) : f.1 t ≤ ⨆ t, f.1 t := le_ciSup (let ⟨C, h⟩ := f.2; ⟨C, Set.forall_mem_range.2 fun t => le_of_abs_le (h t)⟩) t
  obtain ⟨g, zero, sup⟩ := exists_extension_of_le_sublinear ⟨(balanced G).comap (bounded G).subtype, 0⟩ (fun f => ⨆ t, f.1 t)
    (fun c p f => (Real.mul_iSup_of_nonneg p.le _).symm) (fun f g => ciSup_le fun t => add_le_add (le f t) (le g t)) fun f =>
      le_of_forall_pos_le_add fun ε e => by
        obtain ⟨ι, _, _, s, h⟩ := f.2 ε e
        exact neg_le_iff_add_nonneg.1 ((neg_le_of_abs_le (h 0)).trans (expect_le univ_nonempty fun _ _ => le f.1 _))
  obtain ⟨M, rfl⟩ := g.exists_extend
  refine ⟨M, fun f b => ⟨fun c h => (sup ⟨f, b⟩).trans (ciSup_le h), fun s => ?_⟩⟩
  have m : (fun t => f (t + s)) ∈ bounded G := Exists.imp (fun _ h t => h (t + s)) b
  rw [← sub_eq_zero, ← map_sub]
  exact zero ⟨⟨(fun t => f (t + s)) - f, (bounded G).sub_mem m b⟩, sub_mem_balanced s b⟩

structure Mean where
  lim : (G → ℂ) →ₗ[ℂ] ℂ
  lim_star (f : G → ℂ) : lim (fun t => star (f t)) = star (lim f)
  lim_const (c : ℂ) : lim (fun _ => c) = c
  nonneg {f : G → ℂ} : (∃ C, ∀ t, ‖f t‖ ≤ C) → (∀ t, 0 ≤ (f t).re) → 0 ≤ (lim f).re
  shift {f : G → ℂ} : (∃ C, ∀ t, ‖f t‖ ≤ C) → ∀ s, lim (fun t => f (t + s)) = lim f

instance : Nonempty (Mean G) := by
  obtain ⟨M, h⟩ := exists_real_mean G
  have add (f g : G → ℝ) : M (fun t => f t + g t) = M f + M g := map_add M f g
  have sub (f g : G → ℝ) : M (fun t => f t - g t) = M f - M g := map_sub M f g
  have neg (f : G → ℝ) : M (fun t => -f t) = -M f := map_neg M f
  have mul (c : ℝ) (f : G → ℝ) : M (fun t => c * f t) = c * M f := map_smul M c f
  have ge {f c} (b : f ∈ bounded G) (l : ∀ t, c ≤ f t) : c ≤ M f := by simpa using (h _ (neg_mem b)).1 (-c) fun t => neg_le_neg (l t)
  have const (c : ℝ) : M (fun _ => c) = c := le_antisymm ((h _ ⟨_, fun _ => le_rfl⟩).1 c fun _ => le_rfl) (ge ⟨_, fun _ => le_rfl⟩ fun _ => le_rfl)
  have re {f : G → ℂ} (b : ∃ C, ∀ t, ‖f t‖ ≤ C) : (fun t => (f t).re) ∈ bounded G := b.imp fun _ l t => (Complex.abs_re_le_norm _).trans (l t)
  have im {f : G → ℂ} (b : ∃ C, ∀ t, ‖f t‖ ≤ C) : (fun t => (f t).im) ∈ bounded G := b.imp fun _ l t => (Complex.abs_im_le_norm _).trans (l t)
  exact ⟨⟨⟨fun f => ⟨M fun t => (f t).re, M fun t => (f t).im⟩, by simp [Complex.ext_iff, add]⟩, by simp [Complex.ext_iff, add, sub, mul]⟩,
    by simp [Complex.ext_iff, neg], by simp [const], fun b l => ge (re b) l, fun b s => Complex.ext ((h _ (re b)).2 s) ((h _ (im b)).2 s)⟩

end GaussianTensorProducts.Product
