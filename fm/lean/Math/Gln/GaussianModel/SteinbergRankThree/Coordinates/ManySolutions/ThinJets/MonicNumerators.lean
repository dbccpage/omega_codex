import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MarkedTests
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.HasseDerivative

namespace SteinbergRankThree.Coordinates.Many.Thin
open MvPolynomial Finset

variable [Datum] {R S : Type} [CommRing R] [Algebra ℚ_[ℓ] R] [CommRing S] [Algebra ℚ_[ℓ] S] {A : Subalgebra ℚ_[ℓ] R} {y z : Fin 3 → R}

theorem map_monic (φ : R →ₐ[ℚ_[ℓ]] S) (z m a k) : (monic z m a k).map (φ : R →+* S) = monic (fun l => φ (z l)) m a k := by
  simp only [monic, map_prod, map_add, map_X, map_C]; simp only [RingHom.coe_coe, map_sum φ, map_smul φ]

theorem shifted_monic (z : Fin 3 → R) (m) (a : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (k) : shifted (fun j => ∑ l, a j l • z l) (monic z m 0 k) = monic z m a k := by
  simp only [monic, map_prod, map_add, shifted_X, shifted_C, add_assoc]
  simp only [← C_add, ← sum_add_distrib, ← add_smul, Pi.sub_apply, Matrix.zero_apply, zero_sub, ← sub_eq_add_neg]

theorem coeff_monic_mem (h : ∀ l, z l ∈ A) (m a k d) : (monic z m a k).coeff d ∈ A := by
  rw [show monic z m a k = _ from (map_monic A.val (fun l => ⟨z l, h l⟩) m a k).symm, coeff_map]; exact Subtype.prop _

theorem exists_newton {x y : ℕ → R} (hx : ∀ t, x t ∈ A) (hy : ∀ t, y t ∈ A) (j : Fin 3) {k d : ℕ} (l : k < d) :
    ∃ c : Fin d → A, ∑ s, c s • ∏ t ∈ range s, (X j + C (x t) : Pol R) = ∏ t ∈ range k, (X j + C (y t)) := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  induction k generalizing d with
  | zero => exact Submodule.subset_span ⟨⟨0, l⟩, rfl⟩
  | succ k h =>
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (h k.lt_succ_self)
    rw [prod_range_succ, ← e, sum_mul]
    refine sum_mem fun s _ => ?_
    rw [smul_mul_assoc, show (∏ t ∈ range s, (X j + C (x t) : Pol R)) * (X j + C (y k)) =
      ∏ t ∈ range (s + 1), (X j + C (x t)) + (⟨_, sub_mem (hy k) (hx s)⟩ : A) • ∏ t ∈ range s, (X j + C (x t)) by
        rw [prod_range_succ, Subalgebra.smul_def, smul_eq_C_mul, C_sub]; ring]
    exact Submodule.smul_mem _ _ (add_mem (Submodule.subset_span ⟨⟨s + 1, by omega⟩, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, by omega⟩, rfl⟩)))

theorem exists_change (hy : ∀ l, y l ∈ A) (hz : ∀ l, z l ∈ A) (m : ℕ) {d : ℕ} (k : Fin 3 → Fin d) :
    ∃ T : (Fin 3 → Fin d) → R, (∀ s, T s ∈ A) ∧ monic y m 0 (k ·) = ∑ s, T s • monic z m 0 (s ·) := by
  have a {z : Fin 3 → R} (h : ∀ l, z l ∈ A) (t) : ∑ l, (0 - node m t) l • z l ∈ A := sum_mem fun l _ => A.smul_mem (h l) _
  choose c e using fun j => exists_newton (a hz) (a hy) j (k j).2
  refine ⟨fun s => ∏ j, (c j (s j)).1, fun s => prod_mem fun j _ => Subtype.prop _, (prod_congr rfl fun j _ => (e j).symm).trans ?_⟩
  simp only [Fintype.prod_sum, Subalgebra.smul_def, prod_smul]; rfl

end SteinbergRankThree.Coordinates.Many.Thin
