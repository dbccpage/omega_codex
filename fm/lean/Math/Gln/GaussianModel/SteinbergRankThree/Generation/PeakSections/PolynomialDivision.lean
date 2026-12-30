import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.DiagonalWeight
import Gln.GaussianModel.SteinbergRankThree.Generation.LeafTests

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Half Filter
open Submodule (span)
open scoped NNReal MatrixGroups Classical

variable [Datum]

def differences (𝕜 : Coef) (R : ℕ) : Submodule 𝕜.int (Hs × Hs → Cl) := span _ (Set.range fun i y => scaled R i y.2 - scaled R i y.1)

def affine (𝕜 : Coef) (R : ℕ) : Submodule 𝕜.int (Hs × Hs → Cl) := 1 ⊔ span _ (Set.range fun i y => scaled R i y.1) ⊔ differences 𝕜 R

namespace Peaks
variable {𝕜 : Coef} {R d k : ℕ} {p : Hs × Hs → Cl}

theorem pow_le_sec {P : Type} [Leaf P] {Y : Set P} {M ρ} (h : M ≤ Sec 𝕜 Y ρ) : ∀ n : ℕ, M ^ n ≤ Sec 𝕜 Y (ρ ^ n)
  | 0 => Submodule.one_le.2 ⟨isFn_one, by simp⟩
  | n + 1 => by rw [Submodule.pow_succ, pow_succ]; exact Submodule.mul_le.2 fun f a g b => mul_mem_Sec (pow_le_sec h n a) (h b)

theorem sub_le {x y : Cl} {B} (a : ‖x‖₊ ≤ B) (b : ‖y‖₊ ≤ B) : ‖x - y‖₊ ≤ B := by
  rw [sub_eq_add_neg]; exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (by simp [a, b])

theorem affine_le : affine 𝕜 R ≤ Sec 𝕜 .univ fun y => 1 ⊔ height y / ℓ ^ R := by
  have h (i z) (y : Hs × Hs) (l : height z ≤ height y) : ‖scaled R i z‖₊ ≤ 1 ⊔ height y / ℓ ^ R := by
    grw [← l, ← z.vec_le_height i.castSucc]; simp [scaled, div_eq_inv_mul]
  refine sup_le (sup_le (Submodule.one_le.2 ⟨isFn_one, by simp⟩) ?_) ?_ <;>
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ⟨by unfold scaled; is_fn, fun y _ => ?_⟩)
  · exact h _ _ _ (by simp [height_prod])
  · apply sub_le <;> exact h _ _ _ (by simp [height_prod])

theorem polynomial_mem (h : p ∈ differences 𝕜 R ^ d * affine 𝕜 R ^ k) : p ∈ Sec 𝕜 .univ fun y => (1 ⊔ height y / ℓ ^ R) ^ (d + k) :=
  pow_le_sec affine_le _ (by rw [pow_add (affine 𝕜 R)]; exact mul_le_mul' (pow_le_pow_left' (a := differences 𝕜 R) le_sup_right d) le_rfl h)

theorem polynomial_le (h : p ∈ differences 𝕜 R ^ d * affine 𝕜 R ^ k) (y) : ‖p y‖₊ ≤ height y ^ (d + k) :=
  ((polynomial_mem h).2 y trivial).trans (pow_le_pow_left' (sup_le (by simp) (div_le_self zero_le (one_le_pow₀ one_lt_ell.le))) _)

theorem polynomial_mul_mem {q} (m : p ∈ differences 𝕜 R ^ d * affine 𝕜 R ^ k) (h : q ∈ Sec 𝕜 (region _ R) 1) :
    p * q ∈ differences 𝕜 R ^ d * Sec 𝕜 (region _ R) 1 := by
  refine (?_ : (_ : Submodule _ _) ≤ _) (Submodule.mul_mem_mul m h)
  grw [mul_assoc, pow_le_sec affine_le]
  refine mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ a _ b => Integral.mul_mem_Sec (mem_Integral.2 ⟨a.1, fun y z => (a.2 y trivial).trans ?_⟩) b)
  exact pow_le_one' (sup_le le_rfl (div_le_one_of_le₀ (mem_region_iff_height.1 z) zero_le)) k

def moved (c : SL(3, ℚ_[ℓ]) × SL(3, ℚ_[ℓ])) (y : Hs × Hs) : Hs × Hs := (c.1 • y.1, c.2 • y.2)

@[fun_prop] theorem isFn_moved (c) : IsFn 𝕜 (moved c) := by unfold moved; is_fn
@[simp] theorem moved_one (y) : moved 1 y = y := by simp [moved]
theorem moved_mul (b c y) : moved (b * c) y = moved b (moved c y) := by simp [moved, mul_smul]

theorem pull_differences (γ) (Y) : pull (moved (γ, γ)) (differences 𝕜 R) ≤
    differences 𝕜 R * Sec 𝕜 Y fun y => (height y * height (moved (γ, γ) y)) ^ 4 := by
  refine (Submodule.map_span_le ..).2 (Set.forall_mem_range.2 fun i => ?_)
  let a (j : Fin 2) (y : Hs × Hs) : Cl := (algebraMap _ _ (γ i.castSucc j.castSucc) -
    (γ • y.1).vec i.castSucc * algebraMap _ _ (γ 2 j.castSucc)) * (y.2.factor γ.toGL)⁻¹
  have m (j) : a j ∈ Sec 𝕜 Y fun y => (height y * height (moved (γ, γ) y)) ^ 4 := by
    refine ⟨by unfold a; is_fn, fun y _ => ?_⟩
    have e (i j) : ‖algebraMap _ Cl (γ i j)‖₊ ≤ (height y * height (moved (γ, γ) y)) ^ 2 := by
      grw [nnnorm_algebraMap', entry_le_height γ y.1]; gcongr <;> simp [height_prod, moved]
    dsimp only [a]; rw [nnnorm_mul, pow_succ]
    refine mul_le_mul' (sub_le ((e ..).trans (pow_le_pow_right' (one_le_mul (by simp) (by simp)) (by simp))) ?_) ?_
    · grw [nnnorm_mul, e, pow_succ' _ 2, Hs.vec_le_height]
      exact mul_le_mul' (le_mul_of_one_le_of_le (by simp) (by simp [height_prod, moved])) le_rfl
    · grw [inv_eq_of_mul_eq_one_left (a := (γ • y.2).factor γ⁻¹.toGL) (by rw [Hs.sl_smul, ← Hs.factor_mul]; simp), factor_le_height, mul_comm]
      gcongr <;> simp [height_prod, moved]
  convert Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) =>
    Submodule.mul_mem_mul (M := differences 𝕜 R) (Submodule.subset_span ⟨j, rfl⟩) (m j) using 1
  ext y
  have u := Hs.factor_ne_zero γ.toGL y.1
  have v := Hs.factor_ne_zero γ.toGL y.2
  simp only [AlgHom.toLinearMap_apply, pullHom_apply, moved, scaled, a, Hs.sl_smul, Hs.vec_smul, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]
  field_simp
  simp only [Hs.factor, Hs.form_apply, Fin.sum_univ_three, Algebra.smul_def, Hs.vec_two, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Fin.castSucc_zero, Fin.castSucc_one]
  ring

theorem sec_gap_le (𝕜 R) : ∀ᶠ k : ℕ in atTop, ∀ d ≤ k, ∀ ε > (0 : ℝ≥0),
    (Sec 𝕜 (region (Hs × Hs) R) fun y => (gap y.1 y.2 / (ℓ ^ R) ^ 2) ^ (2 * k)) ≤
      differences 𝕜 R ^ d * Sec 𝕜 (region _ R) 1 ⊔ Sec 𝕜 (region _ R) fun _ => ε := by
  classical
  let s : Finset (Hs × Hs → Cl) := Finset.univ.image fun i y => scaled R i y.2 - scaled R i y.1
  have e : span 𝕜.int (s : Set _) = differences 𝕜 R := by simp [s, differences]
  have a (g) (m : g ∈ s) := affine_le (Submodule.mem_sup_right (e ▸ Submodule.subset_span m : g ∈ differences 𝕜 R))
  have u (y) (m : y ∈ region _ R) : maxNorm s y ≤ 1 := Finset.sup_le fun g n =>
    ((a g n).2 y trivial).trans (sup_le le_rfl (div_le_one_of_le₀ (mem_region_iff_height.1 m) zero_le))
  have l (y) (m : y ∈ region (Hs × Hs) R) : gap y.1 y.2 / (ℓ ^ R) ^ 2 ≤ maxNorm s y := by
    have h : ‖y.2.vec - y.1.vec‖₊ ≤ ℓ ^ R * maxNorm s y := by
      refine pi_nnnorm_le_iff.2 (Fin.lastCases (by simp) fun i => ?_)
      grw [maxNorm, ← Finset.le_sup (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
      simp only [scaled, ← mul_sub, nnnorm_mul, nnnorm_pow, nnnorm_ell, inv_pow, mul_inv_cancel_left₀ (pow_pos ell_pos R).ne', Pi.sub_apply, le_rfl]
    refine div_le_of_le_mul₀ zero_le zero_le ?_
    grw [gap_comm, gap_le_height, h, mem_region_iff_height.1 (mem_region_prod.1 m).2]; apply le_of_eq; ring
  filter_upwards [(domain_region 𝕜 R).generate (τ := 1) (𝓡 := ∅) (s := s) (by simp) (fun g m => (a g m).1) (Set.eqOn_refl _ _)
    ⟨1, by rintro _ ⟨_, _, rfl⟩; rfl⟩] with k G d n ε p
  refine le_trans (Sec_mono le_rfl fun y m => ?_) ((G 1 (one_mem _) d ε p).trans
    (sup_le_sup (mul_le_mul' (by rw [e]) (Sec_mono le_rfl fun y m => ?_)) (Sec_mono le_rfl fun y m => ?_)))
  · grw [l y m]; simpa using pow_le_pow_right_of_le_one' (u y m) (by omega)
  · simpa using pow_le_one' (u y m) _
  · simpa using mul_le_of_le_one_right' (a := ε) (pow_le_one' (u y m) (k + d))

theorem mul_moved_mem (𝕜 R) : ∀ᶠ k : ℕ in atTop, ∀ d ≤ k, ∀ ε > (0 : ℝ≥0), ∀ p ∈ differences 𝕜 R ^ d * affine 𝕜 R ^ k, ∀ c,
    ∀ q ∈ Sec 𝕜 (region (Hs × Hs) R) fun y =>
      ((if c.1 = c.2 then 1 else gap y.1 y.2) / (ℓ ^ R) ^ 2) ^ (2 * k) / (height y * height (moved c y)) ^ (5 * k),
    p ∘ moved c * q ∈ differences 𝕜 R ^ d * Sec 𝕜 (region _ R) 1 ⊔ Sec 𝕜 (region _ R) fun _ => ε := by
  filter_upwards [sec_gap_le 𝕜 R] with k G d l ε e p m c q h
  have b {d p} (m : p ∈ differences 𝕜 R ^ d * affine 𝕜 R ^ k) :
      p ∘ moved c ∈ Sec 𝕜 (region _ R) fun y => (height y * height (moved c y)) ^ (d + k) :=
    ⟨(polynomial_mem m).1.comp (isFn_moved c), fun y _ => (polynomial_le m _).trans (pow_le_pow_left' (le_mul_of_one_le_left' (by simp)) _)⟩
  have u (y) {n} (l : n ≤ 5 * k) (B) : (height y * height (moved c y)) ^ n * (B / (height y * height (moved c y)) ^ (5 * k)) ≤ B := by
    grw [pow_le_pow_right' (one_le_mul (one_le_height y) (one_le_height (moved c y))) l, mul_div_cancel₀]
    exact (pow_pos (by simp) _).ne'
  obtain ⟨γ, δ⟩ := c
  obtain rfl | n := eq_or_ne γ δ
  · have a : pull (moved (γ, γ)) (affine 𝕜 R ^ k) ≤ Sec 𝕜 (region _ R) fun y => (height y * height (moved (γ, γ) y)) ^ (0 + k) := by
      rintro _ ⟨p, m, rfl⟩; exact b (by simpa)
    refine Submodule.mem_sup_left ((?_ : (_ : Submodule _ _) ≤ _) (Submodule.mul_mem_mul (mem_pull.2 ⟨p, m, rfl⟩) h))
    grw [map_mul, a, map_pow (pull (moved (γ, γ))) (differences 𝕜 R), pull_differences γ (region _ R), mul_pow (differences 𝕜 R),
      pow_le_sec le_rfl, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ a _ => mul_mem_Sec a)).trans
      (Submodule.mul_le.2 fun _ a _ b => Sec_mono le_rfl (fun y _ => ?_) (mul_mem_Sec a b)))
    simp only [Pi.mul_apply, Pi.pow_apply, ← mul_assoc, ← pow_mul, ← pow_add, ite_true]
    exact (u y (by omega) _).trans (pow_le_one' (div_le_self zero_le (one_le_pow₀ one_lt_ell.le)) _)
  · refine G d l ε e (Sec_mono le_rfl (fun y _ => ?_) (mul_mem_Sec (b m) h))
    simp only [n, ite_false]; exact u y (by omega) _

end Peaks
end SteinbergRankThree.CoordinateGeneration
