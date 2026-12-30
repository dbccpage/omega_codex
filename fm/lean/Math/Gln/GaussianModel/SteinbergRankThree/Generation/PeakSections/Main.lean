import Gln.GaussianModel.SteinbergRankThree.Generation.PeakSections.BumpSection
import Gln.GaussianModel.SteinbergRankThree.Generation.PeakSections.PolynomialDivision

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open Half Filter
open scoped NNReal MatrixGroups

variable [Datum]

def onCluster (n : ℕ) (c : SL(3, ℚ_[ℓ]) × SL(3, ℚ_[ℓ])) (f : Hs × Hs → Cl) (y : Hs × Hs) : Cl :=
  f (c.1 • y.1, c.2 • y.2) / ((y.1.factor c.1.toGL * y.2.factor c.2.toGL) ^ 6 * (decayingWeightFunction y.1 * decayingWeightFunction y.2)) ^ n

namespace Peaks
variable {𝕜 : Coef} {f : Hs × Hs → Cl}

def twist (c : SL(3, ℚ_[ℓ]) × SL(3, ℚ_[ℓ])) (y : Hs × Hs) : Cl := (y.1.factor c.1.toGL * y.2.factor c.2.toGL) ^ 6

theorem twist_ne_zero (c y) : twist c y ≠ 0 := by simp [twist]

theorem weight_moved (c y n) : canon₂ (moved c y) ^ (2 * n) = canon₂ y ^ (2 * n) * ‖twist c y‖₊ ^ n := by
  simp only [canon₂, moved, twist, canon_sl_smul, nnnorm_pow, nnnorm_mul]; ring

theorem onCluster_apply (n c f y) : onCluster n c f y = f (moved c y) / (twist c y * spikeProd y) ^ n := rfl

@[fun_prop] theorem isFn_onCluster (h : IsFn 𝕜 f) (n c) : IsFn 𝕜 (onCluster n c f) := by
  change IsFn 𝕜 fun y => f (moved c y) / (twist c y * spikeProd y) ^ n
  unfold twist; is_fn

theorem onCluster_moved (n b c f) : (onCluster n c fun y => f (moved b y) / twist b y ^ n) = onCluster n (b * c) f := by
  ext y
  have e : twist (b * c) y = twist b (moved c y) * twist c y := by
    simp only [twist, moved, Prod.fst_mul, Prod.snd_mul, map_mul, Hs.factor_mul, Hs.sl_smul]; ring
  simp only [onCluster_apply, moved_mul, e]; ring

theorem exists_onCluster_le (R) : ∃ Λ : ℝ≥0, ∀ y ∈ region _ R, ∀ n c f B,
    ‖f (moved c y)‖₊ ≤ canon₂ (moved c y) ^ (2 * n) * B → ‖onCluster n c f y‖₊ ≤ Λ ^ n * B := by
  obtain ⟨Λ, l⟩ := (domain_region ⊥ R).exists_le
    (((((nef_canon ⊥).comp isFn_fst).mul ((nef_canon ⊥).comp isFn_snd)).pow 2).mul isInv_spikeProd.isFn.nef R)
  refine ⟨Λ, fun y m n c f B h => ?_⟩
  have := nnnorm_ne_zero_iff.2 (twist_ne_zero c y)
  grw [onCluster_apply, nnnorm_div, h, ← l y m, weight_moved]
  simp only [Pi.mul_apply, Pi.pow_apply, nnnorm_pow, nnnorm_mul, nnnorm_inv, mul_pow, inv_pow, canon₂, pow_mul]
  apply le_of_eq; field_simp

theorem eventually_mapsTo (c R) : ∀ᶠ R' in atTop, Set.MapsTo (moved c) (region _ R) (region _ R') :=
  let ⟨n, h⟩ := (isFn_moved (𝕜 := ⊥) c).exists_mapsTo R
  eventually_atTop.2 ⟨n, fun _ l => h.mono_right (region_mono l)⟩

def small (𝕜 : Coef) (R n d : ℕ) (ε : ℝ≥0) : Submodule 𝕜.int (Hs × Hs → Cl) :=
  mult _ _ (ℓ ^ n) * differences 𝕜 R ^ d * Sec 𝕜 (region _ R) 1 ⊔ Sec 𝕜 (region _ R) fun _ => ε

theorem mem_small {R n d ε g} (h : g ∈ differences 𝕜 R ^ d * Sec 𝕜 (region _ R) 1 ⊔ Sec 𝕜 (region _ R) fun _ => ε)
    (e : ∀ y, f y / ℓ ^ n = g y) : f ∈ small 𝕜 R n d ε := by
  grw [small, ← mult_mul_le (n := ℓ ^ n) (𝔫 := Sec 𝕜 _ fun _ => ε), mul_assoc, ← Submodule.mul_sup]
  refine mem_mult_mul.2 ⟨g, h, funext fun y => ?_⟩
  simpa [← e] using mul_div_cancel₀ (f y) (pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : Nat.Prime ℓ).ne_zero))

open Classical in
theorem exists_imitation_one (R₀ M : ℕ) : ∃ (K : ℝ≥0) (w : ℕ), 0 < w ∧ ∀ (𝕜) (C : Finset _), 1 ∈ C →
    (∀ c ∈ C, c ≠ 1 → ∀ y, K ≤ (height y * height (moved c y)) ^ 2) → Scattered K (C.image fun c => c.2 * c.1⁻¹) → ∀ R,
    ∀ᶠ k : ℕ in atTop, ∀ d ≤ k, ∀ ε > (0 : ℝ≥0), ∀ p ∈ differences 𝕜 R₀ ^ d * affine 𝕜 R₀ ^ k,
      ∃ f ∈ Sec 𝕜 (region _ R) (canon₂ ^ (2 * (w * k))), onCluster (w * k) 1 f - p ∈ small 𝕜 R₀ (M * k) d ε ∧
        ∀ c ∈ C, c ≠ 1 → onCluster (w * k) c f ∈ small 𝕜 R₀ (M * k) d ε := by
  obtain ⟨w, o, B⟩ := exists_bump
  obtain ⟨Λ, U⟩ := exists_onCluster_le R₀
  obtain ⟨L, l⟩ := pow_unbounded_of_one_lt (Λ ^ w * ℓ ^ M) one_lt_ell
  obtain ⟨K, B, T⟩ := ((B L).and (eventually_gt_atTop ((Λ ^ w * ℓ ^ M * (ℓ ^ R₀) ^ 10) ^ 2))).exists
  refine ⟨K, w, o, fun 𝕜 C o far s R => ?_⟩
  obtain ⟨R', r, I⟩ := ((eventually_ge_atTop R).and (C.eventually_all.2 fun c _ => eventually_mapsTo c R₀)).exists
  filter_upwards [B 𝕜 _ s (Finset.mem_image.2 ⟨1, o, by simp⟩) R', mul_moved_mem 𝕜 R₀] with k ⟨g, i, b⟩ D d n ε e p m
  obtain ⟨j, P⟩ := polynomial_mem m
  have := ell_pos
  refine ⟨g * p, ⟨i.mul j, fun y z => ?_⟩, ?_, fun c x v => ?_⟩
  · grw [Pi.mul_apply, nnnorm_mul, polynomial_le m, pow_le_pow_right' (one_le_height y) (show d + k ≤ 6 * k by omega),
      (b y (region_mono r z)).decay]
    exact mul_le_of_le_one_right' (pow_le_one' (Finset.prod_le_one fun _ _ => gap_le_one ..) _)
  · refine mem_small (Submodule.mem_sup_left (polynomial_mul_mem m
      (q := fun y => onCluster (w * k) 1 (fun y => g y - spikeProd y ^ (w * k)) y / ℓ ^ (M * k)) ⟨by is_fn, fun y z => ?_⟩)) fun y => ?_
    · grw [nnnorm_div, U y z _ 1 (fun y => g y - spikeProd y ^ (w * k)) _ (b _ (I 1 o z)).near]
      refine le_of_eq_of_le ?_ (pow_le_one' (div_le_one_of_le₀ l.le zero_le) k)
      simp only [nnnorm_pow, nnnorm_ell, inv_pow, div_inv_eq_mul]; ring
    · simp only [onCluster_apply, moved_one, show twist 1 y = 1 by simp [twist], Pi.sub_apply, Pi.mul_apply, one_mul]
      have := spikeProd_ne_zero y
      field_simp
  · refine mem_small (D d n ε e p m c (fun y => onCluster (w * k) c g y / ℓ ^ (M * k)) ⟨by is_fn, fun y z => ?_⟩) fun y => by
      simp only [onCluster_apply, Pi.mul_apply, Function.comp]; ring
    have G : ∏ γ ∈ (C.image fun c => c.2 * c.1⁻¹).erase 1, gap (γ • (moved c y).1) (moved c y).2 ≤ if c.1 = c.2 then 1 else gap y.1 y.2 := by
      split_ifs with h
      · exact Finset.prod_le_one fun _ _ => gap_le_one ..
      · grw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨mul_inv_eq_one.not.2 (Ne.symm h), Finset.mem_image_of_mem (fun c => c.2 * c.1⁻¹) x⟩),
          Finset.prod_le_one fun _ _ => gap_le_one ..]
        simp [moved, mul_smul]
    have H := lt_of_pow_lt_pow_left₀ 2 zero_le (T.trans_le (far c x v y))
    have h := mem_region_iff_height.1 z
    have a := (b _ (I c x z)).decay
    have := height_pos y
    have := height_pos (moved c y)
    rw [← le_div_iff₀ (by positivity), mul_div_assoc] at a
    grw [nnnorm_div, U y z _ _ _ _ a, G]
    refine le_of_eq_of_le ?_ (mul_le_of_le_one_right' (pow_le_one' (div_le_one_of_le₀
      (show Λ ^ w * ℓ ^ M * ((ℓ ^ R₀) ^ 4 * height y ^ 6) ≤ height y * height (moved c y) by grw [← H, h, ← pow_add]) zero_le) k))
    simp only [nnnorm_pow, nnnorm_ell, inv_pow, div_pow, mul_pow]
    field_simp; ring

end Peaks
open Peaks

theorem exists_imitation (R₀ M : ℕ) : ∃ (K : ℝ≥0) (w : ℕ), 0 < w ∧ ∀ (𝕜) (A B), Clusters K A B → ∀ (C : Finset _), ↑C ⊆ A ×ˢ B → ∀ R,
    ∀ᶠ k : ℕ in atTop, ∀ c ∈ C, ∀ d ≤ k, ∀ ε > (0 : ℝ≥0), ∀ p ∈ differences 𝕜 R₀ ^ d * affine 𝕜 R₀ ^ k,
      let small := mult _ _ (ℓ ^ (M * k)) * differences 𝕜 R₀ ^ d * Sec 𝕜 (region _ R₀) 1 ⊔ Sec 𝕜 (region _ R₀) fun _ => ε
      ∃ f ∈ Sec 𝕜 (region _ R) (canon₂ ^ (2 * (w * k))), onCluster (w * k) c f - p ∈ small ∧ ∀ c' ∈ C, c' ≠ c → onCluster (w * k) c' f ∈ small := by
  classical
  obtain ⟨K, w, o, h⟩ := exists_imitation_one R₀ M
  refine ⟨K, w, o, fun 𝕜 A B s C u R => C.eventually_all.2 fun c x => ?_⟩
  obtain ⟨R', I⟩ := (eventually_mapsTo c⁻¹ R).exists
  refine (h 𝕜 (C.image (c⁻¹ * ·)) (Finset.mem_image.2 ⟨c, x, by simp⟩) (Finset.forall_mem_image.2 fun b m n y => ?_) ?_ R').mono
    fun k h d l ε e p m => ?_
  · obtain n | n := not_and_or.1 (Prod.ext_iff.not.1 (inv_mul_eq_one.not.1 n))
    · grw [s.left (u x).1 (u m).1 n y.1, ← spread_sl_smul c.1⁻¹, spread_le_height]; gcongr <;> simp [height_prod, moved, mul_smul]
    · grw [s.right (u x).2 (u m).2 n y.2, ← spread_sl_smul c.2⁻¹, spread_le_height]; gcongr <;> simp [height_prod, moved, mul_smul]
  · simp only [Finset.coe_image]
    rintro _ ⟨_, ⟨a, i, rfl⟩, rfl⟩ _ ⟨_, ⟨b, j, rfl⟩, rfl⟩ n z
    have m {a} (i : a ∈ C) := Set.mul_mem_mul (u i).2 (Set.inv_mem_inv.2 (u i).1)
    simpa [mul_smul] using s.graphs (m i) (m j) (fun e => n (by simpa [mul_assoc] using congrArg (· * c.1) e)) (c.1 • z)
  · obtain ⟨f, ⟨i, b⟩, p, q⟩ := h d l ε e p m
    refine ⟨fun y => f (moved c⁻¹ y) / twist c⁻¹ y ^ (w * k), ⟨by unfold twist; is_fn, fun y z => ?_⟩, ?_, fun b m n => ?_⟩
    · rw [nnnorm_div, nnnorm_pow]; exact div_le_of_le_mul₀ zero_le zero_le ((b _ (I z)).trans_eq (weight_moved ..))
    · rwa [onCluster_moved, inv_mul_cancel]
    · rw [onCluster_moved]; exact q _ (Finset.mem_image_of_mem _ m) (inv_mul_eq_one.not.2 n.symm)

end SteinbergRankThree.CoordinateGeneration
