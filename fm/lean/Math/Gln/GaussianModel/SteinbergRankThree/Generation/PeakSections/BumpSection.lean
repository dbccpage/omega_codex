import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.GraphIdeals
import Gln.GaussianModel.SteinbergRankThree.Generation.LeafTests
import Gln.GaussianModel.SteinbergRankThree.Generation.PeakSections.BrianconSkoda

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration.Peaks
open Half Filter Finset
open scoped NNReal MatrixGroups Classical

variable [Datum] {𝕜 : Coef}

theorem pow_mem_sup {P : Type} [Leaf P] {Y : Set P} {ω G : P → ℝ≥0} {t : ℝ≥0} {θ : P → Cl} (d : Domain 𝕜 Y) (a : NefOn 𝕜 Y (ω * G))
    (b : NefOn 𝕜 Y fun z => ω z * t) (g : ∀ z, G z ≤ 1) (l : t ≤ 1) (p : 0 < t) (h : θ ∈ Sec 𝕜 Y fun z => ω z * (G z ⊔ t)) :
    ∀ᶠ k : ℕ in atTop, θ ^ (3 * k) ∈ Sec 𝕜 Y (ω ^ (3 * k) * G ^ k) ⊔ Sec 𝕜 Y fun z => ω z ^ (3 * k) * t ^ k := by
  have e : univ.sup ![ω * G, fun z => ω z * t] = fun z => ω z * (G z ⊔ t) := by ext1 z; simp [univ_fin2, mul_max]
  filter_upwards [sec_sup_le (𝓡 := ∅) (ω := ![ω * G, fun z => ω z * t]) d (by simp) (Fin.forall_fin_two.2 ⟨a, b⟩)] with k s
  replace s := s 1 (one_mem _) (t ^ k) (by positivity)
  simp only [e, one_mul, Fintype.card_fin] at s
  have u (z) : ω z * (G z ⊔ t) ≤ ω z := mul_le_of_le_one_right' (sup_le (g z) l)
  have v (z x) : (ω z * (G z ⊔ t)) ^ (2 * k) * (ω z * x) ^ k ≤ ω z ^ (3 * k) * x ^ k := by grw [u]; apply le_of_eq; ring
  refine (s.trans (sup_le (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_of_le_left ?_, le_sup_of_le_right ?_⟩)) (le_sup_of_le_right ?_)))
    (pow_mem_Sec h _) <;> refine Sec_mono le_rfl fun z _ => ?_
  exacts [v z _, v z _, (mul_comm _ _).trans_le (mul_le_mul' (pow_le_pow_left' (u z) _) le_rfl)]

def spikeProd (y : Hs × Hs) : Cl := decayingWeightFunction y.1 * decayingWeightFunction y.2

@[fun_prop] theorem isFn_spikeProd : IsFn 𝕜 spikeProd := by unfold spikeProd; is_fn
@[fun_prop] theorem isInv_spikeProd : IsInv 𝕜 spikeProd := by unfold spikeProd decayingWeightFunction; is_fn
@[simp] theorem spikeProd_ne_zero (y) : spikeProd y ≠ 0 := by simp [spikeProd]
theorem weight_pos (y) : 0 < canon₂ y := by simp [canon₂]

def size (y : Hs × Hs) : ℝ≥0 := ‖spikeProd y‖₊ / canon₂ y ^ 2

theorem nnnorm_spikeProd (y) : ‖spikeProd y‖₊ = canon₂ y ^ 2 * size y := (mul_div_cancel₀ _ (pow_pos (weight_pos y) 2).ne').symm

theorem size_mul_heights (y) : size y ^ 3 * (height y.1 * height y.2) ≤ 1 := by
  refine le_of_eq_of_le ?_ (mul_le_one' (decayingWeightFunction_pow_mul_height y.1) (decayingWeightFunction_pow_mul_height y.2))
  simp only [size, spikeProd, canon₂, nnnorm_mul]; ring

theorem size_mul_height (y) : size y ^ 3 * height y ≤ 1 := by
  grw [← size_mul_heights y, height_prod]; gcongr; simp

theorem size_le_one (y) : size y ≤ 1 :=
  (pow_le_one_iff three_ne_zero).1 ((le_mul_of_one_le_right' (one_le_height y)).trans (size_mul_height y))

theorem size_mul_spread {y : Hs × Hs} {z} (h : gap z y.2 < 1) : size y ^ 6 * spread z y.1 ≤ ℓ ^ 4 := by
  grw [spread_triangle z y.2, spread_le_of_gap h, spread_le_height]
  exact le_of_eq_of_le (by ring) (mul_le_of_le_one_right' (pow_le_one' (size_mul_heights y) 2))

theorem exists_correction : ∃ v : ℕ, ∀ L : ℕ, ∀ᶠ K in atTop, ∀ (𝕜) (S : Finset SL(3, ℚ_[ℓ])), Scattered K S → 1 ∈ S → ∀ R, ∀ᶠ k : ℕ in atTop,
    spikeProd ^ (v * k) ∈ (Sec 𝕜 (region _ R) fun y => canon₂ y ^ (2 * (v * k)) * (∏ γ ∈ S.erase 1, gap (γ • y.1) y.2) ^ k) ⊔
      Sec 𝕜 (region _ R) fun y => canon₂ y ^ (2 * (v * k)) * ((ℓ : ℝ≥0)⁻¹ ^ L) ^ k := by
  obtain ⟨C, K₀, N⟩ := nef_graphs
  refine ⟨3 * (C + 1), fun L => ?_⟩
  have p : 0 < (ℓ : ℝ≥0)⁻¹ ^ L := pow_pos (inv_pos.2 ell_pos) _
  filter_upwards [eventually_ge_atTop K₀, eventually_gt_atTop (ℓ ^ 4 / ((ℓ : ℝ≥0)⁻¹ ^ L) ^ 6)] with K a b 𝕜 S s o R
  have c : Nef 𝕜 canon₂ := ((nef_canon 𝕜).comp isFn_fst).mul ((nef_canon 𝕜).comp isFn_snd)
  replace N := N 𝕜 (Matrix.SpecialLinearGroup.toGL '' (S.erase 1 : Set SL(3, ℚ_[ℓ])))
    (Set.Pairwise.image fun γ m δ n e z => a.trans (s (mem_of_mem_erase m) (mem_of_mem_erase n) e z))
  simp only [finprod_mem_image Matrix.SpecialLinearGroup.toGL_injective.injOn, finprod_mem_coe_finset, ← Hs.sl_smul] at N
  refine (pow_mem_sup (ω := canon₂ ^ (2 * (C + 1))) (G := fun y => ∏ γ ∈ S.erase 1, gap (γ • y.1) y.2) (θ := spikeProd ^ (C + 1))
    (domain_region 𝕜 R) (((c.pow (C + 2)).mul N R).congr fun y _ => by simp [canon₂]; ring)
    (((c.pow (2 * (C + 1))).mul (.ell (-L)) R).congr fun y _ => by simp) (fun y => prod_le_one fun _ _ => gap_le_one ..)
    (pow_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) _) p ⟨isFn_spikeProd.pow _, fun y _ => ?_⟩).mono fun k h => ?_
  · simp only [Pi.pow_apply, nnnorm_pow, nnnorm_spikeProd, mul_pow, pow_mul]
    refine mul_le_mul' le_rfl ((pow_le_of_le_one zero_le (size_le_one y) (by simp)).trans ?_)
    by_cases! h : ∃ γ ∈ S.erase 1, gap (γ • y.1) y.2 < 1
    · obtain ⟨γ, m, h⟩ := h
      refine le_sup_of_le_right (le_of_not_gt fun n => ((div_lt_iff₀' (pow_pos p 6)).1 b).not_ge ?_)
      grw [← size_mul_spread h, n, s (mem_of_mem_erase m) o (ne_of_mem_erase m) y.1, one_smul]
    · exact le_sup_of_le_left ((size_le_one y).trans (one_le_prod h))
  · simp only [Pi.mul_def, Pi.pow_apply, ← pow_mul] at h
    rwa [show (C + 1) * (3 * k) = 3 * (C + 1) * k by ring, show 2 * (C + 1) * (3 * k) = 2 * (3 * (C + 1) * k) by ring, pow_mul _ L] at h

structure IsBump (S : Finset SL(3, ℚ_[ℓ])) (t : ℝ≥0) (n k : ℕ) (g : Hs × Hs → Cl) (y : Hs × Hs) : Prop where
  near : ‖g y - spikeProd y ^ n‖₊ ≤ canon₂ y ^ (2 * n) * t ^ k
  decay : ‖g y‖₊ * height y ^ (6 * k) ≤ canon₂ y ^ (2 * n) * (∏ γ ∈ S.erase 1, gap (γ • y.1) y.2) ^ (2 * k)

theorem exists_bump : ∃ w > 0, ∀ L : ℕ, ∀ᶠ K in atTop, ∀ (𝕜) (S : Finset SL(3, ℚ_[ℓ])), Scattered K S → 1 ∈ S → ∀ R, ∀ᶠ k : ℕ in atTop,
    ∃ g, IsFn 𝕜 g ∧ ∀ y ∈ region _ R, IsBump S ((ℓ : ℝ≥0)⁻¹ ^ L) (w * k) k g y := by
  obtain ⟨v, h⟩ := exists_correction
  refine ⟨18 + 2 * v, by omega, fun L => (h L).mono fun K h 𝕜 S s o R => ?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop' two_pos).eventually (h 𝕜 S s o R)] with k h
  obtain ⟨g, ⟨i, a⟩, e, b, h⟩ := Submodule.mem_sup.1 h
  dsimp only [id] at a b h
  refine ⟨fun y => spikeProd y ^ (18 * k) * g y, by is_fn, fun y m => ⟨?_, ?_⟩⟩
  · rw [show spikeProd y ^ (18 * k) * g y - spikeProd y ^ ((18 + 2 * v) * k) = -(spikeProd y ^ (18 * k) * e y) by
      linear_combination (norm := (simp only [Pi.add_apply, Pi.pow_apply]; ring1)) spikeProd y ^ (18 * k) * congrFun h y]
    grw [nnnorm_neg, nnnorm_mul, nnnorm_pow, nnnorm_spikeProd, size_le_one, b.2 y m]; dsimp only
    grw [pow_le_pow_right_of_le_one' (pow_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) L) (show k ≤ 2 * k by omega)]
    apply le_of_eq; ring
  · grw [nnnorm_mul, nnnorm_pow, nnnorm_spikeProd, a y m]
    exact le_of_eq_of_le (by ring) (mul_le_of_le_one_right' (pow_le_one' (size_mul_height y) (6 * k)))

end SteinbergRankThree.CoordinateGeneration.Peaks
