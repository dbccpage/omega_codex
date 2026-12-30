import Gln.Reciprocity.FontaineMazur.Boxes.Ground.GaloisLevels
import Gln.Reciprocity.FontaineMazur.Boxes.FrobeniusModel
import Gln.Reciprocity.FontaineMazur.Registers.Places
import Gln.Reciprocity.FontaineMazur.Boxes.Ground.Descent

noncomputable section

open Finset Real FontaineMazurTheory.Primes FontaineMazurTheory.Registers
open FontaineMazurTheory.Traces (window mem_window)
open FontaineMazurTheory.Traces.Galois (restrict)
open scoped NNReal BigOperators

namespace FontaineMazurTheory.Boxes

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {U : Subgroup Gal(Ω/ℚ)} {p : ℕ}
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V : Places Λ} {F : Type} [Field F] [NumberField F]
  [IsGalois ℚ F] [Algebra F Ω] {A : Type} [Finite A] [Nonempty A] {δ : ℝ}

variable (V U) in
abbrev levelPlaces : EqualPlaces Λ := (V.galoisIn Ω (fieldOf U)).equalPlaces

variable (G V U) in
@[reducible] def frobModel : FrobModel Gal(Ω/ℚ) where
  toModel := G.model (levelPlaces U V)
  frob {p} v := liftFrob Ω p v.1

local notation "𝓜" => frobModel U G V

instance frobeniusModel_hasReadings : (𝓜).HasReadings := hasReadings _

instance nonempty_frobenii : Nonempty (frobenii (ramified F) (law F) p) := by
  by_cases h : p.Prime ∧ p ∉ ramified F
  · obtain ⟨g, pos⟩ := exists_law_pos F h.1
    exact ⟨g, (mem_frobenii h.1 h.2).2 pos⟩
  · exact ⟨1, by rw [frobenii, if_neg h]; simp⟩

namespace IsLevel

variable (h : IsLevel bad U)
include h

theorem isGoodFrobenius (hp : p.Prime) (good : p ∉ bad) (v : (𝓜).Place p) :
    Character.IsGoodFrobenius bad p ((𝓜).frob v) :=
  ⟨hp, good, isFrobenius_liftFrob (h.notMem_ramified good) ((mem_frobenii hp (h.notMem_ramified good)).1 v.2)⟩

variable (G V) (le : U ≤ (restrict Ω F).ker)
include le

section Prime

variable (hp : p.Prime) (good : p ∉ bad)
include hp good

open Classical in
theorem sum_depth (g : Gal(F/ℚ)) :
    ∑ v : (𝓜).Place p with restrict Ω F ((𝓜).frob v) = g, (levelPlaces U V).depth v = V.galoisIn Ω F p g := by
  have good' := h.notMem_ramified good
  rw [V.galoisIn_eq_sum (h.ker.le.trans le) good', sum_filter, sum_filter]
  simp only [good', if_false]
  refine (sum_coe_sort _ fun k : Gal(fieldOf U/ℚ) =>
    if restrict Ω F (liftFrob Ω p k) = g then V.galoisIn Ω (fieldOf U) p k else 0).trans
    (sum_subset (subset_univ _) fun k _ not => ite_eq_right_iff.2 fun _ => ?_)
  refine (((V.galoisIn Ω _).nonneg p k).eq_or_lt.resolve_right fun pos => (size_pos pos).ne' ?_).symm
  rw [PlaceDepths.size_eq _ hp good', (V.galoisIn Ω _).law_eq_zero_of_notMem hp good' not, mul_zero]

theorem sum_size_mul (f : Gal(F/ℚ) → ℝ) :
    ∑ v : (𝓜).Place p, size ((levelPlaces U V).depth v) * f (restrict Ω F ((𝓜).frob v)) =
      ∑ g, size (V.galoisIn Ω F p g) * f g := by
  classical
  rw [← sum_fiberwise univ fun v : (𝓜).Place p => restrict Ω F ((𝓜).frob v)]
  refine sum_congr rfl fun g _ => ?_
  rw [← h.sum_depth G V le hp good, size_sum, sum_mul]
  exact sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2]

theorem expect_frob (f : Gal(F/ℚ) → ℝ) :
    𝔼 v : (𝓜).Place p, f (restrict Ω F ((𝓜).frob v)) = ∑ g, law F p g * f g := by
  have := h.sum_size_mul G V le hp good f
  rw [← (levelPlaces U V).mul_expect_div hp] at this
  have ne (v) := (size_pos ((levelPlaces U V).pos hp v)).ne'
  simp only [mul_div_cancel_left₀ _ (ne _), (V.galoisIn Ω F).size_eq hp (fun m => good (h.ramified_subset le m)),
    mul_assoc, ← mul_sum] at this
  exact mul_left_cancel₀ (log_prime_pos hp).ne' this

theorem sum_pairing (hδ : 0 ≤ δ) (y x : Gal(F/ℚ) → RealFiltration G.Sub) :
    ∑ v : (𝓜).Place p, pairing (δ • (levelPlaces U V).depth v) (y (restrict Ω F ((𝓜).frob v)))
      (x (restrict Ω F ((𝓜).frob v))) = ∑ g, pairing (δ • V.galoisIn Ω F p g) (y g) (x g) := by
  classical
  rw [← sum_fiberwise univ fun v : (𝓜).Place p => restrict Ω F ((𝓜).frob v)]
  refine sum_congr rfl fun g _ => ?_
  rw [← h.sum_depth G V le hp good, smul_sum,
    pairing_sum_depth (fun v _ => smul_nonneg hδ ((levelPlaces U V).nonneg v))]
  · exact sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2]
  · intro v _ w _ ne
    exact (((levelPlaces U V).apart {⟨p, v⟩, ⟨p, w⟩}).smul (fun _ _ => hδ)).disjoint ⟨p, v⟩ (by simp) ⟨p, w⟩
      (by simp) (by simpa using ne)

variable {G V} {y x : (frobModel U G V).Place p → Point G A} {y' x' : Gal(F/ℚ) → RealFiltration G.Sub}

theorem mul_expect_pair (hδ : 0 < δ) (hy : ∀ v, (y v).filt = y' (restrict Ω F ((𝓜).frob v)))
    (hx : ∀ v, (x v).filt = x' (restrict Ω F ((𝓜).frob v))) :
    δ * log p * 𝔼 v, ((𝓜).atDepth v δ).pair (y v) (x v) =
      ∑ g, pairing (δ • V.galoisIn Ω F p g) (y' g) (x' g) := by
  rw [← h.sum_pairing G V le hp good hδ.le, ← (levelPlaces U V).mul_expect_div hp, mul_comm δ, mul_assoc,
    mul_expect]
  congr 2 with v
  rw [G.model_atDepth_pair (levelPlaces U V) hp v hδ, hy, hx, size_smul, ← mul_div_assoc,
    mul_div_mul_left _ _ hδ.ne']

theorem mul_expect_localDistance_sq_eq_sum_defect (hδ : 0 < δ) (hy : ∀ v, (y v).filt = y' (restrict Ω F ((𝓜).frob v)))
    (hx : ∀ v, (x v).filt = x' (restrict Ω F ((𝓜).frob v))) :
    δ * log p * 𝔼 v, ((𝓜).atDepth v δ).dis (y v) (x v) ^ 2 =
      2 * ∑ g, defect (δ • V.galoisIn Ω F p g) (y' g) (x' g) := by
  have a := h.mul_expect_pair le hp good hδ hy hx
  have b := h.mul_expect_pair le hp good hδ hy hy
  have c := h.mul_expect_pair le hp good hδ hx hx
  simp only [Traces.Points.Pairing.pair_self, pairing_self (smul_nonneg hδ.le (PlaceDepths.nonneg _ _ _))] at b c
  simp only [Traces.Points.Pairing.dis_sq_eq_norm_sq_add_sub_pair, expect_sub_distrib, expect_add_distrib, ← mul_expect, defect,
    sum_sub_distrib, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
  linarith

end Prime

variable {G V}

theorem filt_barycentre {w b X : ℝ} (hb : 0 ≤ b) (hX : 0 ≤ X) (large : ∀ p ∈ bad, (p : ℝ) < X)
    {z : ∀ p, (𝓜).Place p → Point G A} {z' : ℕ → Gal(F/ℚ) → RealFiltration G.Sub}
    (eq : ∀ p ∈ window w X, ∀ v, (z p v).filt = z' p (restrict Ω F ((𝓜).frob v))) :
    Point.filt ((𝓜).barycentre z w b X) = (b * X)⁻¹.toNNReal •
      barycentre (window w X ×ˢ univ) (fun v => (b * X / v.1) • V.galoisIn Ω F v.1 v.2) fun v => z' v.1 v.2 := by
  refine congrArg ((b * X)⁻¹.toNNReal • · : RealFiltration G.Sub → _) ?_
  refine (barycentre_smul (fun v _ => (levelPlaces U V).nonneg v.2) (fun v : Σ p, (𝓜).Place p => (z v.1 v.2).filt)
    fun v => (b * X / v.1).toNNReal).trans (barycentre_eq_barycentre fun y => ?_)
  rw [sum_sigma, sum_product]
  refine sum_congr rfl fun p mem => ?_
  obtain ⟨hp, ge, -⟩ := mem_window.1 mem
  have nonneg : 0 ≤ b * X / p := by positivity
  simp only [coe_toNNReal _ nonneg, eq p mem]
  exact h.sum_pairing G V le hp (fun m => (large p m).not_ge ge) nonneg (fun _ => y) (z' p)

end IsLevel

end FontaineMazurTheory.Boxes
