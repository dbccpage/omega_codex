import Gln.Reciprocity.FontaineMazur.BaseCurve.Degree.Heights
import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.Approximation

open Real Filter MetricLattice

namespace FontaineMazurTheory.BaseCurve

open Weil Bundle Degree

variable {Λ : DepthSpace} {E : Bundle Λ} {P : PrimeDepths Λ} {c b : ℝ}

theorem contact_inf_inf_le {δ : Λ} (h : 0 ≤ δ) (X Y R : E.Sub) :
    contact δ (X ⊓ R) (Y ⊓ R) ≤ contact δ X Y + contact δ (X ⊓ Y) R := by
  rw [← relVal_red_inf h, ← relVal_red_inf h, ← relVal_red_inf h, ← inf_inf_distrib_right]
  refine (relVal_triangle _ ((X ⊓ Y).red δ ⊓ R.red δ) _).trans (add_le_add ?_ le_rfl)
  rw [relVal_inf_eq_of_le (inf_le_left.trans (Sub.red_mono inf_le_right δ))]
  exact relVal_mono (inf_le_inf (Sub.red_mono inf_le_left δ) (Sub.red_mono inf_le_left δ)) le_rfl

theorem approachesCurve_lowering {S : ℕ → (ℝ → ℝ) → E.Sub} (hS : ∀ n, IsFirstCurve P c (unit n)⁻¹ (S n)) :
    ApproachesCurve P unit fun n D => S n (unit n • D) ⊓ S n (lowering 1 n) := by
  have hc := (hS 0).cap_pos
  have div {D} (hD : IsCompactDivisor D) (n : ℕ) := hD.isDivisor.smul (unit_pos n).le
  have depth (n p : ℕ) (δ : ℝ) : (unit n * δ) • (unit n)⁻¹ • P p = δ • P p := by
    rw [mul_comm, mul_smul, smul_inv_smul₀ (unit_pos n).ne']
  refine ⟨unit_pos, fun {D} hD => ?_, fun {D D'} hD hD' => ?_, ?_, ?_, 2, fun D hD h0 lt ε hε => ?_⟩
  · filter_upwards [eventually_unit_smul_le hD.regular (half_pos hc), eventually_lowering_le zero_le_one (half_pos hc),
      eventually_deg_lowering 1, eventually_disjoint_lowering hD.hasCompactSupport 1] with n capX capY dg disj
    have cap : unit n • D + lowering 1 n ≤ fun _ => c := fun u => (add_le_add (capX u) (capY u)).trans_eq (add_halves c)
    have dY := isDivisor_lowering 1 n
    have e := (hS n).roch.inf_of_disjoint .zero (div hD n) dY disj (by simpa)
    simp only [zero_add] at e
    rw [e, (hS n).roch.val_eq ((div hD n).add dY) cap, (div hD n).deg_add dY, dg, (hS n).dim_eq, deg_smul,
      max_mul_of_nonneg _ _ (unit_pos n).le]
    congr 1 <;> ring
  · filter_upwards [eventually_unit_smul_le hD.regular hc, eventually_unit_smul_le hD'.regular hc] with n cap cap'
    rw [← inf_inf_distrib_right, ← (hS n).roch.map_sup (div hD n) (div hD' n) cap cap']
    congr 2
    exact funext fun u => mul_max_of_nonneg _ _ (unit_pos n).le
  · intro p L D D' j δ hp hL hD hD' lt hj hδ dom ε hε
    filter_upwards [eventually_congruences hS ((hL.add hD).add hD').regular hp, eventually_contact_le hS
      (hL.add hD').regular (hL.add hD').nonneg (hL.add hD').hasCompactSupport lt p hδ.le hε] with n F small
    have pos := unit_pos n
    simp only [smul_add] at F small ⊢
    have red := F.1 (div hL n) (div hD n) (div hD' n) (div hD' n).le_add_right
      (add_le_add (div hD n).le_add_right le_rfl) hj (mul_pos pos hδ) fun u hu => by
        have := mul_le_mul_of_nonneg_left (dom u (pos_of_mul_pos_right hu pos.le)) pos.le
        rwa [mul_add, ← mul_div_assoc] at this
    rw [depth] at red
    refine (lengthMod_inf_le (smul_nonneg hδ.le (P.nonneg p)) ..).trans ?_
    rwa [lengthMod_of_le inf_le_right, lengthMod_eq_zero_iff.2 ((Sub.red_mono inf_le_left _).trans red), zero_add, zero_add]
  · intro p L D D' δ hp hL hD hD' lt hδ apart ε hε
    have all := (hL.add hD).add hD'
    filter_upwards [eventually_congruences hS all.regular hp, eventually_unit_smul_le all.regular hc,
      eventually_contact_le hS all.regular all.nonneg all.hasCompactSupport lt p hδ.le hε] with n F cap small
    have pos := unit_pos n
    have apart' : Apart p (unit n • D) (unit n • D') := fun u j => by simpa [pos.ne'] using apart u j
    simp only [smul_add] at F cap small ⊢
    have zero := F.2 (div hL n) (div hD n) (div hD' n) le_rfl (mul_pos pos hδ) apart'
    rw [depth] at zero
    refine (contact_inf_inf_le (smul_nonneg hδ.le (P.nonneg p)) ..).trans ?_
    rwa [zero, zero_add, (hS n).roch.inf_of_disjoint (div hL n) (div hD n) (div hD' n) apart'.disjoint cap]
  · simpa only [zero_smul, contact_zero, zero_sub] using eventually_degGE_inf hS hD h0 lt 2 le_rfl hε

theorem IsFirstCurve.exists_baseCurve {G : Ground Λ} {S : (ℝ → ℝ) → G.Sub} (h : IsFirstCurve P c b S) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧ G'.HasBaseCurve (P.map φ) := by
  choose S hS using fun n => h.exists_unit (inv_pos.2 (unit_pos n))
  exact (approachesCurve_lowering hS).exists_baseCurve

end FontaineMazurTheory.BaseCurve
