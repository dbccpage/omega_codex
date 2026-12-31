import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.EulerProducts
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Tate.MellinTransform

noncomputable section
namespace Automorphic.Rankin
open NumberField Filter Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open MeasureTheory hiding integral
open Complex (I)
open mixedEmbedding (mixedSpace)
open scoped SchwartzMap Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : Finset (Place F)} {y : Fin 2 → Adele F} {v w : Place F} {G Φ : (Fin 2 → Adele F) → ℂ}

def rowNorm (v : Place F) (y : Fin 2 → Adele F) : ℝ := max ‖ev v (y 0)‖ ‖ev v (y 1)‖

def primitive (S : Finset (Place F)) : Set (Fin 2 → Adele F) := {y | ∀ v ∉ S, rowNorm v y = 1}

theorem rowNorm_le {r : ℝ} : rowNorm v y ≤ r ↔ ∀ i, ‖ev v (y i)‖ ≤ r := by simp [rowNorm]

@[fun_prop] theorem continuous_rowNorm (v : Place F) : Continuous (rowNorm v) := by unfold rowNorm; fun_prop

theorem rowNorm_smul (x : Adele F) : rowNorm v (x • y) = ‖ev v x‖ * rowNorm v y := by simp [rowNorm, mul_max_of_nonneg]

theorem isClosed_primitive : IsClosed (primitive S) := by
  simp only [primitive, Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

theorem smul_eq_vecMul (t : Idele F) (y : Fin 2 → Adele F) : t.1 • y = Matrix.vecMul y (diagonalGL t t).1 := by
  ext1 i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, mul_comm]

theorem preserving_idele_smul (t : Idele F) :
    MeasurePreserving (fun y : Fin 2 → Adele F => t.1 • y) volume (ENNReal.ofReal (inorm t ^ 2)⁻¹ • volume) :=
  ⟨(continuous_const_smul _).measurable, by simp only [smul_eq_vecMul, map_vecMul, det_diagonalGL, map_mul, sq]⟩

theorem integral_idele_smul (t : Idele F) (G : (Fin 2 → Adele F) → ℂ) : ∫ y, G y = (inorm t : ℂ) ^ 2 * ∫ y, G (t.1 • y) := by
  rw [(preserving_idele_smul t).integral_comp (Homeomorph.smul t).measurableEmbedding, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  simp [(inorm_pos t).ne']

def sievedPrimitiveRowSet (T : Finset {v // v ∉ S}) := {y : Fin 2 → Adele F | ∀ v ∈ T, 1 ≤ rowNorm v.1 y}

theorem measurable_sievedPrimitiveRowSet (T : Finset {v // v ∉ S}) : MeasurableSet (sievedPrimitiveRowSet T) := IsClosed.measurableSet <| by
  simp only [sievedPrimitiveRowSet, Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le continuous_const (continuous_rowNorm _)

theorem sieve_step {c : ℂ} (i : Integrable G) (z : ∀ y, G y ≠ 0 → rowNorm v y ≤ 1) (e : ∀ᵐ y, rowNorm v y ≤ 1 → G ((primeIdele v).1 • y) = c * G y) :
    ∫ y in {y | 1 ≤ rowNorm v y}, G y = (1 - c / (pnorm v : ℂ) ^ 2) * ∫ y, G y := by
  have o : MeasurableSet {y | 1 ≤ rowNorm v y} := (isClosed_le continuous_const (continuous_rowNorm v)).measurableSet
  have b : ∀ᵐ y, {y | 1 ≤ rowNorm v y}ᶜ.indicator G ((primeIdele v).1 • y) = c * G y := e.mono fun y e => by
    have s : rowNorm v ((primeIdele v).1 • y) < 1 ↔ rowNorm v y ≤ 1 := by
      have : (0 : ℝ) < (pnorm v : ℝ)⁻¹ := inv_pos.2 (mod_cast (one_lt_pnorm v).pos)
      simp only [rowNorm, max_lt_iff, norm_lt_one_iff]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, norm_ev_primeIdele, mul_le_iff_le_one_right this, max_le_iff]
    simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, s]
    split_ifs with l
    exacts [e l, by rw [not_not.1 (mt (z y) l), mul_zero]]
  rw [eq_sub_of_add_eq (integral_add_compl o i), ← integral_indicator o.compl, integral_idele_smul (primeIdele v) ({y | 1 ≤ rowNorm v y}ᶜ.indicator G),
    integral_congr_ae b, integral_const_mul, inorm_primeIdele]
  push_cast; ring

theorem tendsto_sievedPrimitiveRowSet (i : Integrable G) (z : ∀ y, G y ≠ 0 → ∀ v ∉ S, rowNorm v y ≤ 1) :
    Tendsto (fun T : Finset {v // v ∉ S} => ∫ y, (sievedPrimitiveRowSet T).indicator G y) atTop (𝓝 (∫ y, (primitive S).indicator G y)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖G y‖) (.of_forall fun T => (i.indicator (measurable_sievedPrimitiveRowSet T)).1)
    (.of_forall fun T => .of_forall fun y => norm_indicator_le_norm_self G y) i.norm (.of_forall fun y => tendsto_const_nhds.congr' ?_)
  by_cases n : G y = 0
  · exact .of_forall fun T => by simp only [Set.indicator_apply, n, ite_self]
  by_cases q : y ∈ primitive S
  · exact .of_forall fun T => by simp only [Set.indicator_of_mem q, Set.indicator_of_mem (show y ∈ sievedPrimitiveRowSet T from fun v _ => (q v v.2).ge)]
  obtain ⟨v, a, b⟩ := not_forall₂.1 q
  filter_upwards [eventually_ge_atTop {⟨v, a⟩}] with T l
  rw [Set.indicator_of_notMem q, Set.indicator_of_notMem
    (show y ∉ sievedPrimitiveRowSet T from fun h => b ((z y n v a).antisymm (h ⟨v, a⟩ (Finset.singleton_subset_iff.1 l))))]

theorem integral_eq_primitive {χ} {s : ℂ} (l : 1 ≤ s.re) (p : Plain S Φ) (i : Integrable fun y => Φ y * G y)
    (e : ∀ v, ∀ᵐ y, G ((primeIdele v).1 • y) = power χ (s - 1) (primeClass v) ^ 2 * G y) :
    ∫ y, Φ y * G y = double S χ s * ∫ y in primitive S, Φ y * G y := by
  set f := fun y => Φ y * G y
  have z (y) (n : f y ≠ 0) (v) (m : v ∉ S) := rowNorm_le.2 (p.support (left_ne_zero_of_mul n) v m)
  have step (T : Finset {v // v ∉ S}) : ∫ y, (sievedPrimitiveRowSet T).indicator f y = (∏ v ∈ T, (1 - power χ s (primeClass v.1) ^ 2)⁻¹)⁻¹ * ∫ y, f y := by
    rw [Finset.prod_inv_distrib, inv_inv]
    induction T using Finset.induction with
    | empty => simp [sievedPrimitiveRowSet]
    | insert v T n k =>
      rw [show sievedPrimitiveRowSet (insert v T) = {y | 1 ≤ rowNorm v.1 y} ∩ sievedPrimitiveRowSet T from Set.ext fun y => Finset.forall_mem_insert ..,
        ← Set.indicator_indicator, integral_indicator (isClosed_le continuous_const (continuous_rowNorm v.1)).measurableSet,
        sieve_step (c := power χ (s - 1) (primeClass v.1) ^ 2) (i.indicator (measurable_sievedPrimitiveRowSet T))
          fun y h => z y (fun o => h (by simp [o])) v v.2, k, Finset.prod_insert n]
      · have : (pnorm v.1 : ℂ) ≠ 0 := mod_cast (one_lt_pnorm v.1).ne_bot
        simp only [power_prime, neg_sub', sub_neg_eq_add, Complex.cpow_add _ _ this, Complex.cpow_one]
        field_simp
      filter_upwards [e v.1] with y e h
      have t : (primeIdele v.1).1 • y ∈ sievedPrimitiveRowSet T ↔ y ∈ sievedPrimitiveRowSet T := forall₂_congr fun w h => by
        rw [rowNorm_smul, ev_primeIdele_ne (Subtype.val_injective.ne (ne_of_mem_of_not_mem h n)), norm_one, one_mul]
      simp only [Set.indicator_apply, t, f, e, p.prime y v.2 (rowNorm_le.1 h)]
      split <;> ring
  rw [← integral_indicator isClosed_primitive.measurableSet, tendsto_nhds_unique ((tendsto_sievedPrimitiveRowSet i z).congr step)
    ((Tendsto.inv₀ (hasProd_double χ S l) (double_ne_zero χ S l)).mul_const (∫ y, f y)), mul_inv_cancel_left₀ (double_ne_zero χ S l)]

theorem pairing_eq_primitive {H : GA F → ℂ} {C χ} {s : ℂ} (d : Decays H C) (r : Tate.Rapid Φ) (p : Plain S Φ) (h : s.re = 4) :
    pairing H Φ χ s = double S χ s * ∫ y in primitive S, Φ y * zeta H χ s (ofRow y) :=
  integral_eq_primitive (by linarith) p (d.integrable_pairing χ (by linarith) r) fun v => ae_row_ofRow.mono fun y e => by
    have := zeta_ofRow (g := diagonalGL (primeIdele v)⁻¹ (primeIdele v) * ofRow y) χ d.1 s (by simp)
    rw [row_diagonal_mul, e] at this
    rw [this, zeta_diagonal χ d.1, div_inv_eq_mul, QuotientGroup.mk_mul, map_mul, sq, primeClass]

end Automorphic.Rankin
