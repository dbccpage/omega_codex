import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.TaylorSeries
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal Topology
open Function Filter Finset IsUltrametricDist

open MvPowerSeries (coeff)

section
variable {K σ : Type*} [NormedField K] [Fintype σ] {F G : MvPowerSeries σ K} {x : σ → K} {u v : K} {r : ℝ≥0}

def Sums (F : MvPowerSeries σ K) (x : σ → K) (v : K) : Prop := HasSum (fun α => coeff α F * ∏ i, x i ^ α i) v

theorem nnnorm_monomial_le (h : ∀ i, ‖x i‖₊ ≤ r) (c : K) (α : σ →₀ ℕ) : ‖c * ∏ i, x i ^ α i‖₊ ≤ ‖c‖₊ * r ^ α.degree := by
  simp only [nnnorm_mul, nnnorm_prod, nnnorm_pow, α.degree_eq_sum, ← prod_pow_eq_pow_sum]; gcongr; apply h

theorem sums_monomial (α : σ →₀ ℕ) (c : K) : Sums (.monomial α c) x (c * ∏ i, x i ^ α i) := by
  simpa [Sums] using hasSum_single (f := fun β => coeff β (.monomial α c) * ∏ i, x i ^ β i) α fun β n => by simp [MvPowerSeries.coeff_monomial_ne n]

theorem sums_C (c : K) : Sums (.C c) x c := by simpa using sums_monomial (x := x) 0 c
theorem sums_X (i : σ) : Sums (.X i) x (x i) := by classical simpa [Finsupp.single_apply, MvPowerSeries.X] using sums_monomial (x := x) (.single i 1) 1
theorem Sums.add (a : Sums F x u) (b : Sums G x v) : Sums (F + G) x (u + v) := by simpa only [Sums, map_add, add_mul] using HasSum.add a b

variable [IsUltrametricDist K]

theorem Sums.mul (a : Sums F x u) (b : Sums G x v) : Sums (F * G) x (u * v) := by
  classical
  have : NonarchimedeanRing K := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  refine (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 (HasSum.mul_of_nonarchimedean a b)).sigma fun α => ?_
  convert hasSum_fintype (β := antidiagonal α) _
  · rw [MvPowerSeries.coeff_mul, sum_mul, ← sum_coe_sort]
    refine sum_congr rfl fun ⟨p, m⟩ _ => ?_
    obtain rfl := mem_antidiagonal.1 m
    simp only [Finsupp.add_apply, pow_add, prod_mul_distrib]; exact mul_mul_mul_comm ..
  all_goals infer_instance

omit [Fintype σ] in
theorem coeff_inv_le (h : ∀ α, ‖coeff α F‖₊ * r ^ α.degree ≤ ‖F.constantCoeff‖₊) (α) : ‖coeff α F⁻¹‖₊ * r ^ α.degree ≤ ‖F.constantCoeff‖₊⁻¹ := by
  classical
  induction α using WellFoundedLT.induction with | _ α ih
  rw [MvPowerSeries.coeff_inv]; split
  · simp [*]
  rw [nnnorm_mul, nnnorm_neg, nnnorm_inv, mul_assoc]
  refine mul_le_of_le_one_right' ((mul_le_mul_left (nnnorm_sum_le_sup_nnnorm ..) _).trans ?_)
  rw [NNReal.finset_sup_mul]
  refine Finset.sup_le fun p m => ?_
  obtain rfl := mem_antidiagonal.1 m
  split
  next l => rw [nnnorm_mul, map_add, pow_add, mul_mul_mul_comm]; exact (mul_le_mul' (h _) (ih _ l)).trans mul_inv_le_one
  simp

end

variable [Datum] {σ : Type*} [Fintype σ] {F : MvPowerSeries σ Cl} {x : σ → Cl} {v : Cl} {r s B : ℝ≥0}

theorem cauchy_of_sums (h : ∀ x : σ → Cl, (∀ i, ‖x i‖₊ ≤ r) → ∃ v, Sums F x v ∧ ‖v‖₊ ≤ B) (α) : ‖coeff α F‖₊ * r ^ α.degree ≤ B := by
  have k (t : Cl) (l : ‖t‖₊ ≤ r) : ‖coeff α F * t ^ α.degree‖₊ ≤ B := le_of_forall_gt_imp_ge_of_dense fun A p => by
    obtain ⟨x, a, b⟩ := exists_nodes
    obtain ⟨v, s, -⟩ := h (fun _ => t) fun _ => l
    obtain ⟨k, u⟩ := ((eventually_cofinite.1 (s.summable.tendsto_cofinite_zero.nnnorm.eventually_le_const
      (u := A) (by simpa using p.pos))).image Finsupp.degree).bddAbove
    simp only [prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum] at u
    refine (coeff_le_of_nodes (W := 1) (B := A) (k := k + α.degree + 1) (c := fun α => coeff α F * t ^ α.degree)
      (fun i j e => by_contra fun n => by simpa [e] using b i j n) a (fun i _ => prod_le_one fun j m => by simp [b i j (ne_of_mem_erase m).symm])
      (fun j => ?_) (fun β l => by_contra fun n => by have := u ⟨β, n, rfl⟩; omega) (by omega)).trans (by simp)
    obtain ⟨v, s, m⟩ := h (fun i => t * x (j i)) fun i => (nnnorm_mul ..).trans_le (mul_le_of_le_of_le_one l (a _))
    exact ⟨v, by simpa only [Sums, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, Finsupp.degree_eq_sum, mul_assoc] using s, m.trans p.le⟩
  simp only [nnnorm_mul, nnnorm_pow] at k
  obtain rfl | p := eq_zero_or_pos r
  · simpa using k 0
  by_contra! n
  have c : Continuous fun r : ℝ≥0 => ‖coeff α F‖₊ * r ^ α.degree := by fun_prop
  obtain ⟨a, l, m⟩ := exists_Ioc_subset_of_mem_nhds ((c.tendsto r).eventually_const_lt n) ⟨0, p⟩
  obtain ⟨t, a, b⟩ := exists_nnnorm_between l
  exact (k t b.le).not_gt (m ⟨a, b.le⟩)

theorem Sums.inv (a : Sums F x v) (n : F.constantCoeff ≠ 0) (m : ∀ i, ‖x i‖₊ ≤ r) (l : r < s)
    (h : ∀ α, ‖coeff α F‖₊ * s ^ α.degree ≤ ‖F.constantCoeff‖₊) : Sums F⁻¹ x v⁻¹ := by
  let ι := algebraMap Cl ℂ_[ℓ]
  have e {F v} : Sums (.map ι F) (fun i => ι (x i)) (ι v) ↔ Sums F x v := by
    refine .trans ?_ ((algebraMap_isometry Cl ℂ_[ℓ]).isEmbedding.isInducing.hasSum_iff _ _)
    simp only [Sums, comp_def, map_mul, map_prod, map_pow, MvPowerSeries.coeff_map, ι]
  obtain ⟨w, b⟩ : ∃ w, Sums (.map ι F⁻¹) (fun i => ι (x i)) w := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    have d : Tendsto (fun α : σ →₀ ℕ => α.degree) cofinite atTop :=
      tendsto_atTop.2 fun n => (Finsupp.finite_of_degree_le n).eventually_cofinite_notMem.mono fun _ h => Nat.le_of_not_le h
    have t := ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one l.pos).2 l)).comp d).const_mul ‖F.constantCoeff‖₊⁻¹
    rw [mul_zero] at t
    refine squeeze_zero_norm (fun α => ?_) (NNReal.tendsto_coe.2 t)
    simp only [MvPowerSeries.coeff_map, ← map_pow, ← map_prod, ← map_mul]
    rw [norm_algebraMap', ← coe_nnnorm, NNReal.coe_le_coe]
    refine (nnnorm_monomial_le m _ α).trans (le_of_eq_of_le ?_ (mul_le_mul_left (coeff_inv_le h α) _))
    rw [mul_assoc, comp_apply, ← mul_pow, mul_div_cancel₀ _ l.pos.ne']
  have c := (e.2 a).mul b
  rw [← map_mul, F.mul_inv_cancel n, map_one, ← map_one MvPowerSeries.C] at c
  rwa [← e, map_inv₀, inv_eq_of_mul_eq_one_right (HasSum.unique c (sums_C 1))]

variable {P : Type} [Leaf P] {𝕜 : Coef} {f g : P → Cl} {y z : P}

theorem sums_expandAt {σ : Type} [Fintype σ] (z y : σ → Cl) (p) : Sums (expandAt z p) (fun i => y i - z i) (p.eval y) := by
  unfold expandAt
  induction p using MvPolynomial.induction_on with
  | C c => simpa [MvPowerSeries.algebraMap_apply] using sums_C c
  | add p q a b => simpa using a.add b
  | mul_X p i a => simpa using a.mul ((sums_C (z i)).add (sums_X i))

namespace IsFn

theorem hasSum_taylor (a : IsFn 𝕜 f) (h : r * height z < 1) (m : y ∈ disc z r) :
    HasSum (fun α => coeff α (taylor z f) * ∏ i, (coord y i - coord z i) ^ α i) (f y) := by
  change Sums _ _ _
  induction a using IsFn.induction with
  | const c => rw [taylor_const]; exact sums_C c
  | coord i => simpa [expandAt] using sums_expandAt (coord z) (coord y) (.X i)
  | wall a k =>
    obtain ⟨s, l, h⟩ := exists_between ((lt_div_iff₀ (height_pos z)).2 h)
    rw [lt_div_iff₀ (height_pos z)] at h
    rw [(isFn_wall (𝕜 := 𝕜) k).taylor_inv (wall_ne_zero k z)]
    obtain ⟨p, rfl⟩ := (Leaf.isWall a k).exists_poly
    rw [taylor_eval]
    refine (sums_expandAt ..).inv (by simpa using wall_ne_zero k z) m l (cauchy_of_sums fun x b => ?_)
    obtain ⟨y, m, e⟩ := exists_mem_disc h b
    obtain rfl := funext e
    exact ⟨_, sums_expandAt .., by simpa using (nnnorm_wall_eq h m k).le⟩
  | add f g a b u v => rw [a.taylor_fun_add b]; exact u.add v
  | mul f g a b u v => rw [a.taylor_fun_mul b]; exact u.mul v

theorem cauchy (a : IsFn 𝕜 f) (h : r * height z < 1) : (∀ y ∈ disc z r, ‖f y‖₊ ≤ B) ↔ ∀ α, ‖coeff α (taylor z f)‖₊ * r ^ α.degree ≤ B := by
  refine ⟨fun k => cauchy_of_sums fun x b => ?_, fun k y m => nnnorm_le_of_hasSum (a.hasSum_taylor h m) fun α => (nnnorm_monomial_le m _ α).trans (k α)⟩
  obtain ⟨y, m, e⟩ := exists_mem_disc h b
  obtain rfl := funext e
  exact ⟨_, a.hasSum_taylor h m, k y m⟩

theorem taylor_eq_zero (a : IsFn 𝕜 f) (z) : taylor z f = 0 ↔ f = 0 := by
  obtain ⟨r, p, h⟩ := exists_radius z
  exact ⟨fun e => a.eq_zero_of_disc (z := z) p (by simpa [e] using a.cauchy (B := 0) h), by simp +contextual⟩

theorem taylor_inj (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) (z) : taylor z f = taylor z g ↔ f = g := by
  rw [← sub_eq_zero, ← a.taylor_sub b]; exact ((a.sub b).taylor_eq_zero z).trans (sub_eq_zero (a := f))

theorem schwarz (a : IsFn 𝕜 f) (h : r * height z < 1) (b : ∀ y ∈ disc z r, ‖f y‖₊ ≤ B) (l : s ≤ 1) {n : ℕ}
    (k : ∀ α : Var P →₀ ℕ, α.degree < n → ‖coeff α (taylor z f)‖₊ * (r * s) ^ α.degree ≤ B * s ^ n) : ∀ y ∈ disc z (r * s), ‖f y‖₊ ≤ B * s ^ n := by
  refine (a.cauchy ((mul_le_mul_left (mul_le_of_le_one_right' l) _).trans_lt h)).2 fun α => (lt_or_ge _ n).elim (k α) fun d => ?_
  rw [mul_pow, ← mul_assoc]; exact mul_le_mul' ((a.cauchy h).1 b α) (pow_le_pow_right_of_le_one' l d)

theorem nnnorm_sub_le (a : IsFn 𝕜 f) (h : r * height z < 1) (b : ∀ y ∈ disc z r, ‖f y‖₊ ≤ B) (l : s ≤ 1) (m : y ∈ disc z (r * s)) :
    ‖f y - f z‖₊ ≤ B * s := by
  classical
  refine nnnorm_le_of_hasSum ((a.hasSum_taylor ((mul_le_mul_left (mul_le_of_le_one_right' l) _).trans_lt h) m).sub (hasSum_ite_eq 0 (f z))) fun α => ?_
  split
  next e => simp [e, a.constantCoeff_taylor]
  next n =>
    rw [sub_zero]; refine (nnnorm_monomial_le m _ α).trans ?_
    rw [mul_pow, ← mul_assoc]; exact mul_le_mul' ((a.cauchy h).1 b α) (pow_le_of_le_one s.2 l (by simpa [Finsupp.degree_eq_zero_iff]))

end IsFn
end SteinbergRankThree.Half
