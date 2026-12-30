import Gln.PadicHodgeTheory.DeRham.Invariants.Hilbert90Finite
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace DeRhamLocal.HilbertAux

open Filter Topology WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem q_pos : (0 : ℝ) < 𝐪 := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)

theorem q_le : 𝐪 ≤ 2⁻¹ := inv_anti₀ two_pos (by exact_mod_cast (Fact.out : p.Prime).two_le)

theorem exists_lt_pow {t : ℝ} (nn : 0 ≤ t) (lt : t < 1) : ∃ c < (1 : ℝ), ∀ x, c < x → t < x ^ p := by
  have ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨t ^ ((p : ℝ)⁻¹), Real.rpow_lt_one nn lt q_pos, fun x hx => ?_⟩
  calc t = (t ^ ((p : ℝ)⁻¹)) ^ p := (Real.rpow_inv_natCast_pow nn ne).symm
    _ < x ^ p := pow_lt_pow_left₀ hx (Real.rpow_nonneg nn _) ne

theorem norm_toInterval_le_of_constantCoeff_eq_zero {a : Ainf p} (h : constantCoeff a = 0) : ‖ainfToRobbaInterval p a‖ ≤ 𝐪 := by
  obtain ⟨b, hb, -⟩ := exists_eq_teichmuller_add a
  have z : a.coeff 0 = 0 := h
  rw [z, teichmuller_zero, zero_add] at hb
  have np : ‖(p : ExtendedRobbaInterval p)‖ = 𝐪 := by rw [norm_robbaInterval_eq_max, map_natCast, map_natCast, max_self, norm_p_B]
  rw [hb, map_mul, map_natCast]
  refine (norm_mul_le _ _).trans ?_
  rw [np]
  exact mul_le_of_le_one_right q_pos.le (norm_toInterval_le_one b)

theorem frobenius_teichmuller (x : Flat p) : frobenius (teichmuller p x) = teichmuller p (x ^ p) := by
  rw [frobenius_eq_map_frobenius, map_teichmuller, frobenius_def]

theorem nrm_le_norm (x : Flat p) : nrm x ≤ ‖ainfToRobbaField p (teichmuller p x)‖ := by
  rw [norm_toRobba_teichmuller]
  exact Real.self_le_rpow_of_le_one (nrm_nonneg x) (nrm_le_one x) rad_lt_one.le

theorem norm_le_inv {x y z : ExtendedRobbaField p} {t : ℝ} (pos : 0 < t) (near : ‖x - y‖ ≤ t) (lt : t < ‖y‖) (e : x * z = 1) :
    ‖z‖ ≤ t⁻¹ := by
  have h : t ≤ ‖x‖ := by
    by_contra hx
    have := IsUltrametricDist.norm_add_le_max x (y - x)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact (this.trans (max_le (not_le.1 hx).le near)).not_gt lt
  rw [eq_inv_of_mul_eq_one_right e, norm_inv]
  exact inv_anti₀ pos h

theorem exists_inv_near {u : Flat p} {b : ExtendedRobbaInterval p} {t : ℝ} (pos : 0 < t) (lt : t < nrm u ^ p)
    (near : ‖b - ainfToRobbaInterval p (teichmuller p u)‖ ≤ t) : ∃ v, ‖v‖ ≤ t⁻¹ ∧ b * v = 1 := by
  have ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have l₀ : t < nrm u := lt.trans_le (pow_le_of_le_one (nrm_nonneg u) (nrm_le_one u) ne)
  have l₁ : t < ‖res p (ainfToRobbaInterval p (teichmuller p u))‖ := l₀.trans_le (nrm_le_norm u)
  have l₂ : t < ‖frob p (ainfToRobbaInterval p (teichmuller p u))‖ := by
    rw [frob_toInterval, frobenius_teichmuller]
    exact (lt.trans_eq (nrm_pow u p).symm).trans_le (nrm_le_norm _)
  rw [norm_robbaInterval_eq_max, max_le_iff] at near
  obtain ⟨v₀, hv₀⟩ := (isUnit_toInterval_teichmuller (x := u) fun z => (pos.trans l₀).ne' (nrm_eq_zero.2 z)).exists_right_inv
  obtain ⟨v, -, hv⟩ := exists_inv_mem (S := ⊤) (by simp) hv₀ trivial (Subring.mem_top b)
    (near.1.trans_lt l₁) (near.2.trans_lt l₂)
  rw [map_sub, map_sub] at near
  refine ⟨v, ?_, hv⟩
  rw [norm_robbaInterval_eq_max, max_le_iff]
  exact ⟨norm_le_inv pos near.1 l₁ (by rw [← map_mul, hv, map_one]),
    norm_le_inv pos near.2 l₂ (by rw [← map_mul, hv, map_one])⟩

theorem constantCoeff_teichmuller (x : Flat p) : constantCoeff (teichmuller p x) = x := teichmuller_coeff_zero p x

theorem trace_one (l : Level p) {c : ℝ} (lt : 1 < c) : ∃ (a : Flat p) (v : ExtendedRobbaInterval p),
    (∀ u ∈ l.J, u • a = a) ∧ ‖v‖ ≤ c ∧
    (∑ᶠ h : (chi p).ker ⧸ l.J, ainfToRobbaInterval p (teichmuller p (h.out • a))) * v = 1 := by
  have := l.finiteIndex
  let : Fintype ((chi p).ker ⧸ l.J) := Fintype.ofFinite _
  have pos : 0 < max 𝐪 c⁻¹ := lt_max_of_lt_left q_pos
  obtain ⟨c₀, h₀, hc⟩ := exists_lt_pow (p := p) pos.le
    (max_lt (q_le.trans_lt (by norm_num)) (inv_lt_one_of_one_lt₀ lt))
  obtain ⟨a, fix, ha⟩ := l.exists_trace h₀
  obtain ⟨v, nv, hv⟩ := exists_inv_near (b := ∑ᶠ h : (chi p).ker ⧸ l.J, ainfToRobbaInterval p (teichmuller p (h.out • a)))
    pos (hc _ ha) (by
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← map_sum, ← map_sub]
      refine le_max_of_le_left (norm_toInterval_le_of_constantCoeff_eq_zero ?_)
      simp only [map_sub, map_sum, constantCoeff_teichmuller, sub_self])
  refine ⟨a, v, fix, nv.trans ?_, hv⟩
  exact inv_le_of_inv_le₀ (one_pos.trans lt) (le_max_right _ _)

theorem constantCoeff_padicIntToAinf (c : ℤ_[p]) :
    constantCoeff (zW p c) = ((ZMod.castHom (dvd_refl p) (Flat p)).comp PadicInt.toZMod) c := by
  have := PadicInt.sub_zmodRepr_mem c
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
  obtain ⟨y, hy⟩ := this
  rw [sub_eq_iff_eq_add] at hy
  generalize c.zmodRepr = n at hy
  subst hy
  simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

theorem smul_toInterval_teichmuller₂ (g : PadicAbsoluteGaloisGroup₃ p) (x : Flat p) :
    g • ainfToRobbaInterval p (teichmuller p x) = ainfToRobbaInterval p (teichmuller p (g • x)) := by
  rw [smul_eq_robbaIntervalMap, robbaIntervalMap_toInterval, map_teichmuller]
  rfl

section
variable {A : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]

theorem norm_prod_sub_le {ι : Type} (s : Finset ι) {f g : ι → A} {t : ℝ} (nn : 0 ≤ t) (hf : ∀ i, ‖f i‖ ≤ 1)
    (hg : ∀ i, ‖g i‖ ≤ 1) (near : ∀ i, ‖f i - g i‖ ≤ t) : ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nn
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hf a)).trans ih)
    · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (near a))
      exact (Finset.norm_prod_le s g).trans (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hg i)

theorem norm_det_sub_le {d : Type} [Fintype d] [DecidableEq d] {M N : Matrix d d A} {t : ℝ} (nn : 0 ≤ t)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) (hN : ∀ i j, ‖N i j‖ ≤ 1) (near : ∀ i j, ‖M i j - N i j‖ ≤ t) :
    ‖M.det - N.det‖ ≤ t := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg nn fun σ _ => ?_
  rw [← mul_sub]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_intCast_le_one A _)).trans ?_)
  exact norm_prod_sub_le _ nn (fun i => hM _ i) (fun i => hN _ i) fun i => near _ i
end

end DeRhamLocal.HilbertAux
