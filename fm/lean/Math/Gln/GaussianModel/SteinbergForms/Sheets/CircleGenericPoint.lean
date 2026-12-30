import Gln.GaussianModel.SteinbergForms.Sheets.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations Maass RankTwoForms Filter Topology SteinbergRankThree Polynomial
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Roots)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦}

namespace Circles

theorem exists_residues : ∃ ω : ℕ → Cl, (∀ n, ‖ω n‖ ≤ 1) ∧ Pairwise fun m n => 1 ≤ ‖ω m - ω n‖ := by
  obtain ⟨ω, l, h⟩ := exists_seq_of_forall_finset_exists (fun x : Cl => ‖x‖ ≤ 1) (fun x y => 1 ≤ ‖y - x‖) fun s small => by
    classical
    obtain rfl | n := s.eq_empty_or_nonempty
    · exact ⟨0, by simp⟩
    have d : 0 < (∏ x ∈ s, (X - C x)).degree := by simpa [degree_prod] using n
    obtain ⟨y, r⟩ := IsAlgClosed.exists_root (∏ x ∈ s, (X - C x) - C 1) (by rw [degree_sub_C d]; exact d.ne')
    replace r : ∏ x ∈ s, ‖y - x‖ = 1 := by rw [← norm_prod, show ∏ x ∈ s, (y - x) = 1 by simpa [eval_prod, sub_eq_zero] using r, norm_one]
    have l : ‖y‖ ≤ 1 := not_lt.1 fun big => r.not_gt <| Finset.prod_const_one.symm.trans_lt <| Finset.prod_lt_prod_of_nonempty₀ (by simp) (fun x m =>
      (lt_max_iff.1 (big.trans_le (by simpa using IsUltrametricDist.norm_add_le_max (y - x) x))).resolve_right (small x m).not_gt) n
    refine ⟨y, l, fun x m => ?_⟩
    rw [← r, ← s.mul_prod_erase _ m]
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (by simp) fun z m =>
      (sub_eq_add_neg y z ▸ IsUltrametricDist.norm_add_le_max ..).trans (by simp [l, small z (Finset.mem_of_mem_erase m)]))
  exact ⟨ω, l, fun m n ne => ne.lt_or_gt.elim (fun l => (h _ _ l).trans_eq (norm_sub_rev ..)) (h _ _)⟩

theorem norm_eq {x : Roots Cl} (h : (ℓ : ℝ)⁻¹ < ‖x 1 - 1‖) : ‖x‖ = ‖x 1 - 1‖ := by have := x.max_norm; grind

theorem exists_separated {x : Roots Cl} (z : x ≠ 0) : ∃ y : ℕ → Roots Cl, (∀ n, ‖y n‖ ≤ ‖x‖) ∧ Pairwise fun m n => ‖x‖ ≤ ‖y m - y n‖ := by
  have n (k : ℕ) : (ℓ : ℚ_[ℓ]) ^ k ≠ 0 := pow_ne_zero _ (mod_cast (Fact.out : Nat.Prime ℓ).ne_zero)
  have lt := inv_lt_one_of_one_lt₀ Bop.one_lt
  obtain ⟨k, big⟩ : ∃ k : ℕ, (ℓ : ℝ)⁻¹ < ‖((ℓ : ℚ_[ℓ]) ^ k)⁻¹ • x‖ := by
    simp only [Roots.norm_smul (inv_ne_zero (n _)), norm_inv, inv_inv, norm_pow, Padic.norm_p]
    exact ((((Real.continuous_const_rpow (norm_ne_zero_iff.2 z)).tendsto' 0 1 (by simp)).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) lt)).eventually_const_lt lt).exists
  rw [← smul_inv_smul₀ (n k) x]
  generalize ((ℓ : ℚ_[ℓ]) ^ k)⁻¹ • x = x at big
  have e : ‖x 1 - 1‖ = ‖x‖ := by have := x.max_norm; grind
  obtain ⟨ω, l, far⟩ := exists_residues
  have le (n) : ‖1 + (x 1 - 1) * ω n - 1‖ ≤ ‖x‖ := by grw [add_sub_cancel_left, norm_mul, e, l, mul_one]
  choose y h using fun n => Roots.exists_apply_one ((le n).trans_lt x.norm_lt_one)
  refine ⟨((ℓ : ℚ_[ℓ]) ^ k • y ·), fun i => ?_, fun i j ne => ?_⟩ <;> simp only [← smul_sub, Roots.norm_smul (n k)] <;> gcongr ?_ ^ _
  · exact (le_max_left ..).trans ((y i).max_norm.ge.trans (max_le (h i ▸ le i) big.le))
  have : ‖x‖ ≤ ‖(y i - y j) 1 - 1‖ := by
    grw [Roots.sub_apply, div_sub_one (by simp), norm_div, Roots.norm_apply, div_one, h, h, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, e, ← show 1 ≤ ‖ω i - ω j‖ from far ne, mul_one]
  rwa [norm_eq (big.trans_le this)]

end Circles

theorem Fibre.exists_multiple (F : Fibre P) {c : ℚ_[ℓ]} (z : c ≠ 0) (l : ‖c‖ ≤ 1) : ∃ F' : Fibre P, F'.pt = c • F.pt := by
  obtain ⟨r, p, h⟩ := F.spread
  refine ⟨⟨c • F.pt, fun i => ?_, r ^ ‖c‖⁻¹, by positivity, fun k x => (h k (c⁻¹ • x)).mono fun j h => ?_⟩, rfl⟩
  · grw [Pi.smul_apply, Roots.norm_smul z, Real.rpow_le_self_of_le_one (norm_nonneg _) (Roots.norm_lt_one _).le ((one_le_inv₀ (norm_pos_iff.2 z)).2 l)]
    exact F.small i
  · grw [h, ← Roots.norm_smul z]; simp [smul_sub, z]

variable (K) in
def Power.plain (free : (𝒦 : Filter ℕ) ≤ atTop) : Power K 𝒦 :=
  have : Unbounded (𝒦 : Filter ℕ) := .of_le_atTop free
  ⟨free, ℕ, fun _ => hyperfilter ℕ, (exists_valuedPow _ K one_pos).choose⟩

theorem exists_fibre (free : (𝒦 : Filter ℕ) ≤ atTop) {c x : Roots Cl} (z : x ≠ 0) (l : ‖c‖ ^ 2 ≤ (ℓ : ℝ)⁻¹) (k : ‖x‖ ^ 2 ≤ (ℓ : ℝ)⁻¹) :
    ∃ F : Fibre (.plain K free), (∀ i, ‖F.pt i - c‖ ≤ ‖x‖) ∧ (Power.plain K free).Spread F.pt ‖x‖ := by
  obtain ⟨y, small, far⟩ := Circles.exists_separated z
  have s : (Power.plain K free).Spread (fun i => c + y i.2) ‖x‖ := fun _ w => hyperfilter_le_cofinite (α := ℕ) <| Set.Subsingleton.finite fun i a j b =>
    by_contra fun ne => (far ne).not_gt <| by
      rw [← dist_eq_norm, ← dist_add_left c]
      exact (dist_triangle_max _ w _).trans_lt (max_lt ((dist_eq_norm ..).trans_lt (not_le.1 a)) ((dist_eq_norm' ..).trans_lt (not_le.1 b)))
  refine ⟨⟨_, fun i => ?_, _, norm_pos_iff.2 z, s⟩, fun i => by simpa using small _, s⟩
  obtain h | h := le_max_iff.1 (IsUltrametricDist.norm_add_le_max c (y i.2)) <;> grw [h]
  exacts [l, (pow_le_pow_left₀ (norm_nonneg _) (small _) 2).trans k]

variable (K) in
theorem exists_onCircle (free : (𝒦 : Filter ℕ) ≤ atTop) (M : ℕ) : ∃ F : Fibre (.plain K free), F.OnCircle M := by
  have prime : Nat.Prime ℓ := Fact.out
  have one := Bop.one_lt
  have pos := one_pos.trans one
  obtain ⟨π, r⟩ := IsAlgClosed.exists_pow_nat_eq (ℓ : Cl) prime.pos
  replace r : ‖π‖ = (ℓ : ℝ) ^ (-(ℓ : ℝ)⁻¹) := by
    rw [← Real.pow_rpow_inv_natCast (norm_nonneg π) prime.ne_zero, ← norm_pow, r, ← map_natCast (algebraMap ℚ_[ℓ] Cl), norm_algebraMap', Padic.norm_p,
      Real.inv_rpow pos.le, Real.rpow_neg pos.le]
  obtain ⟨x, e⟩ := Roots.exists_apply_one (c := 1 + π) (by simpa [r] using Real.rpow_lt_one_of_one_lt_of_neg one (neg_neg_of_pos (inv_pos.2 pos)))
  have n : ‖(ℓ : ℚ_[ℓ]) ^ (M + 1) • x‖ = radius M := by
    rw [Roots.norm_smul (pow_ne_zero _ (mod_cast prime.ne_zero)), Circles.norm_eq, e, add_sub_cancel_left, r, ← Real.rpow_mul pos.le, radius]
    · congr 1; simp [-Padic.norm_p_pow, pow_succ]
    rw [e, add_sub_cancel_left, r]; nth_rw 1 [← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt one (neg_lt_neg (inv_lt_one_of_one_lt₀ one))
  have small {x : Roots Cl} (h : ‖x‖ ≤ (ℓ : ℝ)⁻¹) : ‖x‖ ^ 2 ≤ (ℓ : ℝ)⁻¹ := (pow_le_of_le_one (norm_nonneg _) x.norm_lt_one.le two_ne_zero).trans h
  obtain ⟨F, a, b⟩ := exists_fibre (K := K) free (c := .unity) (norm_pos_iff.1 ((Real.rpow_pos_of_pos pos _).trans_eq n.symm))
    (small (by simpa [(Roots.unity_eq_one (K := Cl)).2] using (Roots.unity (K := Cl)).max_norm))
    (small (by rw [n, radius, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le one.le (neg_le_neg (Real.one_le_rpow one.le M.cast_nonneg))))
  exact ⟨F, n ▸ a, n ▸ b⟩

end SteinbergForms.Sheets
