import Gln.GaussianModel.SteinbergForms.Local.Residue.NewtonInterpolation
import Gln.GaussianModel.SteinbergForms.Local.Nullstellensatz

noncomputable section
namespace SteinbergForms.Local.Residue
open MvPolynomial SteinbergRankThree.Half
open Filter hiding map
open SteinbergRankThree.Datum (ℓ)

section
variable {R K μ : Type} [CommRing R] [NormedField K] [IsUltrametricDist K]

theorem hom_le (ψ : MvPolynomial μ R →+* K) (c : ∀ r, ‖ψ (C r)‖ ≤ 1) (x : ∀ j, ‖ψ (X j)‖ ≤ 1) (f) : ‖ψ f‖ ≤ 1 := by
  induction f using MvPolynomial.induction_on with
  | C r => exact c r
  | add f g a b => rw [map_add]; exact add_le a b
  | mul_X f j a => grw [map_mul, norm_mul, a, x, mul_one]

theorem le_of_span (ψ : R →+* K) (b : ∀ r, ‖ψ r‖ ≤ 1) {s : Set R} {f ε} (m : f ∈ Ideal.span s) (p : 0 ≤ ε) (h : ∀ g ∈ s, ‖ψ g‖ ≤ ε) : ‖ψ f‖ ≤ ε := by
  induction m using Submodule.span_induction with
  | mem g m => exact h g m
  | zero => simpa
  | add _ _ _ _ a b => rw [map_add]; exact add_le a b
  | smul r _ _ a => grw [smul_eq_mul, map_mul, norm_mul, b r, one_mul, a]
end

variable [SteinbergRankThree.Datum] {μ : Type} {s t : ℝ}

def pw (t : ℝ) : ℝ := (ℓ : ℝ) ^ (-t)

theorem zero_lt_negPower (t) : 0 < pw t := Real.rpow_pos_of_pos p_pos _
@[simp] theorem negPower_zero_eq_one : pw 0 = 1 := by simp [pw]
theorem negPower_add_eq_mul (s t) : pw (s + t) = pw s * pw t := by simp only [pw, neg_add, Real.rpow_add p_pos]
theorem negPower_sub_eq_div (s t) : pw (s - t) = pw s / pw t := eq_div_of_mul_eq (zero_lt_negPower t).ne' (by simp [← negPower_add_eq_mul])
@[simp] theorem negPower_le_negPower_iff : pw s ≤ pw t ↔ t ≤ s := by simp [pw, Real.rpow_le_rpow_left_iff one_lt_p]
theorem negPower_le_one (h : 0 ≤ t) : pw t ≤ 1 := negPower_zero_eq_one ▸ negPower_le_negPower_iff.2 h
theorem negPower_pow_eq_negPower_mul (t) (n : ℕ) : pw t ^ n = pw (t * n) := by induction n <;> simp [pow_succ, mul_add, negPower_add_eq_mul, *]
theorem negPower_sum (S : Finset μ) (f : μ → ℝ) : pw (∑ j ∈ S, f j) = ∏ j ∈ S, pw (f j) := by induction S using Finset.cons_induction <;> simp [negPower_add_eq_mul, *]
theorem exists_negPower_eq_of_pos (h : 0 < t) : ∃ s, pw s = t := ⟨-Real.logb ℓ t, by rw [pw, neg_neg, Real.rpow_logb p_pos one_lt_p.ne' h]⟩

theorem norm_p_pow {K : Type} [NormedField K] [NormedAlgebra ℚ_[ℓ] K] (n : ℕ) : ‖(ℓ : K) ^ n‖ = pw n := by
  rw [norm_pow, ← map_natCast (algebraMap ℚ_[ℓ] K), norm_algebraMap']; simp [pw]

theorem exists_norm_between (p : 0 < s) (l : s < t) : ∃ c : Cl, s < ‖c‖ ∧ ‖c‖ < t := by
  obtain ⟨t, rfl⟩ := exists_negPower_eq_of_pos (p.trans l)
  obtain ⟨s, rfl⟩ := exists_negPower_eq_of_pos p
  obtain ⟨q, a, b⟩ := exists_rat_btwn (lt_imp_lt_of_le_imp_le negPower_le_negPower_iff.2 l)
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (((ℓ : Cl) ^ 1) ^ q.num) q.pos
  have : ‖c‖ = pw q := (pow_left_inj₀ (norm_nonneg c) (zero_lt_negPower _).le q.den_ne_zero).1 <| by
    rw [← norm_pow, e, norm_zpow, norm_p_pow, negPower_pow_eq_negPower_mul, show (q : ℝ) * q.den = q.num from mod_cast q.mul_den_eq_num]
    simp [pw, Real.rpow_neg p_pos.le]
  exact ⟨c, by simpa only [this, lt_iff_lt_of_le_iff_le negPower_le_negPower_iff] using And.intro b a⟩

def ValuationIntegers : Type := 𝓞_ℂ_[ℓ]

namespace ValuationIntegers
instance instCommRing : CommRing ValuationIntegers := inferInstanceAs (CommRing 𝓞_ℂ_[ℓ])
instance instIsDomain : IsDomain ValuationIntegers := inferInstanceAs (IsDomain 𝓞_ℂ_[ℓ])
instance : ValuationRing ValuationIntegers := inferInstanceAs (ValuationRing 𝓞_ℂ_[ℓ])
instance : Algebra ValuationIntegers ℂ_[ℓ] := inferInstanceAs (Algebra 𝓞_ℂ_[ℓ] ℂ_[ℓ])
end ValuationIntegers

scoped notation "ι₀" => algebraMap ValuationIntegers ℂ_[SteinbergRankThree.Datum.ℓ]

namespace ValuationIntegers
theorem integers : Valuation.Integers (PadicComplex.valued ℓ).v ValuationIntegers := PadicComplexInt.integers ℓ

theorem v_le {x y : ℂ_[ℓ]} : (PadicComplex.valued ℓ).v x ≤ (PadicComplex.valued ℓ).v y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [PadicComplex.norm_eq_norm, PadicComplex.norm_eq_norm]; exact Valued.toNormedField.norm_le_iff.symm

theorem dvd_iff {x y : ValuationIntegers} : x ∣ y ↔ ‖ι₀ y‖ ≤ ‖ι₀ x‖ := integers.dvd_iff_le.trans v_le
theorem norm_le (x : ValuationIntegers) : ‖ι₀ x‖ ≤ 1 := by simpa using dvd_iff.1 (one_dvd x)
theorem exists_eq {c : ℂ_[ℓ]} (h : ‖c‖ ≤ 1) : ∃ x, ι₀ x = c := integers.exists_of_le_one ((v_le.2 (h.trans norm_one.ge)).trans (map_one _).le)

theorem splits (χ : Polynomial ValuationIntegers) (m : χ.Monic) : χ.Splits :=
  .of_splits_map_of_injective integers.hom_inj (IsAlgClosed.splits _) fun a r =>
    integers.exists_of_le_one (integers.mem_of_integral ⟨χ, m, by simpa [Polynomial.eval_map] using Polynomial.isRoot_of_mem_roots r⟩)

open IsLocalRing in
instance instIsAlgClosedResidueField : IsAlgClosed (ResidueField ValuationIntegers) := .of_exists_root _ fun p m i => by
  obtain ⟨q, rfl, -, m⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts_of_surjective residue_surjective p) m
  exact ((splits q m).map _).exists_eval_eq_zero (Polynomial.degree_pos_of_irreducible i).ne'

open IsLocalRing in
theorem gauss {t : ValuationIntegers} (f : MvPolynomial μ ValuationIntegers) (h : ∀ x, t ∣ eval x f) (d) : t ∣ f.coeff d := by
  by_cases z : f.coeff d = 0
  · simp [z]
  obtain ⟨e, m, top⟩ := f.support.exists_max_image (fun d => ‖ι₀ (f.coeff d)‖) ⟨d, mem_support_iff.2 z⟩
  have dv (d) : f.coeff e ∣ f.coeff d := by
    by_cases z : f.coeff d = 0
    exacts [z ▸ dvd_zero _, dvd_iff.2 (top d (mem_support_iff.2 z))]
  obtain ⟨g, E⟩ := (C_dvd_iff_dvd_coeff _ _).2 dv
  have one : g.coeff e = 1 := mul_left_cancel₀ (mem_support_iff.1 m) (by rw [← coeff_C_mul, ← E, mul_one])
  obtain ⟨x, u⟩ : ∃ x, residue _ (eval x g) ≠ 0 := by
    by_contra! N
    have : map (residue _) g = 0 := MvPolynomial.funext fun x => by
      obtain ⟨x, rfl⟩ := (residue_surjective (R := ValuationIntegers)).comp_left x
      simpa [MvPolynomial.map_eval] using N x
    simpa [coeff_map, one] using congr(($this).coeff e)
  refine .trans (((residue_ne_zero_iff_isUnit _).1 u).dvd_mul_right.1 ?_) (dv d)
  rw [← eval_C (f := x) (f.coeff e), ← map_mul, ← E]; exact h x

theorem eventually_lift (g : MvPolynomial μ ℂ_[ℓ]) : ∀ᶠ m : ℕ in atTop, ∃ f, map ι₀ f = (ℓ : ℂ_[ℓ]) ^ m • g := by
  have (c : ℂ_[ℓ]) : ∀ᶠ m : ℕ in atTop, ‖(ℓ : ℂ_[ℓ]) ^ m * c‖ ≤ 1 := by
    refine ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_).mul_const c).norm.eventually_le_const (by simp)
    rw [← pow_one (ℓ : ℂ_[ℓ]), norm_p_pow, ← negPower_zero_eq_one, ← not_le, negPower_le_negPower_iff]; simp
  induction g using MvPolynomial.induction_on' with
  | monomial d c => exact (this c).mono fun m h => (exists_eq h).elim fun x e => ⟨monomial d x, by simp [smul_monomial, e]⟩
  | add _ _ a b => filter_upwards [a, b] with m ⟨f, a⟩ ⟨g, b⟩ using ⟨f + g, by simp [a, b]⟩

end ValuationIntegers
end SteinbergForms.Local.Residue
