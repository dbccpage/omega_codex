import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.SmallTraceModel.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Roots.ResultantBounds
import Gln.ForMathlib.Elimination.Polynomial.Factor

noncomputable section

open Finset MvPolynomial FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Size

namespace FontaineMazurTheory.DeRham.Algebraic

namespace Poles

variable {σ : Type} {f y : MvPolynomial σ ℤ} {D H K : ℕ}

theorem bounded_of_coeff [Fintype σ] (deg : ∀ i, f.degreeOf i ≤ D) (h : ∀ n, |f.coeff n| ≤ 2 ^ H) :
    Bounded f D (D * Fintype.card σ + H) := by
  refine ⟨deg, ?_⟩
  grw [length_eq_sum (s := exponents σ D) fun n hn => mem_exponents.2 fun i => degreeOf_le_iff.1 (deg i) n hn,
    sum_le_card_nsmul _ _ (2 ^ H) fun n _ => by zify; exact h n, card_exponents, smul_eq_mul,
    show D + 1 ≤ 2 ^ D from Nat.lt_two_pow_self, pow_add, pow_mul]

theorem sum_abs_le (h : Bounded f D H) : ∑ n ∈ f.support, |f.coeff n| ≤ 2 ^ H := by
  simpa [length] using Int.ofNat_le.2 h.2

theorem bounded_det {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial σ ℤ)}
    (h : ∀ i j, Bounded (M i j) K K) (card : Fintype.card ι ≤ K) : Bounded M.det (2 * K ^ 2) (2 * K ^ 2) := by
  rw [Matrix.det_apply]
  refine (Bounded.sum (D := Fintype.card ι * K) (H := Fintype.card ι * K) (c := K * K) (fun π _ => ?_) ?_).mono
    (by nlinarith) (by nlinarith)
  · have := Bounded.prod (s := univ) fun i _ => h (π i) i
    obtain e | e := Int.units_eq_one_or π.sign
    · simpa [e] using this
    · simpa [e] using this.neg
  · grw [card_univ, Fintype.card_perm, Nat.factorial_le card, Nat.factorial_le_pow, pow_mul]
    gcongr; exact Nat.lt_two_pow_self.le

theorem degreeOf_le_of_dvd (dvd : f ∣ y) (ne : y ≠ 0) (i : σ) : f.degreeOf i ≤ y.degreeOf i := by
  obtain ⟨g, rfl⟩ := dvd
  rw [degreeOf_mul_eq (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)]; omega

theorem exists_bounded_of_dvd (d : ℕ) : ∃ C, ∀ {f y : MvPolynomial (Fin d) ℤ} {H}, Bounded y H H → y ≠ 0 → f ∣ y →
    Bounded f ((H + 2) ^ C) ((H + 2) ^ C) := by
  obtain ⟨C, hC⟩ : IsModerate fun H => H * d + 5 * (d * H * (d * H + 1) ^ d + H + 1) := by moderate
  refine ⟨C, fun {f y H} hy ne dvd => ?_⟩
  replace hC := hC H
  dsimp only at hC
  set β := d * H * (d * H + 1) ^ d + H + 1 with hβ
  have total : y.totalDegree ≤ d * H := Finset.sup_le fun n hn => by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa using sum_le_card_nsmul univ n H fun i _ => degreeOf_le_iff.1 (hy.1 i) n hn
  let κ : MvPolynomial (Fin d) ℤ →ₐ[ℤ] Polynomial ℤ := aeval fun i => .X ^ (d * H + 1) ^ (i : ℕ)
  have coeffs {f} (dvd : f ∣ y) n : ∃ k, (κ f).coeff k = f.coeff n :=
    range_coeff_subset_aeval_X_pow (.refl _) (Nat.lt_succ_of_le ((totalDegree_le_of_dvd_of_isDomain dvd ne).trans total)) ⟨n, rfl⟩
  have ne' : κ y ≠ 0 := fun e => ne (MvPolynomial.ext _ _ fun n => by simpa [e, eq_comm] using coeffs dvd_rfl n)
  have mem : κ y ∈ polyBox β β := by
    refine ⟨(aeval_natDegree_le (n := (d * H + 1) ^ d) y total _ fun i => ?_).trans_lt (by omega), fun k => ?_⟩
    · simpa using Nat.pow_le_pow_right (Nat.succ_pos _) i.2.le
    · refine ((sum_abs_le hy).trans (pow_le_pow_right₀ one_le_two (by omega))).trans' ?_
      rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun n _ => ?_)
      simp only [← pow_mul, prod_pow_eq_pow_sum, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> simp
  have := Roots.mem_polyBox_of_dvd mem mem (mul_ne_zero ne' ne') ((map_dvd κ dvd).mul_right _)
    ((Polynomial.natDegree_le_of_dvd (map_dvd κ dvd) ne').trans_lt mem.1) le_rfl
  refine (bounded_of_coeff (H := 5 * β) (fun i => (degreeOf_le_of_dvd dvd ne i).trans (hy.1 i)) fun n => ?_).mono
    (by omega) (by simpa)
  obtain ⟨k, e⟩ := coeffs dvd n
  exact e ▸ this.2 k

end Poles

namespace FreeOrder

variable {ℓ d c c' h h' : ℕ} [Fact ℓ.Prime] (O : FreeOrder ℓ d) {a : ℤ_[ℓ]} {g y : Poly d} {v : O.ι → Poly d}

def HasDenominator (a : ℤ_[ℓ]) (c : ℕ) : Prop :=
  ∃ g : Poly d, g ≠ 0 ∧ g.degreeOf 0 ≤ c ∧ O.θ g * a ∈ O.order.val.range

variable {O}

theorem HasDenominator.mono (h : O.HasDenominator a c) (le : c ≤ c') : O.HasDenominator a c' :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans le, h.2.2⟩

theorem IsFraction.weaken (f : O.IsFraction a h) (le : h ≤ h') : O.IsFraction a h' :=
  f.imp fun _ h => ⟨h.1, h.2.1.mono le le, h.2.2.mono le le⟩

theorem IsFraction.poly_mul (f : O.IsFraction a h) (hg : Bounded g h' h') : O.IsFraction (O.θ g * a) (h' + h) :=
  f.imp fun _ h => ⟨h.1, h.2.1.mono (by omega) (by omega), by rw [mul_left_comm]; exact h.2.2.θ_mul hg⟩

theorem val_eq_iff {u : O.ι → Poly d} (ne : y ≠ 0) (e : O.order.val v = O.θ y * a) :
    O.order.val u = O.θ g * a ↔ ∀ i, g * v i = y * u i := by
  trans O.order.val (g • v) = O.order.val (y • u)
  · rw [O.order.val_smul, O.order.val_smul, e, mul_left_comm, eq_comm]
    exact (mul_right_inj' (O.order.θ_ne_zero ne)).symm
  · exact O.order.val_injective.eq_iff.trans funext_iff

theorem mem_range_iff (ne : y ≠ 0) (e : O.order.val v = O.θ y * a) :
    O.θ g * a ∈ O.order.val.range ↔ ∀ i, y ∣ g * v i :=
  (exists_congr fun _ => val_eq_iff ne e).trans (Classical.skolem (p := fun i u => g * v i = y * u)).symm

theorem hasDenominator_of_dvd (ne : y ≠ 0) (e : O.order.val v = O.θ y * a) {Δ : Poly d}
    (h : ∀ i, ∃ g : Poly d, g ≠ 0 ∧ g.degreeOf 0 ≤ c ∧ y ∣ g * (Δ * v i)) :
    O.HasDenominator (O.θ Δ * a) (Fintype.card O.ι * c) := by
  choose g g0 deg dvd using h
  refine ⟨∏ i, g i, prod_ne_zero_iff.2 fun i _ => g0 i,
    (degreeOf_prod_le ..).trans (sum_le_card_nsmul _ _ _ fun i _ => deg i), ?_⟩
  rw [← mul_assoc, ← map_mul, mem_range_iff ne e]
  exact fun i => (dvd i).trans (by rw [mul_assoc]; exact mul_dvd_mul_right (dvd_prod_of_mem _ (mem_univ i)) _)

theorem exists_small_denominator (ℓ d : ℕ) [Fact ℓ.Prime] : ∃ C, ∀ {O : FreeOrder ℓ d} {a h c}, O.IsFraction a h →
    O.HasDenominator a c → ∃ g : Poly d, g ≠ 0 ∧ g.degreeOf 0 ≤ c ∧ Bounded g ((h + 2) ^ C) ((h + 2) ^ C) ∧
      O.order.Holds (O.θ g * a) ((h + 2) ^ C) ((h + 2) ^ C) := by
  obtain ⟨C, gelfond⟩ := Poles.exists_bounded_of_dvd (d + 1)
  refine ⟨C, ?_⟩
  rintro O a h c ⟨y, y0, hy, v, e, hv⟩ ⟨g, g0, deg, mem⟩
  rw [mem_range_iff y0 e] at mem
  obtain ⟨y, g, z, coprime, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors y y0 g
  have z0 := left_ne_zero_of_mul y0
  choose u hu using fun i => coprime.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left z0).1 (mul_assoc z g _ ▸ mem i))
  refine ⟨z, z0, (Poles.degreeOf_le_of_dvd (dvd_mul_right ..) g0 0).trans deg, gelfond hy y0 (dvd_mul_right ..), u,
    (val_eq_iff y0 e).2 fun i => by rw [hu, mul_assoc], fun i => ?_⟩
  by_cases u0 : u i = 0
  · rw [u0]; exact .zero
  · exact gelfond (hv i) (hu i ▸ mul_ne_zero (right_ne_zero_of_mul y0) u0) (Dvd.intro_left _ (hu i).symm)

end FreeOrder

end FontaineMazurTheory.DeRham.Algebraic
