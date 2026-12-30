import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Ideals
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral

noncomputable section

open Finset Matrix PowerSeries
open LocalHarmonicAnalysis.Sph (ind)

namespace FontaineMazurTheory.Automorphy.Hecke

variable {n k m : ℕ} {f : ℂ⟦X⟧} {μ : Fin n → ℤ} {z : Fin k → ℂ}

def coeffAt (t : ℤ) : ℂ⟦X⟧ →ₗ[ℂ] ℂ := if 0 ≤ t then coeff t.toNat else 0

theorem coeffAt_of_neg {t : ℤ} (h : t < 0) : coeffAt t f = 0 := by simp [coeffAt, h.not_ge]

theorem coeffAt_one (t : ℤ) : coeffAt t 1 = if t = 0 then 1 else 0 := by
  unfold coeffAt; split_ifs <;> simp [coeff_one] <;> omega

theorem coeffAt_monomial_mul (c : ℂ) (s : ℕ) (t : ℤ) : coeffAt t (C c * X ^ s * f) = c * coeffAt (t - s) f := by
  unfold coeffAt; split_ifs <;> simp [mul_assoc, coeff_X_pow_mul'] <;> omega

def jacobi (f : ℂ⟦X⟧) (μ : Fin n → ℤ) : ℂ := det (of fun i j : Fin n => coeffAt (μ i - i + j) f)

open Classical in
def schur (z : Fin k → ℂ) (μ : Fin n → ℤ) : ℂ := if Antitone μ then jacobi (eulerSeries z) μ else 0

theorem jacobi_linear_mul (b : ℂ) : jacobi ((1 - C b * X) * f) μ = ∑ S : Finset (Fin n), (-b) ^ #S * jacobi f (μ - ind S) := by
  have row (t : ℤ) : coeffAt t ((1 - C b * X) * f) = -b * coeffAt (t - 1) f + coeffAt t f := by
    have := coeffAt_monomial_mul (f := f) b 1 t
    rw [pow_one] at this
    rw [sub_mul, one_mul, map_sub, this]; push_cast; ring
  simp only [jacobi, row]
  refine ((detRowAlternating (R := ℂ)).map_add_univ (fun i j : Fin n => -b * coeffAt (μ i - i + j - 1) f)
    fun i j => coeffAt (μ i - i + j) f).trans (sum_congr rfl fun S _ => ?_)
  rw [← prod_const, ← Fintype.prod_ite_mem, ← det_mul_column]
  refine congrArg det (Matrix.ext fun i j => ?_)
  by_cases h : i ∈ S <;> simp [h, ind, sub_add_eq_add_sub, sub_right_comm _ (1 : ℤ)]

theorem schur_sub_ind (h : Antitone μ) (S : Finset (Fin n)) : schur z (μ - ind S) = jacobi (eulerSeries z) (μ - ind S) := by
  refine ite_eq_left_iff.2 fun no => ?_
  rcases n with _ | n
  · exact (no (Subsingleton.antitone _)).elim
  obtain ⟨i, hi⟩ := not_forall.1 (mt Fin.antitone_iff_succ_le.2 no)
  have := h i.castSucc_le_succ
  refine (det_zero_of_row_eq (Fin.castSucc_lt_succ (i := i)).ne (funext fun j => congrArg (coeffAt · _) ?_)).symm
  simp only [Pi.sub_apply, ind, Fin.val_succ, Fin.val_castSucc] at *
  split_ifs at * <;> omega

theorem schur_tail (z : Fin (k + 1) → ℂ) (h : Antitone μ) :
    schur (fun i => z i.succ) μ = ∑ S : Finset (Fin n), (-z 0) ^ #S * schur z (μ - ind S) := by
  simp only [schur_sub_ind h]
  rw [← jacobi_linear_mul, schur, if_pos h, eulerSeries, eulerSeries, Fin.prod_univ_succ, ← mul_assoc, one_sub_mul_geometric, one_mul]

theorem nonneg_of_schur_ne_zero (ne : schur z μ ≠ 0) (i : Fin n) : 0 ≤ μ i := by
  obtain ⟨h, ne⟩ := ite_ne_right_iff.1 ne
  rcases n with _ | n
  · exact i.elim0
  contrapose! ne
  exact det_eq_zero_of_row_eq_zero (Fin.last n) fun j => coeffAt_of_neg (by have := h i.le_last; simp only [Fin.val_last]; omega)

@[simp] theorem schur_zero (z : Fin k → ℂ) : schur z (0 : Fin n → ℤ) = 1 := by
  rw [schur, if_pos (by exact antitone_const), jacobi, det_of_upperTriangular fun i j (h : j < i) => by
    exact coeffAt_of_neg (by simp only [Pi.zero_apply]; omega)]
  simp [coeffAt]

theorem geometric_zero : (PowerSeries.mk fun l => (0 : ℂ) ^ l) = 1 := by simpa using one_sub_mul_geometric 0

theorem zero_schur (μ : Fin n → ℤ) : schur (0 : Fin k → ℂ) μ = if μ = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  by_contra ne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have pos := (nonneg_of_schur_ne_zero ne i).lt_of_ne' hi
  obtain ⟨anti, ne⟩ := ite_ne_right_iff.1 ne
  have := anti (show ⟨0, i.pos⟩ ≤ i from Nat.zero_le _)
  refine ne (det_eq_zero_of_row_eq_zero ⟨0, i.pos⟩ fun j => ?_)
  simp [eulerSeries, geometric_zero, coeffAt_one]; omega

theorem jacobi_ext (le : n ≤ m) (z : Fin k → ℂ) (μ : Fin n → ℤ) : jacobi (eulerSeries z) (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext m μ) = jacobi (eulerSeries z) μ := by
  induction m, le using Nat.le_induction with
  | base => congr 1; funext i; simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]
  | succ m le ih =>
    have last : LocalHarmonicAnalysis.MirabolicRankinSelberg.ext (m + 1) μ (Fin.last m) = 0 := dif_neg le.not_gt
    rw [← ih, jacobi, det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc, sum_eq_zero fun j _ => by
      rw [of_apply, last, coeffAt_of_neg (by simp)]; simp]
    simp only [of_apply, last, zero_sub, neg_add_cancel, Fin.succAbove_last, show coeffAt 0 (eulerSeries z) = 1 by simp [coeffAt],
      Even.neg_one_pow (Even.add_self _), one_mul, zero_add]
    rfl

theorem schur_ext (le : n ≤ m) (z : Fin k → ℂ) (μ : Fin n → ℤ) : schur z (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext m μ) = schur z μ := by
  by_cases h : Antitone (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext m μ)
  · rw [schur, schur, if_pos h, jacobi_ext le, if_pos (c := Antitone μ) fun i j hij => by
      simpa [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext] using h (show i.castLE le ≤ j.castLE le from hij)]
  rw [schur, if_neg h, eq_comm]
  by_contra ne
  refine h fun i j hij => ?_
  unfold LocalHarmonicAnalysis.MirabolicRankinSelberg.ext; split_ifs
  exacts [(ite_ne_right_iff.1 ne).1 hij, by omega, nonneg_of_schur_ne_zero ne _, le_rfl]

theorem hc_eq (z : Fin k → ℂ) (t : ℤ) : SymplecticTransfer.hc z t = coeffAt t (eulerSeries z) := by
  unfold SymplecticTransfer.hc coeffAt; split_ifs
  swap; rfl
  rw [coeff_eulerSeries, ← map_sym_eq_piAntidiag, sum_map, sym_univ, MvPolynomial.hsymm, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_multiset_map_count, prod_subset (subset_univ _) (by simp +contextual)]
  simp

theorem lastEntry_eq₂ (μ : Fin (n + 1) → ℤ) : SymplecticTransfer.lastZ μ = μ (Fin.last n) := by
  simp [SymplecticTransfer.lastZ, SymplecticTransfer.eA, dotProduct, Fin.sum_univ_castSucc, (Fin.is_lt _).ne]

theorem sch_eq_schur_of_last_eq_zero {μ : Fin (n + 1) → ℤ} (h : μ (Fin.last n) = 0) (z : Fin (n + 1) → ℂ) : LocalHarmonicAnalysis.Sph.dominantSchur μ z = schur z μ := by
  simp [LocalHarmonicAnalysis.Sph.dominantSchur, schur, SymplecticTransfer.schur, lastEntry_eq₂, h, hc_eq, jacobi]

theorem schurPolynomial_extend_eq_schur (lt : n < k) (z : Fin k → ℂ) (μ : Fin n → ℤ) : LocalHarmonicAnalysis.Sph.dominantSchur (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext k μ) z = schur z μ := by
  rcases k with _ | k
  · omega
  rw [sch_eq_schur_of_last_eq_zero (dif_neg (by simp only [Fin.val_last]; omega)), schur_ext lt.le]

theorem sch_zero_padded_eq_schur (lt : k < n) (z : Fin k → ℂ) (μ : Fin n → ℤ) :
    LocalHarmonicAnalysis.Sph.dominantSchur μ (fun i : Fin n => if h : i < k then z ⟨i, h⟩ else 0) = schur z μ := by
  have same : eulerSeries (fun i : Fin n => if h : i < k then z ⟨i, h⟩ else 0) = eulerSeries z := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lt.le
    simp [eulerSeries, Fin.prod_univ_add, geometric_zero, -dite_pow]
  rcases n with _ | n
  · omega
  by_cases last : μ (Fin.last n) = 0
  · rw [sch_eq_schur_of_last_eq_zero last, schur, same, schur]
  rw [LocalHarmonicAnalysis.Sph.dominantSchur, SymplecticTransfer.schur, prod_eq_zero (mem_univ (Fin.last n)) (dif_neg (by simp only [Fin.val_last]; omega)), lastEntry_eq₂,
    _root_.zero_zpow _ last, zero_mul, ite_self, eq_comm]
  by_contra ne
  have pos := nonneg_of_schur_ne_zero ne (Fin.last n)
  obtain ⟨anti, ne⟩ := ite_ne_right_iff.1 ne
  have poly : ∑ t ∈ range (n + 1), C ((-1) ^ t * LocalHarmonicAnalysis.Sph.es t z) * X ^ t = ∏ i, (1 - C (z i) * X) := by
    ext t
    simp only [coeff_prod_one_sub, map_sum, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
    exact ite_eq_left_iff.2 fun h => by rw [es_eq_zero_of_lt₂ z (by omega), mul_zero]
  refine ne (exists_mulVec_eq_zero_iff.1 ⟨fun j => (-1) ^ j.rev.val * LocalHarmonicAnalysis.Sph.es j.rev z,
    Function.ne_iff.2 ⟨Fin.last n, by simp [LocalHarmonicAnalysis.Sph.es]⟩, funext fun i => ?_⟩)
  have h := congrArg (fun p => coeffAt (μ i - i + n) (p * eulerSeries z)) poly
  have := anti i.le_last
  simp only [sum_mul, map_sum, coeffAt_monomial_mul] at h
  conv_rhs at h => rw [eulerSeries, ← prod_mul_distrib, prod_eq_one fun i _ => one_sub_mul_geometric _, coeffAt_one, if_neg (by omega)]
  rw [sum_range] at h
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_).trans h
  rw [mul_comm]
  exact congrArg (_ * coeffAt · _) (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega)

variable (n) in
def localMass (z : Fin k → ℂ) (m : ℕ) : ℝ := ∑ μ ∈ piAntidiag univ m, ‖schur z fun i : Fin n => (μ i : ℤ)‖ ^ 2

theorem localMass_nonneg : 0 ≤ localMass n z m := by unfold localMass; positivity

@[simp] theorem localMass_zero : localMass n z 0 = 1 := by simp [localMass, ← Pi.zero_def]

theorem piAntidiag_one : piAntidiag (univ : Finset (Fin n)) 1 = univ.image (Pi.single · 1) := by
  ext μ
  obtain ⟨μ, rfl⟩ : ∃ f : Fin n →₀ ℕ, ⇑f = μ := Finsupp.equivFunOnFinite.surjective μ
  simpa [Finsupp.sum_fintype, ← DFunLike.coe_fn_eq, Finsupp.single_eq_pi_single, eq_comm] using! Finsupp.sum_eq_one_iff μ

theorem localMass_one (pos : 0 < n) : localMass n z 1 = ‖∑ i, z i‖ ^ 2 := by
  have inj {n} : Set.InjOn (fun i : Fin n => (Pi.single i 1 : Fin n → ℕ)) (univ : Finset (Fin n)) := fun i _ j _ h => by
    simpa [Pi.single_apply] using congrFun h i
  rw [localMass, piAntidiag_one, sum_image inj, Fintype.sum_eq_single ⟨0, pos⟩ fun i hi => ?_]
  · have : (fun i => ((Pi.single ⟨0, pos⟩ 1 : Fin n → ℕ) i : ℤ)) = LocalHarmonicAnalysis.MirabolicRankinSelberg.ext n fun _ : Fin 1 => 1 := by
      funext i; simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext, Pi.single_apply, Fin.ext_iff]
    rw [this, schur_ext pos, schur, if_pos antitone_const, jacobi, det_fin_one]
    simp [coeffAt, coeff_eulerSeries, piAntidiag_one, sum_image inj, Pi.single_apply]
  rw [schur, if_neg fun h => by simpa [hi] using h (show ⟨0, pos⟩ ≤ i from Nat.zero_le _)]; simp

variable (n k) in
theorem exists_localMass_le : ∃ C : ℕ, ∀ z : Fin k → ℂ, (∀ i, ‖z i‖ ≤ 1) → ∀ m, localMass n z m ≤ (m + 1) ^ C := by
  have le {n m} {μ : Fin n → ℕ} (hμ : μ ∈ piAntidiag univ m) (i) : μ i ≤ m :=
    (mem_piAntidiag.1 hμ).1 ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have count (n m) : #(piAntidiag (univ : Finset (Fin n)) m) ≤ (m + 1) ^ n :=
    (card_le_card (t := Fintype.piFinset fun _ => range (m + 1)) fun μ hμ =>
      Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2 (le hμ i)).trans (by simp)
  refine ⟨n + (n.factorial + (n + 1) * k * n) * 2, fun z hz m => ?_⟩
  rcases m.eq_zero_or_pos with rfl | pos
  · simp
  have big (c : ℕ) : c < (m + 1) ^ c := Nat.lt_pow_self (by omega)
  have entry {t : ℤ} (ht : t ≤ m + n) : ‖coeffAt t (eulerSeries z)‖ ≤ ((m + 1) ^ (n + 1)) ^ k := by
    unfold coeffAt; split_ifs
    swap; simp only [LinearMap.zero_apply, norm_zero]; positivity
    rw [coeff_eulerSeries]
    refine (norm_sum_le_of_le _ (n := fun _ => 1) fun μ _ => (norm_prod ..).trans_le
      (prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by grw [norm_pow, hz, one_pow])).trans ?_
    rw [← cast_card]; norm_cast
    exact (count _ _).trans (Nat.pow_le_pow_left (by rw [pow_succ]; nlinarith [big n, show t.toNat ≤ m + n by omega]) k)
  refine (sum_le_card_nsmul _ _ (((m + 1 : ℝ) ^ n.factorial * (((m + 1) ^ (n + 1)) ^ k) ^ n) ^ 2) fun μ hμ => ?_).trans ?_
  · gcongr; unfold schur; split_ifs
    swap; rw [norm_zero]; positivity
    refine (det_le (abv := IsAbsoluteValue.toAbsoluteValue norm) (x := ((m + 1 : ℝ) ^ (n + 1)) ^ k)
      (A := of fun i j : Fin n => coeffAt (μ i - i + j) (eulerSeries z)) fun i j : Fin n =>
      entry (t := μ i - i + j) (by have := le hμ i; omega)).trans ?_
    rw [Fintype.card_fin, nsmul_eq_mul]; gcongr; exact_mod_cast (big _).le
  · grw [nsmul_eq_mul, count]; push_cast; simp only [← pow_mul, ← pow_add, le_rfl]

end FontaineMazurTheory.Automorphy.Hecke
