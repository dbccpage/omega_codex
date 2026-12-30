import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.CohomologyWithOperators
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.FractionalPowers
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.GradedMultiplication

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem fil_zero (k n : ℕ) (c : PerfectTestObject p) : (fil p k n 0).W c = ⊤ := Graded.fil_zero k n c

theorem fil_le (k n j : ℕ) (c : PerfectTestObject p) : (fil p k n (j + 1)).W c ≤ (fil p k n j).W c := Graded.fil_le k n j c

theorem fil_last (k n : ℕ) (c : PerfectTestObject p) : (fil p k n k).W c = ⊥ := Graded.fil_last k n c

theorem dvd_of_xi_mul (c : PerfectTestObject p) (n : ℕ) (x : WittVector p c.T) (h : (p : WittVector p c.T) ^ n ∣ WittVector.map c.s (xi p) * x) :
    (p : WittVector p c.T) ^ n ∣ x := by
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    have h0 := (c.toPf.W_dvd _).1 ((dvd_pow_self _ n.succ_ne_zero).trans h)
    rw [c.toPf.xi_eq, map_mul, map_sub, map_natCast, c.toPf.p_zero, c.toPf.constantCoeff_teichmuller₃, zero_sub, neg_mul, neg_eq_zero] at h0
    obtain ⟨y, rfl⟩ := (c.toPf.W_dvd x).2 (c.tp.td.1 _ h0)
    obtain ⟨z, hz⟩ := h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y ⟨z, sub_eq_zero.1 (c.toPf.wittVector_eq_zero_of_p_mul_eq_zero₂ _ (by linear_combination hz))⟩)

theorem Graded.dvd_of_pow_mul (c : PerfectTestObject p) (n j : ℕ) (x : WittVector p c.T)
    (h : (p : WittVector p c.T) ^ n ∣ WittVector.map c.s (xi p) ^ j * x) : (p : WittVector p c.T) ^ n ∣ x := by
  induction j with
  | zero => rwa [pow_zero, one_mul] at h
  | succ j ih => exact ih (dvd_of_xi_mul c n _ (by rwa [pow_succ', mul_assoc] at h))

theorem mem_of_p_mul (c : PerfectTestObject p) (k : ℕ) (x : WittVector p c.T) (h : (p : WittVector p c.T) * x ∈ RingHom.ker c.θ ^ k) :
    x ∈ RingHom.ker c.θ ^ k := by
  obtain ⟨y, hy⟩ := (Graded.mem_pow c k _).1 h
  obtain ⟨z, rfl⟩ := Graded.dvd_of_pow_mul c 1 k y ⟨x, by rw [pow_one, hy]⟩
  exact (Graded.mem_pow c k _).2 ⟨z, sub_eq_zero.1 (c.toPf.wittVector_eq_zero_of_p_mul_eq_zero₂ _ (by linear_combination hy))⟩

theorem exists_graded {k j : ℕ} (h : j < k) (n : ℕ) : ∃ m : ((cO p n).twist j).Hom (Coef.sq (fil p k n j) (fil p k n (j + 1))),
    ∀ c, DeRhamComparison.IsoUp p j (m.u.app c).hom :=
  Graded.exists_graded n h fun c => Graded.dvd_of_pow_mul c n j

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
