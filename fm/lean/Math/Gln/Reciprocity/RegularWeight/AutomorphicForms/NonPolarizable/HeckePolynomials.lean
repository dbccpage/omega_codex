import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ElementarySymmetric
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.InductionCases
section
open Polynomial
noncomputable section
namespace NonPolarizableAndCovers.J
namespace HeckePolynomialRootsResultant

theorem coeff_hpoly {R : Type} [CommRing R] (N q : ℕ) (t : ℕ → R) {k : ℕ} (hk : k ≤ N) :
    (UnitarySimilitudeShimura.hpoly N q t).coeff (N - k) = (-1) ^ k * (q : R) ^ (k * (k - 1) / 2) * t k := by
  unfold UnitarySimilitudeShimura.hpoly
  rw [finsetSum_coeff, Finset.sum_eq_single k]
  · rw [coeff_monomial, if_pos rfl]
  · intro j hj hjk
    rw [coeff_monomial, if_neg]
    have := Finset.mem_range.1 hj
    omega
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem hpoly_monic {R : Type} [CommRing R] (N q : ℕ) (t : ℕ → R) (h0 : t 0 = 1) : (UnitarySimilitudeShimura.hpoly N q t).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one N (UnitarySimilitudeShimura.CC.natDeg_hpoly N q t) ?_
  have := coeff_hpoly N q t (Nat.zero_le N)
  simpa [h0] using this

theorem hpoly_natDegree {R : Type} [CommRing R] [Nontrivial R] (N q : ℕ) (t : ℕ → R) (h0 : t 0 = 1) :
    (UnitarySimilitudeShimura.hpoly N q t).natDegree = N := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (UnitarySimilitudeShimura.CC.natDeg_hpoly N q t) ?_
  have := coeff_hpoly N q t (Nat.zero_le N)
  simp [h0] at this
  rw [this]; exact one_ne_zero

theorem res_zero_iff {K : Type} [Field K] [IsAlgClosed K] {f g : K[X]} {N : ℕ} (hf : f.Monic) (hd : f.natDegree = N)
    (hg : g.natDegree ≤ N) : resultant f g N N = 0 ↔ ∃ x, f.IsRoot x ∧ g.IsRoot x := by
  have e := resultant_eq_prod_eval f g N hg (IsAlgClosed.splits f)
  rw [hd, hf.leadingCoeff, one_pow, one_mul] at e
  rw [e, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, (mem_roots hf.ne_zero).1 hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, (mem_roots hf.ne_zero).2 hx, h⟩

theorem hp_of_esymm {R : Type} [CommRing R] (N q : ℕ) (t : ℕ → R) (s : Multiset R) (hs : s.card = N)
    (h : ∀ k ≤ N, (q : R) ^ (k * (k - 1) / 2) * t k = s.esymm k) :
    UnitarySimilitudeShimura.hpoly N q t = (s.map fun a => X - C a).prod := by
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, UnitarySimilitudeShimura.hpoly, hs]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [← h j hj', ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

theorem esymm_of_hp {R : Type} [CommRing R] (N q : ℕ) (t : ℕ → R) (s : Multiset R) (hs : s.card = N)
    (h : UnitarySimilitudeShimura.hpoly N q t = (s.map fun a => X - C a).prod) {k : ℕ} (hk : k ≤ N) :
    (q : R) ^ (k * (k - 1) / 2) * t k = s.esymm k := by
  have h1 := coeff_hpoly N q t hk
  rw [h, Multiset.prod_X_sub_C_coeff s (by omega), hs, Nat.sub_sub_self hk] at h1
  have h2 : ((-1 : R) ^ k) * ((-1) ^ k) = 1 := by rw [← mul_pow]; simp
  calc (q : R) ^ (k * (k - 1) / 2) * t k = (-1) ^ k * ((-1) ^ k * (q : R) ^ (k * (k - 1) / 2) * t k) := by
        linear_combination (-(q : R) ^ (k * (k - 1) / 2) * t k) * h2
    _ = s.esymm k := by rw [← h1, ← mul_assoc, h2, one_mul]

theorem exists_roots {K : Type} [Field K] [IsAlgClosed K] (N q : ℕ) (t : ℕ → K) (h0 : t 0 = 1) :
    ∃ s : Multiset K, s.card = N ∧ UnitarySimilitudeShimura.hpoly N q t = (s.map fun a => X - C a).prod := by
  have hm := hpoly_monic N q t h0
  have hs := IsAlgClosed.splits (UnitarySimilitudeShimura.hpoly N q t)
  refine ⟨(UnitarySimilitudeShimura.hpoly N q t).roots, ?_, hs.eq_prod_roots_of_monic hm⟩
  rw [← hs.natDegree_eq_card_roots, hpoly_natDegree N q t h0]

theorem isRoot_prod {K : Type} [Field K] (s : Multiset K) (x : K) :
    ((s.map fun a => X - C a).prod).IsRoot x ↔ x ∈ s := by
  rw [IsRoot, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map]
  simp [sub_eq_zero]

theorem sum_range_ite_add_eq_sum_antidiagonal {R : Type} [AddCommMonoid R] (A B k : ℕ) (f : ℕ → ℕ → R)
    (hf : ∀ a b, a + b = k → (A < a ∨ B < b) → f a b = 0) :
    ∑ a ∈ Finset.range (A + 1), ∑ b ∈ Finset.range (B + 1), (if a + b = k then f a b else 0) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, f x.1 x.2 := by
  rw [← Finset.sum_product' (f := fun a b => if a + b = k then f a b else 0), ← Finset.sum_filter]
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.HasAntidiagonal.mem_antidiagonal.2 hx.2
  · intro x hx hx'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    apply hf x.1 x.2 hx
    by_contra hc
    simp only [not_or, not_lt] at hc
    exact hx' (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      Finset.mem_range.2 (by omega)⟩, hx⟩)

theorem triNat (a b : ℕ) : (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  obtain ⟨x, hx⟩ := Nat.even_mul_pred_self a
  obtain ⟨y, hy⟩ := Nat.even_mul_pred_self b
  have e : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
    rcases a with _ | a
    · simp
    rcases b with _ | b
    · simp
    rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega, show a + 1 - 1 = a by omega, show b + 1 - 1 = b by omega]
    ring
  rw [e, hx, hy]
  generalize a * b = z
  omega

theorem facRoots {R : Type} [CommRing R] (q : ℕ) (s₁ s₂ : Multiset R) (t₁ t₂ t : ℕ → R) (c : ℕ → ℕ → R) (lam mu : R)
    (h₁ : ∀ k ≤ s₁.card, (q : R) ^ (k * (k - 1) / 2) * t₁ k = s₁.esymm k)
    (h₂ : ∀ k ≤ s₂.card, (q : R) ^ (k * (k - 1) / 2) * t₂ k = s₂.esymm k)
    (hc : ∀ a ≤ s₁.card, ∀ b ≤ s₂.card, (q : R) ^ (a * b) * c a b = lam ^ a * mu ^ b)
    (k : ℕ) (ht : t k = ∑ a ∈ Finset.range (s₁.card + 1), ∑ b ∈ Finset.range (s₂.card + 1),
      if a + b = k then c a b * t₁ a * t₂ b else 0) :
    (q : R) ^ (k * (k - 1) / 2) * t k = (s₁.map (· * lam) + s₂.map (· * mu)).esymm k := by
  rw [WeightedShifting.EsymmResidueUnit.esymm_add, ← sum_range_ite_add_eq_sum_antidiagonal s₁.card s₂.card k (fun a b => (s₁.map (· * lam)).esymm a * (s₂.map (· * mu)).esymm b)
    (fun a b _ h => by
      rcases h with h | h
      · rw [WeightedShifting.EsymmResidueUnit.esymm_eq_zero _ (by rw [Multiset.card_map]; exact h), zero_mul]
      · rw [WeightedShifting.EsymmResidueUnit.esymm_eq_zero (s₂.map (· * mu)) (by rw [Multiset.card_map]; exact h), mul_zero]), ht]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have ha' : a ≤ s₁.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have hb' : b ≤ s₂.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
  split_ifs with h
  · rw [WeightedShifting.EsymmResidueUnit.esymm_map_mul, WeightedShifting.EsymmResidueUnit.esymm_map_mul, ← h₁ a ha', ← h₂ b hb', ← h, triNat, pow_add, pow_add]
    linear_combination ((q : R) ^ (a * (a - 1) / 2) * t₁ a * ((q : R) ^ (b * (b - 1) / 2) * t₂ b)) * hc a ha' b hb'
  · rw [mul_zero]

end HeckePolynomialRootsResultant
end NonPolarizableAndCovers.J
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace AdelicNormCharacter
open WeightedShifting WeightedShifting.AdelicOrderCharacter WeightedShifting.NormCharacterStatements
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem finite_mulSupport_pow_expo (c : Pl F → (Ol p)ˣ) (S : Finset (Pl F)) (j : ℤ) (n : ℕ) (g : GLa F n) :
    (Function.mulSupport fun w => c w ^ expo S j n w g).Finite :=
  (finite_detValuation_ne_one n g).subset fun w hw h => hw (by simp [expo, h])
def nuChar (c : Pl F → (Ol p)ˣ) (n : ℕ) (S : Finset (Pl F)) (j : ℤ) : GLa F n →* (Ol p)ˣ where
  toFun g := ∏ᶠ w, c w ^ expo S j n w g
  map_one' := by simp [expo]
  map_mul' g h := by
    rw [← finprod_mul_distrib (finite_mulSupport_pow_expo c S j n g) (finite_mulSupport_pow_expo c S j n h)]
    exact finprod_congr fun w => by rw [exponent_mul_eq_add, zpow_add]
theorem nuChar_eq_one_of (c : Pl F → (Ol p)ˣ) {n : ℕ} {S : Finset (Pl F)} {j : ℤ} {g : GLa F n}
    (h : ∀ w ∉ S, dW n w g = 1) : nuChar c n S j g = 1 := by
  show ∏ᶠ w, c w ^ expo S j n w g = 1
  exact finprod_eq_one_of_forall_eq_one fun w => by
    unfold expo; split_ifs with hw
    · simp
    · simp [h w hw]
theorem nuChar_level (c : Pl F → (Ol p)ˣ) {n : ℕ} {S : Finset (Pl F)} {j : ℤ} (u : GLa F n)
    (hu : u ∈ (hyperspecialAwayLevel p n S).K) : nuChar c n S j u = 1 := by
  apply nuChar_eq_one_of
  intro w hw
  unfold hyperspecialAwayLevel ArithmeticGroupCohomology.Level.triv ArithmeticGroupCohomology.prodGL at hu
  have := (Subgroup.mem_iInf.1 hu) w
  simp only [Subgroup.mem_comap, if_neg hw] at this
  simp only [dW, MonoidHom.comp_apply]; exact LocalDeterminantOrder.unitsValuationHom_det_eq_one this
theorem nuChar_integralGLSubgroup (c : Pl F → (Ol p)ˣ) {n : ℕ} {S : Finset (Pl F)} {j : ℤ} (w : Pl F)
    (h : GL (Fin n) (Fv F w)) (hh : h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) : nuChar c n S j (localToAdelicGL w h) = 1 :=
  nuChar_eq_one_of c fun w' _ => LocalDeterminantOrder.dW_locGL_of_mem_integralGL hh w'
theorem nuChar_apply_tk (c : Pl F → (Ol p)ˣ) {n : ℕ} {S : Finset (Pl F)} {j : ℤ} (x : IxG n S) :
    nuChar c n S j (localToAdelicGL x.1.1 (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹)) =
      (c x.1.1) ^ (-(if x.2.2 then j * (x.2.1 : ℕ) else -(j * (x.2.1 : ℕ)))) := by
  obtain ⟨⟨w, hwS, -⟩, i, b⟩ := x
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.1 i.2
  show ∏ᶠ w', c w' ^ expo S j n w' _ = _
  rw [finprod_eq_single _ w (fun w' hne => by
    unfold expo; split_ifs <;> simp [LocalDeterminantOrder.dW_locGL_of_ne hne])]
  cases b
  · simp only [Bool.false_eq_true, if_false, map_inv, expo, if_neg hwS, LocalDeterminantOrder.dW_locGL_tk hi]
    congr 1; simp
  · simp only [if_true, expo, if_neg hwS, LocalDeterminantOrder.dW_locGL_tk hi]
    congr 1; simp
theorem nuChar_rat (c : Pl F → (Ol p)ˣ) {n : ℕ} {S : Finset (Pl F)} {j : ℤ} (γ : GLq F n) : nuChar c n S j (rationalToAdelicGL₅ F n γ) =
    (∏ᶠ w, c w ^ (if w ∈ S then 0 else valuationExponent w (Matrix.GeneralLinearGroup.det γ))) ^ j := by
  have e : ∀ w, expo S j n w (rationalToAdelicGL₅ F n γ) = (if w ∈ S then 0 else valuationExponent w (Matrix.GeneralLinearGroup.det γ)) * j := by
    intro w; unfold expo valuationExponent; split_ifs
    · simp
    · simp only [dW, MonoidHom.comp_apply, NormCharacterRational.det_rat]; ring
  show ∏ᶠ w, c w ^ expo S j n w (rationalToAdelicGL₅ F n γ) = _
  simp_rw [e, zpow_mul]
  refine NormCharacterRational.finprod_zpow' ((finite_detValuation_ne_one n (rationalToAdelicGL₅ F n γ)).subset fun w hw h => hw ?_) j
  have : valuationExponent w (Matrix.GeneralLinearGroup.det γ) = 0 := by
    unfold valuationExponent; rw [← NormCharacterRational.det_rat]; simp; exact h
  simp [this]
end AdelicNormCharacter
end NonPolarizableAndCovers.J
end
end
