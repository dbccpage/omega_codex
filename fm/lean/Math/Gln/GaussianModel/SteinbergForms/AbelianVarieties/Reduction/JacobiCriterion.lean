import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.FormalMaps

noncomputable section
namespace SteinbergForms.Abelian.Reduction

open MvPolynomial in
theorem exists_pderiv_ne {k Ω σ : Type} [Field k] [PerfectField k] [Field Ω] [Algebra k Ω] {x : σ → Ω} (h : ¬AlgebraicIndependent k x) :
    ∃ P : MvPolynomial σ k, aeval x P = 0 ∧ ∃ i, aeval x (pderiv i P) ≠ 0 := by
  contrapose! h
  refine algebraicIndependent_iff.2 fun P e => ?_
  induction n : P.totalDegree using Nat.strong_induction_on generalizing P with | _ m ih =>
  subst n
  obtain z | pos := P.totalDegree.eq_zero_or_pos
  · rw [totalDegree_eq_zero_iff_eq_C.1 z] at e ⊢; simpa using e
  have small {Q : MvPolynomial σ k} (l : ∀ d ∈ Q.support, d.degree < P.totalDegree) (e : aeval x Q = 0) : Q = 0 := ih _ ((Finset.sup_lt_iff pos).2 l) Q e rfl
  have le {d} (m : d ∈ P.support) : d.degree ≤ P.totalDegree := le_totalDegree m
  have dvd {d} (m : d ∈ P.support) (i) : ringChar k ∣ d i := by
    obtain z | p := (d i).eq_zero_or_pos
    · simp [z]
    obtain ⟨d, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 p.ne'))
    have z := small (Q := pderiv i P) (fun d m => by
      rw [mem_support_iff, coeff_pderiv] at m
      simpa using le (mem_support_iff.2 (left_ne_zero_of_mul m))) (h P e i)
    exact ringChar.dvd (by simpa [coeff_pderiv, mem_support_iff.1 m] using congr(($z).coeff d))
  have div {d} (m : d ∈ P.support) : ∃ c, ringChar k • c = d := ⟨d.mapRange (· / ringChar k) (by simp), by ext i; simpa using Nat.mul_div_cancel' (dvd m i)⟩
  obtain p | z := CharP.char_is_prime_or_zero k (ringChar k)
  swap
  · exact small (fun d m => by obtain ⟨c, rfl⟩ := div m; simpa [z]) e
  have := Fact.mk p
  choose! c hc using @div
  let Q := ∑ d ∈ P.support, monomial (@c d) ((frobeniusEquiv k (ringChar k)).symm (P.coeff d))
  have eq : Q ^ ringChar k = P := by
    rw [sum_pow_char]
    exact (Finset.sum_congr rfl fun d m => by rw [monomial_pow, hc m, frobeniusEquiv_symm_pow_p]).trans P.as_sum.symm
  rw [← eq, small (Q := Q) (fun d m => ?_) (eq_zero_of_pow_eq_zero (n := ringChar k) (by rw [← map_pow, eq, e])), zero_pow p.ne_zero]
  classical
  obtain ⟨a, i, j⟩ := Finset.mem_biUnion.1 (support_sum m)
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset j)
  have := le i
  rw [← hc i, map_nsmul, smul_eq_mul] at this
  nlinarith [p.two_le]

open MvPowerSeries

variable {K ι σ ρ : Type} [Field K]

variable (σ) in
def series (R : Subring K) : Subring (MvPowerSeries σ K) := (MvPowerSeries.map R.subtype).range

theorem mem_series {R : Subring K} {u : MvPowerSeries σ K} : u ∈ series σ R ↔ ∀ d, coeff d u ∈ R :=
  ⟨by rintro ⟨v, rfl⟩ d; exact (coeff d v).2, fun h => ⟨fun d => ⟨_, h d⟩, rfl⟩⟩

theorem C_mem_series {R : Subring K} {c} (h : c ∈ R) : C c ∈ series σ R := ⟨C ⟨c, h⟩, by simp⟩

theorem mem_series_of_mul {R : Subring K} {u v : MvPowerSeries σ K} (a : u * v ∈ series σ R) (b : v ∈ series σ R) (n : constantCoeff v ≠ 0)
    (i : (constantCoeff v)⁻¹ ∈ R) : u ∈ series σ R := by
  obtain ⟨v, rfl⟩ := b
  obtain ⟨w, e⟩ := (isUnit_iff_constantCoeff.2 (.of_mul_eq_one ⟨_, i⟩ (Subtype.ext (mul_inv_cancel₀ n))) : IsUnit v).exists_right_inv
  have := mul_mem a ⟨w, rfl⟩
  rwa [mul_assoc, ← map_mul, e, map_one, mul_one] at this

theorem coeff_mul_deep {u v : MvPowerSeries σ K} {d : σ →₀ ℕ} (h : v ∈ deep σ K d.degree) : coeff d (u * v) = constantCoeff u * coeff d v := by
  have := mem_deep.1 (mul_mem_deep (n := 1) (f := u - C (constantCoeff u)) (by simp) h) d (by omega)
  rwa [show (u - C (constantCoeff u)) * v = u * v - C (constantCoeff u) * v by ring, map_sub, coeff_C_mul, sub_eq_zero] at this

theorem coeff_single_mul (u v : MvPowerSeries σ K) (i) :
    coeff (.single i 1) (u * v) = constantCoeff u * coeff (.single i 1) v + constantCoeff v * coeff (.single i 1) u := by
  rw [show u * v = u * (v - C (constantCoeff v)) + C (constantCoeff v) * u by ring, map_add, coeff_mul_deep (by simp), coeff_C_mul]
  simp [coeff_C_of_ne_zero]

variable [Fintype ρ]

theorem coeff_aeval {R : Type} [CommRing R] [Algebra R K] {x y : ρ → MvPowerSeries σ K} {d : σ →₀ ℕ} (p : 0 < d.degree) (h : ∀ j, x j - y j ∈ deep σ K d.degree)
    (P : MvPolynomial ρ R) : coeff d (P.aeval x - P.aeval y) = ∑ j, constantCoeff ((P.pderiv j).aeval x) * coeff d (x j - y j) := by
  classical
  refine And.right (a := P.aeval x - P.aeval y ∈ deep σ K d.degree) ?_
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q a b =>
    rw [map_add, map_add, add_sub_add_comm, map_add, a.2, b.2]
    exact ⟨add_mem a.1 b.1, by simp [add_mul, Finset.sum_add_distrib]⟩
  | mul_X P j a =>
    rw [show (P * .X j).aeval x - (P * .X j).aeval y = P.aeval x * (x j - y j) + y j * (P.aeval x - P.aeval y) by simp; ring]
    refine ⟨add_mem (Ideal.mul_mem_left _ _ (h j)) (Ideal.mul_mem_left _ _ a.1), ?_⟩
    have e : constantCoeff (x j) = constantCoeff (y j) := by simpa [sub_eq_zero] using deep_anti (m := 1) p (h j)
    rw [map_add, coeff_mul_deep (h j), coeff_mul_deep a.1, a.2]
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite, Finset.mul_sum, mul_assoc, e]

variable [Fintype ι] [DecidableEq ι] {O : ValuationSubring K}

theorem exists_integral_coords {x : ρ → MvPowerSeries ι K} (const : ∀ j, constantCoeff (x j) ∈ O) (imm : ∃ J : ι → ρ, (jacobian (x ∘ J)).det ≠ 0)
    (rel : ∀ s : Finset ρ, Fintype.card ι < s.card → ∃ P : MvPolynomial ρ O, P.aeval x = 0 ∧
      (∃ j, O.valuation (constantCoeff ((P.pderiv j).aeval x)) = 1) ∧ ∀ j ∉ s, O.valuation (constantCoeff ((P.pderiv j).aeval x)) < 1) :
    ∃ (J : ι → ρ) (log : Germ ι ι K), IsUnit (jacobian log) ∧ (∀ i, log.pull (x (J i)) = C (constantCoeff (x (J i))) + X i) ∧
      ∀ j, log.pull (x j) ∈ series ι O.toSubring := by
  classical
  obtain ⟨J₀, n⟩ := imm
  have : Nonempty (ι → ρ) := ⟨J₀⟩
  obtain ⟨J, max⟩ := Finite.exists_max fun J : ι → ρ => O.valuation (jacobian (x ∘ J)).det
  let t (J : ι → ρ) : Germ ι ι K := ⟨fun i => x (J i) - C (constantCoeff (x (J i))), by simp⟩
  have jac (J) : jacobian (t J) = jacobian (x ∘ J) := by ext; simp [t, jacobian, coeff_C]
  have u : IsUnit (jacobian (t J)) := (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => n (by simpa [← jac J, z] using max J₀))
  set log := (t J).inv
  let y (j) := log.pull (x j)
  have base (i) : y (J i) = C (constantCoeff (x (J i))) + X i := eq_add_of_sub_eq' (by simpa [t, y] using congr($(Germ.comp_inv u) i))
  refine ⟨J, log, Germ.isUnit_inv u, base, fun j => mem_series.2 fun d => ?_⟩
  have lin (i k) : coeff (.single k 1) (y (J i)) = if k = i then 1 else 0 := by simp [base, coeff_C, coeff_index_single_X]
  induction n : d.degree using Nat.strong_induction_on generalizing j d with | _ m ih =>
  subst n
  refine O.mem_of_valuation_le_one _ ?_
  obtain low | high := lt_or_ge d.degree 2
  · obtain rfl | ⟨i, rfl⟩ := degree_lt_two low
    · simpa using O.valuation_le_one ⟨_, const j⟩
    have e (J) : jacobian ((t J).comp log) = jacobian (y ∘ J) := by ext; simp [t, y, jacobian, coeff_C]
    have := mul_le_mul' (max (Function.update J i j)) (le_refl (O.valuation (jacobian log).det))
    simp only [← map_mul, ← Matrix.det_mul, ← jac, ← Germ.jacobian_comp] at this
    rw [Germ.comp_inv u, e, show jacobian (y ∘ Function.update J i j) = Matrix.updateRow 1 i fun k => coeff (.single k 1) (y j) by
      ext a b; by_cases h : a = i <;> simp [jacobian, h, lin, Matrix.one_apply, eq_comm], ← Matrix.cramer_transpose_apply] at this
    simpa using this
  have : Nonempty ρ := ⟨j⟩
  obtain ⟨k, top⟩ := Finite.exists_max fun j => O.valuation (coeff d (y j))
  refine (top j).trans (not_lt.1 fun big => ?_)
  have zero (i) : coeff d (y (J i)) = 0 := by
    rw [base, map_add, coeff_C, coeff_X, ite_eq_right, ite_eq_right, add_zero] <;> rintro rfl <;> simp at high
  have inj : J.Injective := fun a b e => by simpa [e, lin] using lin a a
  obtain ⟨P, e, ⟨l, one⟩, small⟩ := rel (insert k (Finset.univ.image J)) (by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ inj]; · simp
    simp only [Finset.mem_image]; rintro ⟨i, -, rfl⟩; simp [zero] at big)
  have pull (P : MvPolynomial ρ O) : P.aeval y = log.pull (P.aeval x) := (MvPolynomial.comp_aeval_apply _ (log.pull.restrictScalars O) P).symm
  have int {z : ρ → MvPowerSeries ι K} (h : ∀ j, z j ∈ series ι O.toSubring) (P : MvPolynomial ρ O) : P.aeval z ∈ series ι O.toSubring :=
    MvPolynomial.eval₂_mem (fun d _ => by rw [MvPowerSeries.algebraMap_apply]; exact C_mem_series (P.coeff d).2) h
  obtain ⟨γ, hγ⟩ : ∃ γ : ρ → K, ∀ j, constantCoeff ((P.pderiv j).aeval x) = γ j := ⟨_, fun _ => rfl⟩
  simp only [hγ] at one small
  have pick {c : ρ → K} {r} (p : 0 < r) (j) (s : O.valuation (∑ j, c j) < r) (h : ∀ i ≠ j, O.valuation (c i) < r) : O.valuation (c j) < r := by
    simpa using O.valuation.map_sub_lt s (O.valuation.map_sum_lt (s := Finset.univ.erase j) p.ne' fun i m => h i (Finset.ne_of_mem_erase m))
  have pos := zero_lt_one.trans big
  have first : O.valuation (γ k) < 1 := by
    let z (j) : MvPowerSeries ι K := fun a => if a.degree < d.degree then coeff a (y j) else 0
    have hz (j a) : coeff a (z j) = if a.degree < d.degree then coeff a (y j) else 0 := rfl
    have s := coeff_aeval (x := y) (y := z) (d := d) (by omega) (fun j => mem_deep.2 fun a l => by simp [hz, l]) P
    simp only [pull, e, Germ.constantCoeff_pull, hγ, map_sub, hz, lt_irrefl, ↓reduceIte, sub_zero, map_zero, zero_sub] at s
    refine (mul_lt_iff_lt_one_left pos).1 (map_mul O.valuation .. ▸ pick (c := fun j => γ j * coeff d (y j)) pos k ?_ fun j n => ?_)
    · rw [← s]
      refine (O.valuation.map_neg (coeff d (P.aeval z))).trans_lt <| (O.valuation_le_one ⟨_, mem_series.1 (int (fun j => mem_series.2 fun a => ?_) P) d⟩).trans_lt big
      rw [hz]; split_ifs with l
      exacts [ih _ l j a rfl, zero_mem _]
    by_cases h : ∃ i, J i = j
    · obtain ⟨i, rfl⟩ := h; simpa [zero] using pos
    rw [map_mul]; exact (mul_le_mul' le_rfl (top j)).trans_lt (mul_lt_of_lt_one_left pos (small j (by simpa [n] using h)))
  have rest {j} (h : ¬∃ i, J i = j) : O.valuation (γ j) < 1 := (eq_or_ne j k).elim (· ▸ first) fun n => small j (by simpa [n] using h)
  obtain ⟨i, rfl⟩ := not_not.1 (mt rest one.not_lt)
  have s := coeff_aeval (x := y) (y := fun j => C (constantCoeff (y j))) (d := .single i 1) (by simp) (by simp) P
  have c : P.aeval (fun j => (C (constantCoeff (y j)) : MvPowerSeries ι K)) = C (P.aeval fun j => constantCoeff (y j)) :=
    (MvPolynomial.comp_aeval_apply _ (IsScalarTower.toAlgHom O K (MvPowerSeries ι K)) P).symm
  simp only [pull, e, c, Germ.constantCoeff_pull, hγ, map_sub, map_zero, coeff_C, Finsupp.single_eq_zero, one_ne_zero, ↓reduceIte, sub_zero] at s
  have := pick zero_lt_one (J i) (c := fun j => γ j * coeff (.single i 1) (y j)) (by simp [← s]) fun j n => by
    by_cases h : ∃ i, J i = j
    · obtain ⟨a, rfl⟩ := h; simp [lin, (inj.ne_iff.1 n).symm]
    rw [map_mul]; exact (mul_le_of_le_one_right' (O.valuation_le_one ⟨_, ih 1 high j _ (by simp)⟩)).trans_lt (rest h)
  simp [lin, one] at this

end SteinbergForms.Abelian.Reduction
