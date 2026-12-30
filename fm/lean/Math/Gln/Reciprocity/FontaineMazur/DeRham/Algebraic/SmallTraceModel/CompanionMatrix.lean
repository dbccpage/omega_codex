import Gln.Reciprocity.FontaineMazur.Traces.Size.TraceField
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Eigenvalues
import Gln.ForMathlib.Elimination.Size

noncomputable section

open Set Size Filter FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Size

namespace FontaineMazurTheory.DeRham.Algebraic.Stage

section

variable {A : Type} [CommRing A] {S : Set A} {a b : A} {g g' D : ℕ}

theorem bounded_of_size {ι : Type} {P : MvPolynomial ι ℤ} (h : PolySizeLE g P) : Bounded P g g :=
  ⟨fun i => (P.degreeOf_le_totalDegree i).trans h.1, h.2⟩

theorem size_of_bounded {ι : Type} [Fintype ι] {P : MvPolynomial ι ℤ} (h : Bounded P D D) :
    PolySizeLE (Fintype.card ι * D + D) P := by
  refine ⟨Finset.sup_le fun n hn => le_add_right ?_, h.2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => mem_exponents.1 (h.support_subset hn) i

theorem value_of_holds {O : Traces.Size.Order A} (h : O.Holds a D D) (hθ : ∀ i, O.θ (.X i) ∈ S)
    (he : ∀ i, O.e i ∈ smallPolyValues g S) :
    a ∈ smallPolyValues (Fintype.card O.σ * D + D + g + Fintype.card O.ι) S := by
  obtain ⟨v, rfl, hv⟩ := h
  exact sum_mem_smallPolyValues_add_card fun i _ => mul_mem_smallPolyValues_add
    (map_mem_smallPolyValues O.θ (mapsTo_range_iff.2 hθ) (mem_smallPolyValues_range_X.2 (size_of_bounded (hv i)))) (he i)

def generators (O : Traces.Size.Order A) : O.σ ⊕ O.ι → A := Sum.elim (fun i => O.θ (.X i)) O.e

theorem fraction_of_hasSize {O : Traces.Size.Order A} (h : O.HasSize a D) :
    a ∈ boundedFractions (Fintype.card O.σ * D + D + 1 + Fintype.card O.ι) (range (generators O)) := by
  obtain ⟨y, ne, hy, h⟩ := h
  obtain ⟨i⟩ := O.nonempty
  have value {x} (h : O.Holds x D D) := value_of_holds (S := range (generators O)) h (fun i => ⟨.inl i, rfl⟩)
    fun i => mem_smallPolyValues_self le_rfl ⟨.inr i, rfl⟩
  exact ⟨_, value (h i), _, value ((O.holds_e (D := 0) (H := 0) i).θ_mul hy), O.θ_mul_e_ne_zero ne i, by ring⟩

theorem neg_fraction : a ∈ boundedFractions g S → -a ∈ boundedFractions g S
  | ⟨p, hp, q, hq, ne, eq⟩ => ⟨-p, neg_mem_smallPolyValues hp, q, hq, ne, by rw [mul_neg, eq]⟩

variable [IsDomain A]

theorem natCast_fraction {n : ℕ} (h : n ≤ 2 ^ g) : (n : A) ∈ boundedFractions g S :=
  mem_boundedFractions_of_mem_smallPolyValues (natCast_mem_smallPolyValues_of_le_two_pow h)

theorem add_fraction : a ∈ boundedFractions g S → b ∈ boundedFractions g' S → a + b ∈ boundedFractions (g + g' + 1) S
  | ⟨p, hp, q, hq, ne, eq⟩, ⟨p', hp', q', hq', ne', eq'⟩ =>
    ⟨_, add_mem_smallPolyValues_succ (mul_mem_smallPolyValues_add hp hq') (mul_mem_smallPolyValues_add hq hp'), _,
      smallPolyValues_mono (Nat.le_succ _) le_rfl (mul_mem_smallPolyValues_add hq hq'), mul_ne_zero ne ne',
      by rw [← eq, ← eq']; ring⟩

theorem mul_fraction : a ∈ boundedFractions g S → b ∈ boundedFractions g' S → a * b ∈ boundedFractions (g + g') S
  | ⟨p, hp, q, hq, ne, eq⟩, ⟨p', hp', q', hq', ne', eq'⟩ =>
    ⟨_, mul_mem_smallPolyValues_add hp hp', _, mul_mem_smallPolyValues_add hq hq', mul_ne_zero ne ne',
      by rw [← eq, ← eq']; ring⟩

theorem fraction_of_mul (a0 : a ≠ 0) :
    a ∈ boundedFractions g S → a * b ∈ boundedFractions g' S → b ∈ boundedFractions (g + g') S
  | ⟨p, hp, q, hq, ne, eq⟩, ⟨p', hp', q', hq', ne', eq'⟩ =>
    ⟨_, mul_mem_smallPolyValues_add hq hp', _, mul_mem_smallPolyValues_add hp hq',
      mul_ne_zero (eq ▸ mul_ne_zero ne a0) ne', by rw [← eq, ← eq']; ring⟩

open Finset in
theorem newton {r k : ℕ} (M : Matrix (Fin r) (Fin r) A) (le : k ≤ r) : k * M.charpoly.coeff (r - k) =
    -∑ i ∈ antidiagonal k with i.1 < k, M.charpoly.coeff (r - i.1) * (M ^ i.2).trace := by
  let f := algebraMap A (AlgebraicClosure (FractionRing A))
  have injective : Function.Injective f :=
    (algebraMap (FractionRing A) _).injective.comp (IsFractionRing.injective A _)
  obtain ⟨α, hα⟩ := Eigenvalues.exists_charpoly_eq_prod (M.map f)
  have coeff i (hi : i ≤ r) : f (M.charpoly.coeff (r - i)) = (-1) ^ i * MvPolynomial.aeval α (MvPolynomial.esymm _ ℤ i) := by
    have := (Finset.univ.val.map α).prod_X_sub_C_coeff (k := r - i) (by simp)
    rw [Multiset.map_map, Multiset.card_map, card_val, card_fin, Nat.sub_sub_self hi] at this
    rwa [← Polynomial.coeff_map, ← Matrix.charpoly_map, hα, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have trace j : f (M ^ j).trace = MvPolynomial.aeval α (MvPolynomial.psum _ ℤ j) := by
    rw [AddMonoidHom.map_trace, Matrix.map_pow, Eigenvalues.trace_pow hα]; simp [MvPolynomial.psum]
  have := congr(MvPolynomial.aeval α $(MvPolynomial.mul_esymm_eq_sum (Fin r) ℤ k))
  apply injective
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, trace] at this ⊢
  rw [coeff k le, mul_left_comm, this, ← mul_assoc, ← pow_add, Odd.neg_one_pow ⟨k, by ring⟩, neg_one_mul]
  exact congr_arg _ (sum_congr rfl fun i hi => by rw [coeff _ ((mem_filter.1 hi).2.le.trans le)])

end

variable {R : Rep} {G : Set ℤ_[R.ℓ]} {a b : ℕ → ℤ_[R.ℓ]}

variable (G) in
def polylog : Subring (ℕ → ℤ_[R.ℓ]) where
  carrier := {a | ∃ f, IsModerate f ∧ ∀ x q, R.Good q → q ≤ 2 ^ x → a q ∈ boundedFractions (f x) G}
  zero_mem' := ⟨_, .id, fun _ _ _ _ => mem_boundedFractions_of_mem_smallPolyValues zero_mem_smallPolyValues⟩
  one_mem' := ⟨_, .id, fun _ _ _ _ => mem_boundedFractions_of_mem_smallPolyValues one_mem_smallPolyValues⟩
  neg_mem' := fun ⟨_, hf, h⟩ => ⟨_, hf, fun x q hq le => neg_fraction (h x q hq le)⟩
  add_mem' := fun ⟨_, hf, h⟩ ⟨_, hg, k⟩ =>
    ⟨_, (hf.add hg).add (.const 1), fun x q hq le => add_fraction (h x q hq le) (k x q hq le)⟩
  mul_mem' := fun ⟨_, hf, h⟩ ⟨_, hg, k⟩ => ⟨_, hf.add hg, fun x q hq le => mul_fraction (h x q hq le) (k x q hq le)⟩

theorem polylog_of_mul (ne : ∀ q, a q ≠ 0) : a ∈ polylog G → a * b ∈ polylog G → b ∈ polylog G
  | ⟨_, hf, h⟩, ⟨_, hg, k⟩ => ⟨_, hf.add hg, fun x q hq le => fraction_of_mul (ne q) (h x q hq le) (k x q hq le)⟩

theorem eventually_fraction : a ∈ polylog G →
    ∀ᶠ C in atTop, ∀ x q, R.Good q → q ≤ 2 ^ x → a q ∈ boundedFractions ((x + 2) ^ C) G
  | ⟨_, ⟨C, hC⟩, h⟩ => eventually_atTop.2 ⟨C, fun _ le x q hq hx =>
    boundedFractions_mono ((hC x).trans (Nat.pow_le_pow_right (by omega) le)) le_rfl (h x q hq hx)⟩

theorem trace_polylog {O : Traces.Size.Order ℤ_[R.ℓ]} {C : ℕ} (sizes : ∀ x, R.SizesLE O x ((x + 2) ^ C)) (j : ℕ) :
    (R.trace · j) ∈ polylog (range (generators O)) := by
  obtain rfl | pos := j.eq_zero_or_pos
  · convert natCast_mem (polylog (range (generators O))) R.r
    simp [Rep.trace]
  refine ⟨_, ?_, fun x q hq le => fraction_of_hasSize (sizes (x * j) q j hq pos (by rw [pow_mul]; gcongr))⟩
  moderate

variable (h : ∀ j, (R.trace · j) ∈ polylog G)
include h

theorem coeff_polylog (i : ℕ) : (fun q => (R.ρ (R.frob q)).charpoly.coeff i) ∈ polylog G := by
  obtain lt | le := lt_or_ge R.r i
  · convert zero_mem (polylog G)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa)
  obtain ⟨k, hk, rfl⟩ : ∃ k ≤ R.r, i = R.r - k := ⟨R.r - i, by omega, by omega⟩
  clear le
  induction k using Nat.strong_induction_on with | _ k ih
  obtain rfl | pos := k.eq_zero_or_pos
  · convert one_mem (polylog G) with q
    simpa using (R.ρ (R.frob q)).charpoly_monic.coeff_natDegree
  refine polylog_of_mul (fun _ => by simp [pos.ne']) (natCast_mem _ k) ?_
  convert neg_mem (sum_mem (t := {i ∈ Finset.HasAntidiagonal.antidiagonal k | i.1 < k}) fun i hi =>
    mul_mem (ih i.1 (Finset.mem_filter.1 hi).2 ((Finset.mem_filter.1 hi).2.le.trans hk)) (h i.2))
  funext q
  simpa [Rep.trace] using newton (R.ρ (R.frob q)) hk

theorem inverse_polylog : (fun q => (R.ρ (R.frob q)⁻¹).trace) ∈ polylog G := by
  refine polylog_of_mul (fun q zero => ?_) (coeff_polylog h 0) ?_
  · refine ((Matrix.isUnit_iff_isUnit_det _).1 ((Group.isUnit (R.frob q)).map R.ρ)).ne_zero ?_
    rw [Matrix.det_eq_sign_charpoly_coeff, zero, mul_zero]
  convert neg_mem (sum_mem (t := Finset.range R.r) fun i _ => mul_mem (coeff_polylog h (i + 1)) (h i))
  funext q
  have := congr(($((R.ρ (R.frob q)).aeval_self_charpoly) * R.ρ (R.frob q)⁻¹).trace)
  have inv : R.ρ (R.frob q) * R.ρ (R.frob q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, Finset.sum_range_succ', add_comm] at this
  simpa [Rep.trace, eq_neg_iff_add_eq_zero, pow_succ, mul_assoc, inv] using this

theorem exists_companion : ∃ M : ℕ → Matrix (Fin R.r) (Fin R.r) ℤ_[R.ℓ],
    (∀ q j, (M q ^ j).trace = R.trace q j) ∧ ∀ i j, (M · i j) ∈ polylog G := by
  let N : Matrix (Fin R.r) (Fin R.r) (ℕ → ℤ_[R.ℓ]) := .of fun i j q => R.ρ (R.frob q) i j
  have hN q : N.charpoly.map (Pi.evalRingHom _ q) = (R.ρ (R.frob q)).charpoly := (N.charpoly_map _).symm
  obtain ⟨P, eq, degree, monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := (polylog G).subtype)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, coeff_polylog h i⟩, funext fun q => by simp [← hN]⟩)
    N.charpoly_monic
  obtain ⟨M, rfl⟩ := Eigenvalues.exists_charpoly_eq monic (degree.trans N.charpoly_natDegree_eq_dim)
  refine ⟨fun q => (M.map (polylog G).subtype).map (Pi.evalRingHom _ q), fun q j => ?_, fun i j => (M i j).2⟩
  have : NeZero R.r := ⟨R.r_pos.ne'⟩
  rw [Rep.trace, map_pow, Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff,
    Eigenvalues.charpoly_pow_congr]
  rw [Matrix.charpoly_map, Matrix.charpoly_map, eq, hN]

end FontaineMazurTheory.DeRham.Algebraic.Stage
