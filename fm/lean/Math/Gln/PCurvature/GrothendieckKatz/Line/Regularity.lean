import Gln.PCurvature.GrothendieckKatz.Line.Fuchs

noncomputable section

open Polynomial
open scoped PowerSeries RatFunc
open scoped Matrix

namespace GrothendieckKatz

namespace Regularity

variable {k L S ι : Type} [Field k] [Field L] [CommRing S]

section Cyclic

variable {V : Type} [AddCommGroup V] [Module L V] {r : ℕ → V} {ν : ℕ} {c : Fin (ν + 1) → L}

theorem exists_first_dependence [FiniteDimensional L V] (h0 : r 0 ≠ 0) :
    ∃ (ν : ℕ) (c : Fin (ν + 1) → L), LinearIndependent L (fun j : Fin (ν + 1) => r j) ∧
      ∑ j, c j • r j = r (ν + 1) := by
  by_contra h
  have hr (ν : ℕ) : LinearIndependent L fun j : Fin (ν + 1) => r j := by
    induction ν with
    | zero => exact (linearIndependent_unique_iff (ι := Fin 1)).2 h0
    | succ ν ih =>
      refine linearIndependent_finSucc'.2 ⟨ih, fun hm => ?_⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hm
      exact h ⟨ν, c, ih, hc⟩
  simpa using (hr (Module.finrank L V)).fintype_card_le_finrank

theorem sum_companion_smul (hc : ∑ j, c j • r j = r (ν + 1)) (j : Fin (ν + 1)) :
    ∑ l, companion c l j • r l = r ((j : ℕ) + 1) := by
  induction j using Fin.lastCases with
  | last => simpa [companion] using hc
  | cast j =>
    have e (l : Fin (ν + 1)) : (l : ℕ) = (j : ℕ) + 1 ↔ l = j.succ := Fin.val_inj (b := j.succ)
    simp [companion, e]

theorem sum_iterMatrix_companion_smul {D : L → L} (θ : V →+ V)
    (hθ : ∀ f v, θ (f • v) = D f • v + f • θ v) (hr : ∀ m, θ (r m) = r (m + 1))
    (hc : ∑ j, c j • r j = r (ν + 1)) (m : ℕ) :
    ∑ j, iterMatrix D (companion c) m j 0 • r j = r m := by
  induction m with
  | zero => simp [iterMatrix, Matrix.one_apply]
  | succ m ih =>
    rw [← hr m, ← ih]
    simp only [map_sum, hθ, hr, iterMatrix, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply,
      add_smul, Finset.sum_add_distrib, Finset.sum_smul, add_right_inj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sum_companion_smul hc j, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_comm, mul_smul]

end Cyclic

variable [Fintype ι] [DecidableEq ι]

theorem zeroModP_of_linearIndependent {n : ℕ} {v : Fin n → ι → L} (hv : LinearIndependent L v)
    {u : ℕ → Fin n → L} {w : ℕ → ι → L} (e : ∀ p, ∑ j, u p j • v j = w p)
    (h : ∀ l, ZeroModP fun p => w p l) (j : Fin n) : ZeroModP fun p => u p j := by
  obtain ⟨g, hg⟩ := (Fintype.linearCombination L v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hv.fintypeLinearCombination_injective)
  refine zeroModP_congr
    (zeroModP_sum fun l => zeroModP_mul (h l) (LinearMap.toMatrix' g j l)) fun p => ?_
  have hu : LinearMap.toMatrix' g *ᵥ w p = u p := by
    rw [LinearMap.toMatrix'_mulVec, ← e]
    exact LinearMap.congr_fun hg (u p)
  exact congrFun hu j

theorem exists_scalar_equation [Algebra k L] (D : Derivation k L L) (A : Matrix ι ι L) (i : ι)
    (h : ∀ l, ZeroModP fun p => iterMatrix D A p l i) : ∃ (ν : ℕ) (c : Fin (ν + 1) → L),
      (∀ l, iterMatrix D A (ν + 1) l i = ∑ j, c j * iterMatrix D A j l i) ∧
      ∀ j, ZeroModP fun p => iterMatrix D (companion c) p j 0 := by
  let r (m : ℕ) (l : ι) : L := iterMatrix D A m l i
  let θ : (ι → L) →+ ι → L := AddMonoidHom.mk' (fun v l => D (v l) + (A *ᵥ v) l) fun v w => by
    ext l
    simp only [Matrix.mulVec_add, Pi.add_apply, map_add]
    ring
  have hθ (f : L) (v : ι → L) : θ (f • v) = D f • v + f • θ v := by
    ext l
    change D (f * v l) + (A *ᵥ (f • v)) l = D f * v l + f * (D (v l) + (A *ᵥ v) l)
    simp only [Matrix.mulVec_smul, Pi.smul_apply, Derivation.leibniz, smul_eq_mul]
    ring
  have h0 : r 0 ≠ 0 := fun e => by simpa [r, iterMatrix] using congrFun e i
  obtain ⟨ν, c, hr, hc⟩ := exists_first_dependence (L := L) h0
  exact ⟨ν, c, fun l => (congrFun hc l).symm.trans (Finset.sum_apply _ _ _),
    zeroModP_of_linearIndependent hr
      (sum_iterMatrix_companion_smul (r := r) θ hθ (fun _ => rfl) hc) h⟩

theorem iterate_eq_sum [Algebra k S] {D : Derivation k S S} {a : Matrix ι ι S} {z : ι → S}
    (hz : D ∘ z = z ᵥ* a) (i : ι) (m : ℕ) : D^[m] (z i) = ∑ l, z l * iterMatrix D a m l i := by
  induction m with
  | zero => simp [iterMatrix, Matrix.one_apply]
  | succ m ih =>
    change _ = (z ᵥ* ((iterMatrix D a m).map D + a * iterMatrix D a m)) i
    rw [Function.iterate_succ_apply', ih, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← hz]
    simp [Matrix.vecMul, dotProduct, Finset.sum_add_distrib, mul_comm]

theorem exists_common_denominator {a : Matrix ι ι k⟦X⟧} (ha : ∀ i j, IsRationalSeries (a i j)) :
    ∃ q : k[X], q ≠ 0 ∧ ∀ i j, ∃ P : k[X], (q : k⟦X⟧) * a i j = P := by
  choose q P hq e using fun t : ι × ι => ha t.1 t.2
  refine ⟨∏ t, q t, Finset.prod_ne_zero_iff.2 fun t _ h => by simpa [h] using hq t,
    fun i j => ⟨(∏ t ∈ Finset.univ.erase (i, j), q t) * P (i, j), ?_⟩⟩
  rw [← Finset.prod_erase_mul _ q (Finset.mem_univ (i, j)), Polynomial.coe_mul,
    Polynomial.coe_mul, ← e, mul_assoc]

def numerator (q : k[X]) (P : ι → ι → k[X]) : ℕ → ι → ι → k[X]
  | 0 => fun i j => if i = j then 1 else 0
  | m + 1 => fun i j => q * derivative (numerator q P m i j) -
      (m : k[X]) * derivative q * numerator q P m i j + ∑ l, P i l * numerator q P m l j

theorem map_numerator [Algebra k S] (f : k[X] →+* S) (D : Derivation k S S)
    (hD : ∀ g, D (f g) = f (derivative g)) {q : k[X]} {P : ι → ι → k[X]} (A : Matrix ι ι S)
    (hA : ∀ i j, f q * A i j = f (P i j)) (m : ℕ) (i j : ι) :
    f (numerator q P m i j) = f q ^ m * iterMatrix D A m i j := by
  induction m generalizing i with
  | zero => simp [numerator, iterMatrix, Matrix.one_apply]
  | succ m ih =>
    have hpow (n : ℕ) : f q * D (f q ^ n) = n * D (f q) * f q ^ n := by
      cases n with
      | zero => simp
      | succ n =>
        rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
        ring
    have hsum : f (∑ l, P i l * numerator q P m l j) =
        f q ^ (m + 1) * (A * iterMatrix D A m) i j := by
      rw [map_sum, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, ih, ← hA]; ring
    simp only [numerator, iterMatrix, map_add, map_sub, map_mul, map_natCast, hsum, ← hD, ih,
      Derivation.leibniz, smul_eq_mul, Matrix.add_apply, Matrix.map_apply]
    linear_combination iterMatrix D A m i j * hpow m

theorem exists_coeff_pow_mul {B : Subalgebra ℤ k} {p : k} {q g : k⟦X⟧}
    (hq : ∀ m, PowerSeries.coeff m q ∈ B) (hg : ∀ m, ∃ b ∈ B, PowerSeries.coeff m g = p * b)
    (n : ℕ) : ∀ m, ∃ b ∈ B, PowerSeries.coeff m (q ^ n * g) = p * b := by
  induction n with
  | zero => simpa only [pow_zero, one_mul] using hg
  | succ n ih =>
    choose b hb e using ih
    intro m
    rw [pow_succ', mul_assoc, PowerSeries.coeff_mul]
    simp only [e, mul_left_comm _ p, ← Finset.mul_sum]
    exact ⟨_, sum_mem fun t _ => mul_mem (hq _) (hb _), rfl⟩

theorem zeroModP_map_of_coeff (f : k[X] →+* L) {N : ℕ → k[X]} {B : Subalgebra ℤ k} (hB : B.FG)
    (p₀ : ℕ) (h : ∀ p ≥ p₀, p.Prime → ∀ m, ∃ b ∈ B, (N p).coeff m = p * b) :
    ZeroModP fun p => f (N p) := by
  refine ⟨B.map (f.comp C).toIntAlgHom ⊔ Algebra.adjoin ℤ {f X}, p₀,
    (hB.map _).sup (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton _, rfl⟩), fun p hle hp => ?_⟩
  choose b hb e using h p hle hp
  refine ⟨∑ m ∈ (N p).support, f (C (b m)) * f X ^ m, sum_mem fun m _ => mul_mem ?_ ?_, ?_⟩
  · exact Algebra.mem_sup_left (Subalgebra.mem_map.2 ⟨b m, hb m, rfl⟩)
  · exact pow_mem (Algebra.mem_sup_right (Algebra.self_mem_adjoin_singleton ℤ _)) _
  · refine (congrArg f (N p).as_sum_support_C_mul_X_pow).trans ?_
    simp only [map_sum, e, map_mul, map_natCast, map_pow, Finset.mul_sum, mul_assoc]

theorem zeroModP_numerator (f : k[X] →+* L) {a : Matrix ι ι k⟦X⟧} (ha : IsZeroCurvatureSystem a)
    {q : k[X]} {N : ℕ → k[X]} {i j : ι} (hN : ∀ m, (N m : k⟦X⟧) =
      (q : k⟦X⟧) ^ m * iterMatrix (PowerSeries.derivative (R := k)) a m i j) :
    ZeroModP fun p => f (N p) := by
  obtain ⟨B, p₀, hB, h⟩ := ha.zero
  refine zeroModP_map_of_coeff f (B := B ⊔ Algebra.adjoin ℤ (Set.range q.coeff))
    (hB.sup (Subalgebra.fg_def.2 ⟨_, q.finite_range_coeff, rfl⟩)) p₀ fun p hle hp m => ?_
  rw [← (N p).coeff_coe m, hN]
  refine exists_coeff_pow_mul (fun n => ?_) (fun n => ?_) p m
  · exact Algebra.mem_sup_right (Algebra.subset_adjoin ⟨n, (q.coeff_coe n).symm⟩)
  · obtain ⟨b, hb, e⟩ := h p hle hp i j n
    exact ⟨b, Algebra.mem_sup_left hb, e⟩

theorem ofPowerSeries_coe (g : k[X]) : HahnSeries.ofPowerSeries ℤ k (g : k⟦X⟧) =
    algebraMap (RatFunc k) (LaurentSeries k) (algebraMap k[X] (RatFunc k) g) :=
  RatFunc.coe_coe g

theorem exists_ratFunc_matrix {a : Matrix ι ι k⟦X⟧} (ha : IsZeroCurvatureSystem a)
    {D : Derivation k (RatFunc k) (RatFunc k)}
    (hD : ∀ f : k[X], D (algebraMap _ _ f) = algebraMap _ _ (derivative f)) :
    ∃ A : Matrix ι ι (RatFunc k), (∀ i j, ZeroModP fun p => iterMatrix D A p i j) ∧ ∀ m i j,
      HahnSeries.ofPowerSeries ℤ k (iterMatrix (PowerSeries.derivative (R := k)) a m i j) =
        algebraMap (RatFunc k) (LaurentSeries k) (iterMatrix D A m i j) := by
  obtain ⟨q, hq, hP⟩ := exists_common_denominator ha.rational
  choose P hP using hP
  let f := algebraMap k[X] (RatFunc k)
  have hq' : f q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  let A : Matrix ι ι (RatFunc k) := Matrix.of fun i j => (f q)⁻¹ * f (P i j)
  have hrat := map_numerator f D hD (q := q) (P := P) A fun i j => mul_inv_cancel_left₀ hq' _
  have hser (m : ℕ) (i j : ι) : ((numerator q P m i j : k[X]) : k⟦X⟧) =
      (q : k⟦X⟧) ^ m * iterMatrix (PowerSeries.derivative (R := k)) a m i j :=
    map_numerator coeToPowerSeries.ringHom (PowerSeries.derivative (R := k))
      PowerSeries.derivative_coe (q := q) (P := P) a hP m i j
  refine ⟨A, fun i j => ?_, fun m i j => ?_⟩
  · refine zeroModP_congr (zeroModP_pow_mul (zeroModP_numerator f ha fun m => hser m i j)
      (f q)⁻¹ fun p => p) fun p => ?_
    simp only [hrat, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero p hq')]
  · have e := (ofPowerSeries_coe (numerator q P m i j)).trans
      (congrArg (algebraMap (RatFunc k) (LaurentSeries k)) (hrat m i j))
    rw [hser, map_mul, map_mul, map_pow, map_pow, ofPowerSeries_coe] at e
    exact mul_left_cancel₀
      (pow_ne_zero m ((_root_.map_ne_zero (algebraMap (RatFunc k) (LaurentSeries k))).2 hq')) e

end Regularity

open Regularity in
theorem IsZeroCurvatureSystem.exists_fuchsianEquation {k : Type} [Field k] [CharZero k]
    [IsAlgClosed k] {ι : Type} [Fintype ι] [DecidableEq ι] {a : Matrix ι ι k⟦X⟧}
    (ha : IsZeroCurvatureSystem a) (i : ι) : ∃ (ν : ℕ) (Q : k[X]) (b : Fin (ν + 1) → k[X]),
      ∀ z : ι → k⟦X⟧, PowerSeries.derivative (R := k) ∘ z = z ᵥ* a →
        IsFuchsianEquation Q b (z i) := by
  obtain ⟨D, hD⟩ := exists_ratFunc_derivation k
  obtain ⟨A, hA, hexp⟩ := exists_ratFunc_matrix ha hD
  obtain ⟨ν, c, hc, hzero⟩ := exists_scalar_equation D A i fun l => hA l i
  obtain ⟨Q, b, hmonic, hsep, hpos, hb⟩ := exists_fuchsian_coefficients hD c hzero
  refine ⟨ν, Q, b, fun z hz => ⟨hmonic, hsep, hpos, fun j => (hb j).1, ?_⟩⟩
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  simp only [iterate_eq_sum hz, map_mul, map_pow, map_sum, ofPowerSeries_coe, hexp, hc,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← (hb j).2, map_mul, map_pow, ← pow_sub_mul_pow _ j.2.le]
  ring

end GrothendieckKatz
