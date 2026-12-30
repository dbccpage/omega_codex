import Mathlib

noncomputable section
namespace RankTwoForms.Lattices.Small
open Polynomial Finset Function
variable {ι R S : Type} [DecidableEq ι] [CommRing R] [CommRing S] {s : Finset ι} {i : ι}

def pf (s : Finset ι) (l c : ι → R) : R := ∏ i ∈ s, l i + ∑ i ∈ s, c i * ∏ j ∈ s.erase i, l j

theorem map_partialFractionNumerator (φ : R →+* S) (l c) : φ (pf s l c) = pf s (φ <| l ·) (φ <| c ·) := by simp [pf]
theorem partialFractionNumerator_insert (n : i ∉ s) (l c : ι → R) : pf (insert i s) l c = l i * pf s l c + c i * ∏ j ∈ s, l j := by
  simp only [pf, prod_insert n, sum_insert n, erase_insert n, mul_add, mul_sum]
  rw [sum_congr rfl fun j m => by rw [erase_insert_of_ne (by grind), prod_insert (by grind), mul_left_comm]]; ring
theorem pf_mul (d l c : ι → R) : pf s (fun i => d i * l i) (fun i => d i * c i) = (∏ i ∈ s, d i) * pf s l c := by
  induction s using Finset.induction with
  | empty => simp [pf]
  | insert i s n h => simp only [partialFractionNumerator_insert n, prod_insert n, h, prod_mul_distrib]; ring
theorem partialFractionNumerator_congr {l l' c c' : ι → R} (a : ∀ i ∈ s, l i = l' i) (b : ∀ i ∈ s, c i = c' i) : pf s l c = pf s l' c' := by
  rw [pf, pf, prod_congr rfl a]
  exact congrArg _ (sum_congr rfl fun i m => by rw [b i m, prod_congr rfl fun j k => a j (mem_of_mem_erase k)])

variable {p : ℕ} [Fact p.Prime] in
theorem toZMod_eq_zero {z : ℤ_[p]} : z.toZMod = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact PadicInt.mem_nonunits

theorem hensel {p : ℕ} [Fact p.Prime] {g : ℤ_[p][X]} {a} (r : (g.map PadicInt.toZMod).eval a = 0) (d : (g.map PadicInt.toZMod).derivative.eval a ≠ 0) :
    ∃ z, g.eval z = 0 ∧ z.toZMod = a ∧ ∀ w : ℤ_[p], w.toZMod = a → g.eval w ∣ w - z := by
  obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) a
  have u : ‖g.derivative.eval a‖ = 1 := (PadicInt.norm_le_one _).antisymm (by simpa [toZMod_eq_zero] using d)
  obtain ⟨z, e, l, -⟩ := hensels_lemma (F := g) (a := a) (by simpa [u, toZMod_eq_zero] using r)
  have k : z.toZMod = a.toZMod := by simpa [u, ← toZMod_eq_zero, sub_eq_zero] using l
  refine ⟨z, e, k, fun w m => ?_⟩
  obtain ⟨h, rfl⟩ := dvd_iff_isRoot.2 (show g.eval z = 0 from e)
  have : IsUnit (h.eval w) := by_contra fun n => d (by
    rw [PadicInt.not_isUnit_iff, ← toZMod_eq_zero, ← eval_map_apply, m] at n
    simp [k, n, -eval_map_apply])
  simp [this]

theorem exists_roots {p n : ℕ} [Fact p.Prime] {g : ℤ_[p][X]} {a} {s : Fin n → ZMod p} (u : IsUnit a) (i : Injective s)
    (e : g.map PadicInt.toZMod = C a * ∏ i, (X - C (s i))) : ∃ r : Fin n → ℤ_[p], ∀ i, g.eval (r i) = 0 ∧ (r i).toZMod = s i := by
  have k i : (g.map PadicInt.toZMod).eval (s i) = 0 := by simp [e, eval_prod, prod_eq_zero_iff, sub_eq_zero]
  have d : (g.map PadicInt.toZMod).Separable := e ▸ (separable_prod_X_sub_C_iff.2 i).unit_mul (isUnit_C.2 u)
  choose r x y _ using fun i => hensel (k i) (d.eval₂_derivative_ne_zero (.id _) (k i))
  exact ⟨r, fun i => ⟨x i, y i⟩⟩

variable [Fintype ι] (x y : ι → R) (L : ℕ)

def poly (c : ι → R) : R[X] := pf univ (fun i => C (y i) * X - C (x i)) fun i => C (L ^ 2 * c i)

theorem map_poly (φ : R →+* S) (c) : (poly x y L c).map φ = poly (φ <| x ·) (φ <| y ·) L (φ <| c ·) :=
  (map_partialFractionNumerator (mapRingHom φ) ..).trans (by simp [poly])
theorem eval_poly (c) (z : R) : (poly x y L c).eval z = pf univ (fun i => y i * z - x i) fun i => L ^ 2 * c i :=
  (map_partialFractionNumerator (evalRingHom z) ..).trans (by simp)
theorem poly_add (c e : ι → R) (k : R) : poly x y L (fun i => c i + k * e i) = poly x y L c + C k * (poly x y L e - poly x y L 0) := by
  simp only [poly, pf, add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum, add_assoc, ← sum_add_distrib]
  congr! 2; simp; ring

theorem degree_poly (c) : (poly x y L c).natDegree ≤ Fintype.card ι ∧ (poly x y L c).coeff (Fintype.card ι) = ∏ i, y i := by
  have l i : (C (y i) * X - C (x i)).natDegree ≤ 1 := by compute_degree
  unfold poly Fintype.card
  induction (univ : Finset ι) using Finset.induction with
  | empty => simp [pf]
  | insert i s n h =>
    have k : (C (L ^ 2 * c i) * ∏ j ∈ s, (C (y j) * X - C (x j))).natDegree ≤ #s := by
      grw [natDegree_C_mul_le, natDegree_prod_le, sum_le_sum fun i _ => l i]; simp
    rw [partialFractionNumerator_insert n, card_insert_of_notMem n, add_comm #s, coeff_add, coeff_mul_add_eq_of_natDegree_le (l i) h.1, h.2, coeff_eq_zero_of_natDegree_lt (k.trans_lt (by simp))]
    exact ⟨natDegree_add_le_of_degree_le (natDegree_mul_le_of_le (l i) h.1) (by omega), by simp [n]⟩

structure Apart : Prop where
  pos : 0 < L
  den (i : ι) : y i ∣ L
  det {i j : ι} : j ≠ i → y j * x i - x j * y i ∣ L

namespace Apart
variable {x y L}

omit [DecidableEq ι] [Fintype ι] in
theorem map (h : Apart x y L) (φ : R →+* S) : Apart (φ <| x ·) (φ <| y ·) L :=
  ⟨h.pos, fun i => by simpa using _root_.map_dvd φ (h.den i), fun n => by simpa using _root_.map_dvd φ (h.det n)⟩

theorem injective (h : Apart x y L) (u : IsUnit (L : R)) : Injective (poly x y L) := fun c d e => funext fun i => by
  obtain ⟨z, a⟩ := (isUnit_of_dvd_unit (h.den i) u).dvd (a := x i)
  have := congrArg (Polynomial.eval z) e
  rw [eval_poly, eval_poly, ← insert_erase (mem_univ i)] at this
  simp only [partialFractionNumerator_insert (notMem_erase i _), a, sub_self, zero_mul, zero_add] at this
  exact (u.pow 2).mul_left_cancel (IsUnit.mul_right_cancel (IsUnit.prod_iff.2 fun j n =>
    isUnit_of_dvd_unit (.trans ⟨y i, by rw [a]; ring⟩ (h.det (ne_of_mem_erase n))) u) this)

theorem exists_eq [Finite R] (h : Apart x y L) (u : IsUnit (L : R)) {g : R[X]} (d : g.natDegree ≤ Fintype.card ι ∧ g.coeff (Fintype.card ι) = ∏ i, y i) :
    ∃ c, poly x y L c = g := by
  let φ (f : R[X]) (j : Fin (Fintype.card ι)) := f.coeff j
  have a {g : R[X]} (d : g.natDegree ≤ Fintype.card ι ∧ g.coeff (Fintype.card ι) = ∏ i, y i) {c} (e : φ (poly x y L c) = φ g) : poly x y L c = g := by
    have b := degree_poly x y L c
    refine (ext_iff_natDegree_le b.1 d.1).2 fun j l => ?_
    obtain rfl | l := l.eq_or_lt
    exacts [by rw [b.2, d.2], congrFun e ⟨j, l⟩]
  have := Fintype.ofFinite R
  exact (((Fintype.bijective_iff_injective_and_card fun c => φ (poly x y L c)).2
    ⟨fun c d e => h.injective u (a (degree_poly ..) e), by simp⟩).2 (φ g)).imp fun _ => a d

theorem roots {p : ℕ} [Fact p.Prime] {x y : ι → ℤ_[p]} (h : Apart x y L) (k : p ∣ L) (c) :
    ∃ r : ι → ℚ_[p], Injective r ∧ ∀ i, aeval (r i) (poly x y L c) = 0 ∧ (1 < ‖r i‖ → ‖y i‖ < 1) := by
  have n i : (y i : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.2 (ne_zero_of_dvd_ne_zero (mod_cast h.pos.ne') (h.den i))
  have o := (ZMod.natCast_eq_zero_iff ..).2 k
  have O := (CharP.cast_eq_zero_iff (ZMod p)[X] p L).2 k
  have coe (z : ℤ_[p]) : algebraMap _ ℚ_[p] z = z := rfl
  have a i : ∃ z : ℤ_[p], aeval ((x i + L ^ 2 * z : ℤ_[p]) / y i : ℚ_[p]) (poly x y L c) = 0 := by
    choose! e d using fun j (m : j ∈ univ.erase i) => h.det (ne_of_mem_erase m)
    obtain ⟨z, r, -⟩ := hensel (p := p) (a := -(c i).toZMod) (g := X (R := ℤ_[p]) * pf (univ.erase i) (fun j => 1 + L * C (e j * y j) * X (R := ℤ_[p]))
      (fun j => (L * C (e j * y i * c j) : ℤ_[p][X])) + C (c i) * ∏ j ∈ univ.erase i, (1 + L * C (e j * y j) * X (R := ℤ_[p])))
      (by simp [pf, Polynomial.map_prod, Polynomial.map_sum, O]) (by simp [pf, Polynomial.map_prod, Polynomial.map_sum, O])
    replace r := congrArg (algebraMap _ ℚ_[p]) r
    simp only [← coe_evalRingHom, map_add, map_mul, map_partialFractionNumerator, map_prod, map_natCast, map_one, map_zero] at r
    simp only [coe_evalRingHom, eval_X, eval_C, coe] at r
    refine ⟨z, ?_⟩
    replace d j m := congrArg ((↑) : ℤ_[p] → ℚ_[p]) (d j m)
    have := n i
    push_cast at d ⊢
    have l : ∀ j ∈ univ.erase i, (y j * ((x i + L ^ 2 * z) / y i) - x j : ℚ_[p]) = (y j * x i - x j * y i) / y i * (1 + L * (e j * y j) * z) :=
      fun j m => by rw [d j m]; field_simp; ring
    rw [← eval_map_algebraMap, map_poly, eval_poly]; simp only [coe]
    rw [← insert_erase (mem_univ i), partialFractionNumerator_insert (notMem_erase i _), prod_congr rfl l,
      partialFractionNumerator_congr (c' := fun j => (y j * x i - x j * y i : ℚ_[p]) / y i * (L * (e j * y i * c j))) l fun j m => by rw [d j m]; field_simp,
      pf_mul, prod_mul_distrib, mul_div_cancel₀ _ this]
    linear_combination L ^ 2 * (∏ j ∈ univ.erase i, (y j * x i - x j * y i : ℚ_[p]) / y i) * r
  choose z a using a
  refine ⟨_, fun i j e => by_contra fun d => ?_, fun i => ⟨a i, fun l => ?_⟩⟩
  · obtain ⟨w, d⟩ := h.det (Ne.symm d)
    replace e : (x i + L ^ 2 * z i) * y j = (x j + L ^ 2 * z j) * y i := PadicInt.ext ((div_eq_div_iff (n i) (n j)).1 e)
    have : 1 = L * (w * (z j * y i - z i * y j)) := mul_left_cancel₀ (a := (L : ℤ_[p])) (mod_cast h.pos.ne') (by linear_combination d + w * e)
    simpa [o] using congrArg PadicInt.toZMod this
  · rw [norm_div, one_lt_div (norm_pos_iff.2 (n i))] at l
    exact l.trans_le (PadicInt.norm_le_one _)
end Apart

theorem height_le {n L : ℕ} {x y c : Fin n → ℂ} {R B : ℝ} (o : 1 ≤ R) (p : 0 ≤ B) (h : ∀ i, ‖y i‖ + ‖x i‖ ≤ R) (b : ∀ i, L ^ 2 * ‖c i‖ ≤ Real.exp B) :
    (poly x y L c).logMahlerMeasure ≤ n * (Real.log R + 1) + B := by
  refine Real.circleAverage_mono_on_of_le_circle (intervalIntegrable_mahlerMeasure _) fun z m => ?_
  obtain e | e := (norm_nonneg (eval z (poly x y L c))).eq_or_lt'
  · have := Real.log_nonneg o
    rw [e, Real.log_zero]; positivity
  have a s : ‖∏ i ∈ s, (y i * z - x i)‖ ≤ R ^ n := by
    grw [norm_prod, prod_le_prod₀ (g := fun _ => R) (fun _ _ => norm_nonneg _) fun i _ => (norm_sub_le ..).trans (by simpa [mem_sphere_zero_iff_norm.1 m] using h i),
      prod_const, card_le_univ, Fintype.card_fin]
  have r : 0 < R ^ n := by positivity
  rw [Real.log_le_iff_le_exp e, mul_add_one, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]
  grw [eval_poly, pf, norm_add_le, a, norm_sum_le_of_le (n := fun _ => Real.exp B * R ^ n) _ fun i _ => by grw [norm_mul, a, ← b i]; simp,
    ← Real.add_one_le_exp n]
  simp; nlinarith [Real.one_le_exp p]

theorem irreducible_of_map {K k : Type} [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [Field k] (φ : R →+* k) {f : R[X]}
    (l : φ f.leadingCoeff ≠ 0) (h : Irreducible (f.map φ)) : Irreducible (f.map (algebraMap R K)) := by
  have z : f ≠ 0 := by rintro rfl; simp at l
  have a {k : Type} [Field k] (ψ : R →+* k) (l : ψ f.leadingCoeff ≠ 0) : Irreducible (f.integralNormalization.map ψ) ↔ Irreducible (f.map ψ) := by
    have := invertibleOfNonzero l
    rw [← MulEquiv.irreducible_iff (algEquivCMulXAddC (ψ f.leadingCoeff) 0), algEquivCMulXAddC_apply, C_0, add_zero, aeval_def, eval₂_map]
    exact (congrArg Irreducible (integralNormalization_eval₂_leadingCoeff_mul (h.natDegree_pos.trans_le natDegree_map_le) (C.comp ψ) X)).to_iff.trans
      (irreducible_isUnit_mul ((isUnit_C.2 l.isUnit).pow _))
  have m := monic_integralNormalization z
  exact (a _ (by simpa)).1 (m.irreducible_iff_irreducible_map_fraction_map.1 (m.irreducible_of_irreducible_map φ _ ((a φ l).2 h)))

theorem exists_irreducible {k : Type} [Field k] [Finite k] {φ : R →+* k} (s : Surjective φ) (n : ℕ) [NeZero n] :
    ∃ g : R[X], g.IsMonicOfDegree n ∧ Irreducible (g.map φ) := by
  have := Fact.mk (CharP.prime_ringChar k)
  let b := Field.powerBasisOfFiniteOfSeparable k (FiniteField.Extension k (ringChar k) n)
  obtain ⟨g, e, d, m⟩ := lifts_and_natDegree_eq_and_monic (f := φ) (map_surjective _ s _) (minpoly.monic b.isIntegral_gen)
  exact ⟨g, ⟨by rw [d, b.natDegree_minpoly, ← b.finrank, FiniteField.finrank_extension], m⟩, e ▸ minpoly.irreducible b.isIntegral_gen⟩

end RankTwoForms.Lattices.Small
