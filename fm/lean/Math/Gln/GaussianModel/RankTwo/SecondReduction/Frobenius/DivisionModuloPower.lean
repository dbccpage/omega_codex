import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.NearlyIntegral

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open Polynomial Finset
open scoped Kronecker

variable {d q δ u S i' l' l v c c' θ r s : ℕ} {g : Fld[X]}

theorem mulMod_X_pow (y x : Fin d) (l : g.natDegree + x < r) : mulMod d (X ^ r) g y x = (g * X ^ x.1).coeff y := by
  rw [mulMod, Matrix.of_apply, (modByMonic_eq_self_iff (monic_X_pow r)).2 (degree_lt_degree (natDegree_mul_le.trans_lt (by simpa)))]

theorem cut_mulMod (h : g.natDegree + s ≤ c) (l : c ≤ r) : cut d c * mulMod d (X ^ r) g * cut d s = mulMod d (X ^ r) g * cut d s :=
  (mul_assoc ..).trans <| cut_mul fun y x a => by
    simpa [cut] using fun b : x < s => (mulMod_X_pow (g := g) (r := r) y x (by omega)).trans (coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by simp; omega)))

theorem mulMod_mulMod (f) (h : g.natDegree + s ≤ r) (l : r ≤ d) : mulMod d f 1 * mulMod d (X ^ r) g * cut d s = mulMod d f g * cut d s := by
  rw [mulMod_eq (f := X ^ r), mulMod_mul_ofCols fun _ _ => degree_mod_lt (monic_X_pow r) (by simpa) _]
  ext y x; simp only [cut, Matrix.mul_diagonal]
  split; swap; · simp
  rw [ofCols, Matrix.of_apply, (modByMonic_eq_self_iff (monic_X_pow r)).2 (degree_lt_degree (natDegree_mul_le.trans_lt (by simp; omega))), one_mul]; rfl

def backCoef (q δ u S i' l' D : ℕ) (i : ℤ) : ℤ := (if D / (q * δ) < S ∧ i' ≤ D / (q * δ) * δ then 1 else 0) *
  lag u (D / (q * δ) * δ - i') ((D / (q * δ) * δ : ℕ) - i) * shiftedLagrangePoly (q * (D / (q * δ) * δ - i')) (q * δ) l' (D - q * i)

def backLine (d q δ u S i' i : ℕ) : Matrix (Fin d) (Fin d) Fld := .of fun l' l => backCoef q δ u S i' l' (l + q * i) i

theorem backLine_eq (p : 0 < q * δ) (i : ℕ) : backLine d q δ u S i' i = ∑ σ ∈ range S, (if i' ≤ σ * δ then lag u (σ * δ - i') ((σ * δ : ℕ) - i) else 0 : Fld) •
    (proj d d (q * (σ * δ - i')) (q * δ) * (cut d (q * ((σ + 1) * δ - i)) - cut d (q * (σ * δ - i)))) := by
  ext l' l
  have a (σ) : l < q * (σ * δ - i) ↔ (l + q * i) / (q * δ) < σ := by rw [Nat.div_lt_iff_lt_mul p, Nat.mul_sub, mul_left_comm]; omega
  have b (x σ : ℕ) : ((if x < σ + 1 then 1 else 0) - if x < σ then 1 else 0 : Fld) = if x = σ then 1 else 0 := by grind
  simp only [Matrix.sum_apply, Matrix.smul_apply, cut, Matrix.diagonal_sub, Matrix.mul_diagonal, a, b]
  simp only [mul_ite, mul_zero, smul_ite_zero, sum_ite_eq, backLine, backCoef, Matrix.of_apply]
  generalize (l + q * i) / (q * δ) = σ
  simp [proj, ite_and]

theorem backCoef_self (a : q * δ ≤ l) (b : l < q * u) (h : l + q * v < q * δ * S) : backCoef q δ u S i' l' (l + q * v) v = if i' = v ∧ l' = l then 1 else 0 := by
  have x := Nat.div_mul_le_self (l + q * v) (q * δ)
  have y := Nat.lt_div_mul_add (a := l + q * v) (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h))
  rw [mul_left_comm] at x y
  simp only [backCoef, Nat.div_lt_of_lt_mul h]
  generalize (l + q * v) / (q * δ) * δ = s at x y
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_of_mul_lt_mul_left (show q * v < q * s by omega)).le
  rw [mul_add] at x y
  rw [Nat.cast_add, add_sub_cancel_left, lagrangeBasis_natCast (Nat.lt_of_mul_lt_mul_left (show q * w < q * u by omega))]
  obtain rfl | n := eq_or_ne i' v
  · simp [shiftedLagrangePoly_of_mem (v := q * w) (c := q * δ) (x := l) (by omega) (by omega)]
  · simp [n]; omega

namespace Band
variable (B : Band)

theorem rem_eqn (i v j' j s' s) : rem B.n (B.eqn q) i v j' j s' s = (rem B.n (B.tail q) i v j' j s' s).map (Int.castRingHom Fld) :=
  congrArg (· j' j s' s) (map_rem B.n (B.tail q) i (mapRingHom (Int.castRingHom Fld)).mapMatrix.mapMatrix v).symm

theorem dvd_rem {ψ φ} (p : q.Prime) (h : IsDeg c ψ) (h' : IsDeg (q * c') φ) (le : θ + c + c' + 4 * B.e ≤ B.L) (v : ℕ) (j' j s' s) :
    C ((q : ℤ) ^ θ) ∣ monomial (q * v) (ψ v * φ (q * v)) * (1 : Matrix (Fin B.e) (Fin B.e) (B.Coef q ℤ[X])) j' j s' s -
      ∑ i ∈ range B.n, monomial (q * i) (ψ i * φ (q * i)) * rem B.n (B.tail q) i v j' j s' s := by
  let T (i : ℕ) := monomial (q * i) (ψ i * φ (q * i))
  have base (k : ℕ) : ∃ G, T (k + B.n) • 1 - ∑ I ∈ range B.n, T (k + I) • B.tail q I = C ((q : ℤ) ^ θ) • G := by
    choose G e using fun j' j s' s => (B.dvd_tail p (h.comp (k + ·)) (h'.comp (q * k + ·)) le j' j s' s).mul_left (X ^ (q * k))
    refine ⟨.of fun j' j => .of (G j' j), Matrix.ext fun j' j => Matrix.ext fun s' s => .trans ?_ (e j' j s' s)⟩
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, T, mul_sub, mul_sum, ← mul_assoc, X_pow_mul_monomial, Nat.cast_add, mul_add, add_comm]
  suffices ∃ G, T v • 1 - ∑ i ∈ range B.n, T i • rem B.n (B.tail q) i v = C ((q : ℤ) ^ θ) • G from this.elim fun G e =>
    ⟨G j' j s' s, by simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using congrArg (· j' j s' s) e⟩
  refine division_induction B.n (fun k l => ⟨0, by simp [rem_of_lt, l]⟩) (fun k ih => ?_) v
  choose! G e using ih
  obtain ⟨G', e'⟩ := base k
  refine ⟨G' + ∑ I ∈ range B.n, G I * B.tail q I, ?_⟩
  rw [smul_add, ← e', smul_sum, sum_congr rfl (f := fun I => C ((q : ℤ) ^ θ) • _) fun I m => by rw [← smul_mul_assoc, ← e I m]]
  simp only [sub_mul, sum_mul, smul_mul_assoc, one_mul, sum_sub_distrib, rem_add, smul_sum, sub_add_sub_cancel]; rw [sum_comm]

variable [prime : Above q] (le : θ + u + 5 * B.e ≤ B.L) (big : u + v ≤ B.e * S) (fit : r ≤ d)
  (deg : ∀ i j' j s' s, (rem B.n (B.eqn q) i v j' j s' s).natDegree + q * u ≤ r)
include le big fit deg

theorem back_entry (j' j s' s) (l' l : Fin d) (a : q * B.e ≤ l) (b : l < q * u) :
    ((q : Fld) ^ θ)⁻¹ * ((if i' = v ∧ j' = j ∧ s' = s ∧ l' = l then 1 else 0) -
      ∑ i ∈ range B.n, (backLine d q B.e u S i' i * mulMod d (X ^ r) (rem B.n (B.eqn q) i v j' j s' s)) l' l) ∈ integralSubring₃ q := by
  let E (i : ℕ) (g : ℤ[X]) := ∑ D ∈ range (q * (B.n + v) + d), (monomial (q * i) (backCoef q B.e u S i' l' D i) * g * X ^ l.1).coeff D
  have shift {i g} (h : i ≤ B.n + v) (k : natDegree g + l < d) : E i g = ∑ x : Fin d, backCoef q B.e u S i' l' (x + q * i) i * (g * X ^ l.1).coeff x := by
    obtain ⟨w, e⟩ := Nat.exists_eq_add_of_le h
    simp only [E, e, mul_add, add_right_comm _ _ d, sum_range_add, ← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    rw [sum_eq_zero (s := range (q * i)) (by simp +contextual [← not_lt]), sum_eq_zero (s := range (q * w)) fun x _ => by
      rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by simp; omega))]; simp, sum_range]
    simp [add_comm]
  obtain ⟨z, e⟩ : (q : ℤ) ^ θ ∣ E v ((1 : Matrix (Fin B.e) (Fin B.e) (B.Coef q ℤ[X])) j' j s' s) - ∑ i ∈ range B.n, E i (rem B.n (B.tail q) i v j' j s' s) := by
    rw [sum_comm, ← sum_sub_distrib]; simp only [← finsetSum_coeff, ← coeff_sub, ← sum_mul, ← sub_mul]
    exact dvd_sum fun D _ => (C_dvd_iff_dvd_coeff ..).1 ((B.dvd_rem prime.1 (((isDeg_lagrangeBasis u (D / (q * B.e) * B.e - i')).comp ((D / (q * B.e) * B.e : ℕ) - ·)).const_mul _)
      ((isDeg_shiftedLagrangePoly (q * (D / (q * B.e) * B.e - i')) (q * B.e) l').comp (D - ·)) (by omega) v j' j s' s).mul_right _) D
  simp only [rem_eqn, natDegree_map_eq_of_injective (Int.castRingHom Fld).injective_int] at deg
  have := deg 0 j j s s
  rw [show _ - _ = ((_ : ℤ) : Fld) from .trans ?_ (congrArg Int.cast e)]; · simp [prime.1.ne_zero]
  push_cast; congr 1
  · have one : E v 1 = if i' = v ∧ l' = l then 1 else 0 := by
      rw [shift le_add_self (by simp)]
      simp [coeff_X_pow, Fin.val_inj, backCoef_self a b (v := v) (S := S) (by grw [mul_assoc, ← big, mul_add]; omega)]
    have z : E v 0 = 0 := by simp [E]
    obtain rfl | x := eq_or_ne j' j; swap; · rw [Matrix.one_apply_ne x]; simp [x, z]
    obtain rfl | y := eq_or_ne s' s; exacts [by simp [one], by simp [y, Matrix.one_apply_ne y, z]]
  · refine sum_congr rfl fun i m => ?_
    have := deg i j' j s' s
    rw [shift (by have := mem_range.1 m; omega) (by omega), Matrix.mul_apply, Int.cast_sum, rem_eqn]
    refine sum_congr rfl fun x _ => ?_
    rw [mulMod_X_pow _ _ (by grw [natDegree_map_le]; omega)]; simp [backLine, coeff_mul_X_pow']

theorem back_hom {R : Room (q * B.e) d} (hb : R.b = 0) (hf : R.f = X ^ r) (j' j) : Integral q <| ((q : Fld) ^ θ)⁻¹ •
    (((if i' = v ∧ j' = j then 1 else 0 : Fld) • R.hom 1 - ∑ i ∈ range B.n, 1 ⊗ₖ backLine d q B.e u S i' i * R.hom (rem B.n (B.eqn q) i v j' j)) *
      (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ (cut d (q * u) * (1 - cut d (q * B.e)))) := by
  let P := cut d (q * u) * (1 - cut d (q * B.e))
  let sp : _ →ₗ[Fld] _ := ⟨⟨spread (c := q * B.e) (d := d) R.k, by simp [spread, Matrix.mul_add, Matrix.add_mul, sum_add_distrib]⟩, by simp [spread, smul_sum]⟩
  have e (S a) : 1 ⊗ₖ S * R.hom a * (1 : Matrix (Fin d) (Fin d) Fld) ⊗ₖ P = sp (blow (S * R.line · * P) a) := by rw [R.hom_apply, mul_spread_mul, mul_blow_mul]; rfl
  rw [← one_mul (R.hom 1), ← Matrix.one_kronecker_one, sub_mul, sum_mul, smul_mul_assoc, e, sum_congr rfl fun _ _ => e .., ← map_sum, ← map_smul, ← map_sub, ← map_smul]
  refine Integral.spread (k := R.k) ?_
  rintro ⟨s', l'⟩ ⟨s, l⟩
  have : P = .diagonal fun l : Fin d => if q * B.e ≤ l ∧ l < q * u then 1 else 0 := by
    simp only [P, cut, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal]; congr 1; grind
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, blow_apply, this, Matrix.mul_diagonal]
  by_cases h : q * B.e ≤ l ∧ l < q * u; swap; · simp [h]
  simp only [h, and_self, ↓reduceIte, mul_one, one_mul, Room.line, hb, hf, neg_zero, taylor_zero, smul_eq_mul]
  convert B.back_entry (i' := i') le big fit deg j' j s' s l' l h.1 h.2 using 3
  have := deg 0 j j s s
  obtain rfl | n := eq_or_ne s' s; swap; · simp [n]
  rw [mulMod_X_pow _ _ (by simp; omega)]; simp [coeff_X_pow, Fin.val_inj]; grind

end Band
end RankTwoForms.Integers.Frobenius
