import Gln.GaussianModel.RankTwo.Lattices.SmallPrimeSplitting.SmallHeightFractions

noncomputable section
namespace RankTwoForms.Lattices.Small
open Polynomial Finset Function

theorem exists_model {P n : ℕ} [NeZero n] (z : 0 < P) : ∃ (Q : ℕ) (I : Ideal FldInt) (g : ℕ → FldInt[X]), 0 < Q ∧ Q ≤ 2 ^ (7 * P) ∧ P.lcmUpto.Coprime Q ∧
    I.IsMaximal ∧ ↑Q ∈ I ∧ (∀ t, (g t).natDegree ≤ n ∧ (g t).coeff n = 1 ∧ Irreducible ((g t).map (Ideal.Quotient.mk I))) ∧
    ∀ p : SplitPrime, P < p.1 → p.1 ≤ 2 * P → (∃ m, p.1.Coprime m ∧ Q = p.1 * m) ∧ ∀ t, (g t).map p.residue = ∏ i : Fin n, (X - C (i + t : ZMod p.1)) := by
  obtain ⟨q, p, a, b⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * P) (by omega)
  obtain ⟨I, max, l⟩ := exists_max_ideal_of_mem_nonunits (a := (q : FldInt)) fun u => by simpa [p.ne_one, fldDeg_pos.ne'] using u.map intNorm
  let := Ideal.Quotient.field I
  have := I.finiteQuotientOfFreeOfNeBot (by rintro rfl; simp [p.ne_zero] at l)
  obtain ⟨g, m, i⟩ := exists_irreducible (k := _ ⧸ I) Ideal.Quotient.mk_surjective n
  have k (t : ℕ) : (∏ i : Fin n, (X - C (i + t : FldInt))).IsMonicOfDegree n := ⟨by rw [natDegree_finsetProd_X_sub_C_eq_card]; simp, monic_prod_X_sub_C ..⟩
  have c {p : ℕ} (h : p.Prime) (l : P < p) := ((h.coprime_factorial_of_lt l).of_dvd_right P.lcmUpto_dvd_factorial).symm
  set Q := ∏ p ∈ Ioc P (2 * P) with p.Prime, p
  obtain ⟨u, v, e⟩ := Nat.Coprime.cast (R := FldInt) (a := q) (b := Q) (.prod_right fun r m => (Nat.coprime_primes p (mem_filter.1 m).2).2 (by grind))
  refine ⟨Q * q, I, fun t => C (u * q) * ∏ i : Fin n, (X - C (i + t : FldInt)) + C (v * Q) * g, Nat.mul_pos (prod_pos (by grind)) p.pos, ?_,
    .mul_right (.prod_right fun r m => c (mem_filter.1 m).2 (by grind)) (c p (by omega)), max, by simpa using I.mul_mem_left Q l, fun t =>
    ⟨natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans (k t).1.le) ((natDegree_C_mul_le ..).trans m.1.le), ?_, ?_⟩, fun r x y => ?_⟩
  · grw [show Q ≤ primorial (2 * P) from prod_le_prod_of_subset_of_one_le (by grind) fun _ m _ => (mem_filter.1 m).2.pos, primorial_le_four_pow,
      show q ≤ 2 ^ P * (2 ^ P * 2 ^ P) by have := P.lt_two_pow_self; grw [b]; gcongr <;> omega, show 4 = 2 ^ 2 from rfl]
    simp only [← pow_mul, ← pow_add]; gcongr <;> omega
  · simp only [coeff_add, coeff_C_mul, ((isMonicOfDegree_iff ..).1 (k t)).2, ((isMonicOfDegree_iff ..).1 m).2, mul_one, e]
  · rw [eq_sub_of_add_eq' e]; simpa [-map_natCast, Ideal.Quotient.eq_zero_iff_mem.2 l] using i
  · have d : _ = Q := mul_prod_erase (a := r.1) _ (fun p => p) (by simp [r.2, x, y])
    refine ⟨⟨(∏ x ∈ {p ∈ Ioc P (2 * P) | p.Prime}.erase r.1, x) * q,
      .mul_right ?_ ((Nat.coprime_primes r.2 p).2 (by omega)), by rw [← d, mul_assoc]⟩, fun t => ?_⟩
    · exact .prod_right fun s m => (Nat.coprime_primes r.2 (mem_filter.1 (mem_of_mem_erase m)).2).2 (ne_of_mem_erase m).symm
    · rw [eq_sub_of_add_eq e]; simp [(CharP.cast_eq_zero_iff (ZMod r.1)[X] r.1 Q).2 ⟨_, d.symm⟩, Polynomial.map_prod]

theorem Apart.exists_congr {n L Q : ℕ} {x y : Fin n → FldInt} (h : Apart x y L) (p : 0 < Q) (k : L.Coprime Q) {g : FldInt[X]}
    (d : g.natDegree ≤ n) (e : g.coeff n = ∏ i, y i) : ∃ c w, poly x y L c = g + C (Q : FldInt) * w ∧ ∀ i, ‖toAdele (c i)‖ ≤ Adele.cellSize * Q := by
  have := Finite.of_surjective _ (Adele.digit_bijective p).2
  obtain ⟨c, a⟩ := (h.map (Ideal.Quotient.mk (.span {(Q : FldInt)}))).exists_eq (g := g.map (Ideal.Quotient.mk _)) (by
    have := (k.cast (R := FldInt)).map (Ideal.Quotient.mk (.span {(Q : FldInt)}))
    rwa [Ideal.Quotient.mk_singleton_self, isCoprime_zero_right, map_natCast] at this) (by simpa [e] using natDegree_map_le.trans d)
  choose b u v using fun i => exists_residue p (c i)
  rw [← funext u, ← map_poly] at a
  obtain ⟨w, e⟩ := (C_dvd_iff_dvd_coeff (Q : FldInt) (poly x y L b - g)).2 fun i => by
    rw [← Ideal.mem_span_singleton, coeff_sub, ← Ideal.Quotient.eq, ← coeff_map, a, coeff_map]
  exact ⟨b, w, eq_add_of_sub_eq' e, v⟩

theorem exists_uniform {p n m : ℕ} [Fact p.Prime] (l : n ≤ p) (k : p.Coprime m) (S : ℕ) {F : ℕ → ℤ_[p][X]} {h : ℤ_[p][X]} {a} (u : IsUnit a)
    (e : ∀ t, (F t).map PadicInt.toZMod = C a * ∏ i : Fin n, (X - C (i + t : ZMod p))) (o : h.map PadicInt.toZMod = 1) :
    ∃ r : Fin (p * m) × Fin S → Fin n → ℤ_[p], (∀ k, Injective (r k)) ∧ (∀ k i, (F k.1 + C ((p * m * k.2 : ℕ) : ℤ_[p]) * h).eval (r k i) = 0) ∧
      ∀ J ρ, #{z : _ × Fin n | (r z.1 z.2).toZModPow (J + 1) = ρ} * p ^ (J + 1) ≤ p * m * (S + p ^ J) * n := by
  have P : p.Prime := Fact.out
  choose r x y using fun k : Fin (p * m) × Fin S => exists_roots (g := F k.1 + C ((p * m * k.2 : ℕ) : ℤ_[p]) * h) (s := fun i : Fin n => i + k.1) u
    (fun i j e => by simpa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((Fin.is_lt _).trans_le l), Fin.ext_iff] using e) (by simp [e])
  refine ⟨r, fun k i j e => ?_, x, fun J ρ => ?_⟩
  · simpa [y, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((Fin.is_lt _).trans_le l), Fin.ext_iff] using congrArg PadicInt.toZMod e
  refine (Nat.mul_le_mul_right _ (card_le_card_of_injOn (t := range m ×ˢ Iic (S / p ^ J) ×ˢ univ) (fun z => (z.1.1.1 / p, z.1.2.1 / p ^ J, z.2))
    (fun z _ => by simpa using ⟨Nat.div_lt_of_lt_mul z.1.1.2, Nat.div_le_div_right z.1.2.2.le⟩) ?_)).trans ?_
  swap
  · refine le_trans ?_ (show p * m * (S / p ^ J * p ^ J + p ^ J) * n ≤ _ by grw [Nat.div_mul_le_self])
    simp only [card_product, card_range, Nat.card_Iic, card_univ, Fintype.card_fin]; exact le_of_eq (by ring)
  rintro ⟨⟨t, s⟩, i⟩ a ⟨⟨t', s'⟩, j⟩ b c
  simp only [Prod.mk.injEq] at c
  obtain ⟨c, d, rfl⟩ := c
  have q : (r (t, s) i).toZModPow (J + 1) = (r (t', s') i).toZModPow (J + 1) := (mem_filter.1 a).2.trans (mem_filter.1 b).2.symm
  obtain ⟨w, v⟩ := Ideal.mem_span_singleton.1 (PadicInt.ker_toZModPow (p := p) _ ▸ (RingHom.sub_mem_ker_iff _).2 q)
  obtain rfl : t = t' := Fin.ext (Nat.ext_div_modEq c (by simpa [y, sub_eq_zero, ZMod.natCast_eq_natCast_iff] using congrArg PadicInt.toZMod v))
  have u : IsUnit (h.eval (r (t, s') i)) := by_contra fun n => by rw [PadicInt.not_isUnit_iff, ← toZMod_eq_zero, ← eval_map_apply, o] at n; simp at n
  have z := congrArg (PadicInt.toZModPow (J + 1)) ((x (t, s) i).trans (x (t, s') i).symm)
  replace u := u.map (PadicInt.toZModPow (J + 1))
  simp only [eval_add, eval_C_mul, map_add, map_mul, ← eval_map_apply, q, add_right_inj] at z u
  replace z := u.mul_right_cancel z
  rw [map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff, pow_succ', mul_assoc, mul_assoc] at z
  rw [Fin.ext (Nat.ext_div_modEq d ((z.mul_left_cancel' P.ne_zero).cancel_left_of_coprime (k.pow_left J)))]

end RankTwoForms.Lattices.Small
