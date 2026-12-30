import Gln.GaussianModel.Foundations.Ideles.BoxRadius
import Gln.GaussianModel.RankTwo.Lattices.PrimeSums
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.Chebyshev

namespace SteinbergRankThree.Coordinates.Many.Thick
open Filter GaussianFoundations GaussianFoundations.Ideles NumberField Module Real

variable (F : Type) [Field F] [NumberField F]

theorem exists_intBasis : ∃ (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (C : ℕ), ∀ (B : ℕ) (x : 𝓞 F), house (x : F) ≤ B → ∀ i, |ω.repr x i| ≤ (C * B : ℕ) := by
  classical
  obtain ⟨c, h⟩ : ∃ c : ℝ, ∀ (x : 𝓞 F) i, ‖(((integralBasis F).reindex (equivReindex F).symm).repr x i : ℂ)‖ ≤ c * house (x : F) :=
    ⟨_, house.basis_repr_norm_le_const_mul_house F⟩
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin (finrank ℚ F) := Fintype.equivFinOfCardEq (by rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank])
  refine ⟨(RingOfIntegers.basis F).reindex e, ⌈c⌉₊, fun B x l i => ?_⟩
  have k := (h x ((equivReindex F).symm (e.symm i))).trans (mul_le_mul (Nat.le_ceil c) l (house_nonneg _) (by positivity))
  rw [Basis.repr_reindex_apply, Equiv.symm_symm] at k
  rw [Basis.repr_reindex_apply]; rify; simpa using k

theorem exists_small : ∃ C > (0 : ℝ), ∀ B : ℕ, 0 < B → ∃ s : Finset (𝓞 F), s.card ≤ C * B ^ finrank ℚ F ∧ ∀ x : 𝓞 F, house (x : F) ≤ B → x ∈ s := by
  obtain ⟨ω, C, h⟩ := exists_intBasis F
  refine ⟨(2 * C + 1) ^ finrank ℚ F, by positivity, fun B p =>
    ⟨(Fintype.piFinset fun _ => Finset.Icc (-(C * B : ℕ) : ℤ) (C * B : ℕ)).map ω.equivFun.symm.toEmbedding, ?_, fun x l => ?_⟩⟩
  · rw [Finset.card_map, Fintype.card_piFinset_const, ← mul_pow]; norm_cast; gcongr
    rw [Int.card_Icc, add_mul, mul_assoc]; omega
  · exact Finset.mem_map_equiv.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (h B x l i)))

theorem exists_intBox : ∃ C : ℕ, ∀ B : ℕ, ∃ P : Finset (𝓞 F), P.card = B ^ finrank ℚ F ∧ ∀ p ∈ P, house (p : F) ≤ C * B := by
  obtain ⟨ω, -⟩ := exists_intBasis F
  refine ⟨⌈∑ i, house (ω i : F)⌉₊, fun B => ⟨Finset.univ.map ⟨fun k : Fin _ → Fin B => ω.equivFun.symm fun i => k i,
    ω.equivFun.symm.injective.comp (Nat.cast_injective.comp Fin.val_injective).comp_left⟩, by simp, Finset.forall_mem_map.2 fun k _ => ?_⟩⟩
  have e : (ω.equivFun.symm fun i => k i : F) = ∑ i, (k i : F) * ω i := by simp
  grw [Function.Embedding.coeFn_mk, e, house_sum_le_sum_house, ← Nat.le_ceil, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [house_nat_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (mod_cast (k i).2.le) (house_nonneg _)

variable {F} in
private theorem house_sub (x y : F) : house (x - y) ≤ house x + house y := by simpa only [house, map_sub] using norm_sub_le ..

variable {F} in
theorem exists_cofactor {x : 𝓞 F} (n : x ≠ 0) {B : ℝ} (l : house (x : F) ≤ B) : (Ideal.span {x}).absNorm ≤ B ^ finrank ℚ F ∧
    ∃ u : 𝓞 F, (Ideal.span {x}).absNorm = x * u ∧ house (u : F) ≤ B ^ (finrank ℚ F - 1) := by
  have p := house_nonneg (x : F)
  have q := p.trans l
  have k (φ : F →+* ℂ) : (Ideal.span {x}).absNorm ≤ ‖φ x‖ * B ^ (finrank ℚ F - 1) := by
    grw [← l, ← norm_norm_le_norm_mul_house_pow, ← Algebra.coe_norm_int]; simp [Int.norm_eq_abs]
  obtain ⟨u, e⟩ := Ideal.mem_span_singleton.1 (Ideal.span {x}).absNorm_mem
  refine ⟨?_, u, e, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => le_of_mul_le_mul_left (.trans ?_ (k φ)) (by simpa)⟩
  · grw [k (Classical.arbitrary _), norm_embedding_le_house, l, mul_pow_sub_one finrank_pos.ne']
  · have := congrArg (fun y : 𝓞 F => ‖φ y‖) e
    simp only [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at this; exact this.ge

theorem exists_poles : ∃ C > (0 : ℝ), ∀ B : ℕ, 0 < B → ∃ (P : Finset (𝓞 F)) (ρ : 𝓞 F), P.card = B ^ finrank ℚ F ∧ ρ ≠ 0 ∧
    (∀ v : Place F, pnorm v ≤ B ^ finrank ℚ F → ρ ∈ v.asIdeal) ∧
    ∀ x : 𝓞 F, house (x : F) ≤ B → ∀ p ∈ P, ∃ u : 𝓞 F, (x - p) * u = ρ ∧ house (u : F) ≤ exp (C * B ^ finrank ℚ F) := by
  obtain ⟨C, h⟩ := exists_intBox F
  refine ⟨(log 4 + 5) * (2 * C + 3) ^ finrank ℚ F, by positivity, fun B pos => ?_⟩
  obtain ⟨P, c, s⟩ := h B
  have one : (1 : ℝ) ≤ B := mod_cast pos
  let A := (2 * C + 3) * B
  have le : B ≤ A := Nat.le_mul_of_pos_left _ (by omega)
  have dvd {n} (a : n ≠ 0) (b : n ≤ A ^ finrank ℚ F) : n ∣ (A ^ finrank ℚ F).lcmUpto := Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨by omega, b⟩)
  refine ⟨P.map (addRightEmbedding ((C + 2) * B : ℕ)), (A ^ finrank ℚ F).lcmUpto, by simpa, mod_cast Nat.lcmUpto_ne_zero _, fun v l =>
    Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (dvd (one_lt_pnorm v).ne_bot (by grw [l, le]))) v.asIdeal.absNorm_mem, fun x l => Finset.forall_mem_map.2 fun p m => ?_⟩
  have nat (n : ℕ) : house ((n : 𝓞 F) : F) = n := by simpa using house_intCast (K := F) n
  have d : house ((x - p : 𝓞 F) : F) ≤ B + C * B := (house_sub ..).trans (add_le_add l (s p m))
  rw [addRightEmbedding_apply, ← sub_sub]
  have n : x - p - ((C + 2) * B : ℕ) ≠ 0 := sub_ne_zero.2 fun e => by rw [e, nat] at d; push_cast at d; linarith
  obtain ⟨a, u, e, b⟩ := exists_cofactor n (B := A) ((house_sub ((x - p : 𝓞 F) : F) _).trans ((add_le_add d (nat _).le).trans (by simp [A]; linarith)))
  obtain ⟨k, f⟩ := dvd (by rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]) (mod_cast a : (Ideal.span {x - p - ((C + 2) * B : ℕ)}).absNorm ≤ _)
  refine ⟨k * u, by rw [f, Nat.cast_mul _ k, e]; ring, ?_⟩
  have k₁ : (k : ℝ) ≤ exp ((log 4 + 4) * (A ^ finrank ℚ F : ℕ)) := by
    grw [← Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _), Chebyshev.psi_eq_log_lcmUpto, exp_log (mod_cast Nat.lcmUpto_pos _)]
    exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos _) (Dvd.intro_left _ f.symm)
  have k₂ : house (u : F) ≤ exp (A ^ finrank ℚ F) :=
    b.trans ((pow_le_pow_right₀ (by grw [one, le]) (Nat.sub_le ..)).trans (by linarith [add_one_le_exp (A ^ finrank ℚ F)]))
  refine ((house_nat_mul (u : F) k).trans_le (mul_le_mul k₁ k₂ (house_nonneg _) (exp_nonneg _))).trans_eq ?_
  rw [← exp_add]; simp [A, mul_pow]; ring

theorem exists_progression (n : ℕ) : ∃ R : ℕ, ∀ (B : ℕ) (v : Place F), B ^ finrank ℚ F ≤ n * pnorm v → ∃ u : Fin (finrank ℚ F) → F,
    ∀ x ∈ v.asIdeal, house (x : F) ≤ 2 * B → ∃ k : Fin (finrank ℚ F) → ℤ, (∀ i, |k i| ≤ R) ∧ (x : F) = ∑ i, k i • u i := by
  obtain ⟨ω, C, h⟩ := exists_intBasis F
  refine ⟨C * (2 ^ finrank ℚ F * n), fun B v l => ?_⟩
  by_cases! z : ∀ x ∈ v.asIdeal, house (x : F) ≤ 2 * B → x = 0
  · exact ⟨0, fun x a b => ⟨0, fun _ => Int.natCast_nonneg _, by simp [z x a b]⟩⟩
  obtain ⟨δ, m, s, ne⟩ := z
  obtain ⟨-, u, e, b⟩ := exists_cofactor ne s
  obtain ⟨I, f⟩ := Ideal.dvd_span_singleton.2 m
  have k : I.absNorm ≠ 0 := fun o => ne (by simpa [Ideal.absNorm_eq_zero_iff.1 o] using f)
  refine ⟨fun i => δ / I.absNorm * ω i, fun x a t => ?_⟩
  obtain ⟨y, g⟩ := Ideal.mem_span_singleton.1 (f ▸ Ideal.mul_mem_mul a I.absNorm_mem)
  rw [f, map_mul, Nat.cast_mul] at e
  have q : pnorm v * y = x * u := mul_left_cancel₀ ne (by linear_combination x * e - pnorm v * g)
  refine ⟨ω.repr y, h _ y (le_of_mul_le_mul_left (a := (pnorm v : ℝ)) ?_ (mod_cast (one_lt_pnorm v).pos)), ?_⟩
  · rw [← house_nat_mul, show (pnorm v * y : F) = x * u from congrArg (algebraMap _ F) q]
    grw [house_mul_le, mul_le_mul t b (house_nonneg _) (by positivity), mul_pow_sub_one finrank_pos.ne', mul_pow]
    norm_cast; grw [l]; linarith
  · have : (x : F) = δ / I.absNorm * y := by rw [div_mul_eq_mul_div, eq_div_iff (mod_cast k)]; exact congrArg (algebraMap _ F) g
    rw [this]; nth_rw 1 [← ω.sum_repr y]; simp only [map_sum, map_zsmul, Finset.mul_sum, mul_smul_comm]

theorem exists_primes (M : ℝ) : ∃ n : ℕ, ∀ᶠ h : ℕ in atTop, ∃ Q : Finset (Place F), (∀ v ∈ Q, pnorm v ≤ h ∧ h ≤ n * pnorm v) ∧
    M ≤ ∑ v ∈ Q, log (pnorm v) / pnorm v := by
  classical
  let S (x : ℝ) := (finite_pnorm_le F x).toFinset
  have mem (x v) : v ∈ S x ↔ pnorm v ≤ x := Set.Finite.mem_toFinset _
  obtain ⟨C, -, k⟩ := RankTwoForms.Lattices.PrimeSums.mertens (v := id) Function.injective_id (by simp) mem
  obtain ⟨n, a, b⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually ((eventually_ge_atTop 1).and (tendsto_log_atTop.eventually_ge_atTop (M + 2 * C)))).exists
  refine ⟨n, (eventually_ge_atTop n).mono fun h l => ⟨S h \ S (h / n), fun v m => ?_, ?_⟩⟩
  · rw [Finset.mem_sdiff, mem, mem, not_le, div_lt_iff₀' (by positivity)] at m; exact_mod_cast m.imp_right le_of_lt
  rify at l
  rw [Finset.sum_sdiff_eq_sub fun v m => (mem ..).2 (((mem ..).1 m).trans (div_le_self (by positivity) a))]
  have u := abs_le.1 (k h (a.trans l))
  have w := abs_le.1 (k (h / n) ((one_le_div (by positivity)).2 l))
  rw [log_div (by linarith) (by positivity)] at w; simp only [id] at u w; linarith [u.1, w.2]

end SteinbergRankThree.Coordinates.Many.Thick
