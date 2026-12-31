import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.FrobeniusTypes.Trace
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.FrobeniusTypes.Roots

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Types
open Polynomial Module
open Speed (biTrace IsRat)

variable {R O K : Type} [CommRing R] [Ring O] [Algebra R O] [Field K] [Algebra R K]
  {P : ℤ[X]} {F F' x y : O} {φ ψ : Qbar → Qbar} {q : ℕ}

def Val (P : ℤ[X]) (F x : O) (φ : Qbar → Qbar) : Prop :=
  ∃ (n : ℤ) (f : ℤ[X]), n ≠ 0 ∧ aeval F f = n • x ∧ ∀ a, aeval a P = 0 → aeval a f = n * φ a

theorem Val.self : Val P F F fun a => a := ⟨1, X, by simp⟩

theorem Val.add : Val P F x φ → Val P F y ψ → Val P F (x + y) fun a => φ a + ψ a
  | ⟨m, f, hm, e, u⟩, ⟨n, g, hn, e', w⟩ => ⟨m * n, n • f + m • g, mul_ne_zero hm hn,
    by simp only [map_add, map_zsmul, e, e']; module, fun a ha => by simp [u a ha, w a ha]; ring⟩

theorem Val.mul : Val P F x φ → Val P F y ψ → Val P F (x * y) fun a => φ a * ψ a
  | ⟨m, f, hm, e, u⟩, ⟨n, g, hn, e', w⟩ => ⟨m * n, f * g, mul_ne_zero hm hn,
    by rw [map_mul, e, e', smul_mul_smul_comm], fun a ha => by simp [u a ha, w a ha]; ring⟩

theorem Val.poly (h : Val P F x φ) (f : ℤ[X]) : Val P F (aeval x f) fun a => aeval (φ a) f := by
  induction f using Polynomial.induction_on with
  | C n => exact ⟨1, C n, by simp⟩
  | add f g a b => simpa only [map_add] using a.add b
  | monomial n c a => simpa only [pow_succ, ← mul_assoc, map_mul, aeval_X] using a.mul h

theorem Val.adjoint (h : Abelian.Ordinary q P) (hq : q.Prime) (root : aeval F P = 0) (mul : F * F' = q) :
    Val P F F' fun a => q / a := by
  have key {A : Type} [Ring A] [Algebra ℤ A] {x y : A} (r : aeval x P = 0) (m : x * y = q) :
      aeval x (-(P.divX * (q : ℤ[X]))) = P.coeff 0 * y := by
    rw [← divX_mul_X_add P] at r
    simpa [neg_eq_iff_add_eq_zero, add_mul, mul_assoc, m] using congrArg (· * y) r
  refine ⟨P.coeff 0, _, fun e => root_ne_zero h hq (a := 0) ?_ rfl, (key root mul).trans (zsmul_eq_mul ..).symm,
    fun a ha => key ha (mul_div_cancel₀ _ (root_ne_zero h hq ha))⟩
  simp [← coeff_zero_eq_aeval_zero', e]

theorem Val.eq_zero [IsDomain R] [CharZero R] [Free R O] (h : Abelian.Ordinary q P) (root : aeval F P = 0)
    (v : Val P F x φ) (z : ∀ a, aeval a P = 0 → φ a = 0) : x = 0 := by
  obtain ⟨n, f, hn, e, u⟩ := v
  obtain ⟨g, rfl⟩ : P ∣ f := (map_dvd_map (Int.castRingHom Qbar) Int.cast_injective h.monic).1 <|
    dvd_of_roots h (.id _) fun a ha => by
      rw [Subsingleton.elim (Int.castRingHom _) (algebraMap ℤ Qbar), eval_map_algebraMap]
      simp [u a ha, z a ha]
  rw [map_mul, root, zero_mul, ← Int.cast_smul_eq_zsmul R] at e
  exact (smul_eq_zero.1 e.symm).resolve_left (Int.cast_ne_zero.2 hn)

variable (R) in
structure Pairs (e : Qbar →+* K) (P : ℤ[X]) (F : O) (M : Multiset (Qbar × Qbar)) : Prop where
  root : ∀ z ∈ M, aeval z.1 P = 0 ∧ aeval z.2 P = 0
  trace (i j : ℕ) : algebraMap R K (biTrace R (F ^ i) (F ^ j)) = e (M.map fun z => z.1 ^ i * z.2 ^ j).sum

variable {e : Qbar →+* K} {M : Multiset (Qbar × Qbar)}

theorem Pairs.swap (h : Pairs R e P F M) (comm : ∀ b b' : O, biTrace R b b' = biTrace R b' b) :
    Pairs R e P F (M.map Prod.swap) :=
  ⟨Multiset.forall_mem_map_iff.2 fun z hz => (h.root z hz).symm, fun i j => by rw [comm, h.trace]; simp [mul_comm]⟩

variable [CharZero K]

theorem Pairs.card [Free R O] [Module.Finite R O] (h : Pairs R e P F M) : finrank R O = M.card := by
  simpa [biTrace_one] using h.trace 0 0

theorem Pairs.exists [Free R O] [Module.Finite R O] (h : Abelian.Ordinary q P) (root : aeval F P = 0) (e : Qbar →+* K) :
    ∃ M, Pairs R e P F M := by
  classical
  let up := (End.baseChangeHom R K O).toRingHom
  have kill {A : End R O} (r : aeval A P = 0) (f : K[X]) (hf : ∀ a ∈ (P.aroots Qbar).toFinset, f.eval (e a) = 0) :
      aeval (up A) f = 0 := by
    obtain ⟨g, rfl⟩ := dvd_of_roots h e fun a ha => hf a (Multiset.mem_toFinset.2 ((mem_roots h.monic).2 ha))
    rw [map_mul, ← algebraMap_int_eq, aeval_map_algebraMap, aeval_hom, r, map_zero, zero_mul]
  have left : aeval (LinearMap.mulLeft R F) P = 0 := by
    ext z
    simpa [aeval_eq_sum_range, Finset.sum_mul, mul_assoc] using congrArg (· * z) root
  have right : aeval (LinearMap.mulRight R F) P = 0 := by
    ext z
    simpa [aeval_eq_sum_range, Finset.mul_sum, -zsmul_eq_mul] using congrArg (z * ·) root
  obtain ⟨M, m, k⟩ := exists_pairs ((LinearMap.commute_mulLeft_right F F).map up) e.injective (kill left) (kill right)
  refine ⟨M, by simpa only [Multiset.mem_toFinset, mem_roots h.monic] using m, fun i j => ?_⟩
  have := k i j
  rw [← map_pow, ← map_pow, ← map_mul, LinearMap.pow_mulLeft, LinearMap.pow_mulRight] at this
  exact (LinearMap.trace_baseChange _ K).symm.trans (this.trans (by simp [map_multiset_sum]))

theorem Pairs.val (h : Pairs R e P F M) (rat : ∀ m n : ℕ, IsRat (biTrace R (F ^ m) (F ^ n))) (hx : Val P F x φ)
    (hy : Val P F y ψ) : ∃ r : ℚ, algebraMap R K (biTrace R x y) = r ∧ (M.map fun z => φ z.1 * ψ z.2).sum = r := by
  let Q (x y : O) (φ ψ : Qbar → Qbar) :=
    ∃ r : ℚ, algebraMap R K (biForm R O x y) = r ∧ (M.map fun z => φ z.1 * ψ z.2).sum = r
  have pow (i j : ℕ) : Q (F ^ i) (F ^ j) (· ^ i) (· ^ j) := by
    obtain ⟨m, n, hm, k⟩ := rat i j
    have : algebraMap R K (biTrace R (F ^ i) (F ^ j)) = (n / m : ℚ) := by
      simpa [eq_div_iff (Int.cast_ne_zero.2 hm : (m : K) ≠ 0), mul_comm] using congrArg (algebraMap R K) k
    exact ⟨_, this, e.injective (by rw [← h.trace, this, map_ratCast])⟩
  have poly (f g : ℤ[X]) : Q (aeval F f) (aeval F g) (aeval · f) (aeval · g) := by
    induction f using Polynomial.induction_on' with
    | add f f' a b =>
      obtain ⟨⟨r, a, a'⟩, s, b, b'⟩ := a, b
      exact ⟨r + s, by simp [a, b], by simp [add_mul, ← a', ← b']⟩
    | monomial i c =>
      induction g using Polynomial.induction_on' with
      | add g g' a b =>
        obtain ⟨⟨r, a, a'⟩, s, b, b'⟩ := a, b
        exact ⟨r + s, by simp [← a, ← b], by simp [mul_add, ← a', ← b']⟩
      | monomial j d =>
        obtain ⟨r, a, b⟩ := pow i j
        refine ⟨c * d * r, ?_, ?_⟩
        · simp only [aeval_monomial, ← Algebra.smul_def, map_zsmul, LinearMap.smul_apply, a]
          simp; ring
        · push_cast
          rw [← b, ← Multiset.sum_map_mul_left]
          exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp; ring)
  obtain ⟨⟨m, f, hm, ex, u⟩, n, g, hn, ey, w⟩ := hx, hy
  obtain ⟨r, a, b⟩ := poly f g
  refine ⟨r / (m * n), ?_, ?_⟩ <;> push_cast <;> rw [eq_div_iff (by simp [hm, hn])]
  · simp only [← a, ex, ey, map_zsmul, LinearMap.smul_apply, biTrace_eq]
    simp; ring
  · rw [← b, ← Multiset.sum_map_mul_right]
    exact congrArg _ (Multiset.map_congr rfl fun z hz => by simp only [u _ (h.root z hz).1, w _ (h.root z hz).2]; ring)

theorem abs_sum_sub {ι : Type} {v : AlgebraicPrime} (hv : v.p.Prime) (M : Multiset ι) (p : ι → Prop) [DecidablePred p] (f : ι → Qbar)
    (c : Qbar) (h : ∀ z ∈ M, v.abs (f z - if p z then c else 0) < 1) : v.abs ((M.map f).sum - M.countP p * c) < 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons z M ih =>
    rw [Multiset.forall_mem_cons] at h
    refine lt_of_eq_of_lt (congrArg _ ?_) ((AlgebraicPrime.isNonarchimedean hv _ _).trans_lt (max_lt h.1 (ih h.2)))
    by_cases k : p z <;> simp [k] <;> ring

theorem Pairs.ordinary [IsDomain R] [CharZero R] [Free R O] (inj : Function.Injective (algebraMap R K))
    (h : Pairs R e P F M) {v : AlgebraicPrime} {k t : ℕ} (hq : v.p.Prime) (hP : Abelian.Ordinary v.p P) (deg : P.natDegree ≤ k)
    (mul : F * F' = v.p) (mul' : F' * F = v.p) (root : aeval F P = 0)
    (rat : ∀ m n : ℕ, IsRat (biTrace R (F ^ m) (F ^ n))) (comm : ∀ b b' : O, biTrace R b b' = biTrace R b' b)
    (ht : (M.countP fun z => v.abs z.1 < 1 ∧ ¬ v.abs z.2 < 1) = t) (le : 2 * t ≤ finrank R O) :
    Speed.Ordinary R (3 * k) v.p F F' t := by
  obtain ⟨f, m, d, b, unit, zero⟩ := exists_real hP hq deg
  have adj := Val.adjoint hP hq root mul
  have sum := Val.self.add adj
  refine ⟨hq, mul, mul', ⟨P, hP.separable, root⟩, rat, le, f, m, by omega, b, unit,
    (sum.poly f).eq_zero (R := R) hP root zero, ?_⟩
  let u (a : Qbar) : Qbar := aeval (a + v.p / a) f.divX
  obtain ⟨r, e₁, e₂⟩ := h.val (φ := fun a => v.p / a * u a) (ψ := fun a => a * u a) rat (adj.mul (sum.poly f.divX))
    (Val.self.mul (sum.poly f.divX))
  have i₁ {a : Qbar} (ha : aeval a P = 0) : IsIntegral ℤ a := ⟨P, hP.monic, ha⟩
  have i₂ {a : Qbar} (ha : aeval a P = 0) := i₁ (root_div hP hq ha)
  have i₃ {a : Qbar} (ha : aeval a P = 0) : IsIntegral ℤ (u a) :=
    adjoin_le_integralClosure ((i₁ ha).add (i₂ ha)) (aeval_mem_adjoin_singleton ℤ _)
  obtain ⟨n, hn⟩ := int_of_rat (r := r) <| e₂ ▸ .multiset_sum (Multiset.forall_mem_map_iff.2 fun z hz =>
    have ⟨a, b⟩ := h.root z hz
    ((i₂ a).mul (i₃ a)).mul ((i₁ b).mul (i₃ b)))
  obtain rfl : r = n := by exact_mod_cast hn
  replace e₁ := inj (a₂ := n) (e₁.trans (by simp))
  refine ⟨n, (Int.modEq_iff_dvd.2 ((AlgebraicPrime.abs_intCast_lt_iff hq _).1 ?_)).symm, e₁, (comm _ _).trans e₁⟩
  push_cast
  rw [← hn, ← e₂, ← ht]
  refine abs_sum_sub hq _ _ _ _ fun ⟨a, b⟩ hz => ?_
  obtain ⟨ha, hb⟩ := h.root _ hz
  dsimp only at ha hb ⊢
  have small {x y : Qbar} (hx : v.abs x < 1) (hy : IsIntegral ℤ y) : v.abs (x * y) < 1 :=
    (v.abs.map_mul x y).trans_lt ((mul_le_of_le_one_right (v.abs.nonneg _) (AlgebraicPrime.abs_le_one hq hy)).trans_lt hx)
  have const {a : Qbar} (ha : aeval a P = 0) : u a * (a + v.p / a) + f.coeff 0 = 0 := by
    have := zero a ha
    rw [← divX_mul_X_add f] at this
    simpa [u] using this
  rcases root_cases hP hq rfl ha with ⟨x, y⟩ | ⟨x, -⟩
  · simpa only [x, lt_irrefl, false_and, ite_false, sub_zero, mul_assoc] using small y ((i₃ ha).mul ((i₁ hb).mul (i₃ hb)))
  rcases root_cases hP hq rfl hb with ⟨x', y⟩ | ⟨y, -⟩
  · rw [ite_eq_left ⟨x, x'.not_lt⟩]
    refine lt_of_eq_of_lt (congrArg _ ?_) ((AlgebraicPrime.abs_sub_le_max hq _ _).trans_lt (max_lt
      (small y ((i₃ hb).mul (isIntegral_intCast (f.coeff 0)))) (small x ((i₃ ha).mul ((i₁ hb).mul (i₃ hb))))))
    linear_combination b * u b * const ha - (f.coeff 0 : Qbar) * const hb
  · rw [ite_eq_right fun k => k.2 y]
    exact lt_of_eq_of_lt (congrArg _ (by ring)) (small y (((i₂ ha).mul (i₃ ha)).mul (i₃ hb)))

end ShtukaTheory.Abelian.Reference.Types
