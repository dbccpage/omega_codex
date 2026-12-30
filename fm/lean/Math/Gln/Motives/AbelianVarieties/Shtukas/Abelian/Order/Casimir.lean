import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Order
open Matrix Polynomial

namespace Casimir
variable {L ι κ : Type} [Field L] [IsAlgClosed L] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem spectrum_aeval (A : Matrix ι ι L) (q : L[X]) : spectrum L (aeval A q) = (q.eval ·) '' spectrum L A := by
  cases isEmpty_or_nonempty ι
  · simp [spectrum.of_subsingleton]
  · exact spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ _)

theorem trace_mem (A : Matrix ι ι L) (q : L[X]) (S : AddSubmonoid L) (h : ∀ z ∈ spectrum L A, q.eval z ∈ S) :
    (aeval A q).trace ∈ S ∧ ∀ z ∈ spectrum L A, ∃ s ∈ S, (aeval A q).trace = q.eval z + s := by
  have all : ∀ y ∈ (aeval A q).charpoly.roots, y ∈ S := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := spectrum_aeval A q ▸ mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hy)
    exact h z hz
  rw [trace_eq_sum_roots_charpoly]
  refine ⟨S.multiset_sum_mem _ all, fun z hz => ?_⟩
  obtain ⟨t, e⟩ := Multiset.exists_cons_of_mem <| (mem_roots (aeval A q).charpoly_monic.ne_zero).2 <|
    mem_spectrum_iff_isRoot_charpoly.1 (show q.eval z ∈ _ from spectrum_aeval A q ▸ ⟨z, hz, rfl⟩)
  rw [e] at all ⊢
  exact ⟨t.sum, S.multiset_sum_mem _ fun y hy => all y (by simp [hy]), by simp⟩

theorem rational [CharZero L] (A : Matrix ι ι L) (B : Matrix κ κ L) {N : ℤ} (hN : N ≠ 0)
    (h : ∀ k : ℕ, (A ^ (k + 1)).trace = N * (B ^ k).trace) :
    IsUnit B ∧ ∀ z ∈ spectrum L A, ∃ r : ℚ, z = r := by
  classical
  have key (q : L[X]) : (aeval A (X * q)).trace = N * (aeval B q).trace := by
    induction q using Polynomial.induction_on' with
    | add p q a b => simp only [mul_add, map_add, trace_add, a, b]
    | monomial k c => simp only [X_mul_monomial, aeval_monomial, ← Algebra.smul_def, trace_smul, h, smul_eq_mul]; ring
  have peak (z : L) : ∃ q : L[X], ∀ y ∈ spectrum L A ∪ spectrum L B, q.eval y = if y = z then 1 else 0 :=
    ⟨Lagrange.interpolate (A.finite_spectrum.union B.finite_spectrum).toFinset id fun y => if y = z then 1 else 0,
      fun y hy => Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) (by simpa using hy)⟩
  constructor
  · by_contra no
    rw [← spectrum.zero_mem_iff L] at no
    obtain ⟨q, hq⟩ := peak 0
    have a := (trace_mem A (X * q) ⊥ fun y hy => by by_cases e : y = 0 <;> simp [hq y (.inl hy)] <;> tauto).1
    obtain ⟨_, ⟨n, rfl⟩, b⟩ := (trace_mem B q (.multiples 1) fun y hy => by
      rw [hq y (.inr hy)]; split_ifs; exacts [AddSubmonoid.mem_multiples _, zero_mem _]).2 0 no
    rw [key, b, hq 0 (.inr no)] at a
    simp [hN] at a
    norm_cast at a
    omega
  · intro z hz
    obtain ⟨q, hq⟩ := peak z
    obtain ⟨_, ⟨n, rfl⟩, a⟩ := (trace_mem A (X * q) (.multiples z) fun y hy => by
      rw [eval_mul, hq y (.inl hy)]; split_ifs with e <;> simp [e]).2 z hz
    obtain ⟨k, b⟩ := (trace_mem B q (.multiples 1) fun y hy => by
      rw [hq y (.inr hy)]; split_ifs; exacts [AddSubmonoid.mem_multiples _, zero_mem _]).1
    rw [key, ← b, eval_mul, hq z (.inl hz)] at a
    refine ⟨N * k / (n + 1), ?_⟩
    have := Nat.cast_add_one_ne_zero (R := L) n
    simp at a
    push_cast
    field_simp
    linear_combination -a

end Casimir

namespace Traced
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] (T : Traced ℓ O)

theorem comm (x y : O) : T.tr (x * y) = T.tr (y * x) := by
  obtain ⟨d, f, -, e⟩ := T.rep
  exact PadicInt.ext (by rw [e, e, map_mul, map_mul, trace_mul_comm])

structure Dual where
  r : ℕ
  a : Fin r → O
  b : Fin r → O
  N : ℤ
  pos : 0 < N
  expand (x) : ∑ k, T.tr (b k * x) • a k = N • x
  q : ℤ[X]
  n : ℤ
  n_pos : 0 < n
  inv : (∑ k, a k * b k) * aeval (∑ k, a k * b k) q = n
  cube : ∃ s t : ℤ, 0 < t ∧ t * T.tr ((∑ k, a k * b k) ^ 3) = s

theorem nonempty_dual : Nonempty T.Dual := by
  have := T.free
  have := T.finite
  let a := Module.finBasis ℤ_[ℓ] O
  let G := Matrix.of fun k l => T.tr (a k * a l)
  have ne : G.det ≠ 0 := fun e => by
    obtain ⟨v, v0, hv⟩ := exists_vecMul_eq_zero_iff.2 e
    refine v0 (funext <| Fintype.linearIndependent_iff.1 a.linearIndependent v <| T.nondeg _ fun y => ?_)
    refine LinearMap.congr_fun (a.ext (f₁ := T.tr ∘ₗ LinearMap.mulLeft _ (∑ k, v k • a k)) (f₂ := 0) fun l => ?_) y
    simpa [Finset.sum_mul, vecMul, dotProduct, G] using congrFun hv l
  obtain ⟨N, pos, c, hc⟩ : ∃ N : ℤ, 0 < N ∧ ∃ c, c * G.det = N :=
    ⟨ℓ ^ G.det.valuation, by have := hℓ.out.pos; positivity, ((PadicInt.unitCoeff ne)⁻¹ : ℤ_[ℓ]ˣ), by
      rw [Units.inv_mul_eq_iff_eq_mul]; simpa using PadicInt.unitCoeff_spec ne⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin _ → O, ∀ k x, T.tr (b k * x) = N * a.repr x k := by
    refine ⟨fun k => c • ∑ l, G.adjugate k l • a l, fun k => LinearMap.congr_fun
      (a.ext (f₁ := T.tr ∘ₗ LinearMap.mulLeft _ (c • ∑ l, G.adjugate k l • a l)) (f₂ := (N : ℤ_[ℓ]) • a.coord k) fun m => ?_)⟩
    have : ∑ l, G.adjugate k l * T.tr (a l * a m) = _ := congrFun₂ G.adjugate_mul k m
    simp [Finset.sum_mul, this, Finsupp.single_apply, one_apply, ← hc, eq_comm]
  generalize hz : ∑ k, a k * b k = z
  have reg (x) : T.tr (x * z) = N * (Algebra.leftMulMatrix a x).trace := by
    simp only [← hz, Finset.mul_sum, map_sum, trace, diag, Algebra.leftMulMatrix_eq_repr_mul, ← hb]
    exact Finset.sum_congr rfl fun k _ => by rw [T.comm (b k), mul_assoc]
  obtain ⟨d, f, inj, tr⟩ := T.rep
  let L := AlgebraicClosure ℚ_[ℓ]
  let j : ℤ_[ℓ] →+* L := (algebraMap ℚ_[ℓ] L).comp PadicInt.Coe.ringHom
  let A : O →+* Matrix (Fin d) (Fin d) L := (algebraMap ℚ_[ℓ] L).mapMatrix.comp f
  have trA (x) : (A x).trace = j (T.tr x) := by
    change _ = algebraMap ℚ_[ℓ] L (T.tr x : ℤ_[ℓ])
    rw [tr, AddMonoidHom.map_trace]; rfl
  obtain ⟨unit, rat⟩ := Casimir.rational (A z) (j.mapMatrix (Algebra.leftMulMatrix a z)) pos.ne' fun k => by
    rw [← map_pow, ← map_pow, ← map_pow, trA, pow_succ, reg, map_mul, map_intCast, AddMonoidHom.map_trace]; rfl
  have regular : IsLeftRegular z := fun x y e => Algebra.leftMulMatrix_injective a <|
    Matrix.map_injective (f := j) ((algebraMap ℚ_[ℓ] L).injective.comp Subtype.val_injective) <|
      unit.mul_left_cancel <| by
        simpa only [map_mul] using! congrArg (fun x => j.mapMatrix (Algebra.leftMulMatrix a x)) e
  obtain ⟨P, P0, hP⟩ : ∃ P : ℤ[X], P ≠ 0 ∧ aeval z P = 0 := by
    have (s : Multiset L) (h : ∀ z ∈ s, ∃ r : ℚ, z = r) :
        ∃ P : ℤ[X], P ≠ 0 ∧ (s.map (X - C ·)).prod ∣ P.map (algebraMap ℤ L) := by
      induction s using Multiset.induction_on with
      | empty => exact ⟨1, one_ne_zero, by simp⟩
      | cons y s ih =>
        obtain ⟨P, P0, hP⟩ := ih fun z hz => h z (by simp [hz])
        obtain ⟨r, rfl⟩ := h y (by simp)
        obtain ⟨Q, Q0, hQ⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (isAlgebraic_algebraMap r)
        refine ⟨Q * P, mul_ne_zero Q0 P0, ?_⟩
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul]
        exact mul_dvd_mul (dvd_iff_isRoot.2 (by rw [Polynomial.IsRoot, eval_map_algebraMap]; simpa using hQ)) hP
    obtain ⟨P, P0, Q, e⟩ := this (A z).charpoly.roots fun y hy =>
      rat y (mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hy))
    rw [← (IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _)] at e
    refine ⟨P, P0, (map_eq_zero_iff A fun _ _ e => inj (Matrix.map_injective (algebraMap ℚ_[ℓ] L).injective e)).1 ?_⟩
    have := congrArg (aeval (A z)) e
    rw [map_mul, aeval_self_charpoly, zero_mul, aeval_map_algebraMap] at this
    rw [← this, aeval_def, hom_eval₂, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  obtain ⟨Q, e, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P0 0
  rw [map_zero, sub_zero] at e hQ
  rw [X_dvd_iff] at hQ
  rw [e, map_mul, map_pow, aeval_X, (regular.pow _).mul_left_eq_zero_iff, ← Q.X_mul_divX_add] at hP
  simp only [map_add, map_mul, aeval_X, eq_intCast, add_eq_zero_iff_eq_neg] at hP
  refine ⟨⟨_, a, b, N, pos, fun x => ?_, -Q.coeff 0 • Q.divX, Q.coeff 0 * Q.coeff 0, mul_self_pos.2 hQ, ?_, ?_⟩⟩
  · simp only [hb, mul_smul, ← Finset.smul_sum, a.sum_repr, Int.cast_smul_eq_zsmul]
  · rw [hz, map_zsmul, mul_smul_comm, hP]; simp
  · obtain ⟨r, e⟩ := (Casimir.trace_mem (A z) (X ^ 3) (AddMonoidHom.mrange (Rat.castHom L)) fun y hy => by
      obtain ⟨r, rfl⟩ := rat y hy; exact ⟨r ^ 3, by simp⟩).1
    rw [map_pow, aeval_X, ← map_pow, trA] at e
    refine ⟨r.num, r.den, by simp [r.pos], ((algebraMap ℚ_[ℓ] L).injective.comp Subtype.val_injective : Function.Injective j) ?_⟩
    change j _ = j _
    rw [hz, map_mul, ← e, map_intCast, map_intCast]
    simpa using congrArg (Rat.cast (K := L)) r.den_mul_eq_num |>.symm.trans (Rat.cast_mul _ _) |>.symm

end Traced
end ShtukaTheory.Abelian.Order
