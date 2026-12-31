import Mathlib

noncomputable section

namespace DeRhamLocal.DescentAux

open Polynomial

theorem mem_span_fixed {G B V : Type*} [Group G] [CommRing B] [AddCommGroup V] [Module B V]
    (φ : G → B →+* B) (a : G → V →+ V) (a_mul : ∀ g h v, a (g * h) v = a g (a h v))
    (a_smul : ∀ g (b : B) v, a g (b • v) = φ g b • a g v) (U : Subgroup G) [Finite (G ⧸ U)] (ζ : B)
    (fix : ∀ u ∈ U, φ u ζ = ζ) (unit : ∀ g ∉ U, IsUnit (ζ - φ g ζ)) {v : V} (hv : ∀ u ∈ U, a u v = v) :
    v ∈ Submodule.span B {s | ∀ g, a g s = s} := by
  classical
  have := Fintype.ofFinite (G ⧸ U)
  have tr : ∀ y : V, (∀ u ∈ U, a u y = y) → ∀ g, a g (∑ x : G ⧸ U, a x.out y) = ∑ x : G ⧸ U, a x.out y := by
    intro y hy g
    rw [map_sum, ← Equiv.sum_comp (MulAction.toPerm g) (fun x : G ⧸ U => a x.out y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h : ((g * x.out : G) : G ⧸ U) = g • x := by
      conv_rhs => rw [← x.out_eq]
      rfl
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (g * x.out)
    rw [MulAction.toPerm_apply, ← h, hu, a_mul _ (u : G), hy _ u.2, a_mul]
  have key : ∀ P : B[X], ∑ x : G ⧸ U, P.eval (φ x.out ζ) • a x.out v ∈ Submodule.span B {s | ∀ g, a g s = s} := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp only [eval_add, add_smul, Finset.sum_add_distrib]
      exact add_mem hP hQ
    | monomial n c =>
      have e : ∑ x : G ⧸ U, (monomial n c).eval (φ x.out ζ) • a x.out v
          = c • ∑ x : G ⧸ U, a x.out (ζ ^ n • v) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [eval_monomial, a_smul, map_pow, mul_smul]
      rw [e]
      refine Submodule.smul_mem _ _ (Submodule.subset_span (tr _ fun u hu => ?_))
      rw [a_smul, map_pow, fix u hu, hv u hu]
  have mem : ∀ x : G ⧸ U, x.out ∈ U ↔ x = ((1 : G) : G ⧸ U) := by
    intro x
    conv_rhs => rw [← x.out_eq, eq_comm]
    exact (by simpa using (QuotientGroup.eq (s := U) (a := 1) (b := x.out)).symm)
  have h := key (∏ y ∈ Finset.univ.erase ((1 : G) : G ⧸ U), (X - C (φ y.out ζ)))
  rw [Finset.sum_eq_single ((1 : G) : G ⧸ U), fix _ ((mem _).2 rfl), hv _ ((mem _).2 rfl)] at h
  · have hu : IsUnit ((∏ y ∈ Finset.univ.erase ((1 : G) : G ⧸ U), (X - C (φ y.out ζ))).eval ζ) := by
      rw [eval_prod]
      refine IsUnit.prod_iff.2 fun y hy => ?_
      simpa using unit _ fun hy' => (Finset.mem_erase.1 hy).1 ((mem _).1 hy')
    obtain ⟨u, hu⟩ := hu
    rw [← hu] at h
    simpa [smul_smul] using Submodule.smul_mem _ ((u⁻¹ : Bˣ) : B) h
  · intro x _ hx
    rw [eval_prod, Finset.prod_eq_zero (i := x) (by simpa using hx) (by simp), zero_smul]
  · simp

variable {B d : Type*} [CommRing B] [Fintype d] [DecidableEq d]

theorem exists_det_ne_zero (S : Set (d → B)) {A : Matrix d d B} (hA : A.det ≠ 0)
    (mem : ∀ i, A i ∈ Submodule.span B S) : ∃ N : Matrix d d B, N.det ≠ 0 ∧ ∀ i, N i ∈ S := by
  have key : ∀ T : Finset d, ∃ N : Matrix d d B, N.det ≠ 0 ∧ (∀ i, N i ∈ Submodule.span B S) ∧
      ∀ i ∈ T, N i ∈ S := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨A, hA, mem, by simp⟩
    | insert i T _ ih =>
      obtain ⟨N, h0, h1, h2⟩ := ih
      have : ∃ s ∈ S, (N.updateRow i s).det ≠ 0 := by
        by_contra hc
        push Not at hc
        have le : Submodule.span B S ≤ LinearMap.ker ((LinearMap.proj i).comp (Matrix.cramer N.transpose)) := by
          rw [Submodule.span_le]
          intro s hs
          simpa [Matrix.cramer_transpose_apply] using hc s hs
        exact h0 (by simpa [Matrix.cramer_transpose_apply] using le (h1 i))
      obtain ⟨s, hs, h3⟩ := this
      refine ⟨_, h3, fun j => ?_, fun j hj => ?_⟩
      · by_cases e : j = i
        · rw [e, Matrix.updateRow_self]; exact Submodule.subset_span hs
        · rw [Matrix.updateRow_ne e]; exact h1 j
      · by_cases e : j = i
        · rw [e, Matrix.updateRow_self]; exact hs
        · rw [Matrix.updateRow_ne e]; exact h2 j ((Finset.mem_insert.1 hj).resolve_left e)
  obtain ⟨N, h0, -, h2⟩ := key Finset.univ
  exact ⟨N, h0, fun i => h2 i (Finset.mem_univ i)⟩

theorem exists_rows_span {t : B} (ht : t ∈ nonZeroDivisors B)
    (fac : ∀ x : B, x ≠ 0 → ∃ n : ℕ, Associated (t ^ n) x) (S : Set (d → B)) {A : Matrix d d B} (hA : A.det ≠ 0)
    (mem : ∀ i, A i ∈ Submodule.span B S) :
    ∃ M N : Matrix d d B, N.det ∈ nonZeroDivisors B ∧ (∀ i, N i ∈ S) ∧ M * N = A := by
  classical
  have ex : ∃ n : ℕ, ∃ N : Matrix d d B, (∀ i, N i ∈ S) ∧ Associated (t ^ n) N.det := by
    obtain ⟨N, h0, h1⟩ := exists_det_ne_zero S hA mem
    obtain ⟨n, hn⟩ := fac _ h0
    exact ⟨n, N, h1, hn⟩
  obtain ⟨N, h1, h2⟩ := Nat.find_spec ex
  have nz : N.det ∈ nonZeroDivisors B := by
    obtain ⟨u, hu⟩ := h2
    rw [← hu]
    exact mul_mem (pow_mem ht _) u.isUnit.mem_nonZeroDivisors
  have dvd : ∀ N' : Matrix d d B, (∀ i, N' i ∈ S) → N.det ∣ N'.det := by
    intro N' h
    by_cases h0 : N'.det = 0
    · simp [h0]
    obtain ⟨n, hn⟩ := fac _ h0
    exact h2.symm.dvd.trans ((pow_dvd_pow t (Nat.find_min' ex ⟨N', h, hn⟩)).trans hn.dvd)
  have le : Submodule.span B S ≤ LinearMap.range N.vecMulLinear := by
    rw [Submodule.span_le]
    intro s hs
    have : ∀ i, N.det ∣ Matrix.cramer N.transpose s i := by
      intro i
      rw [Matrix.cramer_transpose_apply]
      refine dvd _ fun j => ?_
      by_cases e : j = i
      · rw [e, Matrix.updateRow_self]; exact hs
      · rw [Matrix.updateRow_ne e]; exact h1 j
    choose c hc using this
    have e : Matrix.cramer N.transpose s = N.det • c := funext hc
    have h := Matrix.mulVec_cramer N.transpose s
    rw [e, Matrix.mulVec_smul, Matrix.det_transpose, Matrix.mulVec_transpose] at h
    refine ⟨c, funext fun j => ?_⟩
    exact (mul_cancel_left_mem_nonZeroDivisors nz).1 (congrFun h j)
  choose m hm using fun i => le (mem i)
  exact ⟨Matrix.of m, N, nz, h1, funext fun i => hm i⟩

theorem cancel_right {N X Y : Matrix d d B} (nz : N.det ∈ nonZeroDivisors B) (h : X * N = Y * N) : X = Y := by
  have e := congrArg (· * N.adjugate) h
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at e
  ext i j
  exact (mul_cancel_left_mem_nonZeroDivisors nz).1 (congrFun (congrFun e i) j)

theorem eq_zero_of_dvd {t : B} [IsHausdorff (Ideal.span {t}) B] {x : B} (h : ∀ K : ℕ, t ^ K ∣ x) : x = 0 := by
  refine IsHausdorff.haus' (I := Ideal.span {t}) x fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h n

theorem exists_lim {t : B} [IsPrecomplete (Ideal.span {t}) B] {f : ℕ → B} (h : ∀ K, t ^ K ∣ f (K + 1) - f K) :
    ∃ L, ∀ K, t ^ K ∣ f K - L := by
  have e : ∀ (n : ℕ) (x y : B), x ≡ y [SMOD (Ideal.span {t} ^ n • ⊤ : Submodule B B)] ↔ t ^ n ∣ x - y := by
    intro n x y
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {t}) f fun {m n} hmn => by
    rw [e]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hn ih => simpa using ih.sub ((pow_dvd_pow t hn).trans (h n))
  exact ⟨L, fun K => (e ..).1 (hL K)⟩

theorem exists_associated {t : B} [IsHausdorff (Ideal.span {t}) B] (unit : ∀ x, ¬ t ∣ x → IsUnit x) (x : B)
    (hx : x ≠ 0) : ∃ n : ℕ, Associated (t ^ n) x := by
  by_contra hc
  refine hx (eq_zero_of_dvd (t := t) fun K => ?_)
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨y, rfl⟩ := ih
    by_cases h : t ∣ y
    · rw [pow_succ]; exact mul_dvd_mul_left _ h
    · exact absurd ⟨K, (unit y h).unit, by simp⟩ hc

end DeRhamLocal.DescentAux
