import Gln.GaussianModel.SteinbergForms.Local.Residue.BezoutianDualBases

noncomputable section
namespace SteinbergForms.Local.Residue
open MvPolynomial Finset
open Fintype (card)

variable {O μ ν : Type} [CommRing O] [Fintype μ] [Fintype ν] {ℓ D c M : ℕ}

theorem exists_monic_of {A : Type} [CommRing A] [Algebra O A] {g : μ → MvPolynomial μ O} (π : MvPolynomial μ O →ₐ[O] A) (o : Function.Surjective π)
    (l : (ℓ : A) ^ M = 0) (h : ∀ j, π (monic ℓ D g j) = 0) (a : A) : ∃ χ : Polynomial O, χ.Monic ∧ χ.natDegree ≤ (D + 1) ^ card μ ∧ χ.aeval a = 0 := by
  classical
  let b (d : μ → Fin (D + 1)) := ∏ j, π (X j) ^ (d j).1
  let V := Submodule.span O (.range b)
  have one (a : A) : ∃ q, a - ℓ * q ∈ V := by
    obtain ⟨f, rfl⟩ := o a
    induction f using MvPolynomial.induction_on' with
    | add f g a b =>
      obtain ⟨⟨p, a⟩, q, b⟩ := And.intro a b
      exact ⟨p + q, by convert add_mem a b using 1; rw [map_add]; ring⟩
    | monomial d r =>
      have e : π (monomial d r) = r • ∏ j, π (X j) ^ d j := by simp [monomial_eq, Algebra.smul_def]
      by_cases! s : ∀ j, d j < D + 1
      · exact ⟨0, by rw [mul_zero, sub_zero, e]; exact V.smul_mem r (Submodule.subset_span ⟨fun j => ⟨_, s j⟩, rfl⟩)⟩
      obtain ⟨j, s⟩ := s
      obtain ⟨q, z⟩ : (ℓ : A) ∣ ∏ j, π (X j) ^ d j := .trans ⟨π (g j), by simpa [monic, sub_eq_zero] using h j⟩ <|
        (pow_dvd_pow (π (X j)) s).trans (dvd_prod_of_mem (fun j => π (X j) ^ d j) (mem_univ j))
      exact ⟨r • q, by simp [e, z]⟩
  have all (n : ℕ) (a : A) : ∃ q, a - ℓ ^ n * q ∈ V := by
    induction n with
    | zero => exact ⟨a, by simp⟩
    | succ n h =>
      obtain ⟨p, h⟩ := h
      obtain ⟨q, k⟩ := one p
      exact ⟨q, by convert add_mem h (nsmul_mem k (ℓ ^ n)) using 1; simp only [nsmul_eq_mul, Nat.cast_pow]; ring⟩
  have top : V = ⊤ := eq_top_iff.2 fun a _ => by simpa [l] using all M a
  have : Module.Finite O A := ⟨top ▸ Submodule.fg_span (Set.finite_range b)⟩
  obtain ⟨χ, m, d, z⟩ := LinearMap.exists_monic_and_natDegree_eq_and_aeval_eq_zero O (Algebra.lmul O A a)
  refine ⟨χ, m, ?_, Algebra.lmul_injective (R := O) (by rw [← Polynomial.aeval_algHom_apply, z, map_zero])⟩
  rw [d, ← top]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range b)).trans ?_
  simpa using Set.ncard_image_le (f := b) Set.finite_univ

theorem exists_monic (g : μ → MvPolynomial μ O) {J : Ideal (MvPolynomial μ O)} (l : (ℓ : MvPolynomial μ O) ^ M ∈ J) (h : ∀ j, monic ℓ D g j ∈ J) (f) :
    ∃ χ : Polynomial O, χ.Monic ∧ χ.natDegree ≤ (D + 1) ^ card μ ∧ χ.aeval f ∈ J := by
  obtain ⟨χ, m, d, z⟩ := exists_monic_of (M := M) (Ideal.Quotient.mkₐ O J) Ideal.Quotient.mk_surjective
    (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 l) (fun j => Ideal.Quotient.eq_zero_iff_mem.2 (h j)) (Ideal.Quotient.mkₐ O J f)
  rw [Polynomial.aeval_algHom_apply] at z
  exact ⟨χ, m, d, Ideal.Quotient.eq_zero_iff_mem.1 z⟩

theorem coeff_rescale (z : μ → O) (f : MvPolynomial μ O) (d) : (aeval (fun j => C (z j) * X j) f).coeff d = (∏ j, z j ^ d j) * f.coeff d := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g a b => rw [map_add]; exact congr($a + $b).trans (mul_add ..).symm
  | monomial e r =>
    rw [show aeval (fun j => C (z j) * X j) (monomial e r) = C (∏ j, z j ^ e j) * monomial e r by
      simp [monomial_eq, mul_pow, prod_mul_distrib, mul_left_comm], coeff_C_mul, coeff_monomial]
    split <;> simp [*]

omit [Fintype μ] in
theorem eval_aeval {ι} (x : ι → O) (z : μ → MvPolynomial ι O) (f : MvPolynomial μ O) : eval x (aeval z f) = eval (fun j => eval x (z j)) f :=
  comp_aeval_apply z (aeval x) f

variable [IsDomain O] [ValuationRing O] {eq : μ → MvPolynomial μ O} {δ t : O} (gauss : ∀ f : MvPolynomial μ O, (∀ x, t ∣ eval x f) → ∀ d, t ∣ f.coeff d)
include gauss

theorem newton (n : ℕ) (s : μ → Multiset O) (J : Ideal (MvPolynomial μ O)) (f) (l : ∑ j, (s j).card < n) (mt : C t ∈ J) (me : ∀ k, eq k ∈ J)
    (ms : ∀ j, ((s j).map (X j - C ·)).prod ∈ J) (h : ∀ x : μ → O, (∀ j, ∃ r ∈ s j, δ ∣ x j - r) → (∀ k, δ ∣ eval x (eq k)) → t ∣ eval x f) :
    C δ ^ n * f ∈ J := by
  classical
  induction n generalizing s J f with
  | zero => cases l
  | succ n ih =>
  by_cases! z : ∃ j, s j = 0
  · obtain ⟨j, z⟩ := z
    simpa [z] using J.mul_mem_left (C δ ^ (n + 1) * f) (ms j)
  choose a ha using fun j => Multiset.exists_mem_of_ne_zero (z j)
  let I : Ideal (MvPolynomial μ O) := Submodule.comap (LinearMap.mulLeft _ (C δ ^ n)) J
  have le : J ≤ I := fun _ => J.mul_mem_left _
  have step (j r) (m : r ∈ s j) (g) (h : ∀ x : μ → O, (∀ j, ∃ r ∈ s j, δ ∣ x j - r) → (∀ k, δ ∣ eval x (eq k)) → t ∣ eval x g) :
      (X j - C r) * g ∈ I := by
    change C δ ^ n * _ ∈ J
    have sub (k) : Function.update s j ((s j).erase r) k ≤ s k := by by_cases e : k = j <;> simp [e, Multiset.erase_le]
    rw [mul_left_comm]
    refine ih (Function.update s j ((s j).erase r)) (Submodule.comap (LinearMap.mulLeft _ (X j - C r)) J) g ?_ (J.mul_mem_left _ mt)
      (fun k => J.mul_mem_left _ (me k)) (fun k => ?_) fun x p => h x fun k => (p k).imp fun _ => .imp_left (Multiset.mem_of_le (sub k))
    · exact (sum_lt_sum (fun k _ => Multiset.card_le_card (sub k)) ⟨j, mem_univ j, by simpa using Multiset.card_erase_lt_of_mem m⟩).trans_le (by omega)
    change (X j - C r) * _ ∈ J
    obtain rfl | e := eq_or_ne k j
    · rw [Function.update_self, Multiset.prod_map_erase (f := (X k - C ·)) m]; exact ms k
    · rw [Function.update_of_ne e]; exact J.mul_mem_left _ (ms k)
  rw [pow_succ, mul_assoc]
  change C δ * f ∈ I
  have large {r} (n : ¬δ ∣ r) (m : C r * f ∈ I) : C δ * f ∈ I :=
    I.mem_of_dvd (mul_dvd_mul_right (map_dvd C ((ValuationRing.dvd_total δ r).resolve_left n)) f) m
  by_cases! far : ∃ k, ¬δ ∣ eval a (eq k)
  · obtain ⟨k, far⟩ := far
    obtain ⟨q, e⟩ := exists_taylor a (eq k)
    refine large far ?_
    rw [← sub_sub_cancel (eq k) (C _), ← e, sub_mul, sum_mul]
    exact sub_mem (I.mul_mem_right _ (le (me k))) (sum_mem fun j _ => by rw [mul_assoc]; exact I.mul_mem_left _ (step j _ (ha j) f h))
  by_cases! two : ∃ j, ∃ r ∈ s j, ¬δ ∣ r - a j
  · obtain ⟨j, r, m, two⟩ := two
    exact large two (by convert sub_mem (step j _ (ha j) f h) (step j r m f h) using 1; rw [map_sub]; ring)
  have G := gauss (aeval (fun j => C δ * X j) (aeval (fun j => X j + C (a j)) f)) fun x => by
    rw [eval_aeval, eval_aeval]
    refine h _ (fun j => ⟨_, ha j, by simp⟩) fun k => (dvd_sub_left (far k)).1 <| Ideal.mem_span_singleton.1 ?_
    exact hom_sub_mem _ _ (by simp) (by simp [Ideal.mem_span_singleton]) _
  rw [← aeval_off a f]
  generalize aeval (fun j => X j + C (a j)) f = g at G
  rw [g.as_sum, map_sum, mul_sum]
  refine sum_mem fun d _ => ?_
  specialize G d
  rw [coeff_rescale] at G
  generalize g.coeff d = r at G
  obtain rfl | e := eq_or_ne d 0
  · exact I.mul_mem_left _ (I.mem_of_dvd (by simpa using map_dvd (C (σ := μ)) G) (le mt))
  obtain ⟨j, e⟩ := Finsupp.ne_iff.1 e
  obtain ⟨d, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 e))
  replace G : t ∣ eval (fun _ => δ) (monomial (.single j 1 + d) r) := by rwa [eval_monomial, Finsupp.prod_pow, mul_comm]
  rw [monomial_single_add, pow_one, map_mul] at G ⊢
  rw [aeval_X, mul_left_comm]
  refine step j _ (ha j) _ fun x p _ => G.trans ?_
  simp only [map_mul, eval_aeval, eval_monomial, Finsupp.prod_pow, eval_X, eval_C]
  refine mul_dvd_mul_left _ (mul_dvd_mul_left _ (prod_dvd_prod_of_dvd _ _ fun k _ => pow_dvd_pow_of_dvd ?_ _))
  obtain ⟨r, m, p⟩ := p k
  simpa [off] using p.add (two k r m)

theorem Dual.dvd_coord (split : ∀ χ : Polynomial O, χ.Monic → χ.Splits) (d : Dual ν ℓ D eq c) (l : t ∣ ℓ ^ M) {f}
    (h : ∀ x, (∀ k, δ ∣ eval x (eq k)) → t ∣ eval x f) (i) : t ∣ δ ^ (card μ * (D + 1) ^ card μ + 1) * d.coord M i f := by
  rw [← Ideal.mem_span_singleton] at l ⊢
  rw [← smul_eq_mul, ← map_smul, smul_eq_C_mul, C_pow]
  refine d.coord_mem l ?_ i
  set J := Ideal.span (.range eq ∪ .range (monic ℓ D d.g) ∪ C '' (Ideal.span {t} : Ideal O))
  choose χ m n z using fun j => exists_monic (ℓ := ℓ) (D := D) (M := M) d.g (J := J) (Ideal.subset_span (.inr ⟨_, l, by simp⟩))
    (fun j => Ideal.subset_span (.inl (.inr ⟨j, rfl⟩))) (X j)
  refine newton gauss _ (fun j => (χ j).roots) J f (Nat.lt_succ_of_le ?_) (Ideal.subset_span (.inr ⟨_, Ideal.mem_span_singleton_self t, rfl⟩))
    (fun j => Ideal.subset_span (.inl (.inl ⟨j, rfl⟩))) (fun j => ?_) fun x _ => h x
  · exact sum_le_card_nsmul _ _ _ fun j _ => (χ j).card_roots'.trans (n j)
  · have := z j
    rw [(split _ (m j)).eq_prod_roots_of_monic (m j)] at this
    simpa [map_multiset_prod] using this

end SteinbergForms.Local.Residue
