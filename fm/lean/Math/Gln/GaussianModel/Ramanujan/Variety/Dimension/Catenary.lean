import Mathlib

noncomputable section
namespace RamanujanBound.Dim
open Function Algebra

section
variable {α : Type*} [PartialOrder α] {d : α → ℕ} (anti : StrictAnti d)
include anti

theorem exists_covBy_le {x z : α} (h : x < z) : ∃ y, x ⋖ y ∧ y ≤ z := by
  induction e : d x - d z using Nat.strong_induction_on generalizing z with | _ n ih =>
  by_cases c : x ⋖ z
  · exact ⟨z, c, le_rfl⟩
  obtain ⟨w, a, b⟩ := (not_covBy_iff h).1 c
  obtain ⟨y, c, l⟩ := ih _ (by have := anti a; have := anti b; omega) a rfl
  exact ⟨y, c, l.trans b.le⟩

theorem coheight_of_grade {r : ℕ} (cov : ∀ x y, x ⋖ y → d x = d y + 1) (top : ∀ x, IsMax x → d x = r) (x : α) :
    ∃ n : ℕ, Order.coheight x = n ∧ d x = n + r := by
  induction e : d x using Nat.strong_induction_on generalizing x with | _ m ih =>
  subst e
  by_cases h : IsMax x
  · exact ⟨0, by simpa, by simpa using top x h⟩
  obtain ⟨z, l⟩ := not_isMax_iff.1 h
  obtain ⟨y, c, -⟩ := exists_covBy_le anti l
  obtain ⟨n, hn, e⟩ := ih _ (anti c.lt) y rfl
  have := cov x y c
  refine ⟨n + 1, le_antisymm (Order.coheight_le_coe_iff.2 fun w l => ?_) ?_, by omega⟩
  · obtain ⟨m, hm, _⟩ := ih _ (anti l) w rfl
    rw [hm, Nat.cast_lt]
    have := anti l
    omega
  · simpa [hn] using Order.coheight_add_one_le c.lt

end

variable (k : Type) [Field k] {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

variable (A) in
def td : ℕ := (trdeg k A).toNat

variable [FiniteType k A]

variable (A) in
theorem trdeg_eq [IsDomain A] : trdeg k A = td k A := (Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType).symm

section
variable {k} [FiniteType k B] [IsDomain A] [IsDomain B] (φ : A →ₐ[k] B)

theorem td_lt_of_ker_ne_bot (hφ : Surjective φ) {a : A} (n : a ≠ 0) (z : φ a = 0) : td k B < td k A := by
  by_contra! h
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k B
  choose l hl using hφ
  have e : φ ∘ (fun i : s => l i) = Subtype.val := funext fun _ => hl _
  have ind : AlgebraicIndependent k fun i : s => l i := .of_comp φ (by rw [e]; exact hs.1)
  have b := ind.isTranscendenceBasis_of_trdeg_le trdeg_lt_aleph0_of_finiteType (by rwa [hs.cardinalMk_eq_trdeg, trdeg_eq, trdeg_eq, Nat.cast_le])
  refine Ideal.under_ne_bot_of_algebraic_mem (I := RingHom.ker φ) n z (b.isAlgebraic.1 a) (eq_bot_iff.2 ?_)
  rintro ⟨c, hc⟩ (m : φ c = 0)
  obtain ⟨p, rfl⟩ := (adjoin_range_eq_range_aeval k _).le hc
  obtain rfl : p = 0 := hs.1 (by simpa [MvPolynomial.comp_aeval_apply, hl] using m)
  exact Subtype.ext (map_zero _)

open MvPolynomial in
theorem td_le_add_one (h : ∀ Q : Ideal A, Q.IsPrime → Q ≤ RingHom.ker φ → Q = ⊥ ∨ Q = RingHom.ker φ) : td k A ≤ td k B + 1 := by
  obtain ⟨n, g, inj, int⟩ := exists_integral_inj_algHom_of_fg k A
  algebraize [g.toRingHom]
  have : FaithfulSMul (MvPolynomial (Fin n) k) A := (faithfulSMul_iff_algebraMap_injective ..).2 inj
  have : Algebra.IsIntegral (MvPolynomial (Fin n) k) A := ⟨int⟩
  have e : n = td k A := by simpa [trdeg_eq_zero, trdeg_eq k A] using trdeg_add_eq k (MvPolynomial (Fin n) k) (A := A)
  rw [← e]
  by_cases z : (RingHom.ker φ).under (MvPolynomial (Fin n) k) = ⊥
  · exact Nat.le_succ_of_le (by simpa [trdeg_eq k B] using trdeg_le_of_injective (φ.comp g) ((RingHom.injective_iff_ker_eq_bot _).2 z))
  have := RingHom.ker_isPrime φ
  obtain ⟨f, m, p⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot inferInstance z
  have := (Ideal.span_singleton_prime p.ne_zero).2 p
  obtain ⟨Q, l, hQ, ⟨o⟩⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := .span {f}) (q := (RingHom.ker φ).under _) (RingHom.ker φ)
    ((Ideal.span_singleton_le_iff_mem _).2 m)
  obtain rfl | rfl := h Q hQ l
  · simp [p.ne_zero] at o
  obtain ⟨i, hi⟩ : ∃ i, i ∈ f.vars := by
    by_contra! c
    have c := vars_eq_empty_iff_eq_C.1 (Finset.eq_empty_of_forall_notMem c)
    exact p.not_isUnit (c ▸ (Ne.isUnit fun z => p.ne_zero (by rw [c, z, map_zero])).map C)
  have := trdeg_le_of_injective ((φ.comp g).comp (rename (Subtype.val : {j // j ≠ i} → _))) <| (injective_iff_map_eq_zero _).2 fun q hq => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (o.ge hq)
    by_contra n
    have c0 : c ≠ 0 := by rintro rfl; exact n (rename_injective _ Subtype.val_injective (by simpa using hc))
    have : i ∈ (f * c).vars := by
      rw [mem_vars_iff_degreeOf_ne_zero] at hi ⊢
      simp [degreeOf_mul_eq p.ne_zero c0, hi]
    obtain ⟨j, -, hj⟩ := mem_vars_rename _ _ (hc ▸ this)
    exact j.2 hj
  simpa [trdeg_eq k B] using this

end

theorem strictAnti_td_quotient : StrictAnti fun P : PrimeSpectrum A => td k (A ⧸ P.asIdeal) := fun P Q h => by
  obtain ⟨a, m, n⟩ := SetLike.exists_of_lt (show P.asIdeal < Q.asIdeal from h)
  exact td_lt_of_ker_ne_bot (Ideal.Quotient.factorₐ k h.le) (Ideal.Quotient.factor_surjective h.le) (a := Ideal.Quotient.mk _ a)
    (mt Ideal.Quotient.eq_zero_iff_mem.1 n) (Ideal.Quotient.eq_zero_iff_mem.2 m)

theorem td_quotient_of_covBy (P Q : PrimeSpectrum A) (h : P ⋖ Q) : td k (A ⧸ P.asIdeal) = td k (A ⧸ Q.asIdeal) + 1 := by
  refine le_antisymm (td_le_add_one (Ideal.Quotient.factorₐ k h.le) fun J _ l => ?_) (strictAnti_td_quotient k h.lt)
  refine (h.eq_or_eq (c := ⟨J.comap (Ideal.Quotient.mk _), inferInstance⟩) (fun a m => ?_) fun a m => ?_).imp (fun e => eq_bot_iff.2 ?_)
    fun e => le_antisymm l ?_
  · simp [Ideal.Quotient.eq_zero_iff_mem.2 m]
  · exact Ideal.Quotient.eq_zero_iff_mem.1 (l m)
  · rintro ⟨a⟩ m
    exact Ideal.Quotient.eq_zero_iff_mem.2 (e.le m)
  · rintro ⟨a⟩ m
    exact e.ge (Ideal.Quotient.eq_zero_iff_mem.1 m)

theorem td_quotient_of_isMax (P : PrimeSpectrum A) (h : IsMax P) : td k (A ⧸ P.asIdeal) = 0 := by
  have := PrimeSpectrum.isMax_iff.1 h
  let := Ideal.Quotient.field P.asIdeal
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ P.asIdeal)
  simp [td, trdeg_eq_zero]

theorem ringKrullDim_quotient_eq_transcendenceDegree (P : Ideal A) [h : P.IsPrime] : ringKrullDim (A ⧸ P) = td k (A ⧸ P) := by
  obtain ⟨n, hn, e⟩ := coheight_of_grade (strictAnti_td_quotient k) (td_quotient_of_covBy k) (td_quotient_of_isMax k) ⟨P, h⟩
  rw [ringKrullDim_quotient, show td k (A ⧸ P) = n from e]
  exact (Order.coheight_eq_krullDim_Ici (⟨P, h⟩ : PrimeSpectrum A)).symm.trans (by rw [hn]; rfl)

omit [FiniteType k A] in
theorem trdeg_residueField (P : Ideal A) [P.IsPrime] : trdeg k P.ResidueField = trdeg k (A ⧸ P) := by
  have := IsLocalization.isAlgebraic P.ResidueField (nonZeroDivisors (A ⧸ P))
  simpa [trdeg_eq_zero] using (trdeg_add_eq k (A ⧸ P) (A := P.ResidueField)).symm

theorem covBy_of_minimal [IsNoetherianRing A] {P Q : PrimeSpectrum A} {a : A} (n : a ∉ P.asIdeal)
    (h : Q.asIdeal ∈ (P.asIdeal ⊔ .span {a}).minimalPrimes) : P ⋖ Q := by
  refine ⟨lt_of_le_not_ge (le_sup_left.trans h.1.2 : P.asIdeal ≤ _) fun l => n (l (h.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)))),
    fun J l l' => ?_⟩
  have prime {J : PrimeSpectrum A} (l : P ≤ J) : (J.asIdeal.map (Ideal.Quotient.mk P.asIdeal)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime l
  have step {J J' : PrimeSpectrum A} (l : P ≤ J) (l' : J < J') :
      (J.asIdeal.map (Ideal.Quotient.mk P.asIdeal)).height + 1 ≤ (J'.asIdeal.map (Ideal.Quotient.mk P.asIdeal)).height := by
    have := prime l
    have := prime (l.trans l'.le)
    refine Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge (Ideal.map_mono l'.le) fun c => l'.not_ge fun b m => ?_)
    exact (Ideal.mem_quotient_iff_mem l).1 (c (Ideal.mem_map_of_mem _ m))
  have := (add_le_add_left (le_add_self.trans (step le_rfl l)) 1).trans ((step l.le l').trans (Ideal.map_height_le_one_of_mem_minimalPrimes h))
  exact absurd this (by decide)

include k in
theorem exists_maximal {P : Ideal A} [h : P.IsPrime] {a : A} (n : a ∉ P) : ∃ m : Ideal A, P ≤ m ∧ m.IsMaximal ∧ a ∉ m := by
  rw [← (isJacobsonRing_of_finiteType (A := k) (B := A)).out h.isRadical] at n
  simpa [Ideal.jacobson] using n

end RamanujanBound.Dim
