import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.Local

set_option maxSynthPendingDepth 1

noncomputable section
namespace ShtukaTheory.Gluing.Points
open Real Finset Polynomial

variable {e m : ℕ}

theorem exists_extension {A B : Type} [CommRing A] [IsDomain A] [CommRing B] (f : B →+* A) (hf : f.IsIntegral)
    (φ : B →+* Qbar) (h : RingHom.ker f ≤ RingHom.ker φ) : ∃ ψ : A →+* Qbar, ∀ b, ψ (f b) = φ b := by
  algebraize [f]
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, _, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := A) (RingHom.ker φ) h
  have : Q.LiesOver (RingHom.ker φ) := ⟨hQ.symm⟩
  let := φ.kerLift.toAlgebra
  have : FaithfulSMul (B ⧸ RingHom.ker φ) Qbar := (faithfulSMul_iff_algebraMap_injective _ _).2 φ.kerLift_injective
  let ψ : A ⧸ Q →ₐ[B ⧸ RingHom.ker φ] Qbar := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), fun b => ψ.commutes (Ideal.Quotient.mk _ b)⟩

abbrev rat : MvPolynomial (Fin m) ℤ →+* MvPolynomial (Fin m) ℚ := MvPolynomial.map (Int.castRingHom ℚ)

theorem aeval_rat {A : Type} [CommRing A] [Algebra ℚ A] [Algebra ℤ A] (x : Fin m → A) (f) :
    MvPolynomial.aeval x (rat f) = MvPolynomial.aeval x f := by
  induction f using MvPolynomial.induction_on <;> simp_all

theorem clear (f : MvPolynomial (Fin m) ℚ) : ∃ c : ℤ, c ≠ 0 ∧ ∃ g, rat g = (c : MvPolynomial (Fin m) ℚ) * f := by
  induction f using MvPolynomial.induction_on with
  | C q => exact ⟨q.den, by simp, q.num, by
      simpa only [map_mul, map_intCast, map_natCast, Int.cast_natCast] using
        congrArg (MvPolynomial.C (σ := Fin m)) q.den_mul_eq_num.symm⟩
  | add f f' p q =>
    obtain ⟨⟨c, hc, g, h⟩, c', hc', g', h'⟩ := And.intro p q
    exact ⟨c * c', mul_ne_zero hc hc', c' * g + c * g', by simp only [map_add, map_mul, map_intCast, h, h']; push_cast; ring⟩
  | mul_X f k p => obtain ⟨c, hc, g, h⟩ := p; exact ⟨c, hc, g * .X k, by simp [h, mul_assoc]⟩

theorem clear' (f : (MvPolynomial (Fin m) ℚ)[X]) : ∃ c : ℤ, c ≠ 0 ∧ ∃ g : (MvPolynomial (Fin m) ℤ)[X], g.map rat = c * f := by
  induction f using Polynomial.induction_on' with
  | add f f' p q =>
    obtain ⟨⟨c, hc, g, h⟩, c', hc', g', h'⟩ := And.intro p q
    exact ⟨c * c', mul_ne_zero hc hc', c' * g + c * g', by simp [h, h']; ring⟩
  | monomial k f =>
    obtain ⟨c, hc, g, h⟩ := clear f
    exact ⟨c, hc, monomial k g, by simp [← C_mul_X_pow_eq_monomial, h, mul_assoc]⟩

theorem exists_normalisation (J : Ideal (MvPolynomial (Fin m) ℚ)) [hJ : J.IsPrime] :
    ∃ (e : ℕ) (ξ : Fin e → MvPolynomial (Fin m) ℤ) (g : MvPolynomial (Fin e) ℚ →+* MvPolynomial (Fin m) ℚ ⧸ J),
      Function.Injective g ∧ g.IsIntegral ∧ ∀ k, g (.X k) = Ideal.Quotient.mk J (rat (ξ k)) := by
  obtain ⟨e, -, g, inj, int⟩ := exists_integral_inj_algHom_of_quotient J hJ.ne_top
  choose f hf using fun k => Ideal.Quotient.mk_surjective (g (.X k))
  choose c hc ξ hξ using fun k => clear (f k)
  let s : MvPolynomial (Fin e) ℚ ≃ₐ[ℚ] MvPolynomial (Fin e) ℚ :=
    .ofAlgHom (MvPolynomial.aeval fun k => (c k : ℚ) • .X k) (MvPolynomial.aeval fun k => (c k : ℚ)⁻¹ • .X k)
      (by ext1 k; simp [smul_smul, hc]) (by ext1 k; simp [smul_smul, hc])
  refine ⟨e, ξ, g.toRingHom.comp s, inj.comp s.injective,
    .trans _ _ (RingHom.isIntegral_of_surjective _ s.surjective) int, fun k => ?_⟩
  simp [s, hξ, hf, Algebra.smul_def]

theorem exists_minpoly {A : Type} [CommRing A] [IsDomain A] {ϖ : MvPolynomial (Fin m) ℤ →+* A} {R : Set (MvPolynomial (Fin m) ℤ)}
    (hR : ∀ f, ϖ f = 0 ↔ f ∈ R) {ξ : Fin e → MvPolynomial (Fin m) ℤ} {g : MvPolynomial (Fin e) ℚ →+* A}
    (inj : Function.Injective g) (int : g.IsIntegral) (hg : ∀ k, g (.X k) = ϖ (ξ k)) (u : MvPolynomial (Fin m) ℤ) :
    ∃ P : (MvPolynomial (Fin e) ℤ)[X], (∃ n ≠ 0, ∃ b ≠ 0, Eqn P n b) ∧
      (∃ f ∈ R, ∀ x, (spec (proj ξ x) P).eval (MvPolynomial.aeval x u) = MvPolynomial.aeval x f) ∧
      ∀ z t, (spec z P).eval t = 0 → ∃ x ∈ zs R, proj ξ x = z ∧ MvPolynomial.aeval x u = t := by
  let := g.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin e) ℚ) A := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have iu : IsIntegral (MvPolynomial (Fin e) ℚ) (ϖ u) := int _
  obtain ⟨c, hc, P, hP⟩ := clear' (minpoly (MvPolynomial (Fin e) ℚ) (ϖ u))
  have ri : Function.Injective (rat (m := e)) := MvPolynomial.map_injective _ Int.cast_injective
  refine ⟨P, exists_eqn hc (ri ?_), ⟨P.eval₂ (MvPolynomial.aeval ξ).toRingHom u, ?_, fun x => ?_⟩, fun z t h => ?_⟩
  · rw [← leadingCoeff_map_of_injective ri, hP, leadingCoeff_mul_monic (minpoly.monic iu), ← C_eq_intCast,
      leadingCoeff_C, map_intCast]
  · rw [← hR]
    have : ϖ.comp (MvPolynomial.aeval ξ).toRingHom = g.comp rat := MvPolynomial.ringHom_ext (by simp) (by simp [hg])
    rw [hom_eval₂, this, ← eval₂_map, hP, eval₂_mul]
    exact mul_eq_zero_of_right _ (minpoly.aeval _ (ϖ u))
  · refine (eval_map _ _).trans (Eq.trans ?_ (hom_eval₂ P _ (MvPolynomial.aeval x).toRingHom u).symm)
    congr 1
    exact MvPolynomial.ringHom_ext (by simp) (by simp [proj])
  · let φ : (MvPolynomial (Fin e) ℚ)[X] →+* Qbar := eval₂RingHom (MvPolynomial.aeval z).toRingHom t
    have h0 : φ (minpoly _ (ϖ u)) = 0 := by
      have : φ (P.map rat) = 0 := by
        refine (eval₂_map _ _ _).trans (Eq.trans ?_ ((eval_map _ _).symm.trans h))
        congr 1
        exact RingHom.ext (aeval_rat z)
      simpa [hP, hc] using this
    obtain ⟨ψ, hψ⟩ := exists_extension (eval₂RingHom g (ϖ u)) (.tower_top C _ (by convert int; exact RingHom.ext (by simp))) φ
      fun q hq => by
        obtain ⟨r, rfl⟩ := minpoly.isIntegrallyClosed_dvd iu (p := q) hq
        simp [h0]
    have ev (f : MvPolynomial (Fin m) ℤ) : MvPolynomial.aeval (fun k => ψ (ϖ (.X k))) f = ψ (ϖ f) := by
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add f f' p q => simp only [map_add, p, q]
      | mul_X f k p => simp only [map_mul, p, MvPolynomial.aeval_X]
    refine ⟨fun k => ψ (ϖ (.X k)), fun f hf => ?_, funext fun k => ?_, ?_⟩
    · rw [ev, (hR f).2 hf, map_zero]
    · rw [proj, ev]; simpa [φ, hg] using hψ (C (.X k))
    · rw [ev]; simpa [φ] using hψ X

theorem exists_form {v : AlgebraicPrime} (hv : v.p.Prime) {α : Type} {N : ℕ} (hN : N < v.p) (w : α → Fin m → Qbar) {δ : ℝ}
    (s : Finset α) (hs : s.card ≤ N) (h : ∀ a ∈ s, ∃ k, δ < v.abs (w a k)) :
    ∃ u : Fin m → ℕ, (∀ k, u k ≤ s.card * N) ∧ ∀ a ∈ s, δ < v.abs (∑ k, u k * w a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha] at hs ⊢
    obtain ⟨u, hu, good⟩ := ih (by omega) fun b hb => h b (mem_insert_of_mem hb)
    obtain ⟨k, hk⟩ := h a (mem_insert_self ..)
    obtain ⟨j, hj⟩ : ∃ j : Fin (N + 1), ∀ b ∈ insert a s, δ < v.abs (∑ k, u k * w b k + j.1 * w b k) := by
      by_contra! bad
      choose b hb bad using bad
      obtain ⟨j, -, j', -, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := univ) (t := insert a s) (f := b)
        (by rw [card_insert_of_notMem ha]; simp; omega) fun j _ => hb j
      have one : v.abs ((j.1 : Qbar) - j'.1) = 1 := by
        simpa using AlgebraicPrime.abs_intCast_eq_one hv (n := j.1 - j'.1) fun d => ne <| by
          have := Int.eq_zero_of_abs_lt_dvd d (abs_lt.2 (by omega)); omega
      have sm := (AlgebraicPrime.abs_sub_le_max hv _ _).trans (max_le (bad j) (bad j'))
      rw [← eq, add_sub_add_left_eq_sub, ← sub_mul, map_mul, one, one_mul] at sm
      rcases mem_insert.1 (hb j) with e | e
      · exact hk.not_ge (e ▸ sm)
      · refine (good _ e).not_ge ?_
        simpa using (AlgebraicPrime.abs_sub_le_max hv _ _).trans (max_le (bad j) (abs_mul_le (AlgebraicPrime.abs_natCast_le hv j) sm))
    refine ⟨fun l => u l + if l = k then j.1 else 0, fun l => ?_, fun b hb => ?_⟩
    · have := hu l; rw [add_mul]; dsimp only; split_ifs <;> omega
    · simpa [add_mul, sum_add_distrib] using hj b hb

theorem exists_cover (J : Ideal (MvPolynomial (Fin m) ℚ)) [J.IsPrime] :
    ∃ (e : ℕ) (ξ : Fin e → _) (n b : ℕ), Cover {f | rat f ∈ J} ξ n b := by
  classical
  obtain ⟨e, ξ, g, inj, int, hg⟩ := exists_normalisation J
  choose P eqn rel root using exists_minpoly (ϖ := (Ideal.Quotient.mk J).comp rat) (R := {f | rat f ∈ J})
    (fun _ => Ideal.Quotient.eq_zero_iff_mem) inj int hg
  choose n hn b hb eqn using eqn
  choose f hf rel using rel
  let N := ∏ k, n (.X k)
  have few (z) : ∃ s : Finset _, s.card ≤ N ∧ ∀ x ∈ zs {f | rat f ∈ J}, proj ξ x = z → x ∈ s := by
    choose s card mem using fun k => (eqn (.X k)).existsFinsetRootsCardLe z
    refine ⟨Fintype.piFinset s, by rw [Fintype.card_piFinset]; exact prod_le_prod fun k _ => card k, ?_⟩
    rintro x hx rfl
    exact Fintype.mem_piFinset.2 fun k => mem k _ (by simpa using (rel (.X k) x).trans (hx _ (hf _)))
  let T : Finset (MvPolynomial (Fin m) ℤ) := univ.image .X ∪
    (Fintype.piFinset fun _ => Iic (N * N)).image fun u : Fin m → ℕ => ∑ k, MvPolynomial.C (u k : ℤ) * .X k
  let n' := T.sup n + N + 1
  let b' := N.factorial * ∏ u ∈ T, b u
  have hb' : b' ≠ 0 := mul_ne_zero (by positivity) (prod_ne_zero_iff.2 fun _ _ => hb _)
  have E (u) (hu : u ∈ T) : Eqn (P u) n' b' :=
    (eqn u).mono (hn u) (by have := le_sup (f := n) hu; omega) hb' ((dvd_prod_of_mem b hu).mul_left _)
  refine ⟨e, ξ, n', b', by omega, hb', fun z => (few z).imp fun _ => .imp_left fun _ => by omega,
    fun v x k hx => ?_, fun {v Δ x z} hv nd hΔ hx sm cl => ?_⟩
  · exact (E (.X k) (by simp [T])).size v (by simpa using (rel (.X k) x).trans (hx _ (hf _)))
  · obtain ⟨s, card, mem⟩ := few z
    by_contra! far
    obtain ⟨u, hu, good⟩ := exists_form hv (N := N) (not_le.1 fun le => nd ((Nat.dvd_factorial hv.pos le).mul_right _))
      (fun x' k => x k - x' k) (δ := exp (-(Δ / n'))) {x' ∈ s | x' ∈ zs {f | rat f ∈ J} ∧ proj ξ x' = z}
      ((card_filter_le _ _).trans card) fun x' h => by
        by_contra! c
        exact far x' (mem_filter.1 h).2.1 (mem_filter.1 h).2.2 (close_of hv (by positivity) hx c)
    obtain ⟨t, ht, le⟩ := (E (∑ k, MvPolynomial.C (u k : ℤ) * .X k) (mem_union_right _ (mem_image.2 ⟨u, Fintype.mem_piFinset.2 fun k =>
      mem_Iic.2 ((hu k).trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans card))), rfl⟩))).near
      hv nd hΔ cl (abs_aeval_le_one hv hx _) ((congrArg v.abs (rel _ x)).trans_le (sm _ (hf _)))
    obtain ⟨x', p, q, rfl⟩ := root _ z t ht
    exact (good x' (mem_filter.2 ⟨mem x' p q, p, q⟩)).not_ge (by simpa [mul_sub] using le)

end ShtukaTheory.Gluing.Points
