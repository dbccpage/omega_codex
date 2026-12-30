import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.FrobeniusDatum
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open NumberField MvPolynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

local notation "Qb" => AlgebraicClosure ℚ

variable {ℓ : ℕ} {R K : Type} [CommRing R] [Field K] {φ : R →+* Qb} {res : R →+* K} {g : Gal(Qb/ℚ)}


namespace HyperplaneTwoReductions

def Red (P : Ideal (𝓞 Qb)) [hP : P.IsPrime] : Subring (Qb × (𝓞 Qb ⧸ P)) where
  carrier := {z | ∃ a b : 𝓞 Qb, b ∉ P ∧ z.1 * algebraMap (𝓞 Qb) Qb b = algebraMap (𝓞 Qb) Qb a ∧
    z.2 * Ideal.Quotient.mk P b = Ideal.Quotient.mk P a}
  mul_mem' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨a, b, hb, h1, h2⟩ ⟨a', b', hb', h1', h2'⟩
    refine ⟨a * a', b * b', fun h => (hP.mem_or_mem h).elim hb hb', ?_, ?_⟩
    · simp only [map_mul, Prod.mk_mul_mk] at h1 h1' ⊢
      linear_combination (x' * algebraMap (𝓞 Qb) Qb b') * h1 + algebraMap (𝓞 Qb) Qb a * h1'
    · simp only [map_mul, Prod.mk_mul_mk] at h2 h2' ⊢
      linear_combination (y' * Ideal.Quotient.mk P b') * h2 + Ideal.Quotient.mk P a * h2'
  one_mem' := ⟨1, 1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simp, by simp⟩
  add_mem' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨a, b, hb, h1, h2⟩ ⟨a', b', hb', h1', h2'⟩
    refine ⟨a * b' + a' * b, b * b', fun h => (hP.mem_or_mem h).elim hb hb', ?_, ?_⟩
    · simp only [map_mul, map_add, Prod.mk_add_mk] at h1 h1' ⊢
      linear_combination (algebraMap (𝓞 Qb) Qb b') * h1 + algebraMap (𝓞 Qb) Qb b * h1'
    · simp only [map_mul, map_add, Prod.mk_add_mk] at h2 h2' ⊢
      linear_combination (Ideal.Quotient.mk P b') * h2 + Ideal.Quotient.mk P b * h2'
  zero_mem' := ⟨0, 1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simp, by simp⟩
  neg_mem' := by
    rintro ⟨x, y⟩ ⟨a, b, hb, h1, h2⟩
    refine ⟨-a, b, hb, ?_, ?_⟩
    · simp only [map_neg, Prod.neg_mk] at h1 ⊢
      linear_combination -h1
    · simp only [map_neg, Prod.neg_mk] at h2 ⊢
      linear_combination -h2

section

variable {P : Ideal (𝓞 Qb)} [hP : P.IsPrime]

theorem mem_red {x : Qb} {y : 𝓞 Qb ⧸ P} : (x, y) ∈ Red P ↔ ∃ a b : 𝓞 Qb, b ∉ P ∧
    x * algebraMap (𝓞 Qb) Qb b = algebraMap (𝓞 Qb) Qb a ∧ y * Ideal.Quotient.mk P b = Ideal.Quotient.mk P a := Iff.rfl

theorem red_int (a : 𝓞 Qb) : (algebraMap (𝓞 Qb) Qb a, Ideal.Quotient.mk P a) ∈ Red P :=
  ⟨a, 1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simp, by simp⟩

theorem red_zero {y : 𝓞 Qb ⧸ P} (h : ((0 : Qb), y) ∈ Red P) : y = 0 := by
  obtain ⟨a, b, hb, h1, h2⟩ := mem_red.1 h
  have ha : a = 0 := RingOfIntegers.coe_injective (by rw [← h1, zero_mul, map_zero])
  rw [ha, map_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_right fun h => hb (Ideal.Quotient.eq_zero_iff_mem.1 h)

theorem red_unique {x : Qb} {y y' : 𝓞 Qb ⧸ P} (h : (x, y) ∈ Red P) (h' : (x, y') ∈ Red P) : y = y' := by
  have := sub_mem h h'
  rw [Prod.mk_sub_mk, sub_self] at this
  exact sub_eq_zero.1 (red_zero this)

theorem red_inv {x x' : Qb} {y y' : 𝓞 Qb ⧸ P} (hx : x * x' = 1) (hy : y * y' = 1) (h : (x, y) ∈ Red P) : (x', y') ∈ Red P := by
  obtain ⟨a, b, hb, h1, h2⟩ := mem_red.1 h
  have h3 : y' * Ideal.Quotient.mk P a = Ideal.Quotient.mk P b := by
    linear_combination (Ideal.Quotient.mk P b) * hy - y' * h2
  refine mem_red.2 ⟨b, a, fun ha => hb ?_, ?_, h3⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem] at ha ⊢
    rw [← h3, ha, mul_zero]
  · linear_combination (algebraMap (𝓞 Qb) Qb b) * hx - x' * h1

theorem coe_smul (σ : Gal(Qb/ℚ)) (a : 𝓞 Qb) : algebraMap (𝓞 Qb) Qb (σ • a) = σ (algebraMap (𝓞 Qb) Qb a) := rfl

theorem red_pow {σ : Gal(Qb/ℚ)} {q : ℕ} (frob : ∀ x : 𝓞 Qb, σ • x - x ^ q ∈ P) {x : Qb} {y : 𝓞 Qb ⧸ P} (fix : σ x = x)
    (h : (x, y) ∈ Red P) : y ^ q = y := by
  obtain ⟨a, b, hb, h1, h2⟩ := mem_red.1 h
  have e : ∀ c : 𝓞 Qb, Ideal.Quotient.mk P (σ • c) = Ideal.Quotient.mk P c ^ q := fun c => by
    rw [← map_pow]; exact Ideal.Quotient.eq.2 (frob c)
  refine red_unique (mem_red.2 ⟨σ • a, σ • b, fun hb' => hb ?_, ?_, ?_⟩) h
  · rw [← Ideal.Quotient.eq_zero_iff_mem] at hb' ⊢
    rw [e] at hb'
    exact eq_zero_of_pow_eq_zero hb'
  · rw [coe_smul, coe_smul, ← h1, map_mul, fix]
  · rw [e, e, ← h2, mul_pow]

variable {N : ℕ}

theorem red_eval {ρ : R →+* 𝓞 Qb ⧸ P} (h : ∀ r, (φ r, ρ r) ∈ Red P) (a : Fin N → 𝓞 Qb) (p : MvPolynomial (Fin N) R) :
    (eval₂Hom φ (fun i => algebraMap (𝓞 Qb) Qb (a i)) p, eval₂Hom ρ (fun i => Ideal.Quotient.mk P (a i)) p) ∈ Red P := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [eval₂Hom_C] using h r
  | add p q hp hq => simpa only [map_add, Prod.mk_add_mk] using add_mem hp hq
  | mul_X p i hp => simpa only [map_mul, eval₂Hom_X', Prod.mk_mul_mk] using mul_mem hp (red_int (a i))

omit hP in
theorem away_induction {A : Type} [CommRing A] {Δ : A} (U : Subring (Localization.Away Δ)) (h : ∀ a, algebraMap A _ a ∈ U)
    (inv : ∀ x y, x * y = 1 → x ∈ U → y ∈ U) (s : Localization.Away Δ) : s ∈ U := by
  obtain ⟨⟨a, b⟩, hs⟩ := IsLocalization.surj (Submonoid.powers Δ) s
  obtain ⟨c, hc⟩ := (IsLocalization.map_units (Localization.Away Δ) b).exists_right_inv
  have : s = algebraMap A _ a * c := by rw [← hs, mul_assoc, hc, mul_one]
  rw [this]
  exact mul_mem (h a) (inv _ _ hc (h b))

theorem red_section {ρ : R →+* 𝓞 Qb ⧸ P} (h : ∀ r, (φ r, ρ r) ∈ Red P) (a : Fin N → 𝓞 Qb) {Δ : MvPolynomial (Fin N) R}
    {Φ : Localization.Away Δ →+* Qb} {Ψ : Localization.Away Δ →+* 𝓞 Qb ⧸ P}
    (hΦ : ∀ p, Φ (algebraMap (MvPolynomial (Fin N) R) _ p) = eval₂Hom φ (fun i => algebraMap (𝓞 Qb) Qb (a i)) p)
    (hΨ : ∀ p, Ψ (algebraMap (MvPolynomial (Fin N) R) _ p) = eval₂Hom ρ (fun i => Ideal.Quotient.mk P (a i)) p) (s) :
    (Φ s, Ψ s) ∈ Red P := by
  refine away_induction ((Red P).comap (Φ.prod Ψ)) (fun p => ?_) (fun x y hxy hx => ?_) s
  · change (Φ _, Ψ _) ∈ Red P
    rw [hΦ, hΨ]
    exact red_eval h a p
  · exact red_inv (x := Φ x) (y := Ψ x) (by rw [← map_mul, hxy, map_one]) (by rw [← map_mul, hxy, map_one]) hx

theorem exists_section {ρ : R →+* 𝓞 Qb ⧸ P} (h : ∀ r, (φ r, ρ r) ∈ Red P) (a : Fin N → 𝓞 Qb) {Δ : MvPolynomial (Fin N) R}
    (ne : eval₂Hom ρ (fun i => Ideal.Quotient.mk P (a i)) Δ ≠ 0) : ∃ Φ : Localization.Away Δ →+* Qb,
    ∀ p, Φ (algebraMap (MvPolynomial (Fin N) R) _ p) = eval₂Hom φ (fun i => algebraMap (𝓞 Qb) Qb (a i)) p := by
  have : eval₂Hom φ (fun i => algebraMap (𝓞 Qb) Qb (a i)) Δ ≠ 0 := fun h0 => ne (red_zero (h0 ▸ red_eval h a Δ))
  exact ⟨IsLocalization.Away.lift Δ this.isUnit, fun p => IsLocalization.Away.lift_eq _ _ p⟩

omit hP in
theorem mem_section (k : Subfield Qb) (h : ∀ r, φ r ∈ k) {a : Fin N → Qb} (ha : ∀ i, a i ∈ k) {Δ : MvPolynomial (Fin N) R}
    {Φ : Localization.Away Δ →+* Qb} (hΦ : ∀ p, Φ (algebraMap (MvPolynomial (Fin N) R) _ p) = eval₂Hom φ a p) (s) : Φ s ∈ k := by
  refine away_induction (k.toSubring.comap Φ) (fun p => ?_) (fun x y hxy hx => ?_) s
  · change Φ _ ∈ k
    rw [hΦ]
    induction p using MvPolynomial.induction_on with
    | C r => simpa only [eval₂Hom_C] using h r
    | add p q hp hq => simpa only [map_add] using add_mem hp hq
    | mul_X p i hp => simpa only [map_mul, eval₂Hom_X'] using mul_mem hp (ha i)
  · change Φ y ∈ k
    have : Φ y = (Φ x)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← map_mul, hxy, map_one])
    rw [this]
    exact inv_mem (show Φ x ∈ k from hx)

end

theorem isIntegral_rat (x : Qb) : IsIntegral ℚ x := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral

theorem exists_period (g : Gal(Qb/ℚ)) (x : Qb) : ∃ m, 0 < m ∧ ∀ n, m ∣ n → (g ^ n) x = x := by
  have hx : IsIntegral ℚ x := isIntegral_rat x
  have maps : ∀ n : ℕ, (g ^ n) x ∈ (minpoly ℚ x).rootSet Qb := fun n => by
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hx, ?_⟩
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨a, b, hab, e⟩ := (Polynomial.rootSet_finite (minpoly ℚ x) Qb).exists_lt_map_eq_of_forall_mem maps
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  rw [add_assoc, pow_add, AlgEquiv.mul_apply] at e
  have e' : (g ^ (c + 1)) x = x := ((g ^ a).injective e).symm
  refine ⟨c + 1, c.succ_pos, ?_⟩
  rintro _ ⟨t, rfl⟩
  induction t with
  | zero => simp
  | succ t ih => rw [mul_add, mul_one, pow_add, AlgEquiv.mul_apply, e', ih]

theorem mem_range_of_pow {L F : Type} [Field L] [Finite L] [Field F] (j : L →+* F) {y : F} (h : y ^ Nat.card L = y) :
    y ∈ j.range := by
  classical
  have := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card] at h
  have e := congrArg (Polynomial.eval₂RingHom j y) (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (p := (Polynomial.X ^ Fintype.card L - Polynomial.X : Polynomial L))
    (Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast Fintype.one_lt_card))
    (by rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq L Fintype.one_lt_card]; rfl))
  rw [map_multiset_prod, map_sub, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, h, sub_self,
    Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at e
  obtain ⟨c, -, hc⟩ := e
  refine ⟨c, ?_⟩
  simp only [Function.comp, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at hc
  exact (sub_eq_zero.1 hc).symm

theorem exists_datum (k : IntermediateField ℚ Qb) [FiniteDimensional ℚ k] (P : Ideal (𝓞 Qb)) [hP : P.IsMaximal]
    (away : (ℓ : 𝓞 Qb) ∉ P) (ρ : R →+* 𝓞 Qb ⧸ P) (hk : ∀ r, φ r ∈ k) (h : ∀ r, (φ r, ρ r) ∈ Red P) :
    ∃ (L : Type) (_ : Field L) (res' : R →+* L) (g' : Gal(Qb/ℚ)),
      ∀ φ' : R →+* Qb, (∀ r, φ' r ∈ k) → (∀ r, (φ' r, ρ r) ∈ Red P) → IsDatum ℓ φ' res' g' := by
  have : NumberField k := {}
  obtain ⟨g', fix, frob⟩ := exists_frobenius k P
  have hw : (P.comap (algebraMap (𝓞 k) (𝓞 Qb))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  have fin : Finite (𝓞 k ⧸ P.comap (algebraMap (𝓞 k) (𝓞 Qb))) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (Ring.ne_bot_of_isMaximal_of_not_isField hw (RingOfIntegers.not_isField k))
  letI := Ideal.Quotient.field (P.comap (algebraMap (𝓞 k) (𝓞 Qb)))
  letI := Ideal.Quotient.field P
  let j : (𝓞 k ⧸ P.comap (algebraMap (𝓞 k) (𝓞 Qb))) →+* 𝓞 Qb ⧸ P := Ideal.quotientMap P (algebraMap (𝓞 k) (𝓞 Qb)) le_rfl
  have mem : ∀ r, ρ r ∈ j.range := fun r => mem_range_of_pow j (red_pow frob (fix _ (hk r)) (h r))
  choose s hs using mem
  have inj := j.injective
  let res' : R →+* 𝓞 k ⧸ P.comap (algebraMap (𝓞 k) (𝓞 Qb)) :=
    { toFun := s
      map_one' := inj (by rw [hs, map_one, map_one])
      map_mul' := fun x y => inj (by rw [map_mul, hs, hs, hs, map_mul])
      map_zero' := inj (by rw [hs, map_zero, map_zero])
      map_add' := fun x y => inj (by rw [map_add, hs, hs, hs, map_add]) }
  refine ⟨_, inferInstance, res', g', fun φ' hk' h' => ⟨P, j, fin, hP, away, ⟨k, inferInstance, hk'⟩, fun r => ?_,
    fun r => fix _ (hk' r), frob⟩⟩
  have := h' r
  rw [← hs r] at this
  exact this

theorem exists_other {P j} (h : IsDatumAt ℓ φ res g P j) : ∃ (P' : Ideal (𝓞 Qb)) (_ : P'.IsMaximal) (j' : K →+* 𝓞 Qb ⧸ P') (θ : 𝓞 Qb),
    (ℓ : 𝓞 Qb) ∉ P' ∧ θ ∈ P' ∧ θ - 1 ∈ P ∧ ∀ r, (φ r, j' (res r)) ∈ Red P' := by
  obtain ⟨k, fd, hk⟩ := h.number
  have : NumberField k := {}
  have := h.max
  obtain ⟨σ, θ, fix, h1, h2⟩ := exists_second_prime k P
  let s : 𝓞 Qb →+* 𝓞 Qb := MulSemiringAction.toRingHom _ _ σ
  let t : 𝓞 Qb →+* 𝓞 Qb := MulSemiringAction.toRingHom _ _ σ⁻¹
  have st : ∀ x, s (t x) = x := fun x => smul_inv_smul σ x
  have max : (P.comap s).IsMaximal := Ideal.comap_isMaximal_of_surjective s fun x => ⟨t x, st x⟩
  have le : P ≤ (P.comap s).comap t := fun x hx => by rwa [Ideal.mem_comap, Ideal.mem_comap, st]
  refine ⟨P.comap s, max, (Ideal.quotientMap _ t le).comp j, θ, ?_, h1, h2, fun r => ?_⟩
  · rw [Ideal.mem_comap, map_natCast]; exact h.away
  · obtain ⟨a, b, hb, h3, h4⟩ := mem_red.1 (show (φ r, j (res r)) ∈ Red P from h.reduces r)
    refine mem_red.2 ⟨t a, t b, by rwa [Ideal.mem_comap, st], σ.injective ?_, ?_⟩
    · rw [map_mul, fix _ (hk r), ← coe_smul, ← coe_smul]
      change _ * algebraMap _ _ (s (t b)) = algebraMap _ _ (s (t a))
      rw [st, st, h3]
    · have := congrArg (Ideal.quotientMap _ t le) h4
      rwa [map_mul, Ideal.quotientMap_mk, Ideal.quotientMap_mk] at this

theorem exists_point (P : Ideal (𝓞 Qb)) [P.IsMaximal] (j : K →+* 𝓞 Qb ⧸ P) {N : ℕ} {Δ : MvPolynomial (Fin N) R} (ne : Δ.map res ≠ 0) :
    ∃ a : Fin N → 𝓞 Qb, IsUnit (eval₂Hom (j.comp res) (fun i => Ideal.Quotient.mk P (a i)) Δ) := by
  letI := Ideal.Quotient.field P
  have := isAlgClosed_quotient P
  have ne' : (Δ.map res).map j ≠ 0 := fun h => ne (MvPolynomial.map_injective j j.injective (by rw [h, map_zero]))
  obtain ⟨x, hx⟩ : ∃ x, eval x ((Δ.map res).map j) ≠ 0 := by
    by_contra h
    exact ne' (MvPolynomial.funext fun x => by rw [map_zero]; exact not_not.1 fun h' => h ⟨x, h'⟩)
  choose a ha using fun i => Ideal.Quotient.mk_surjective (x i)
  refine ⟨a, Ne.isUnit ?_⟩
  rw [MvPolynomial.map_map, eval_map] at hx
  rw [funext ha]
  exact hx

end HyperplaneTwoReductions

open HyperplaneTwoReductions in
theorem IsDatum.exists_sections (h : IsDatum ℓ φ res g) {N : ℕ} {Δ : MvPolynomial (Fin N) R} (ne : Δ.map res ≠ 0) :
    ∃ (m : ℕ) (φ₀ : Localization.Away Δ →+* Qb), 0 < m ∧ ∀ n, m ∣ n → ∀ (K' : Type) [Field K'] (e : K →+* K'),
      Nat.card K' = Nat.card K ^ n → ∀ a : Fin N → K', Δ.eval₂ (e.comp res) a ≠ 0 →
      ∃ (φ₁ : Localization.Away Δ →+* Qb) (res₁ : Localization.Away Δ →+* K'),
        φ₁.comp ((algebraMap (MvPolynomial (Fin N) R) _).comp C) = φ ∧ res₁.comp (algebraMap (MvPolynomial (Fin N) R) _) = eval₂Hom (e.comp res) a ∧ IsDatum ℓ φ₁ res₁ (g ^ n) ∧
        ∃ (K'' : Type) (_ : Field K'') (res'' : Localization.Away Δ →+* K'') (g' : Gal(Qb/ℚ)),
          IsDatum ℓ φ₁ res'' g' ∧ IsDatum ℓ φ₀ res'' g' := by
  classical
  obtain ⟨P, j, h⟩ := h
  have := h.max
  obtain ⟨P', _, j₂, θ, away, θP', θP, red'⟩ := exists_other h
  obtain ⟨a₀, unit⟩ := exists_point P' j₂ ne
  obtain ⟨φ₀, hφ₀⟩ := exists_section (ρ := j₂.comp res) red' a₀ unit.ne_zero
  obtain ⟨m₁, pos₁, hm₁⟩ := exists_period g (algebraMap (𝓞 Qb) Qb θ)
  choose m₀ pos₀ hm₀ using fun i => exists_period g (algebraMap (𝓞 Qb) Qb (a₀ i))
  refine ⟨m₁ * ∏ i, m₀ i, φ₀, mul_pos pos₁ (Finset.prod_pos fun i _ => pos₀ i), fun n hn K' _ e card b hb => ?_⟩
  obtain ⟨j', -, h'⟩ := h.pow e card
  choose τ _ fixτ hτ using fun i => h'.exists_lift (b i)
  obtain ⟨k, fd, hk⟩ := h.number
  obtain ⟨a, ha⟩ : ∃ a : Fin N → 𝓞 Qb, ∀ i, a i = (1 - θ) * a₀ i + θ * τ i := ⟨_, fun _ => rfl⟩
  have aP' : (fun i => Ideal.Quotient.mk P' (a i)) = fun i => Ideal.Quotient.mk P' (a₀ i) := funext fun i => by
    rw [ha, map_add, map_mul, map_mul, map_sub, Ideal.Quotient.eq_zero_iff_mem.2 θP', map_one]; ring
  have aP : ∀ i, Ideal.Quotient.mk P (a i) = j' (b i) := fun i => by
    rw [ha, map_add, map_mul, map_mul, map_sub, Ideal.Quotient.eq.2 θP, map_one, hτ]; ring
  have fixa : ∀ i, (g ^ n) (algebraMap (𝓞 Qb) Qb (a i)) = algebraMap (𝓞 Qb) Qb (a i) := fun i => by
    have e1 := hm₁ n ((dvd_mul_right _ _).trans hn)
    have e2 := hm₀ i n (((Finset.dvd_prod_of_mem m₀ (Finset.mem_univ i)).mul_left _).trans hn)
    have e3 : (g ^ n) (algebraMap (𝓞 Qb) Qb (τ i)) = algebraMap (𝓞 Qb) Qb (τ i) := by rw [← coe_smul, fixτ]
    simp only [ha, map_add, map_mul, map_sub, map_one, e1, e2, e3]
  obtain ⟨φ₁, hφ₁⟩ := exists_section (ρ := j₂.comp res) red' a (Δ := Δ) (by rw [aP']; exact unit.ne_zero)
  let S : Set Qb := Set.range (fun i => algebraMap (𝓞 Qb) Qb (a i)) ∪ Set.range (fun i => algebraMap (𝓞 Qb) Qb (a₀ i))
  have : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => isIntegral_rat x
  obtain ⟨k', fd', le, sub⟩ : ∃ k' : IntermediateField ℚ Qb, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ ∀ x ∈ S, x ∈ k' :=
    ⟨k ⊔ IntermediateField.adjoin ℚ S, inferInstance, le_sup_left,
      fun x hx => (le_sup_right : _ ≤ k ⊔ IntermediateField.adjoin ℚ S) (IntermediateField.subset_adjoin ℚ S hx)⟩
  have k₁ : ∀ s, φ₁ s ∈ k' := mem_section k'.toSubfield (fun r => le (hk r)) (fun i => sub _ (Or.inl ⟨i, rfl⟩)) hφ₁
  have k₀ : ∀ s, φ₀ s ∈ k' := mem_section k'.toSubfield (fun r => le (hk r)) (fun i => sub _ (Or.inr ⟨i, rfl⟩)) hφ₀
  obtain ⟨res₁, hres₁⟩ : ∃ res₁ : Localization.Away Δ →+* K',
      ∀ p, res₁ (algebraMap (MvPolynomial (Fin N) R) _ p) = eval₂Hom (e.comp res) b p :=
    ⟨IsLocalization.Away.lift Δ (g := eval₂Hom (e.comp res) b) (Ne.isUnit hb), fun p => IsLocalization.Away.lift_eq _ _ p⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Localization.Away Δ →+* 𝓞 Qb ⧸ P', ∀ p, ρ (algebraMap (MvPolynomial (Fin N) R) _ p) =
      eval₂Hom (j₂.comp res) (fun i => Ideal.Quotient.mk P' (a₀ i)) p :=
    ⟨IsLocalization.Away.lift Δ unit, fun p => IsLocalization.Away.lift_eq _ _ p⟩
  have r₀ := red_section (ρ := j₂.comp res) red' a₀ hφ₀ hρ
  have r₁ := red_section (ρ := j₂.comp res) red' a hφ₁ (Ψ := ρ) (by rw [aP']; exact hρ)
  obtain ⟨L, _, res'', g', H⟩ := exists_datum k' P' away ρ k₀ r₀
  refine ⟨φ₁, res₁, RingHom.ext fun r => ?_, RingHom.ext hres₁,
    ⟨P, j', h'.finite, h'.max, h'.away, ⟨k', fd', k₁⟩, ?_, ?_, h'.frobenius⟩, L, inferInstance, res'', g', H _ k₁ r₁, H _ k₀ r₀⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, hφ₁, eval₂Hom_C]
  · refine red_section (ρ := j'.comp (e.comp res)) h'.reduces a hφ₁ (Ψ := j'.comp res₁) fun p => ?_
    rw [RingHom.comp_apply, hres₁, map_eval₂Hom, funext aP]
  · exact mem_section (RingHom.eqLocusField ((g ^ n : Gal(Qb/ℚ)) : Qb →+* Qb) (RingHom.id Qb)) h'.fixes fixa hφ₁

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
