import Mathlib

namespace FormsAsCovers.Summit.Tempered.Quarter

open NumberField Module Polynomial

inductive IsTower : ∀ (E : Type) [Field E] [NumberField E], Prop
  | rat : IsTower ℚ
  | step (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] : IsTower K → finrank K L = 2 → IsTower L

variable {K L : Type} [Field K] [Field L] {M Q n p : ℕ} {u c : 𝓞 K}

def evens (u : 𝓞 K) : Ideal (𝓞 K) := .span {b | IsSquare (u * b : K)}

theorem evens_map (j : K →+* L) : (evens u).map (RingOfIntegers.mapRingHom j) ≤ evens (RingOfIntegers.mapRingHom j u) :=
  Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun b h => Ideal.subset_span (by simpa using IsSquare.map j h))

theorem exists_root {x : L} {b : 𝓞 L} (e : x ^ 2 = b) : ∃ y : 𝓞 L, y = x := ⟨⟨x, IsIntegral.of_pow two_pos (e ▸ b.2)⟩, rfl⟩

variable [NumberField K] [NumberField L]

variable (K p) in
def Splits : Prop := ∃ s : Finset (Ideal (𝓞 K)), finrank ℚ K ≤ s.card ∧ ∀ P ∈ s, P.IsPrime ∧ (p : 𝓞 K) ∈ P

section
variable [Algebra K L] (two : finrank K L = 2) {θ : 𝓞 L} (eq : θ ^ 2 = θ + algebraMap (𝓞 K) _ c) (new : ∀ x : K, algebraMap K L x ≠ θ)
include two

theorem minpoly_eq {x : 𝓞 L} {a b : 𝓞 K} (e : x ^ 2 = algebraMap (𝓞 K) _ a * x + algebraMap (𝓞 K) _ b) (new : ∀ y : K, algebraMap K L y ≠ x) :
    minpoly (𝓞 K) x = X ^ 2 - C a * X - C b ∧ Algebra.adjoin K {(x : L)} = ⊤ := by
  have deg : (X ^ 2 - C a * X - C b).natDegree = 2 := by compute_degree!
  have := Subalgebra.isSimpleOrder_of_finrank two
  have int := Algebra.IsIntegral.isIntegral (R := 𝓞 K) x
  exact ⟨(eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic int) (by monicity!) (minpoly.isIntegrallyClosed_dvd int (by simp [e]))
    (deg.trans_le ((minpoly.two_le_natDegree_iff int).2 fun ⟨y, e⟩ => new y (e ▸ rfl)))).symm,
    (eq_bot_or_eq_top _).resolve_left fun h => let ⟨y, e⟩ := Algebra.mem_bot.1 (h ▸ Algebra.self_mem_adjoin_singleton K (x : L)); new y e⟩

theorem mem_different {x : 𝓞 L} {a b : 𝓞 K} (e : x ^ 2 = algebraMap (𝓞 K) _ a * x + algebraMap (𝓞 K) _ b) (new : ∀ y : K, algebraMap K L y ≠ x) :
    2 * x - algebraMap (𝓞 K) _ a ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  simpa [(minpoly_eq two e new).1, one_add_one_eq_two, map_ofNat] using aeval_derivative_mem_differentIdeal (𝓞 K) K L x (minpoly_eq two e new).2

include eq new

theorem discr_le (pos : n ≠ 0) (mem : (n : 𝓞 K) ∈ evens (1 + 4 * c)) : (discr L).natAbs ≤ n ^ finrank ℚ L * (discr K).natAbs ^ 2 := by
  have root := mem_different (a := 1) two (by simpa using eq) new
  have eq' : (θ : L) ^ 2 = θ + algebraMap K L c := congrArg RingOfIntegers.val eq
  have ne : (2 * θ - 1 : L) ≠ 0 := fun e => new 2⁻¹ (by rw [map_inv₀, map_ofNat]; linear_combination -e / 2)
  have sub : evens (1 + 4 * c) ≤ (differentIdeal (𝓞 K) (𝓞 L)).comap (algebraMap _ _) := Ideal.span_le.2 fun b ⟨a, e⟩ => by
    replace e : (1 + 4 * algebraMap K L c) * algebraMap K L b = algebraMap K L a * algebraMap K L a := by simpa [map_ofNat] using congrArg (algebraMap K L) e
    have sq : (algebraMap K L a / (2 * θ - 1)) ^ 2 = algebraMap K L b := by field_simp; linear_combination -e - 4 * algebraMap K L b * eq'
    obtain rfl | z := eq_or_ne a 0
    · simp [show b = 0 by simpa using sq.symm]
    obtain ⟨y, ey⟩ := exists_root (b := algebraMap (𝓞 K) _ b) sq
    replace sq : y ^ 2 = algebraMap (𝓞 K) _ b := RingOfIntegers.ext (by rwa [← ey] at sq)
    have even := mem_different (a := 0) two (by simpa using sq) fun w e => new ((a / w + 1) / 2) (by simp [e, ey, map_ofNat, z])
    refine Ideal.mem_comap.2 (Ideal.mem_of_dvd _ (dvd_of_eq ?_) (sub_mem (Ideal.mul_mem_left _ (θ * y) even) (Ideal.mul_mem_left _ (y ^ 2) root)))
    rw [← sq, map_zero, map_one]; ring
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L), two]
  gcongr
  refine Nat.le_of_dvd (by positivity) ?_
  simpa [Ideal.absNorm_span_natCast, RingOfIntegers.rank, -Ideal.absNorm_span_singleton] using
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_comap.1 (sub mem)))

theorem exists_above {P : Ideal (𝓞 K)} (prime : P.IsPrime) (mem : c ∈ P) (b : Bool) : ∃ R : Ideal (𝓞 L), R.IsPrime ∧ R.comap (algebraMap _ _) = P ∧ θ - b.toNat ∈ R := by
  let f := (aeval θ : (𝓞 K)[X] →ₐ[𝓞 K] 𝓞 L).toRingHom
  let _ := f.toAlgebra
  have : IsScalarTower (𝓞 K) (𝓞 K)[X] (𝓞 L) := .of_algHom (aeval θ)
  have := Algebra.IsIntegral.tower_top (𝓞 K) (S := (𝓞 K)[X]) (T := 𝓞 L)
  obtain ⟨R, -, pr, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (P.comap (evalRingHom (b.toNat : 𝓞 K))) (⊥ : Ideal (𝓞 L)) fun g z =>
    Ideal.mem_of_dvd _ (minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral θ) z) (by
      rw [(minpoly_eq (a := 1) two (by simpa using eq) new).1]; cases b <;> simpa)
  have key (g : (𝓞 K)[X]) : aeval θ g ∈ R ↔ g.eval ↑b.toNat ∈ P := SetLike.ext_iff.1 e g
  exact ⟨R, pr, Ideal.ext fun x => by simpa using key (C x), by
    have := (key (X - C (Nat.cast b.toNat))).2 (by rw [eval_sub, eval_X, eval_C, sub_self]; exact zero_mem _)
    rwa [map_sub, aeval_X, aeval_C, map_natCast] at this⟩

theorem Splits.step (h : Splits K p) (dvd : (p : 𝓞 K) ∣ c) : Splits L p := by
  classical
  obtain ⟨s, card, h⟩ := h
  choose! R prime under mem using fun P m => exists_above two eq new (h P m).1 (P.mem_of_dvd dvd (h P m).2)
  refine ⟨(s ×ˢ .univ).image R.uncurry, ?_, Finset.forall_mem_image.2 fun x m => ?_⟩
  · rw [Finset.card_image_of_injOn, ← finrank_mul_finrank ℚ K L, two]
    · simpa
    rintro ⟨P, a⟩ m ⟨P', b⟩ m' (e : R P a = R P' b)
    replace m := (Finset.mem_product.1 m).1; replace m' := (Finset.mem_product.1 m').1
    refine Prod.ext ((under P m a).symm.trans (e ▸ under P' m' b)) ?_
    have := sub_mem (mem P m a) (e ▸ mem P' m' b); have := (prime P m a).one_notMem
    cases a <;> cases b <;> simp_all only [sub_sub_sub_cancel_left, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, sub_zero, zero_sub, neg_mem_iff, sub_sub_cancel, sub_sub_cancel_left]
  replace m := (Finset.mem_product.1 m).1
  exact ⟨prime _ m _, by simpa using! (under _ m x.2).ge (h _ m).2⟩

end

structure Tower (M Q : ℕ) where
  E : Type
  [field : Field E]
  [number : NumberField E]
  tower : IsTower E
  splits (p : ℕ) : p.Prime → p ∣ M → Splits E p
  discr : (discr E).natAbs ≤ Q ^ finrank ℚ E

attribute [instance] Tower.field Tower.number

namespace Tower

abbrev weaken (T : Tower M Q) {M' Q' : ℕ} (dvd : M' ∣ M) (le : Q ≤ Q') : Tower M' Q' := ⟨T.E, T.tower, fun p h d => T.splits p h (d.trans dvd), by grw [T.discr, le]⟩

theorem adjoin (T : Tower M Q) {u : 𝓞 T.E} (dvd : (4 * M : 𝓞 T.E) ∣ u - 1) (pos : n ≠ 0) (mem : (n : 𝓞 T.E) ∈ evens u) :
    ∃ (U : Tower M (n * Q)) (j : T.E →+* U.E), IsSquare (j u) := by
  by_cases old : IsSquare (u : T.E)
  · exact ⟨T.weaken dvd_rfl (Nat.le_mul_of_pos_left _ (by positivity)), .id _, old⟩
  obtain ⟨c, factor, rfl⟩ : ∃ c, (M : 𝓞 T.E) ∣ c ∧ u = 1 + 4 * c := let ⟨c, e⟩ := dvd; ⟨_, dvd_mul_right _ c, by linear_combination e⟩
  have : Fact (∀ r : T.E, r ^ 2 ≠ c + 1 * r) := ⟨fun r e => old ⟨2 * r - 1, by simp only [map_add, map_one, map_mul, map_ofNat]; linear_combination -4 * e⟩⟩
  obtain ⟨L, _, _, two, x, eq, new⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra T.E L), finrank T.E L = 2 ∧ ∃ x : L, x ^ 2 = x + algebraMap T.E L c ∧ ∀ y, algebraMap T.E L y ≠ x :=
    ⟨QuadraticAlgebra T.E c 1, inferInstance, inferInstance, QuadraticAlgebra.finrank_eq_two .., ⟨0, 1⟩, by ext <;> simp [sq], fun y e => by simpa using congr(($e).im)⟩
  have := finite_of_finrank_eq_succ two; have := NumberField.of_module_finite T.E L
  obtain ⟨θ, rfl⟩ : ∃ θ : 𝓞 L, θ = x := ⟨⟨x, isIntegral_trans (A := 𝓞 T.E) x ⟨X ^ 2 - X - C c, by monicity!, by simp [eq, IsScalarTower.algebraMap_apply (𝓞 T.E) T.E L]⟩⟩, rfl⟩
  replace eq : θ ^ 2 = θ + algebraMap (𝓞 T.E) _ c := RingOfIntegers.ext eq
  refine ⟨⟨L, T.tower.step _ L two, fun p h d => (T.splits p h d).step two eq new (d.natCast.trans factor), ?_⟩, algebraMap _ _, 2 * θ - 1, ?_⟩
  · grw [discr_le two eq new pos mem, T.discr, mul_pow, ← finrank_mul_finrank ℚ T.E L, two, pow_mul Q]
  have : (θ : L) ^ 2 = θ + algebraMap T.E L c := congrArg RingOfIntegers.val eq
  simp only [map_add, map_one, map_mul, map_ofNat]; linear_combination -4 * this

theorem adjoin_all (T : Tower M Q) (s : Finset (𝓞 T.E)) (h : ∀ u ∈ s, (4 * M : 𝓞 T.E) ∣ u - 1 ∧ evens u = ⊤) :
    ∃ (U : Tower M Q) (j : T.E →+* U.E), ∀ u ∈ s, IsSquare (j u) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨T, .id _, by simp⟩
  | cons u s _ i =>
    simp only [Finset.forall_mem_cons] at h ⊢
    obtain ⟨U, j, old⟩ := i h.2
    obtain ⟨V, k, new⟩ := U.adjoin (u := RingOfIntegers.mapRingHom j u) (by simpa [map_ofNat] using _root_.map_dvd (RingOfIntegers.mapRingHom j) h.1.1) one_ne_zero
      (evens_map j (by simp [h.1.2, Ideal.map_top]))
    exact ⟨V.weaken dvd_rfl (by simp), k.comp j, new, fun u m => (old u m).map k⟩

end Tower

theorem card_le_finrank (j : K →+* L) {ι : Type} [Fintype ι] (u : ι → K) (ne : ∀ i, u i ≠ 0) (apart : Pairwise fun i k => ¬IsSquare (u i * u k))
    (sq : ∀ i, IsSquare (j (u i))) : Fintype.card ι ≤ finrank ℚ L := by
  let _ := j.toAlgebra
  choose x e using show ∀ i, IsSquare (algebraMap K L (u i)) from sq
  refine (LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := Algebra.traceForm K L) (v := x) (fun i k d => ?_) fun i => ?_).fintype_card_le_finrank.trans
    (finrank_top_le_finrank_of_isScalarTower ℚ K L)
  · have := minpoly.eq_of_irreducible_of_monic (x := x i * x k) (X_pow_sub_C_irreducible_of_prime (a := u i * u k) Nat.prime_two fun b e => apart d (e ▸ .sq b))
      (by simp [e]; ring) (by monicity!)
    change Algebra.trace K L (x i * x k) = 0
    simp [trace_eq_finrank_mul_minpoly_nextCoeff, ← this, nextCoeff, -map_mul]
  change Algebra.trace K L (x i * x i) ≠ 0
  simp [← e, ne, finrank_pos.ne']

end FormsAsCovers.Summit.Tempered.Quarter
