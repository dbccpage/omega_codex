import Mathlib

noncomputable section
namespace ShtukaTheory.Abelian.Transport
open Polynomial

variable {O A A' B S : Type} [CommRing O] [CommRing A] [CommRing A'] [CommRing B] [CommRing S]
  [Algebra O A] [Algebra O A'] [Algebra O B]

def flow (ψ : A' →ₐ[O] B) (D : Derivation O A' A') (ε : B) (h : ε * ε = 0) : A' →ₐ[O] B where
  toFun f := ψ f + ε * ψ (D f)
  map_one' := by simp
  map_mul' f g := by
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
    linear_combination -(ψ (D f) * ψ (D g)) * h
  map_zero' := by simp
  map_add' f g := by simp only [map_add]; ring
  commutes' c := by simp

theorem mk_eq {a b c : B} : Ideal.Quotient.mk (Ideal.span {c}) a = Ideal.Quotient.mk _ b ↔ c ∣ a - b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem newton [Algebra.FormallySmooth O A'] (D : Derivation O A' A') {t' : A'} {δ : O[X]} (hD : D t' = aeval t' δ)
    {t y : B} (φ : A' →ₐ[O] B ⧸ Ideal.span {y ^ (0 + 1) * aeval t δ ^ 2}) (ht : φ t' = Ideal.Quotient.mk _ t) (j : ℕ) :
    ∃ ψ : A' →ₐ[O] B ⧸ Ideal.span {y ^ (j + 1) * aeval t δ ^ 2}, ψ t' = Ideal.Quotient.mk _ t ∧
      ∀ f a, φ f = Ideal.Quotient.mk _ a → ∃ b, ψ f = Ideal.Quotient.mk _ (a + y * b) := by
  induction j with
  | zero => exact ⟨φ, ht, fun f a h => ⟨0, by rw [h, mul_zero, add_zero a]⟩⟩
  | succ j ih =>
    obtain ⟨ψ, h₁, h₂⟩ := ih
    let d := aeval t δ
    have le : Ideal.span {y ^ (j + 1 + 1) * d ^ 2} ≤ Ideal.span {y ^ (j + 1) * d ^ 2} :=
      Ideal.span_singleton_le_span_singleton.2 ⟨y, by ring⟩
    let π := Ideal.Quotient.factorₐ O le
    have nil : IsNilpotent (RingHom.ker π.toRingHom) := by
      refine ⟨2, le_bot_iff.1 ?_⟩
      rw [pow_two (RingHom.ker _), Ideal.mul_le]
      intro a ha b hb
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨a, rfl⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ a).1 ha
      obtain ⟨b, rfl⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ b).1 hb
      rw [← map_mul]
      exact (Ideal.Quotient.eq_zero_iff_dvd _ _).2 ⟨y ^ j * d ^ 2 * a * b, by ring⟩
    obtain ⟨χ, hχ⟩ : ∃ χ : A' →ₐ[O] _, ∀ f, π (χ f) = ψ f :=
      ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply ψ π (Ideal.Quotient.factor_surjective le) nil⟩
    have lift (f : A') (a : B) (h : ψ f = Ideal.Quotient.mk _ a) :
        ∃ z, χ f = Ideal.Quotient.mk _ (a + y ^ (j + 1) * d ^ 2 * z) := by
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (χ f)
      rw [← hχ, ← hb] at h
      obtain ⟨z, hz⟩ := (mk_eq (a := b)).1 h
      exact ⟨z, by rw [← hb, ← hz, add_sub_cancel]⟩
    obtain ⟨z, hz⟩ := lift _ _ h₁
    refine ⟨flow χ D (Ideal.Quotient.mk _ (-(y ^ (j + 1) * d * z))) ?_, ?_, fun f a h => ?_⟩
    · rw [← map_mul]
      exact (Ideal.Quotient.eq_zero_iff_dvd _ _).2 ⟨y ^ j * z ^ 2, by ring⟩
    · change χ t' + _ * χ (D t') = _
      have e (b : B) : aeval (Ideal.Quotient.mk (Ideal.span {y ^ (j + 1 + 1) * d ^ 2}) b) δ =
          Ideal.Quotient.mk _ (aeval b δ) := aeval_algHom_apply (Ideal.Quotient.mkₐ O _) b δ
      rw [hD, ← aeval_algHom_apply, hz, e, ← map_mul, ← map_add]
      obtain ⟨w, hw⟩ := sub_dvd_eval_sub (t + y ^ (j + 1) * d ^ 2 * z) t (δ.map (algebraMap O B))
      simp only [eval_map_algebraMap] at hw
      exact mk_eq.2 ⟨-(y ^ j * d * z ^ 2 * w), by linear_combination -(y ^ (j + 1) * d * z) * hw⟩
    · obtain ⟨b, hb⟩ := h₂ f a h
      obtain ⟨w, hw⟩ := lift _ _ hb
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (χ (D f))
      refine ⟨b + y ^ j * d ^ 2 * w - y ^ j * d * z * c, ?_⟩
      change χ f + _ * χ (D f) = _
      rw [hw, ← hc, ← map_mul, ← map_add]
      congr 1
      ring

theorem exists_transport [Algebra.FormallySmooth O A'] (D : Derivation O A' A') {t' : A'} {δ : O[X]}
    (hD : D t' = aeval t' δ) {t ϖ : A} (φ : A' →ₐ[O] A ⧸ Ideal.span {ϖ}) (ht : φ t' = Ideal.Quotient.mk _ t) (j : ℕ) (f' : A') :
    ∃ f : A, ∀ (S : Type) [CommRing S] (e : A →+* S), e ϖ ^ j = 0 → IsUnit (e (aeval t δ)) →
      ∃ α : A' →+* S, (∀ c, α (algebraMap O _ c) = e (algebraMap O _ c)) ∧ α t' = e t ∧
        (∀ g' g, φ g' = Ideal.Quotient.mk _ g → e ϖ ∣ α g' - e g) ∧ e f = e (aeval t δ) ^ (2 * j) * α f' := by
  generalize hd : aeval t δ = d
  let Q : A[X] := X * C (d ^ 2) - C ϖ
  let y := AdjoinRoot.root Q
  let ι : A →ₐ[O] AdjoinRoot Q := IsScalarTower.toAlgHom O A _
  have hι : aeval (ι t) δ = ι d := by rw [aeval_algHom_apply, hd]
  have rel : y * ι d ^ 2 = ι ϖ := by
    have : AdjoinRoot.mk Q (X * C (d ^ 2) - C ϖ) = 0 := AdjoinRoot.mk_self
    rwa [map_sub, map_mul, map_pow, map_pow, sub_eq_zero] at this
  have trunc (j : ℕ) (b : AdjoinRoot Q) : ∃ f z, ι d ^ (2 * j) * b = ι f + y ^ j * z := by
    induction j generalizing b with
    | zero => exact ⟨0, b, by simp⟩
    | succ j ih =>
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
      obtain ⟨f, z, h⟩ := ih (AdjoinRoot.mk Q p.divX)
      have e : AdjoinRoot.mk Q p = y * AdjoinRoot.mk Q p.divX + ι (p.coeff 0) :=
        (congrArg (AdjoinRoot.mk Q) p.X_mul_divX_add).symm
      refine ⟨d ^ (2 * (j + 1)) * p.coeff 0 + ϖ * f, ι d ^ 2 * z, ?_⟩
      simp only [map_add, map_mul, map_pow, e, ← rel]
      linear_combination y * ι d ^ 2 * h
  obtain ⟨ψ, h₁, h₂⟩ := newton D hD (t := ι t) (y := y) ((Ideal.quotientMapₐ _ ι (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton, hι, zero_add, pow_one, rel])).comp φ)
    (by rw [AlgHom.comp_apply, ht]; rfl) j
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (ψ f')
  obtain ⟨f, z, hf⟩ := trunc j b
  refine ⟨f, fun S _ e nil unit => ?_⟩
  obtain ⟨u, hu⟩ := unit.exists_left_inv
  let E : AdjoinRoot Q →+* S := AdjoinRoot.lift e (e ϖ * u ^ 2) (by
    simp only [Q, eval₂_sub, eval₂_mul, eval₂_X, eval₂_C, e.map_pow]
    linear_combination e ϖ * (u * e d + 1) * hu)
  have Ey : E y = e ϖ * u ^ 2 := AdjoinRoot.lift_root _
  have Eι (a : A) : E (ι a) = e a := AdjoinRoot.lift_of _
  have Ej : E y ^ j = 0 := by rw [Ey, mul_pow, nil, zero_mul]
  obtain ⟨α, hα⟩ : ∃ α : A' →+* S, ∀ g b, ψ g = Ideal.Quotient.mk _ b → α g = E b :=
    ⟨(Ideal.Quotient.lift _ E fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
      rw [map_mul, map_mul, map_pow, pow_succ, Ej]; simp).comp ψ.toRingHom, fun g b h => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h, Ideal.Quotient.lift_mk]⟩
  refine ⟨α, fun c => ?_, by rw [hα _ _ h₁, Eι], fun g' g h => ?_, ?_⟩
  · rw [hα _ (algebraMap O _ c) (ψ.commutes c), ← ι.commutes, Eι]
  · obtain ⟨w, hw⟩ := h₂ g' (ι g) (by rw [AlgHom.comp_apply, h]; rfl)
    exact ⟨u ^ 2 * E w, by rw [hα _ _ hw, map_add, map_mul, Eι, Ey]; ring⟩
  · have := congrArg E hf
    simp only [map_add, map_mul, map_pow, Eι, Ej, zero_mul, add_zero] at this
    rw [hα _ _ hb.symm, this]

theorem derivation_eq_zero [IsDomain A] [CharZero A] {M : Type} [AddCommGroup M] [Module A M] [Module O M]
    [IsScalarTower O A M] [Module.IsTorsionFree A M] (E : Derivation O A M) {f : A} (n : ℕ) :
    ∀ Q : A[X], Q.natDegree = n → Q ≠ 0 → (∀ i, E (Q.coeff i) = 0) → Q.eval f = 0 → E f = 0 := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rintro Q rfl ne c root
  have pos : Q.natDegree ≠ 0 := fun h => ne <| by
    rw [eq_C_of_natDegree_eq_zero h] at root ⊢
    simpa using root
  by_cases h : Q.derivative.eval f = 0
  · exact ih _ (natDegree_derivative_lt pos) _ rfl (by simpa using pos) (fun i => by simp [coeff_derivative, c]) h
  · have : E (Q.eval f) = Q.derivative.eval f • E f := by
      rw [derivative_eval, eval_eq_sum, sum_def, sum_def, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [c, mul_smul, Nat.cast_smul_eq_nsmul]
    rw [root, map_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_left h

open KaehlerDifferential in
theorem smul_D [IsDomain A] [CharZero A] [Algebra.FormallySmooth O A] (E : Derivation O A A) {t f : A}
    (h : ∃ Q : A[X], Q ≠ 0 ∧ (∀ i, ∃ p : O[X], aeval t p = Q.coeff i) ∧ Q.eval f = 0) :
    E t • D O A f = E f • D O A t := by
  obtain ⟨Q, ne, c, root⟩ := h
  let F : Derivation O A Ω[A⁄O] := E t • D O A - (LinearMap.toSpanSingleton A _ (D O A t)).compDer E
  have e (f : A) : F f = E t • D O A f - E f • D O A t := rfl
  rw [← sub_eq_zero, ← e]
  refine derivation_eq_zero F _ Q rfl ne (fun i => ?_) root
  obtain ⟨p, hp⟩ := c i
  rw [← hp, F.map_aeval, e, sub_self, smul_zero]

variable (O) in
def Unramified (t d : A) : Prop := ∀ f, ∃ g : A, d • KaehlerDifferential.D O A f = g • KaehlerDifferential.D O A t

theorem Unramified.eq_of_sq {t d : A} (h : Unramified O t d) {α β : A →+* S}
    (hc : ∀ c, α (algebraMap O A c) = β (algebraMap O A c)) (ht : α t = β t) (unit : IsUnit (β d))
    (sq : ∀ f g, (α f - β f) * (α g - β g) = 0) (f : A) : α f = β f := by
  let _ := β.toAlgebra
  let _ := (β.comp (algebraMap O A)).toAlgebra
  have : IsScalarTower O A S := .of_algebraMap_eq' rfl
  let E : Derivation O A S := .mk'
    { toFun f := α f - β f
      map_add' f g := by simp only [map_add]; ring
      map_smul' c f := by
        rw [Algebra.smul_def c f, map_mul, map_mul, hc, ← mul_sub]; rfl } fun f g => by
      change α (f * g) - β (f * g) = β f * (α g - β g) + β g * (α f - β f)
      simp only [map_mul]
      linear_combination sq f g
  obtain ⟨g, hg⟩ := h f
  have := congrArg E.liftKaehlerDifferential hg
  simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D] at this
  change β d * (α f - β f) = β g * (α t - β t) at this
  rwa [ht, sub_self, mul_zero, unit.mul_right_eq_zero, sub_eq_zero] at this

theorem Unramified.ext [Algebra.FiniteType O A] {t d : A} (h : Unramified O t d) {α β : A →+* S}
    (hc : ∀ c, α (algebraMap O A c) = β (algebraMap O A c)) (ht : α t = β t) (unit : IsUnit (β d))
    (near : ∀ f z, IsUnit ((α f - β f) * z + 1)) : α = β := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := O) (A := A)
  let K := Ideal.span ((fun f => α f - β f) '' s)
  have mem (f : A) : α f - β f ∈ K := by
    have hf : f ∈ Algebra.adjoin O (s : Set A) := hs ▸ Algebra.mem_top
    rw [← Ideal.Quotient.eq]
    induction hf using Algebra.adjoin_induction with
    | mem x h => exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨x, h, rfl⟩)
    | algebraMap c => rw [hc]
    | add x y _ _ a b => simp only [map_add, a, b]
    | mul x y _ _ a b => simp only [map_mul, a, b]
  have : K = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot K K (Submodule.fg_span (s.finite_toSet.image _))
      (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) <;> rintro _ ⟨f, -, rfl⟩
    · refine Ideal.Quotient.eq.1 (h.eq_of_sq (α := (Ideal.Quotient.mk (K * K)).comp α) (β := (Ideal.Quotient.mk _).comp β)
        (fun c => congrArg _ (hc c)) (congrArg _ ht) (unit.map (Ideal.Quotient.mk (K * K))) (fun f g => ?_) f)
      simp only [RingHom.comp_apply, ← map_sub, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_mul (mem f) (mem g))
    · exact Ideal.mem_jacobson_bot.2 (near f)
  ext f
  exact sub_eq_zero.1 (this.le (mem f))

end ShtukaTheory.Abelian.Transport
