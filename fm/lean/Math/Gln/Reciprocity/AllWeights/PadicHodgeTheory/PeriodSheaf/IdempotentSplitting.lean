import Mathlib

set_option maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.OntoA

theorem glue {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : R →+* S) (h : R →+* T)
    (hb : Function.Bijective (g.prod h)) {W Y : Scheme.{0}} (π : W ⟶ Y) (y : Spec (.of R) ⟶ Y)
    (a : Spec (.of S) ⟶ W) (b : Spec (.of T) ⟶ W) (ha : a ≫ π = Spec.map (CommRingCat.ofHom g) ≫ y)
    (hb' : b ≫ π = Spec.map (CommRingCat.ofHom h) ≫ y) :
    ∃ s : Spec (.of R) ⟶ W, Spec.map (CommRingCat.ofHom g) ≫ s = a ∧ s ≫ π = y := by
  have : IsIso (CommRingCat.ofHom (g.prod h)) := (ConcreteCategory.isIso_iff_bijective _).2 hb
  obtain ⟨E, hE⟩ : ∃ E, E = coprodSpec S T ≫ Spec.map (CommRingCat.ofHom (g.prod h)) := ⟨_, rfl⟩
  have : IsIso E := by rw [hE]; infer_instance
  have e₁ : coprod.inl ≫ E = Spec.map (CommRingCat.ofHom g) := by
    rw [hE, ← Category.assoc, coprodSpec_inl, ← Spec.map_comp]; rfl
  have e₂ : coprod.inr ≫ E = Spec.map (CommRingCat.ofHom h) := by
    rw [hE, ← Category.assoc, coprodSpec_inr, ← Spec.map_comp]; rfl
  refine ⟨inv E ≫ coprod.desc a b, ?_, ?_⟩
  · rw [← e₁, Category.assoc, IsIso.hom_inv_id_assoc, coprod.inl_desc]
  · rw [Category.assoc, IsIso.inv_comp_eq]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, ha, ← e₁, Category.assoc]
    · rw [coprod.inr_desc_assoc, hb', ← e₂, Category.assoc]

theorem bijective_prod {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) {e : R} (he : IsIdempotentElem e)
    (surj : Function.Surjective g) (one : g e = 1) (ker : ∀ x, g x = 0 → e * x = 0) :
    Function.Bijective (g.prod (Ideal.Quotient.mk (Ideal.span {e}))) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h₁ := ker x (congrArg Prod.fst hx)
    have h₂ : Ideal.Quotient.mk (Ideal.span {e}) x = 0 := congrArg Prod.snd hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h₂)
    rwa [← mul_assoc, he.eq] at h₁
  · rintro ⟨s, t⟩
    obtain ⟨a, rfl⟩ := surj s
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective t
    have h₀ : Ideal.Quotient.mk (Ideal.span {e}) e = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self e)
    refine ⟨e * a + (1 - e) * b, Prod.ext ?_ ?_⟩
    · simp [one]
    · simp [h₀]

theorem of_ker {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) {e : R} (he : IsIdempotentElem e)
    (ker : RingHom.ker g = Ideal.span {1 - e}) : g e = 1 ∧ ∀ x, g x = 0 → e * x = 0 := by
  constructor
  · have : g (1 - e) = 0 := by
      rw [← RingHom.mem_ker, ker]; exact Ideal.mem_span_singleton_self _
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this.symm
  · intro x hx
    rw [← RingHom.mem_ker, ker] at hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hx
    rw [← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul]

theorem ker_eq {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) {e : R} (one : g e = 1)
    (ker : ∀ x, g x = 0 → e * x = 0) : RingHom.ker g = Ideal.span {1 - e} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hx
    exact ⟨x, by rw [sub_mul, one_mul, ker x hx, sub_zero]⟩
  · rintro ⟨r, rfl⟩
    rw [map_mul, map_sub, map_one, one, sub_self, zero_mul]

theorem bijective_away {A A' P P' : Type} [CommRing A] [CommRing A'] [CommRing P] [CommRing P'] [Algebra A P] [Algebra A' P']
    (w : A) (w' : A') [IsLocalization.Away w P] [IsLocalization.Away w' P'] (u : A →+* A') (hw : u w = w') (G : P →+* P')
    (hG : ∀ x, G (algebraMap A P x) = algebraMap A' P' (u x)) {ε : A} (hε : IsIdempotentElem ε)
    (surj : Function.Surjective u) (ker : RingHom.ker u = Ideal.span {1 - ε}) :
    Function.Bijective (G.prod (Ideal.Quotient.mk (Ideal.span {algebraMap A P ε}))) := by
  obtain ⟨h₁, h₀⟩ := of_ker u hε ker
  have hu : IsUnit (algebraMap A P w) := IsLocalization.Away.algebraMap_isUnit w
  have hu' : IsUnit (algebraMap A' P' w') := IsLocalization.Away.algebraMap_isUnit w'
  refine bijective_prod G (hε.map _) (fun z => ?_) (by rw [hG, h₁, map_one]) (fun x hx => ?_)
  · obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj w' z
    obtain ⟨a, rfl⟩ := surj b
    obtain ⟨v, hv⟩ := (hu.pow n).exists_right_inv
    refine ⟨algebraMap A P a * v, ?_⟩
    rw [map_mul, hG, ← hb, ← hw, ← hG, ← map_pow, mul_assoc, ← map_mul, hv, map_one, mul_one]
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj w x
    have h₂ : algebraMap A' P' (u a) = algebraMap A' P' 0 := by rw [← hG, ← ha, map_mul, hx, zero_mul, map_zero]
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq w' h₂
    have h₃ := congrArg (algebraMap A P) (h₀ (w ^ m * a) (by rw [map_mul, map_pow, hw, hm, mul_zero]))
    rw [map_mul, map_mul, map_pow, ← ha, map_zero] at h₃
    refine ((hu.pow m).mul (hu.pow n)).mul_right_eq_zero.1 ?_
    rw [← h₃]; ring

theorem teichmuller_mul_eq_zero (p : ℕ) [Fact p.Prime] {T T' : Type} [CommRing T] [CommRing T'] (g : T →+* T') {τ : T}
    (hτ : IsIdempotentElem τ) (ker : ∀ x, g x = 0 → τ * x = 0) (x : WittVector p T) (hx : WittVector.map g x = 0) :
    WittVector.teichmuller p τ * x = 0 := by
  have h₁ : WittVector.map g (WittVector.teichmuller p τ * x) = 0 := by rw [map_mul, hx, mul_zero]
  have h₂ : WittVector.map (Ideal.Quotient.mk (Ideal.span {τ})) (WittVector.teichmuller p τ * x) = 0 := by
    rw [map_mul, WittVector.map_teichmuller, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self τ),
      WittVector.teichmuller_zero, zero_mul]
  ext n
  have k₁ := congrArg (fun z => z.coeff n) h₁
  have k₂ := congrArg (fun z => z.coeff n) h₂
  simp only [WittVector.map_coeff, WittVector.zero_coeff] at k₁ k₂ ⊢
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 k₂)
  have k₃ := ker _ k₁
  rwa [hr, ← mul_assoc, hτ.eq, ← hr] at k₃

theorem mul_mem_of_map_mem {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) {e : R} (surj : Function.Surjective g)
    (ker : ∀ x, g x = 0 → e * x = 0) (I : Ideal R) (x : R) (hx : g x ∈ I.map g) : e * x ∈ I := by
  obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective g surj).1 hx
  have := ker (x - y) (by rw [map_sub, hxy, sub_self])
  rw [mul_sub, sub_eq_zero] at this
  rw [this]
  exact I.mul_mem_left e hy

theorem mem_of_natCast_mul (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (φ : ℤ_[p] →+* R) (I : Ideal R)
    (hI : ∀ x, (p : R) * x ∈ I → x ∈ I) {n : ℕ} (hn : n ≠ 0) (x : R) (hx : (n : R) * x ∈ I) : x ∈ I := by
  have hp : p.Prime := Fact.out
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hu : IsUnit (m : R) := by
    have := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.coprime_iff_not_dvd.2 hm))).map φ
    rwa [map_natCast] at this
  have key : ∀ (v : ℕ) (y : R), (p : R) ^ v * y ∈ I → y ∈ I := by
    intro v
    induction v with
    | zero => intro y hy; simpa using hy
    | succ v ih => intro y hy; exact hI y (ih _ (by rwa [← mul_assoc, ← pow_succ]))
  rw [Nat.cast_mul, Nat.cast_pow, mul_assoc] at hx
  exact (I.unit_mul_mem_iff_mem hu).1 (key v _ hx)

theorem idempotent_of_pow {R S : Type} [CommRing R] [CommRing S] (θ : R →+* S) {k : ℕ} (hk : 0 < k) (x : R)
    (hx : IsIdempotentElem (Ideal.Quotient.mk (RingHom.ker θ ^ k) x)) : IsIdempotentElem (θ x) := by
  have h : x * x - x ∈ RingHom.ker θ ^ k := Ideal.Quotient.eq.1 hx.eq
  have h' := Ideal.pow_le_self hk.ne' h
  rw [RingHom.mem_ker, map_sub, map_mul, sub_eq_zero] at h'
  exact h'

theorem mk_eq_of_idempotent {R S : Type} [CommRing R] [CommRing S] (θ : R →+* S) (k : ℕ) (x y : R)
    (hx : IsIdempotentElem (Ideal.Quotient.mk (RingHom.ker θ ^ k) x))
    (hy : IsIdempotentElem (Ideal.Quotient.mk (RingHom.ker θ ^ k) y)) (h : θ x = θ y) :
    Ideal.Quotient.mk (RingHom.ker θ ^ k) x = Ideal.Quotient.mk (RingHom.ker θ ^ k) y := by
  refine eq_of_isNilpotent_sub_of_isIdempotentElem hx hy ⟨k, ?_⟩
  rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (by rw [RingHom.mem_ker, map_sub, h, sub_self]) k

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.OntoA
