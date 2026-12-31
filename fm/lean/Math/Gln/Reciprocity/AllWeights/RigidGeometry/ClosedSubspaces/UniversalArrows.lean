import Mathlib

open CategoryTheory

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Inclusion

theorem ker_aux {T W W' A : Type*} [CommRing T] [CommRing W] [CommRing W'] [CommRing A] (τ : T →* W) (θ : W →+* A)
    (φ : W →+* W') (K : T → Prop) (𝔞 : Ideal A) (P : W) (t : T) (q : A)
    (hτ : ∀ e, IsIdempotentElem e → τ (1 - e) = 1 - τ e)
    (hs : ∀ w, φ w = 0 → ∃ x y, K x ∧ φ y = 0 ∧ w = τ x + P * y)
    (h : ∀ x, K x → ∀ m : ℕ, ∃ ε, IsIdempotentElem ε ∧ (∃ j : ℕ, q ^ j * θ (τ ε) ∈ 𝔞) ∧ t ^ m ∣ (1 - ε) * x)
    (J : Ideal W) (m : ℕ) (ht : τ t ^ m ∈ J) (n : ℕ) (w : W) (hw : φ w = 0) :
    ∃ ε, IsIdempotentElem ε ∧ (∃ j : ℕ, q ^ j * θ (τ ε) ∈ 𝔞) ∧ ∃ y, (1 - τ ε) * w - P ^ n * y ∈ J := by
  induction n generalizing w with
  | zero =>
    have h0 : τ 0 = 0 := by simpa using hτ 1 .one
    exact ⟨0, .zero, ⟨0, by simp [h0]⟩, w, by simp [h0]⟩
  | succ n ih =>
    obtain ⟨x, y, hx, hy, rfl⟩ := hs w hw
    obtain ⟨a, ha, ⟨i, hi⟩, r, hr⟩ := h x hx m
    obtain ⟨b, hb, ⟨j, hj⟩, z, hz⟩ := ih y hy
    have hab := ha.one_sub.mul hb.one_sub
    have e : τ (1 - (1 - a) * (1 - b)) = 1 - (1 - τ a) * (1 - τ b) := by rw [hτ _ hab, map_mul, hτ a ha, hτ b hb]
    have hr' : (1 - τ a) * τ x ∈ J := by
      rw [← hτ a ha, ← map_mul, hr, map_mul, map_pow]
      exact J.mul_mem_right _ ht
    refine ⟨1 - (1 - a) * (1 - b), hab.one_sub, ⟨i + j, ?_⟩, (1 - τ a) * z, ?_⟩
    · convert 𝔞.add_mem (𝔞.mul_mem_left (q ^ j) hi) (𝔞.mul_mem_left (q ^ i * (1 - θ (τ a))) hj) using 1
      rw [e]
      simp only [map_sub, map_mul, map_one]
      ring
    · convert J.add_mem (J.mul_mem_left (1 - τ b) hr') (J.mul_mem_left (P * (1 - τ a)) hz) using 1
      rw [e]
      ring

theorem pow_mem {W : Type*} [CommRing W] (P u : W) (k n : ℕ) :
    u ^ (k + n) ∈ Ideal.span {P - u} ^ k ⊔ Ideal.span {P ^ n} := by
  rw [← Ideal.span_singleton_pow]
  refine Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow ?_ _)
  have := Ideal.sub_mem _ (Ideal.mem_sup_right (S := Ideal.span {P - u}) (Ideal.mem_span_singleton_self P))
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (P - u)))
  simpa using this

theorem ker_mod {T W W' A : Type*} [CommRing T] [CommRing W] [CommRing W'] [CommRing A] (τ : T →* W) (θ : W →+* A)
    (φ : W →+* W') (hφ : Function.Surjective φ) (K : T → Prop) (𝔞 : Ideal A) (P : W) (t : T) (q : A)
    (hτ : ∀ e, IsIdempotentElem e → τ (1 - e) = 1 - τ e)
    (hs : ∀ w, φ w = 0 → ∃ x y, K x ∧ φ y = 0 ∧ w = τ x + P * y)
    (h : ∀ x, K x → ∀ m : ℕ, ∃ ε, IsIdempotentElem ε ∧ (∃ j : ℕ, q ^ j * θ (τ ε) ∈ 𝔞) ∧ t ^ m ∣ (1 - ε) * x)
    (k n : ℕ) (w : W) (hw : φ w ∈ Ideal.span {φ (P - τ t)} ^ k ⊔ Ideal.span {φ P ^ n}) :
    ∃ ε, IsIdempotentElem ε ∧ (∃ j : ℕ, q ^ j * θ (τ ε) ∈ 𝔞) ∧
      (1 - τ ε) * w ∈ Ideal.span {P - τ t} ^ k ⊔ Ideal.span {P ^ n} := by
  have hm : φ w ∈ (Ideal.span {P - τ t} ^ k ⊔ Ideal.span {P ^ n}).map φ := by
    rwa [Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, map_pow]
  obtain ⟨v, hv, e⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).1 hm
  obtain ⟨ε, h1, h2, y, h3⟩ := ker_aux τ θ φ K 𝔞 P t q hτ hs h _ (k + n) (pow_mem P (τ t) k n) n (w - v)
    (by rw [map_sub, e, sub_self])
  refine ⟨ε, h1, h2, ?_⟩
  convert Ideal.add_mem _ (Ideal.add_mem _ h3 (Ideal.mul_mem_left _ (1 - τ ε) hv))
    (Ideal.mem_sup_right (Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self (P ^ n)))) using 1
  ring

theorem exists_adj {C D : Type*} [Category C] [Category D] (G : D ⥤ C) (Q : ∀ (c : C) (d : D), (c ⟶ G.obj d) → Prop)
    (h : ∀ c, ∃ (d : D) (η : c ⟶ G.obj d), Q c d η ∧ ∀ (d' : D) (b : c ⟶ G.obj d'), ∃! b' : d ⟶ d', η ≫ G.map b' = b) :
    ∃ (L : C ⥤ D) (adj : L ⊣ G), ∀ c, Q c (L.obj c) (adj.unit.app c) := by
  choose F η hQ hη using h
  let e : ∀ c d, (F c ⟶ d) ≃ (c ⟶ G.obj d) := fun c d =>
    Equiv.ofBijective (fun b => η c ≫ G.map b) ((Function.bijective_iff_existsUnique _).2 (hη c d))
  have he : ∀ c d d' (g : d ⟶ d') (b : F c ⟶ d), e c d' (b ≫ g) = e c d b ≫ G.map g := fun c d d' g b => by
    change η c ≫ G.map (b ≫ g) = (η c ≫ G.map b) ≫ G.map g
    rw [G.map_comp, Category.assoc]
  refine ⟨Adjunction.leftAdjointOfEquiv e he, Adjunction.adjunctionOfEquivLeft e he, fun c => ?_⟩
  have : η c ≫ G.map (𝟙 (F c)) = η c := by rw [G.map_id, Category.comp_id]
  change Q c (F c) (η c ≫ G.map (𝟙 (F c)))
  rw [this]
  exact hQ c

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Inclusion
