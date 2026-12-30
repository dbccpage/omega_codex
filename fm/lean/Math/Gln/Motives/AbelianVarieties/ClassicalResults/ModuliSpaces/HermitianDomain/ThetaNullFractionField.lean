import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix
open SiegelFamily (sym siegel)

theorem countable_closure {A : Type} [CommRing A] {s : Set A} (hs : s.Countable) : (Subring.closure s : Set A).Countable := by
  have h : (Algebra.adjoin ℤ s : Set A).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable] at hs ⊢
    exact (Algebra.cardinalMk_adjoin_le ℤ s).trans (sup_le (sup_le Cardinal.mk_le_aleph0 hs) le_rfl)
  exact h.mono ((Subring.closure_le (t := (Algebra.adjoin ℤ s).toSubring)).2 Algebra.subset_adjoin)

theorem fld_of_ring {g : ℕ} (D : Datum g) (A : Type) [CommRing A] [Algebra ℂ A] (act : D.Γ →* (A ≃ₐ[ℂ] A))
    (Q : DyadicVector g → (Fin g → Fin 4) → A) {ι : Type} [Fintype ι] (t : ι → A) (fixed : ∀ γ i, act γ (t i) = t i)
    (integral : ∀ x : A, IsIntegral (Algebra.adjoin ℂ (Set.range t)) x)
    (move : ∀ γ j a c, act γ (Q (j, a) c) = Q (j, γ.1.1 *ᵥ a) c)
    (special : ∃ (ev : A →ₐ[ℂ] ℂ) (k : ℂ), k ≠ 0 ∧ ∀ a c, ev (Q a c) = k * P D.τ₀ (vec ℝ a) c)
    (general : ∀ T : Set A, T.Countable → ∃ τ ∈ siegel g, ∃ (ev : A →ₐ[ℂ] ℂ) (k : ℂ), k ≠ 0 ∧
      (∀ a c, ev (Q a c) = k * P τ (vec ℝ a) c) ∧ ∀ r ∈ T, ev r = 0 → r = 0)
    (degree : ∃ C : ℕ, ∀ x : A, (∀ γ, act γ x = x) → ∃ p : Polynomial (Algebra.adjoin ℂ (Set.range t)), p ≠ 0 ∧
      p.natDegree ≤ C ∧ Polynomial.aeval x p = 0) : Nonempty (Fld D) := by
  classical
  have : Nontrivial A := by
    obtain ⟨ev, -⟩ := special
    exact ev.toRingHom.domain_nontrivial
  have : NoZeroDivisors A := ⟨fun {a b} h => by
    obtain ⟨-, -, ev, -, -, -, H⟩ := general {a, b} (Set.toFinite _).countable
    have := congrArg ev h
    rw [map_mul, map_zero, mul_eq_zero] at this
    exact this.imp (H a (by simp)) (H b (by simp))⟩
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  let L := FractionRing A
  let i : A →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ A L
  have hi : Function.Injective i := IsFractionRing.injective A L
  let e : A ≃ₐ[ℂ] i.range := AlgEquiv.ofInjective i hi
  let act' : D.Γ →* (L ≃ₐ[ℂ] L) := (IsFractionRing.fieldEquivOfAlgEquivHom ℂ L).comp act
  have hact (γ x) : act' γ (i x) = i (act γ x) := IsFractionRing.fieldEquivOfAlgEquiv_algebraMap ℂ L L (act γ) x
  let s : Finset L := Finset.univ.image fun k => i (t k)
  have hs : Algebra.adjoin ℂ (s : Set L) = (Algebra.adjoin ℂ (Set.range t)).map i := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]; simp [s, Function.comp_def]
  let φ : Algebra.adjoin ℂ (Set.range t) →ₐ[ℂ] Algebra.adjoin ℂ (s : Set L) :=
    (i.comp (Subalgebra.val _)).codRestrict _ fun x => by rw [hs]; exact ⟨x, x.2, rfl⟩
  have hφ : Function.Injective φ := fun a b h => Subtype.ext (hi (congrArg Subtype.val h))
  have fx (γ) (x : A) (hx : x ∈ Algebra.adjoin ℂ (Set.range t)) : act γ x = x := by
    have : Algebra.adjoin ℂ (Set.range t) ≤ AlgHom.equalizer (act γ : A →ₐ[ℂ] A) (AlgHom.id ℂ A) :=
      Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact fixed γ k)
    exact this hx
  refine ⟨{ L := L, act := act', R := i.range, Q := fun a c => e (Q a c), s := s, sub := ?_, fixed := ?_, integral := ?_,
            frac := ?_, move := ?_, special := ?_, general := ?_, degree := ?_ }⟩
  · intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨_, rfl⟩
  · intro γ x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hact, fixed]
  · rintro _ ⟨x, rfl⟩
    exact (integral x).map_of_comp_eq φ.toRingHom i.toRingHom rfl
  · intro x
    obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective A x
    exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h.symm⟩
  · intro γ j a c
    exact (hact γ _).trans (congrArg i (move γ j a c))
  · obtain ⟨ev, k, hk, h⟩ := special
    exact ⟨ev.comp e.symm, k, hk, fun a c => by simpa using h a c⟩
  · obtain ⟨τ, hτ, ev, k, hk, h, h'⟩ := general _
      ((countable_closure (Set.countable_range (Function.uncurry fun a c => e (Q a c)))).image e.symm)
    refine ⟨τ, hτ, ev.comp e.symm, k, hk, fun a c => by simpa using h a c, fun a ha b hb hab => ?_⟩
    have := h' _ ⟨a - b, sub_mem ha hb, rfl⟩ (by rw [map_sub, map_sub]; exact sub_eq_zero.2 hab)
    rw [map_sub, sub_eq_zero] at this
    exact e.symm.injective this
  · obtain ⟨C, hC⟩ := degree
    refine ⟨C, fun x hx => ?_⟩
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective A x
    obtain ⟨r, hr, b', hb'⟩ := (integral b).isAlgebraic.exists_nonzero_dvd hb
    have hb0 : i b ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (hi (h.trans (map_zero i).symm))
    have key : i r * x = i (a * b') := by
      have h1 : (r : A) = b * b' := hb'
      have h2 : x = i a / i b := h.symm
      rw [h1, h2, map_mul, map_mul, mul_right_comm, mul_div_cancel₀ _ hb0]
    obtain ⟨p, hp, hd, hz⟩ := hC (a * b') fun γ => hi (by rw [← hact, ← key, map_mul, hact, hx, fx γ _ r.2])
    have hr' : φ r ≠ 0 := fun h => hr (hφ (h.trans (map_zero φ).symm))
    have hq : (Polynomial.C (φ r) * Polynomial.X).natDegree = 1 := Polynomial.natDegree_C_mul_X _ hr'
    refine ⟨(p.map φ.toRingHom).comp (Polynomial.C (φ r) * Polynomial.X), ?_, ?_, ?_⟩
    · rw [Ne, Polynomial.comp_eq_zero_iff]
      rintro (h | ⟨-, h⟩)
      · exact hp ((Polynomial.map_eq_zero_iff hφ).1 h)
      · rw [h, Polynomial.natDegree_C] at hq; exact zero_ne_one hq
    · rw [Polynomial.natDegree_comp, hq, mul_one]
      exact Polynomial.natDegree_map_le.trans hd
    · rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      have h1 : algebraMap _ L (φ r) * x = i.toRingHom (a * b') := key
      have h2 := congrArg i.toRingHom hz
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at h2
      rw [h1, Polynomial.aeval_def, Polynomial.eval₂_map]
      exact h2

end AbelianMotives.ClassicalResults₂.HalfTwist₂
