import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian MvPolynomial Pre
open Curves (Analytic')
open scoped Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g}

namespace Link
variable (k : Link X)

theorem hom_ext {S : Type} [CommRing S] {α β : k.R →+* S} (h : ∀ i, α (k.co (some i)) = β (k.co (some i))) : α = β := by
  have h1 : α (aeval (k.co ∘ some) k.f) = β (aeval (k.co ∘ some) k.f) := by
    induction k.f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X, Function.comp, h]
  have a := congrArg α k.inv
  have b := congrArg β k.inv
  rw [map_mul, map_one] at a b
  rw [h1] at a
  have h2 (i) : α (k.co i) = β (k.co i) := by
    cases i with
    | some i => exact h i
    | none => linear_combination β (k.co none) * a - α (k.co none) * b
  ext r
  obtain ⟨q, rfl⟩ := k.surj r
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, h2]

theorem exists_integral {v : AbsoluteValue Qbar ℝ} (ω : k.R →+* Qbar) (h : ∀ i, v (ω (k.co i)) ≤ 1) :
    ∃ φ : k.R →+* integers v, (integers v).subtype.comp φ = ω := by
  refine ⟨ω.codRestrict _ fun r => ?_, rfl⟩
  obtain ⟨q, rfl⟩ := k.surj r
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X]; exact mul_mem hp (Subring.subset_closure (h i))

def ev (φ : k.R →+* Qbar) : MvPolynomial (Option (Fin X.m)) ℚ →+* Qbar := (aeval (φ ∘ k.co)).toRingHom

theorem ev_comp (φ : k.R →+* Qbar) :
    (k.ev φ).comp (MvPolynomial.map (Int.castRingHom ℚ)) = φ.comp (aeval (R := ℤ) k.co).toRingHom := by
  refine ringHom_ext' (Subsingleton.elim _ _) fun i => ?_
  simp [ev]

theorem exists_lift {σ : Type} (G : MvPolynomial σ k.R) : ∃ G' : MvPolynomial σ (MvPolynomial (Option (Fin X.m)) ℚ),
    G'.support ⊆ G.support ∧ ∀ (φ : k.R →+* Qbar) (S : Type) [CommRing S] (e : Qbar →+* S) (y : σ → S),
      eval₂ (e.comp (k.ev φ)) y G' = eval₂ (e.comp φ) y G := by
  classical
  choose s hs using k.surj
  refine ⟨∑ d ∈ G.support, monomial d (MvPolynomial.map (Int.castRingHom ℚ) (s (G.coeff d))), fun d hd => ?_,
    fun φ S _ e y => ?_⟩
  · by_contra h
    apply mem_support_iff.1 hd
    rw [coeff_sum]
    exact Finset.sum_eq_zero fun c hc => by rw [coeff_monomial, ite_eq_right (by rintro rfl; exact h hc)]
  · conv_rhs => rw [G.as_sum]
    rw [eval₂_sum, eval₂_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have : k.ev φ (MvPolynomial.map (Int.castRingHom ℚ) (s (G.coeff d))) = φ (G.coeff d) :=
      (RingHom.congr_fun (k.ev_comp φ) _).trans (congrArg φ (hs _))
    rw [eval₂_monomial, eval₂_monomial, RingHom.comp_apply, RingHom.comp_apply, this]

theorem exists_monic {δ : k.R[X]} (h : δ.Monic) : ∃ δ' : Polynomial (MvPolynomial (Option (Fin X.m)) ℚ),
    δ'.Monic ∧ ∀ φ : k.R →+* Qbar, δ'.map (k.ev φ) = δ.map φ := by
  obtain ⟨q, rfl, -, hq⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := (aeval (R := ℤ) k.co).toRingHom) k.surj δ) h
  exact ⟨q.map (MvPolynomial.map (Int.castRingHom ℚ)), hq.map _, fun φ => by
    rw [Polynomial.map_map, Polynomial.map_map, k.ev_comp]⟩

theorem aeval_f (x : Fin X.m → Qbar) : aeval x (MvPolynomial.map (Int.castRingHom ℚ) k.f) = aeval x k.f :=
  aeval_map_algebraMap ℚ x k.f

theorem coord_eq (P : Patch X) (h : P.f = MvPolynomial.map (Int.castRingHom ℚ) k.f) (φ : k.R →+* Qbar) :
    P.coord (φ ∘ k.co ∘ some) = φ ∘ k.co := by
  funext i
  cases i with
  | some i => rfl
  | none =>
    have a := congrArg φ k.inv
    have b : φ (aeval (k.co ∘ some) k.f) = aeval (φ ∘ k.co ∘ some) k.f := by
      induction k.f using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, hp, aeval_X, Function.comp_apply]
    rw [map_mul, map_one, b] at a
    change (aeval (φ ∘ k.co ∘ some) P.f)⁻¹ = φ (k.co none)
    rw [h, k.aeval_f]
    exact (eq_inv_of_mul_eq_one_left a).symm

theorem ev_eq (P : Patch X) (h : P.f = MvPolynomial.map (Int.castRingHom ℚ) k.f) (φ : k.R →+* Qbar) :
    P.ev (φ ∘ k.co ∘ some) = k.ev φ := by
  rw [Patch.ev, k.coord_eq P h, ev]

end Link

theorem dvd_of_abs_le {v : AbsoluteValue Qbar ℝ} {a b : integers v} (h : v b ≤ v a) : a ∣ b := by
  by_cases h0 : (a : Qbar) = 0
  · rw [h0, map_zero] at h
    have : b = 0 := Subtype.ext (v.eq_zero.1 (le_antisymm h (v.nonneg _)))
    exact this ▸ dvd_zero a
  · refine ⟨⟨b / a, Subring.subset_closure ?_⟩, Subtype.ext ?_⟩
    · change v _ ≤ 1
      rw [map_div₀]
      exact div_le_one_of_le₀ h (v.nonneg _)
    · change (b : Qbar) = a * (b / a)
      field_simp

theorem isHomogeneous_of_support {σ A B : Type} [CommRing A] [CommRing B] {G : MvPolynomial σ A} {G' : MvPolynomial σ B} {m : ℕ}
    (h : G'.support ⊆ G.support) (hG : G.IsHomogeneous m) : G'.IsHomogeneous m :=
  fun _ hd => hG (mem_support_iff.1 (h (mem_support_iff.2 hd)))

theorem totalDegree_le_of_support {σ A B : Type} [CommRing A] [CommRing B] {G : MvPolynomial σ A} {G' : MvPolynomial σ B}
    (h : G'.support ⊆ G.support) : G'.totalDegree ≤ G.totalDegree := Finset.sup_mono h

theorem mulAt_of_mulForms (k : Ready X) (h : MulForms k.M g) (φ : k.R →+* Qbar) (e : Qbar →+* ℂ) :
    (k.unif (e.comp φ)).MulAt e := fun N hN => by
  obtain ⟨f, Q, hf, hQ, H⟩ := h k.s _ k.unif (e.comp φ) N hN k.norm
  refine ⟨fun i => C (φ f)⁻¹ * MvPolynomial.map φ (Q i), fun i => ⟨((hQ i).map φ).C_mul _, fun z => ?_⟩⟩
  rw [eval₂_mul, eval₂_C, eval₂_map, ← H _ hf i z, map_inv₀]
  exact (inv_mul_cancel_left₀ hf _).symm

theorem real_in {R : Type} [CommRing R] {n : ℕ} {M : Pre R n} (hM : M.IsModel g) {s : M.Setup g} {φ : R →+* Qbar}
    {tor : (HomologyBasisIndex g → ℚ_[ℓ]) →+ M.Pt φ} {C : Tower ℓ g (n + 1)} (c : s.Real tor C) :
    s.IsOnAffineCurve ((algebraMap Qbar C.A).comp φ) c.p :=
  ⟨(hM.has_on c.lim.fits.1).2, c.lim.fits.2⟩

theorem lPatch_of (hDelta : All fun M g => HasDelta M g) (hParameter : All fun M g => HasParameter M g)
    (hRelations : All fun M g => HasRelations M g) (hReal : All fun M g => HasReal M g ℓ)
    (hGeneric : All fun M g => RealGeneric M g ℓ) (hReduces : All fun M g => RealReduces M g ℓ)
    (hCongruent : All fun M g => RealCongruent M g ℓ) (hAnalytic : All fun M g => RealAnalytic M g ℓ)
    (hMul : All fun M g => MulForms M g) : LPatch ℓ := by
  intro g X k
  have hM := k.model
  obtain ⟨δ, hδ⟩ := hDelta _ _ _ _ hM k.s
  obtain ⟨δ', hm, hδ'⟩ := k.exists_monic hδ.1
  have (x : Fin X.m → Qbar) : ∃ C : Tower ℓ g (k.n + 1), X.IsPointOfBase x ∧ aeval x (MvPolynomial.map (Int.castRingHom ℚ) k.f) ≠ 0 →
      ∃ φ : k.R →+* Qbar, φ ∘ k.co ∘ some = x ∧ Nonempty (k.s.Real (k.tor φ) C) := by
    by_cases h : X.IsPointOfBase x ∧ aeval x (MvPolynomial.map (Int.castRingHom ℚ) k.f) ≠ 0
    · obtain ⟨φ, hφ⟩ := k.lifts x h.1 (k.aeval_f x ▸ h.2)
      obtain ⟨C, hC⟩ := hReal _ _ _ _ hM k.s φ _ (k.tate φ)
      exact ⟨C, fun _ => ⟨φ, hφ, hC⟩⟩
    · exact ⟨{ A := Qbar, y := 0, taylor := Algebra.ofId _ _, deck := fun _ => 1 }, fun h' => (h h').elim⟩
  choose tower ht using this
  let P : Patch X := ⟨MvPolynomial.map (Int.castRingHom ℚ) k.f, k.n + 1, k.d, ℓ + 1, tower, δ'⟩
  have hev := k.ev_eq P rfl
  have hmap (φ : k.R →+* Qbar) : P.δ.map (P.ev (φ ∘ k.co ∘ some)) = δ.map φ := by rw [hev]; exact hδ' φ
  have hint {p v} (ω : k.R →+* Qbar) (h : P.Good p v (ω ∘ k.co ∘ some)) :
      p ≠ ℓ ∧ ∃ φ : k.R →+* integers v, (integers v).subtype.comp φ = ω :=
    ⟨(Nat.lt_of_succ_le h.large).ne', k.exists_integral ω fun i => by
      have := h.integral i
      rwa [k.coord_eq P rfl] at this⟩
  refine ⟨P, ⟨hm, fun {x} hx => ?_, fun {x} hx => ?_, fun {p v x} j hx => ?_, fun {p v x x'} j ϖ hx hx' h1 h2 => ?_,
    fun i => ?_, ?_, ?_⟩, rfl⟩
  · obtain ⟨φ, rfl, -⟩ := ht x hx
    rw [← Polynomial.coeff_map, hmap, Polynomial.coeff_map]
    exact (hδ.2.1.map φ).ne_zero
  · obtain ⟨φ, rfl, ⟨c⟩⟩ := ht x hx
    rw [hmap]
    exact hGeneric _ _ _ _ hM k.s φ _ _ c _ δ (k.count φ) hδ
  · obtain ⟨ω, rfl, ⟨c⟩⟩ := ht x hx.mem
    obtain ⟨hp, φ, hφ⟩ := hint ω hx
    exact hReduces _ _ _ _ hM k.s p v φ ω _ _ c j _ hx.prime hp hφ (k.count ω)
  · obtain ⟨ω, rfl, ⟨c⟩⟩ := ht x hx.mem
    obtain ⟨ω', rfl, ⟨c'⟩⟩ := ht x' hx'.mem
    obtain ⟨hp, φ, hφ⟩ := hint ω hx
    obtain ⟨-, φ', hφ'⟩ := hint ω' hx'
    refine hCongruent _ _ _ _ hM k.s p v φ φ' ω ω' _ _ _ _ c c' _ j ϖ hx.prime hp hφ hφ'
      (k.red φ φ' ω ω' hx.prime hp hφ hφ') h1 fun r => ?_
    have : (Ideal.Quotient.mk (Ideal.span {ϖ})).comp φ = (Ideal.Quotient.mk (Ideal.span {ϖ})).comp φ' :=
      k.hom_ext fun i => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (dvd_of_abs_le (by
        have := h2 i
        rw [← hφ, ← hφ'] at this
        exact this)))
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (RingHom.congr_fun this r))
  · obtain ⟨G, H, h⟩ := hParameter _ _ _ _ hM k.s i
    obtain ⟨G', -, hG⟩ := k.exists_lift G
    choose H' _ hH using fun a b => k.exists_lift (H a b)
    refine ⟨G', H', fun x hx => ?_⟩
    obtain ⟨φ, rfl, ⟨c⟩⟩ := ht x hx
    have := h _ _ _ (real_in hM c)
    simp only [← c.y, ← hG, ← hH, ← hev] at this
    exact this
  · obtain ⟨m, h⟩ := hRelations _ _ _ _ hM k.s
    refine ⟨m, fun i => ?_⟩
    obtain ⟨G, H, h1, h2, h⟩ := h i
    obtain ⟨G', sG, hG⟩ := k.exists_lift G
    obtain ⟨H', sH, hH⟩ := k.exists_lift H
    refine ⟨G', H', (totalDegree_le_of_support sG).trans h1, (totalDegree_le_of_support sH).trans h2, fun x hx => ?_⟩
    obtain ⟨φ, rfl, ⟨c⟩⟩ := ht x hx
    have := h _ _ _ (real_in hM c)
    simp only [← c.y, ← hG, ← hH, ← hev] at this
    exact this
  · obtain ⟨m, Q, G, h1, h2, h⟩ := k.doubling
    choose Q' sQ hQ using fun a => k.exists_lift (Q a)
    choose G' sG hG using fun a b => k.exists_lift (G a b)
    refine ⟨m, Q', G', fun i => isHomogeneous_of_support (sQ i) (h1 i),
      fun a b => isHomogeneous_of_support (sG a b) (h2 a b), fun x e hx => ?_⟩
    obtain ⟨φ, rfl, ⟨c⟩⟩ := ht x hx
    have key := hAnalytic _ _ _ _ hM k.s φ _ _ c e _ (k.unif (e.comp φ)) _ δ (k.norm _) (k.betti φ e) hδ
      (mulAt_of_mulForms k (hMul _ _ _ _ hM) φ e)
    rw [← hmap] at key
    obtain ⟨T, hT⟩ := key
    refine ⟨T, fun i z => ?_⟩
    have hT' (z) : k.s.Y (e.comp φ) ((k.unif (e.comp φ)).θ · z) = (T.θ · z) := funext fun i => (hT i z).symm
    have := h (e.comp φ) (by simp) i z
    simp only [hT', map_one, one_mul, ← hQ, ← hG, ← hev] at this
    exact this

end AbelianMotives.ClassicalResults₂.Cv
