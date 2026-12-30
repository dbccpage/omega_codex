import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial Pre

variable {R S : Type} [CommRing R] [CommRing S] {g n : ℕ} {M : Pre R n}

theorem eval₂_add_of_mul_eq_zero {ι : Type} [Fintype ι] (φ : R →+* S) (p v : ι → S) (hv : ∀ k l, v k * v l = 0)
    (F : MvPolynomial ι R) : eval₂ φ (p + v) F = eval₂ φ p F + ∑ i, eval₂ φ p (pderiv i F) * v i := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp only [eval₂_add, map_add, hF, hG, add_mul, Finset.sum_add_distrib]; ring
  | mul_X F k hF =>
    have h0 : (∑ i, eval₂ φ p (pderiv i F) * v i) * v k = 0 := by simp [Finset.sum_mul, mul_assoc, hv]
    have h1 : ∑ i, eval₂ φ p (pderiv i (F * X k)) * v i = (∑ i, eval₂ φ p (pderiv i F) * v i) * p k + eval₂ φ p F * v k := by
      simp only [pderiv_mul, eval₂_add, eval₂_mul, eval₂_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul, pderiv_X,
        Pi.single_apply, apply_ite (eval₂ φ p), eval₂_one, eval₂_zero]
      simp [mul_right_comm]
    rw [h1, eval₂_mul, eval₂_mul, hF, eval₂_X, eval₂_X, Pi.add_apply]
    linear_combination h0

def Pre.Setup.secondOrder (s : M.Setup g) : Ideal (MvPolynomial (Fin (n + 1 + 1)) R) where
  carrier := {a | ∃ (G : MvPolynomial (Fin (n + 1 + 1)) R) (H : _ → _ → MvPolynomial (Fin (n + 1 + 1)) R),
    ∀ (S : Type) [CommRing S] (φ : R →+* S) (p : V n S) y, s.IsOnAffineCurve φ p → (y = fun k => s.Y φ p (some k)) →
      eval₂ φ y a = y 0 * eval₂ φ y G + ∑ k, ∑ l, y k * y l * eval₂ φ y (H k l)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨G, H, h⟩ ⟨G', H', h'⟩
    refine ⟨G + G', H + H', fun S _ φ p y c d => ?_⟩
    simp only [eval₂_add, h S φ p y c d, h' S φ p y c d, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  smul_mem' := by
    rintro a b ⟨G, H, h⟩
    refine ⟨a * G, fun k l => a * H k l, fun S _ φ p y c d => ?_⟩
    simp only [smul_eq_mul, eval₂_mul, h S φ p y c d, mul_add, Finset.mul_sum, mul_left_comm (eval₂ φ y a)]

theorem hasParameter_of (hM : M.IsModel g) (hδ : HasDelta M g) : HasParameter M g := fun s => by
  classical
  suffices h : ∀ i, X i ∈ s.secondOrder by
    intro i
    obtain ⟨G, H, h⟩ := h i
    exact ⟨G, H, fun S _ φ p hp => by simpa using h S φ p _ hp rfl⟩
  have h0 : X 0 ∈ s.secondOrder := ⟨1, 0, by simp⟩
  refine Fin.cases h0 fun i => ?_
  obtain ⟨δ, -, hu, hF⟩ := hδ s
  obtain ⟨F, hF⟩ := hF i
  let π := Ideal.Quotient.mk s.secondOrder
  let φ := π.comp C
  let v : V n _ := fun k => π (X k.succ)
  have hv (k l) : v k * v l = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨0, Pi.single k.succ (Pi.single l.succ 1), fun S _ φ p y _ _ => ?_⟩
    rw [Finset.sum_eq_single k.succ (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single l.succ (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have key (a : MvPolynomial (Fin (n + 1)) R) (c : R) (h : ∀ (S : Type) [CommRing S] (φ : R →+* S) (p : V n S), s.IsOnAffineCurve φ p →
      eval₂ φ p a = lin φ s.τ p * φ c) : eval₂ φ (φ ∘ s.o + v) a = 0 := by
    have : φ ∘ s.o + v = π ∘ fun k => C (s.o k) + X k.succ := by
      funext k
      exact (π.map_add _ _).symm
    rw [this, ← eval₂_comp_left, Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨C c, 0, fun S _ φ p y hp hy => ?_⟩
    have : (eval₂Hom φ y ∘ fun k => C (s.o k) + X k.succ) = p := by
      funext k
      simp [hy, Setup.Y, hp.2.1]
    rw [← coe_eval₂Hom, eval₂_comp_left, this, eval₂Hom_comp_C, h S φ p hp]
    simp [hy, Setup.Y]
  obtain ⟨⟨o1, o2, o3⟩, o4⟩ := hM.origin_fits s φ
  have o0 := (hM.has_on o1).2
  have t1 : v ∈ M.tangent φ (φ ∘ s.o) := mem_tangent.2 fun a => by
    have := key (M.G a) 0 fun _ _ _ _ h => by rw [h.1 a, map_zero, mul_zero]
    rwa [eval₂_add_of_mul_eq_zero _ _ _ hv, o0 a, zero_add] at this
  have t2 := key (linearFormPolynomial₂ s.σ - 1) 0 fun _ _ _ _ h => by rw [eval₂_sub, eval_linearFormPolynomial₂, h.2.1, eval₂_one, sub_self, map_zero, mul_zero]
  rw [eval₂_sub, eval_linearFormPolynomial₂, lin_add, o2, eval₂_one, add_sub_cancel_left] at t2
  have t3 := key (linearFormPolynomial₂ s.τ) 1 fun _ _ _ _ _ => by rw [eval_linearFormPolynomial₂, map_one, mul_one]
  rw [eval_linearFormPolynomial₂, lin_add, o4, zero_add] at t3
  have t4 (k) : lin φ (s.υ k) v = 0 := by
    have := key (linearFormPolynomial₂ (s.υ k)) 0 fun _ _ _ _ h => by rw [eval_linearFormPolynomial₂, h.2.2, map_zero, mul_zero]
    rwa [eval_linearFormPolynomial₂, lin_add, o3, zero_add] at this
  have := hF _ φ _ v ⟨o0, o2, o3⟩ t1 t2 t4
  rw [o4, t3, mul_zero, Polynomial.eval₂_at_zero, (hu.map φ).mul_right_eq_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

end AbelianMotives.ClassicalResults₂.Cv
