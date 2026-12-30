import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Transport.Laurent

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian ShtukaTheory.Abelian.Transport ShtukaTheory.Abelian.Tower Polynomial
open scoped LaurentSeries

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

theorem ord_coeff_mul {R : Type} [CommRing R] {K K' : ℕ} {z w : R⸨X⸩} (h : Ord K z) (h' : Ord K' w) :
    (z * w).coeff (-(K + K' : ℕ)) = z.coeff (-K) * w.coeff (-K') := by
  conv_lhs => rw [h.eq, h'.eq, mul_mul_mul_comm, HahnSeries.single_mul_single, ← map_mul, HahnSeries.coeff_single_mul,
    show (-(K + K' : ℕ) : ℤ) - (-K + -K') = (0 : ℕ) by omega, HahnSeries.ofPowerSeries_apply_coeff]
  simp

variable {T : Tower ℓ g r} {d D j : ℕ} {δ : Qbar[X]} {v : AbsoluteValue Qbar ℝ}

theorem t_mem_model (G : T.Generic d δ) (u : IsNonarchimedean v) : T.t ∈ T.model v j :=
  (mem_model u).2 ⟨G.t_mem, fun m => by rw [G.taylor_t, PowerSeries.coeff_X]; split_ifs <;> simp⟩

variable (v j) in
def Lead (b : Fin D → T.A →+* Qbar⸨X⸩) (k : ℕ) (c : Fin D → Qbar) : Prop :=
  ∃ f ∈ T.model v j, T.PoleLE f k ∧ ∀ i, (b i f).coeff (-k) = c i

variable {b : Fin D → T.A →+* Qbar⸨X⸩} {k k' : ℕ} {c c' : Fin D → Qbar}

theorem Lead.mul (p : ∀ i, T.IsPole (b i)) (h : Lead j v b k c) (h' : Lead j v b k' c') :
    Lead j v b (k + k') (c * c') := by
  obtain ⟨f, m, o, e⟩ := h
  obtain ⟨f', m', o', e'⟩ := h'
  refine ⟨f * f', mul_mem m m', fun β hβ => ?_, fun i => ?_⟩
  · rw [map_mul]; exact Ord.mul (o β hβ) (o' β hβ)
  · rw [map_mul, ord_coeff_mul (o _ (p i)) (o' _ (p i)), e, e', Pi.mul_apply]

theorem Lead.add (h : Lead j v b k c) (h' : Lead j v b k c') : Lead j v b k (c + c') := by
  obtain ⟨f, m, o, e⟩ := h
  obtain ⟨f', m', o', e'⟩ := h'
  refine ⟨f + f', add_mem m m', fun β hβ n hn => ?_, fun i => ?_⟩
  · rw [map_add, HahnSeries.coeff_add, o β hβ n hn, o' β hβ n hn, add_zero]
  · rw [map_add, HahnSeries.coeff_add, e, e', Pi.add_apply]

theorem Lead.monomial (G : T.Generic d δ) (u : IsNonarchimedean v) (p : ∀ i, T.IsPole (b i)) {a : Qbar} (ha : v a ≤ 1)
    (k : ℕ) : Lead j v b k fun _ => a := by
  have e (β) (hβ : T.IsPole β) : β (algebraMap Qbar T.A a * T.t ^ k) = HahnSeries.single (-k : ℤ) a :=
    IsExp.monomial (ρ := RingHom.id Qbar) ⟨hβ.1, hβ.2⟩ a k
  refine ⟨algebraMap Qbar T.A a * T.t ^ k, mul_mem ((T.model v j).algebraMap_mem ⟨a, (mem_integers u).2 ha⟩)
    (pow_mem (t_mem_model G u) k), fun β hβ n hn => ?_, fun i => ?_⟩
  · rw [e β hβ, HahnSeries.coeff_single_of_ne hn.ne]
  · rw [e _ (p i), HahnSeries.coeff_single_same]

theorem Lead.prod (G : T.Generic d δ) (u : IsNonarchimedean v) (p : ∀ i, T.IsPole (b i)) {ι : Type}
    {c : ι → Fin D → Qbar} (h : ∀ l, Lead j v b k (c l)) (s : Finset ι) : Lead j v b (s.card * k) (∏ l ∈ s, c l) := by
  induction s using Finset.cons_induction with
  | empty => exact Lead.monomial G u p (a := 1) (by simp) _
  | cons i s hi ih => rw [Finset.prod_cons, Finset.card_cons, add_one_mul, add_comm]; exact (h i).mul p ih

variable (ℓ g r) in
theorem lPoles : LPoles ℓ g r := by
  rintro T d δ G D v j u ⟨b, p, int, sep⟩
  have one (i i' : Fin D) : ∃ (k : ℕ) (c : Fin D → Qbar), Lead j v b k c ∧ c i = 1 ∧ (i' ≠ i → c i' = 0) := by
    by_cases e : i = i'
    · exact ⟨0, _, Lead.monomial G u p (a := 1) (by simp) 0, rfl, fun h => (h e.symm).elim⟩
    obtain ⟨f, m, k, o, unit⟩ := sep i i' e
    have ne : (b i f).coeff (-k) - (b i' f).coeff (-k) ≠ 0 := fun z => by simp [z] at unit
    refine ⟨_, _, (Lead.monomial G u p (a := ((b i f).coeff (-k) - (b i' f).coeff (-k))⁻¹)
      (by rw [map_inv₀, unit, inv_one]) 0).mul p (Lead.add ⟨f, m, o, fun _ => rfl⟩
        (Lead.monomial G u p (a := -(b i' f).coeff (-k)) (by rw [v.map_neg]; exact int _ _ f m) k)), ?_, fun _ => ?_⟩
    · rw [Pi.mul_apply, Pi.add_apply, ← sub_eq_add_neg, inv_mul_cancel₀ ne]
    · rw [Pi.mul_apply, Pi.add_apply, add_neg_cancel, mul_zero]
  choose k c lead c1 c0 using one
  obtain ⟨K, hK⟩ := Finite.exists_le fun x : Fin D × Fin D => k x.1 x.2
  have up (i i' : Fin D) : Lead j v b K (c i i') := by
    have := (lead i i').mul p (Lead.monomial G u p (a := 1) (by simp) (K - k i i'))
    rwa [Nat.add_sub_cancel' (hK (i, i')), show (c i i' * fun _ => 1) = c i i' from mul_one _] at this
  refine ⟨b, (Finset.univ : Finset (Fin D)).card * K, p, int, fun i => ?_⟩
  obtain ⟨f, m, o, e⟩ := Lead.prod G u p (up i) .univ
  refine ⟨f, m, o, fun i' => ?_⟩
  rw [e, Finset.prod_apply]
  split_ifs with h
  · exact Finset.prod_eq_one fun l _ => h ▸ c1 i l
  · exact Finset.prod_eq_zero (Finset.mem_univ i') (c0 i i' h)

end AbelianMotives.ClassicalResults₂.Curves
