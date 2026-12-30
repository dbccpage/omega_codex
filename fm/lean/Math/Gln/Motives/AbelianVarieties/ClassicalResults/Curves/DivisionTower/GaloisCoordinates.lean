import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Tower Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

namespace Galois

def red (j : ℕ) (a : HomologyBasisIndex g → ℤ_[ℓ]) : HomologyBasisIndex g → ZMod (ℓ ^ j) := fun k => PadicInt.toZModPow j (a k)

def lift (j : ℕ) (h : HomologyBasisIndex g → ZMod (ℓ ^ j)) : HomologyBasisIndex g → ℤ_[ℓ] := fun k => ((h k).val : ℤ_[ℓ])

instance instNeZeroNatHPow_motives (j : ℕ) : NeZero (ℓ ^ j) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩

theorem red_lift (j : ℕ) (h : HomologyBasisIndex g → ZMod (ℓ ^ j)) : red j (lift j h) = h := funext fun k => by
  simp only [red, lift, map_natCast, ZMod.natCast_zmod_val]

theorem red_add (j : ℕ) (a b : HomologyBasisIndex g → ℤ_[ℓ]) : red j (a + b) = red j a + red j b := funext fun k => by
  simp only [red, Pi.add_apply, map_add]

theorem red_neg (j : ℕ) (a : HomologyBasisIndex g → ℤ_[ℓ]) : red j (-a) = -red j a := funext fun k => by
  simp only [red, Pi.neg_apply, map_neg]

theorem red_smul (j : ℕ) (a : HomologyBasisIndex g → ℤ_[ℓ]) : red j (ℓ ^ j • a) = 0 := funext fun k => by
  simp only [red, Pi.smul_apply, Pi.zero_apply]
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem lift_zero (j : ℕ) : lift j (0 : HomologyBasisIndex g → ZMod (ℓ ^ j)) = 0 := funext fun k => by
  simp only [lift, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]

variable {C : Tower ℓ g r} {d j : ℕ} {δ : Qbar[X]}

def trace (C : Tower ℓ g r) (j : ℕ) (w : C.A) : C.A := ∑ h : HomologyBasisIndex g → ZMod (ℓ ^ j), C.deck (lift j h) w

theorem deck_lift (G : Generic' C d δ) (a) {w : C.A} (hw : w ∈ C.level j) : C.deck (lift j (red j a)) w = C.deck a w :=
  G.deck_congr hw fun k => congrFun (red_lift j (red j a)) k

theorem trace_mem (G : Generic' C d δ) {w : C.A} (hw : w ∈ C.level j) : trace C j w ∈ C.level 0 :=
  mem_level.2 fun a => by
    rw [pow_zero, one_smul, trace, map_sum]
    refine Fintype.sum_equiv (Equiv.addLeft (red j a)) _ _ fun h => ?_
    rw [G.deck_deck, ← deck_lift G _ hw, red_add, red_lift]; rfl

theorem exists_coords_finset (G : Generic' C d δ) (F : Free C) (s : Finset (HomologyBasisIndex g → ZMod (ℓ ^ j))) :
    ∃ (ι : Type) (_ : Fintype ι) (x y : ι → C.A), (∀ i, x i ∈ C.level j) ∧ (∀ i, y i ∈ C.level j) ∧
      ∑ i, x i * y i = 1 ∧ ∀ h ∈ s, h ≠ 0 → ∑ i, x i * C.deck (lift j h) (y i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, fun _ => one_mem _, fun _ => one_mem _, by simp, by simp⟩
  | insert h s _ ih =>
    obtain ⟨ι, _, x, y, hx, hy, one, zero⟩ := ih
    by_cases h0 : h = 0
    · refine ⟨ι, _, x, y, hx, hy, one, fun h' m n => ?_⟩
      rcases Finset.mem_insert.1 m with rfl | m
      exacts [absurd h0 n, zero h' m n]
    obtain ⟨n, f, u, e⟩ := F j (lift j h) fun b eb => h0 (by rw [← red_lift j h, eb, red_smul])
    let x' : Fin n ⊕ Fin n → C.A := Sum.elim (fun i => C.deck (lift j h) (f i) * u i) fun i => -u i
    let y' : Fin n ⊕ Fin n → C.A := Sum.elim (fun _ => 1) fun i => f i
    have hx' (i) : x' i ∈ C.level j := by
      rcases i with i | i
      exacts [mul_mem (G.deck_mem _ (f i).2) (u i).2, neg_mem (u i).2]
    have hy' (i) : y' i ∈ C.level j := by
      rcases i with i | i
      exacts [one_mem _, (f i).2]
    have one' : ∑ i, x' i * y' i = 1 := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← e]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [x', y', Sum.elim_inl, Sum.elim_inr]; ring
    have zero' : ∑ i, x' i * C.deck (lift j h) (y' i) = 0 := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [x', y', Sum.elim_inl, Sum.elim_inr, map_one]; ring
    refine ⟨ι × (Fin n ⊕ Fin n), inferInstance, fun p => x p.1 * x' p.2, fun p => y p.1 * y' p.2,
      fun p => mul_mem (hx _) (hx' _), fun p => mul_mem (hy _) (hy' _), ?_, fun h' m n' => ?_⟩
    · rw [← mul_one (1 : C.A)]
      nth_rw 2 [← one']
      rw [← one, Fintype.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    · have : ∑ p : ι × (Fin n ⊕ Fin n), x p.1 * x' p.2 * C.deck (lift j h') (y p.1 * y' p.2) =
          (∑ i, x i * C.deck (lift j h') (y i)) * ∑ k, x' k * C.deck (lift j h') (y' k) := by
        rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
      rw [this]
      rcases Finset.mem_insert.1 m with rfl | m
      · rw [zero', mul_zero]
      · rw [zero h' m n', zero_mul]

theorem sum_mul_trace (G : Generic' C d δ) {ι : Type} [Fintype ι] {x y : ι → C.A} (one : ∑ i, x i * y i = 1)
    (zero : ∀ h : HomologyBasisIndex g → ZMod (ℓ ^ j), h ≠ 0 → ∑ i, x i * C.deck (lift j h) (y i) = 0) (w : C.A) :
    ∑ i, x i * trace C j (y i * w) = w := by
  simp only [trace, Finset.mul_sum, map_mul, ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · rw [← Finset.sum_mul, lift_zero, G.deck_zero]
    simp only [AlgEquiv.one_apply, one, one_mul]
  · intro h _ n
    rw [← Finset.sum_mul, zero h n, zero_mul]
  · simp

theorem exists_coords (G : Generic' C d δ) (F : Free C) (j : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (x y : ι → C.A), (∀ i, x i ∈ C.level j) ∧ (∀ i, y i ∈ C.level j) ∧
      ∑ i, x i * y i = 1 ∧ (∀ w, ∑ i, x i * trace C j (y i * w) = w) ∧ ∀ w, ∑ i, y i * trace C j (x i * w) = w := by
  obtain ⟨ι, _, x, y, hx, hy, one, zero⟩ := exists_coords_finset (j := j) G F Finset.univ
  refine ⟨ι, _, x, y, hx, hy, one, sum_mul_trace G one fun h => zero h (Finset.mem_univ _),
    sum_mul_trace G (by simpa only [mul_comm] using one) fun h n => ?_⟩
  have := congrArg (C.deck (lift j h)) (zero (-h) (Finset.mem_univ _) (neg_ne_zero.2 n))
  rw [map_sum, map_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, G.deck_deck, ← deck_lift G _ (hy i), red_add, red_lift, red_lift, add_neg_cancel, lift_zero, G.deck_zero,
    AlgEquiv.one_apply, mul_comm]

end Galois

theorem lFiniteAt : LFiniteAt ℓ g r := by
  rintro C d δ G F ⟨n, f, hf⟩ j
  obtain ⟨ι, _, x, y, hx, hy, -, hxy, -⟩ := Galois.exists_coords G F j
  let e := (Fintype.equivFin (ι × Fin n)).symm
  refine ⟨_, fun k => ⟨x (e k).1 * f (e k).2, mul_mem (hx _) (level_mono (Nat.zero_le j) (f _).2)⟩, fun u hu => ?_⟩
  choose P hP using fun i => hf _ (Galois.trace_mem G (mul_mem (hy i) hu))
  refine ⟨fun k => P (e k).1 (e k).2, ?_⟩
  refine (e.sum_comp fun p => aeval C.t (P p.1 p.2) * (x p.1 * (f p.2 : C.A))).trans ?_
  rw [Fintype.sum_prod_type, ← hxy u]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hP, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end AbelianMotives.ClassicalResults₂.Curves
