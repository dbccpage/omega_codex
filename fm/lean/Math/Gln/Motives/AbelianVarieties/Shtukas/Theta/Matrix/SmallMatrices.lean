import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.Defs

noncomputable section
namespace ShtukaTheory.Theta.Mx
open Filter Topology Real

variable {X Y Z : Space} {v : AlgebraicPrime} {c d : ℝ} {A A' : Mat X Y}

theorem eventually_le_exp (C : ℝ) {ε : ℝ} (h : 0 < ε) : ∀ᶠ D : ℕ in atTop, C * (D : ℝ) ^ 2 ≤ exp ((D : ℝ) ^ 2 * ε) := by
  filter_upwards [tendsto_sq.eventually_ge_atTop (2 * C / ε ^ 2)] with D hD
  have p : (0 : ℝ) ≤ (D : ℝ) ^ 2 := by positivity
  have := quadratic_le_exp_of_nonneg (mul_nonneg p h.le)
  rw [div_le_iff₀ (by positivity)] at hD
  nlinarith [mul_le_mul_of_nonneg_right hD p, mul_nonneg p h.le]

theorem const_le_exp (C : ℝ) {ε : ℝ} (h : 0 < ε) : ∀ᶠ D : ℕ in atTop, C ≤ exp ((D : ℝ) ^ 2 * ε) :=
  (tendsto_exp_atTop.comp (tendsto_sq.atTop_mul_const h)).eventually_ge_atTop C

theorem Space.card_le_exp (X : Space) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, Fintype.card (X.ix D) ≤ exp ((D : ℝ) ^ 2 * ε) :=
  X.fits.elim fun C k => (eventually_le_exp C h).mono fun D => (k D).trans

namespace Small

theorem of_le (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] (M : ℝ)
    (h : ∀ᶠ D : ℕ in atTop, ∀ i j, A D i j ∈ K ∧ v.abs (A D i j) ≤ M * exp ((D : ℝ) ^ 2 * c)) : Small v c A where
  field := ⟨K, ‹_›, h.mono fun _ h i j => (h i j).1⟩
  le ε hε := by
    filter_upwards [h, const_le_exp M hε] with D h k i j
    rw [mul_add, exp_add, mul_comm]
    exact (h i j).2.trans (by gcongr)

theorem mono (h : Small v c A) (le : c ≤ d) : Small v d A :=
  ⟨h.field, fun ε hε => (h.le ε hε).mono fun D k i j => (k i j).trans (by gcongr)⟩

theorem congr (h : Small v c A) (e : ∀ᶠ D in atTop, A D = A' D) : Small v c A' :=
  ⟨h.field.imp fun _ k => ⟨k.1, k.2.mp (e.mono fun _ e k => e ▸ k)⟩, fun ε hε => (h.le ε hε).mp (e.mono fun _ e k => e ▸ k)⟩

theorem of_entries {X' Y' : Space} {B : Mat X' Y'} (h : Small v c A)
    (e : ∀ᶠ D in atTop, ∀ i j, B D i j = 0 ∨ ∃ i' j', B D i j = A D i' j') : Small v c B := by
  refine ⟨h.field.imp fun K k => ⟨k.1, k.2.mp (e.mono fun D e k i j => ?_)⟩,
    fun ε hε => (h.le ε hε).mp (e.mono fun D e k i j => ?_)⟩ <;>
  rcases e i j with e | ⟨i', j', e⟩ <;> simp [e, k, (exp_pos _).le]

theorem zero : Small v c (0 : Mat X Y) := .of_le ⊥ 0 (by simp)

theorem of_eq_zero (e : ∀ᶠ D in atTop, A D = 0) : Small v c A := zero.congr (e.mono fun _ => Eq.symm)

theorem of_bits (e : ∀ D i j, A D i j = 0 ∨ A D i j = 1) : Small v 0 A :=
  .of_le ⊥ 1 (.of_forall fun D i j => by rcases e D i j with e | e <;> simp [e])

theorem one : Small v 0 (fun _ => 1 : Mat X X) := by
  refine of_bits (X := X) (Y := X) (A := fun _ => 1) fun D i j => ?_
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem neg (h : Small v c A) : Small v c fun D => -A D :=
  ⟨by simpa using h.field, by simpa using h.le⟩

theorem add (h : Small v c A) (k : Small v c A') : Small v c fun D => A D + A' D := by
  obtain ⟨K, _, hK⟩ := h.field
  obtain ⟨L, _, hL⟩ := k.field
  refine ⟨⟨K ⊔ L, K.finiteDimensional_sup L, ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [hK, hL] with D a b i j
    exact add_mem (le_sup_left (a := K) (a i j)) (le_sup_right (a := K) (b i j))
  · filter_upwards [h.le _ (half_pos hε), k.le _ (half_pos hε), const_le_exp 2 (half_pos hε)] with D a b t i j
    refine (v.abs.add_le _ _).trans ((add_le_add (a i j) (b i j)).trans ?_)
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right t (exp_pos _).le).trans_eq (by rw [← exp_add]; ring_nf)

theorem sub (h : Small v c A) (k : Small v c A') : Small v c fun D => A D - A' D := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type*} {s : Finset ι} {A : ι → Mat X Y} (h : ∀ i ∈ s, Small v c (A i)) :
    Small v c fun D => ∑ i ∈ s, A i D := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons a s _ ih => simpa only [Finset.sum_cons] using (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem mul {B : Mat Z X} (h : Small v c A) (k : Small v d B) : Small v (c + d) fun D => A D * B D := by
  obtain ⟨K, _, hK⟩ := h.field
  obtain ⟨L, _, hL⟩ := k.field
  refine ⟨⟨K ⊔ L, K.finiteDimensional_sup L, ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [hK, hL] with D a b i j
    exact sum_mem fun m _ => mul_mem (le_sup_left (a := K) (a i m)) (le_sup_right (a := K) (b m j))
  · have p : 0 < ε / 3 := by positivity
    filter_upwards [h.le _ p, k.le _ p, X.card_le_exp p] with D a b t i j
    refine (v.abs.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun m _ =>
      (v.abs.map_mul _ _).trans_le (mul_le_mul (a i m) (b m j) (v.abs.nonneg _) (exp_pos _).le)).trans ?_)
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right t (by positivity)).trans_eq (by simp only [← exp_add]; ring_nf)

theorem mul_zero {B : Mat Z X} (h : Small v c A) (k : Small v 0 B) : Small v c fun D => A D * B D := by
  simpa only [add_zero] using h.mul k

theorem zero_mul {B : Mat Z X} (h : Small v 0 A) (k : Small v c B) : Small v c fun D => A D * B D := by
  simpa only [zero_add] using h.mul k

end Small

theorem tay_eq {A : Type} (G : Germs A) {g : Grid} (h : 0 ≤ g.η) (a : A) {j : ℕ} (hj : j < g.m) (D r i) :
    tay G g.κ g.η a j D r i = 0 ∨ ∃ n : ℕ, n ≤ (D : ℝ) ^ 2 * (g.m * g.η) ∧ tay G g.κ g.η a j D r i = (G.f i.1 a).coeff n := by
  simp only [tay, Matrix.of_apply, PowerSeries.coeff_X_pow_mul']
  split_ifs
  · refine .inr ⟨_, ?_, rfl⟩
    have : j * num g.η D + r - i.2 ≤ g.m * num g.η D := (Nat.sub_le _ _).trans (by nlinarith [r.2])
    refine (Nat.cast_le.2 this).trans ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left (num_le h D) g.m.cast_nonneg]
  · exact .inl rfl

theorem conds_small {A : Type} (G : Germs A) {g : Grid} (h : g.HasPositiveParameters) (v : AlgebraicPrime) (c) : (conds G g v c).Small v := by
  obtain ⟨K, _, hK⟩ := G.field
  obtain ⟨M, -, hM⟩ := G.bound
  refine .of_le K (exp (M v)) (.of_forall fun D r i => ?_)
  rcases tay_eq G h.2.le c.1 c.2.2 D r i with e | ⟨n, le, e⟩ <;> simp only [e]
  · exact ⟨zero_mem _, by rw [map_zero]; positivity⟩
  · refine ⟨hK _ _ _, (hM v _ _ _).trans ?_⟩
    rw [← exp_add, ← mul_assoc]
    gcongr
    exact G.nonneg v

end ShtukaTheory.Theta.Mx
