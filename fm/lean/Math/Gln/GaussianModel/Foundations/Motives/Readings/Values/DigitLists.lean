import Gln.GaussianModel.Foundations.Motives.Readings.Values.RareChanges
import Gln.GaussianModel.Foundations.Motives.Readings.Probabilities

noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function _root_.GaussianFoundations.Flag MeasureTheory
variable {L : Lin} [World L] {I A Ω α β : Type} [Fintype A] [Nontrivial A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {π π' : (I → A) → Ω} {k : (I → A) → α} {n ℓ : ℕ} {γ : Gate I A} {T : Finset I} {ε : ℝ}

structure Samples (π : (I → A) → Ω) : Prop where
  finitary : Finitary π
  pr (p : Ω → Prop) : unif.real {x | p (π x)} = pr p

namespace Samples

theorem of_reads [Finite Ω] (h : Reads π n) (c : Nat.card Ω = Fintype.card A ^ n) : Samples π := ⟨h.finitary, fun p => by
  classical
  have := Fintype.ofFinite Ω
  rw [← integral_indicator_one (h.finitary.map p).measurableSet]
  refine .trans (by simp [indicator_apply]) ((h.finitary.integral_eq (fun _ => Finset.mem_univ _) fun a => if p a then 1 else 0).trans ?_)
  simp only [h.law c, prob_eq_expect₃, ← Finset.mul_sum, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_eq_nat_card (α := Ω), c]
  simp [inv_mul_eq_div]⟩

theorem digits (T : Finset I) : Samples (T.restrict : (I → A) → _) := of_reads (.digits T) (by simp [Nat.card_fun])

omit [Nontrivial A] [MeasurableSingletonClass A] in
theorem comp (h : Samples π) {f : Ω → α} (u : Uniform f) : Samples fun x => f (π x) := ⟨h.finitary.map f, fun p => (h.pr (p <| f ·)).trans (u p)⟩

omit [Nontrivial A] [MeasurableSingletonClass A] in
theorem reads (h : Samples π) (c : Nat.card Ω = Fintype.card A ^ n) : Reads π n := ⟨h.finitary, fun x => by simp [h.pr (· = π x), c]⟩

theorem exists_gate_comp_eq_of_samples (h : Samples π) (k : Samples π') : ∃ γ : Gate I A, ∀ x, π (γ.1 x) = π' x :=
  let ⟨_, d⟩ := h.finitary.pair k.finitary
  (Motives.exists_gate_of_law_eq (dependsOn_map d Prod.fst) (dependsOn_map d Prod.snd) fun a => (h.pr (· = a)).trans (k.pr (· = a)).symm).imp fun _ => And.right

theorem integral [Fintype Ω] (h : Samples π) (F : Ω → ℝ) : ∫ x, F (π x) ∂unif = Finset.univ.expect F := by
  simp [h.finitary.integral_eq fun _ => Finset.mem_univ _, fun a => h.pr (· = a), Finset.expect_eq_sum_div_card, Finset.sum_div, inv_mul_eq_div]

end Samples

theorem exists_samples [Infinite I] (c : Nat.card Ω = Fintype.card A ^ n) (T : Finset I) : ∃ π : (I → A) → Ω, Samples π ∧ DependsOn π (↑T)ᶜ := by
  obtain ⟨S, l, rfl⟩ := T.finite_toSet.infinite_compl.exists_subset_card_eq n
  have : Finite Ω := Nat.finite_of_card_ne_zero (by simp [c])
  obtain ⟨e⟩ := (Finite.card_eq (α := S → A) (β := Ω)).1 (by simp [c, Nat.card_fun])
  exact ⟨_, (Samples.digits S).comp (.equiv e), (dependsOn_map (dependsOn_digits S) e).mono l⟩

theorem exists_register (h : Reads k n) (d : DependsOn k T) : ∃ r : (T → A) → Fin n → A, Uniform r ∧ ∀ x y, k x = k y ↔ r (T.restrict x) = r (T.restrict y) := by
  have := h.finitary.finite_range.to_subtype
  obtain ⟨e⟩ := (Finite.card_eq (β := Fin n → A)).1 (h.card_range.trans (by simp))
  obtain ⟨r, q⟩ := (factorsThrough_iff (f := T.restrict) fun x => e ⟨k x, x, rfl⟩).1 fun x y h => by simp [d (restrict_eq_iff_eqOn.1 h)]
  have key x y : r (T.restrict x) = r (T.restrict y) ↔ k x = k y := by simp [show ∀ x, r (T.restrict x) = e ⟨k x, x, rfl⟩ from congrFun q.symm]; exact Subtype.ext_iff
  exact ⟨r, fun p => ((Samples.digits T).pr _).symm.trans ((Samples.of_reads (h.congr key) (by simp)).pr p), fun x y => (key x y).symm⟩

variable (L I A) in
structure Lists where
  gate : Gate I A →* Aut L
  value : Finset I → L.SubspaceFlag
  same {γ : Gate I A} {S T : Finset I} : (∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) T) → gate γ • value S = value T
  near : ∀ ε > 0, ∃ C, ∀ S T : Finset I, S ⊆ T → d2 (value S) (value T) ≤ √(T.card - S.card) + ε * √T.card + C

namespace Lists
variable (V : Lists L I A)

section
omit [Fintype A] [Nontrivial A] [MeasurableSpace A] [MeasurableSingletonClass A]

open Classical in
def flag (k : (I → A) → α) : L.SubspaceFlag :=
  if h : ∃ p : Gate I A × Finset I, ∀ x y, k x = k y ↔ EqOn (p.1.1 x) (p.1.1 y) p.2 then V.gate h.choose.1⁻¹ • V.value h.choose.2 else 0

theorem flag_eq (e : ∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) T) : V.flag k = V.gate γ⁻¹ • V.value T := by
  have h : ∃ p : Gate I A × Finset I, ∀ x y, k x = k y ↔ EqOn (p.1.1 x) (p.1.1 y) p.2 := ⟨(γ, T), e⟩
  have q := h.choose_spec
  rw [flag, dite_eq_left h]; generalize h.choose = p at q
  rw [← V.same (γ := γ * p.1⁻¹) (S := p.2) (T := T) (by simp [← e]; simp [q])]; simp [mul_smul]

theorem gate_smul_flag_comp (γ : Gate I A) (k : (I → A) → α) : V.gate γ • V.flag (fun x => k (γ.1 x)) = V.flag k := by
  by_cases h : ∃ p : Gate I A × Finset I, ∀ x y, k x = k y ↔ EqOn (p.1.1 x) (p.1.1 y) p.2
  · obtain ⟨p, e⟩ := h; rw [V.flag_eq e, V.flag_eq (γ := p.1 * γ) fun _ _ => e _ _]; simp [mul_smul]
  · rw [flag, flag, dite_eq_right h, dite_eq_right fun ⟨p, e⟩ => h ⟨(p.1 * γ⁻¹, p.2), by simp [← e]⟩, aut_zero]

end
variable [Infinite I]

theorem exists_registers : ∃ R : Registers L (Fintype.card A), ∀ {Ω α β : Type} {π : (I → A) → Ω} (f : Ω → α) (g : Ω → β), Samples π →
    d2 (V.flag fun x => f (π x)) (V.flag fun x => g (π x)) = d2 (R.flag f) (R.flag g) := by
  classical
  have ex Ω [P : Power (Fintype.card A) Ω] : ∃ π : (I → A) → Ω, Samples π := (exists_samples P.out.choose_spec ∅).imp fun _ => And.left
  refine ⟨⟨fun {Ω _} f => if h : ∃ π : (I → A) → Ω, Samples π then V.flag fun x => f (h.choose x) else 0, fun {Ω Ω' _ _ h} u => ?_,
    fun ε p => (V.near ε p).imp fun C near Ω α β _ a b g φ c d u v => ?_⟩, fun {Ω α β π} f g h => ?_⟩
  · obtain ⟨γ, e⟩ := (ex Ω).choose_spec.exists_gate_comp_eq_of_samples ((ex Ω').choose_spec.comp u)
    exact ⟨V.gate γ, fun α f => by simpa only [ex, dite_true, e] using V.gate_smul_flag_comp γ fun x => f ((ex Ω).choose x)⟩
  · have s := (ex Ω).choose_spec.comp u
    obtain ⟨γ, S, T, l, rfl, rfl, e⟩ := ((s.comp v).reads c).exists_nested (s.reads d) fun _ _ => congrArg φ
    simp only [ex, dite_true]; rw [V.flag_eq fun x y => (e x y).1, V.flag_eq fun x y => (e x y).2, d2_aut]; exact near S T l
  · have k : ∃ π : (I → A) → Ω, Samples π := ⟨π, h⟩
    obtain ⟨γ, e⟩ := h.exists_gate_comp_eq_of_samples k.choose_spec
    rw [← V.gate_smul_flag_comp γ fun x => f (π x), ← V.gate_smul_flag_comp γ fun x => g (π x), d2_aut]; simp only [k, dite_true, e]

theorem usually (pos : 0 < ε) : ∃ δ > 0, ∃ C, ∀ {α β : Type} {a b : ℕ} {k : (I → A) → α} {k' : (I → A) → β} {E : (I → A) → Prop},
    Reads k a → Reads k' b → Finitary E → unif.real {x | E x} ≤ δ → (∀ x y, ¬E x → ¬E y → k' x = k' y → k x = k y) →
    d2 (V.flag k) (V.flag k') ≤ √(b - a) + ε * √b + C := by
  classical
  have : Fact (1 < Fintype.card A) := ⟨Fintype.one_lt_card⟩
  have : Power (Fintype.card A) A := ⟨1, by simp⟩
  obtain ⟨R, eq⟩ := V.exists_registers
  obtain ⟨δ, p, C, h⟩ := R.usually pos
  refine ⟨δ, p, C, fun {α β a b k k' E} u u' f small det => ?_⟩
  obtain ⟨T, d⟩ := (u.finitary.pair u'.finitary).pair f
  obtain ⟨r, u, e⟩ := exists_register u (dependsOn_map d (·.1.1))
  obtain ⟨r', u', e'⟩ := exists_register u' (dependsOn_map d (·.1.2))
  obtain ⟨E, rfl⟩ := (factorsThrough_iff (f := T.restrict) E).1 fun x y h => dependsOn_map d (·.2) (restrict_eq_iff_eqOn.1 h)
  have congr {α β : Type} {k : (I → A) → α} {k' : _ → β} (e : ∀ x y, k x = k y ↔ k' x = k' y) : V.flag k = V.flag k' := by simp only [flag, e]
  rw [congr e, congr e', eq r r' (.digits T)]
  exact h (by simp) (by simp) u u' (((Samples.digits T).pr E).ge.trans small) fun x y => by
    simpa only [e, e', comp_apply, restrict_update] using det (updateFinset (Classical.arbitrary _) T x) (updateFinset (Classical.arbitrary _) T y)

end Lists
end GaussianFoundations.Motives.Readings.Values
