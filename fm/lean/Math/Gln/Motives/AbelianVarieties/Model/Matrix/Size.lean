import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.SmallMatrices
import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes

noncomputable section
namespace ShtukaTheory.Theta.Mx
open Filter

variable {X Y Z : Space} {A A' : Mat X Y} {B : Mat Z X} {f g : AlgebraicPrime → ℝ} {v : AlgebraicPrime} {c d : ℝ}

structure SizeLe (A : Mat X Y) (f : AlgebraicPrime → ℝ) : Prop where
  simple : AlgebraicPrime.Simple f
  integral : ∃ S : Finset ℕ, ∀ᶠ D in atTop, ∀ v : AlgebraicPrime, v.p ∉ S → ∀ i j, v.abs (A D i j) ≤ 1
  small (v : AlgebraicPrime) : Small v (f v) A

def Admissible (A : Mat X Y) : Prop := ∃ f, SizeLe A f

private theorem simple_map₂ (h : AlgebraicPrime.Simple f) (k : AlgebraicPrime.Simple g) (φ : ℝ → ℝ → ℝ) (z : φ 0 0 = 0) :
    AlgebraicPrime.Simple fun u => φ (f u) (g u) := by
  obtain ⟨S, hS⟩ := h.supp
  obtain ⟨T, hT⟩ := k.supp
  refine ⟨h.loc.map₂ k.loc φ, S ∪ T, fun v n => ?_⟩
  rw [Finset.notMem_union] at n
  rw [hS v n.1, hT v n.2, z]

private theorem simple_zero : AlgebraicPrime.Simple (0 : AlgebraicPrime → ℝ) := ⟨AlgebraicPrime.locConst_const 0, ∅, fun _ _ => rfl⟩

theorem SizeLe.one : SizeLe (fun _ => 1 : Mat X X) 0 := by
  refine ⟨simple_zero, ⟨∅, .of_forall fun D v _ i j => ?_⟩, fun _ => .one⟩
  rw [Matrix.one_apply]
  split_ifs <;> simp

private theorem SizeLe.entries_integral_outside_finite {X' Y' : Space} {B : Mat X' Y'} (h : SizeLe A f) (k : SizeLe B g) : ∃ S : Finset ℕ, ∀ᶠ D in atTop,
    ∀ v : AlgebraicPrime, v.p ∉ S → ∃ p : v.p.Prime, (∀ i j, A D i j ∈ v.valuationRingAtPrime p) ∧ ∀ i j, B D i j ∈ v.valuationRingAtPrime p := by
  obtain ⟨S, hS⟩ := h.integral
  obtain ⟨T, hT⟩ := k.integral
  refine ⟨insert 0 (S ∪ T), ?_⟩
  filter_upwards [hS, hT] with D a b v n
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at n
  exact ⟨v.zero_or_prime.resolve_left n.1, a v n.2.1, b v n.2.2⟩

namespace Admissible
theorem one : Admissible (fun _ => 1 : Mat X X) := ⟨_, .one⟩
theorem zero : Admissible (0 : Mat X Y) := ⟨0, simple_zero, ⟨∅, .of_forall fun D v _ i j => by simp⟩, fun _ => .zero⟩

theorem add (h : Admissible A) (k : Admissible A') : Admissible fun D => A D + A' D := by
  obtain ⟨f, h⟩ := h
  obtain ⟨g, k⟩ := k
  refine ⟨_, simple_map₂ h.simple k.simple max (max_self 0), (h.entries_integral_outside_finite k).imp fun S hS => hS.mono fun D a v n i j => ?_,
    fun v => ((h.small v).mono (le_max_left ..)).add ((k.small v).mono (le_max_right ..))⟩
  obtain ⟨p, a, b⟩ := a v n
  exact add_mem (a i j) (b i j)

theorem sub (h : Admissible A) (k : Admissible A') : Admissible fun D => A D - A' D := by
  obtain ⟨f, h⟩ := h
  obtain ⟨g, k⟩ := k
  refine ⟨_, simple_map₂ h.simple k.simple max (max_self 0), (h.entries_integral_outside_finite k).imp fun S hS => hS.mono fun D a v n i j => ?_,
    fun v => ((h.small v).mono (le_max_left ..)).sub ((k.small v).mono (le_max_right ..))⟩
  obtain ⟨p, a, b⟩ := a v n
  exact sub_mem (a i j) (b i j)

theorem mul (h : Admissible A) (k : Admissible B) : Admissible fun D => A D * B D := by
  obtain ⟨f, h⟩ := h
  obtain ⟨g, k⟩ := k
  refine ⟨_, simple_map₂ h.simple k.simple (· + ·) (add_zero 0), (h.entries_integral_outside_finite k).imp fun S hS => hS.mono fun D a v n i j => ?_,
    fun v => (h.small v).mul (k.small v)⟩
  obtain ⟨p, a, b⟩ := a v n
  exact (AlgebraicPrime.mem_valuationRingAtPrime (h := p)).1 (sum_mem fun m _ => mul_mem (a i m) (b m j))

theorem exists_sizeLe (h : Admissible A) (k : Small v c A) : ∃ f, SizeLe A f ∧ f v = c := by
  classical
  obtain ⟨f, h⟩ := h
  obtain ⟨K, _, hK⟩ := k.field
  obtain ⟨S, hS⟩ := h.simple.supp
  let P (u : AlgebraicPrime) : Prop := u.p = v.p ∧ ∀ x ∈ K, u.abs x = v.abs x
  have l : AlgebraicPrime.LocConst P := by
    refine ⟨⟨K.fixingSubgroup, K.fixingSubgroup_isOpen⟩, fun g m u => propext (and_congr .rfl (forall₂_congr fun x hx => ?_))⟩
    rw [AlgebraicPrime.smul_abs, g.symm_apply_eq.2 ((K.mem_fixingSubgroup_iff g).1 m x hx).symm]
  refine ⟨fun u => if P u then c else f u, ⟨⟨by convert l.map₂ h.simple.loc fun a b => if a then c else b, insert v.p S, fun u n => ?_⟩,
    h.integral, fun u => ?_⟩, ite_eq_left ⟨rfl, fun _ _ => rfl⟩⟩
  · simp only [Finset.mem_insert, not_or] at n
    rw [ite_eq_right fun m => n.1 m.1, hS u n.2]
  · split_ifs with m
    · refine ⟨k.field, fun ε pos => ?_⟩
      filter_upwards [k.le ε pos, hK] with D a b i j
      exact (m.2 _ (b i j)).trans_le (a i j)
    · exact h.small u

end Admissible

def scal (X : Space) (l : ℕ → Qbar) : Mat X X := fun D => l D • 1

private theorem sizeLe_zpow {q : ℕ} (hq : q.Prime) {n : ℕ → ℤ} {a : ℝ} (h : ∀ D : ℕ, |n D - (D : ℝ) ^ 2 * a| ≤ 1) (X : Space) :
    SizeLe (scal X fun D => (q : Qbar) ^ n D) fun u => a * Real.log (u.abs q) := by
  have one (u : AlgebraicPrime) (m : u.p ∉ ({0, q} : Finset ℕ)) : u.abs q = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at m
    have p := u.zero_or_prime.resolve_left m.1
    exact AlgebraicPrime.abs_natCast_eq_one p fun d => m.2 ((Nat.prime_dvd_prime_iff_eq p hq).1 d)
  have e D i j : scal X (fun D => (q : Qbar) ^ n D) D i j = 0 ∨ scal X (fun D => (q : Qbar) ^ n D) D i j = (q : Qbar) ^ n D := by
    rw [scal, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨⟨(AlgebraicPrime.locConst_abs q).map fun x => a * Real.log x, {0, q}, fun u m => by simp [one u m]⟩,
    ⟨{0, q}, .of_forall fun D u m i j => ?_⟩, fun u => .of_le ⊥ (Real.exp |Real.log (u.abs q)|) (.of_forall fun D i j => ?_)⟩
  · rcases e D i j with e | e <;> simp [e, one u m]
  · rcases e D i j with e | e <;> rw [e]
    · exact ⟨zero_mem _, by rw [map_zero]; positivity⟩
    · refine ⟨zpow_mem (natCast_mem _ q) _, ?_⟩
      have pos : 0 < u.abs q := u.abs.pos (Nat.cast_ne_zero.2 hq.ne_zero)
      rw [map_zpow₀, ← Real.exp_log (zpow_pos pos _), Real.log_zpow, ← Real.exp_add, Real.exp_le_exp]
      have := (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg (Real.log (u.abs q))) (h D)))
      linarith

theorem exists_unif (v : AlgebraicPrime) (c : ℝ) : ∃ l : ℕ → Qbar, (∀ D, l D ≠ 0) ∧ (c = 0 → l = 1) ∧ ∀ X : Space,
    Admissible (scal X l) ∧ Small v (-c) (scal X l) ∧ Admissible (scal X l⁻¹) ∧ Small v c (scal X l⁻¹) := by
  obtain ⟨q, hq, ne⟩ : ∃ q : ℕ, q.Prime ∧ Real.log (v.abs q) ≠ 0 := by
    rcases v.zero_or_prime with e | e
    · refine ⟨2, Nat.prime_two, ?_⟩
      have : v.abs (2 : ℕ) = 2 := by simpa using AlgebraicPrime.abs_ratCast_infinite e 2
      rw [this]
      exact (Real.log_pos one_lt_two).ne'
    · refine ⟨v.p, e, ?_⟩
      rw [AlgebraicPrime.abs_p e, Real.log_inv, neg_ne_zero]
      exact (Real.log_pos (mod_cast e.one_lt)).ne'
  let a := -c / Real.log (v.abs q)
  have h (D : ℕ) : |(⌊(D : ℝ) ^ 2 * a⌋ : ℤ) - (D : ℝ) ^ 2 * a| ≤ 1 :=
    abs_le.2 ⟨by linarith [Int.lt_floor_add_one ((D : ℝ) ^ 2 * a)], by linarith [Int.floor_le ((D : ℝ) ^ 2 * a)]⟩
  refine ⟨fun D => (q : Qbar) ^ ⌊(D : ℝ) ^ 2 * a⌋, fun D => zpow_ne_zero _ (Nat.cast_ne_zero.2 hq.ne_zero),
    fun e => funext fun D => by simp [a, e], fun X => ?_⟩
  have s := sizeLe_zpow hq h X
  have t := sizeLe_zpow hq (n := fun D => -⌊(D : ℝ) ^ 2 * a⌋) (a := -a)
    (fun D => by rw [← abs_neg]; convert h D using 2; push_cast; ring) X
  simp only [zpow_neg] at t
  have e : a * Real.log (v.abs q) = -c := div_mul_cancel₀ _ ne
  exact ⟨⟨_, s⟩, (s.small v).mono e.le, ⟨_, t⟩, (t.small v).mono (by rw [neg_mul, e, neg_neg])⟩

def unif (v : AlgebraicPrime) (c : ℝ) : ℕ → Qbar := (exists_unif v c).choose

theorem sizeLe_tay {α : Type} (G : Germs α) {g : Grid} (ok : g.HasPositiveParameters) (c : α × Fin g.m) :
    SizeLe (tay G g.κ g.η c.1 c.2) ((g.m * g.η) • G.b) := by
  obtain ⟨M, ⟨-, S, hS⟩, hM⟩ := G.bound
  obtain ⟨T, hT⟩ := G.simple.supp
  refine ⟨simple_map₂ G.simple G.simple (fun x _ => g.m * g.η * x) (mul_zero _), ⟨S ∪ T, .of_forall fun D v n r i => ?_⟩,
    fun v => conds_small G ok v c⟩
  rw [Finset.notMem_union] at n
  rcases tay_eq G ok.2.le c.1 c.2.2 D r i with e | ⟨m, -, e⟩ <;> rw [e]
  · simp
  · simpa [hS v n.1, hT v n.2] using hM v i.1 c.1 m

end ShtukaTheory.Theta.Mx
