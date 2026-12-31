import Gln.GaussianModel.Foundations.Laurent.Clifford.Defs
import Gln.GaussianModel.Foundations.Laurent.Clifford.StateEstimates

namespace GaussianFoundations.Laurent.Clifford
open Mean
open scoped Matrix.Norms.L2Operator
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] (j : Irrep G → ℂ)

abbrev Mat (ρ : Irrep G) := Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ

noncomputable def minus (ρ : Irrep G) (a : ℝ) (g : G) : Mat ρ := tilt (-j ρ) a (star (ρ.hom g - 1))

noncomputable def plus (ρ : Irrep G) (a : ℝ) (g : G) : Mat ρ := tilt (1 + j ρ) a (ρ.hom g - 1)

@[simp] theorem minus_zero (ρ) : minus j ρ 0 1 = 0 := by simp [minus, tilt]

@[simp] theorem plus_zero (ρ) : plus j ρ 0 1 = 0 := by simp [plus, tilt]

structure Rule where
  c : ℝ
  rep : Irrep G
  form : Mat rep →ₗ[ℝ] ℝ
  small (a : ℝ) (g : G) : |a| ≤ 1 / 4 → |c * a + form (minus j rep a g)| < 1 / 4

theorem exists_matrix {n : ℕ} (l : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ) : ∃ C : Matrix (Fin n) (Fin n) ℂ, ∀ X, (C * X).trace.re = l X := by
  refine ⟨.of fun p q => ⟨l (.single q p 1), -l (.single q p Complex.I)⟩, fun X => ?_⟩
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y a b => rw [mul_add, Matrix.trace_add, Complex.add_re, a, b, map_add]
  | h_std_basis p q z =>
    conv_rhs => rw [show Matrix.single p q z = z.re • .single p q 1 + z.im • .single p q Complex.I by simp [← Matrix.single_add], map_add, map_smul, map_smul]
    simp [Matrix.trace_mul_single]; ring

theorem exists_term {m m' : ℝ} (p : 0 < m) (p' : 0 < m') (b c : ℝ) (ρ : Irrep G) (l : Mat ρ →ₗ[ℝ] ℝ) : ∃ φ : Tower.Term G, ∀ a a' g g',
    |a| ≤ 1 / 4 → |a'| ≤ 1 / 4 →
    φ.eval j (m * (1 + a), g) (m' * (1 + a'), g') = b + c * a + l (minus j ρ a g * plus j ρ a' g' + plus j ρ a' g' + minus j ρ a g) := by
  let z := (m : ℂ) ^ (-j ρ) * (m' : ℂ) ^ (1 + j ρ)
  have z0 : z ≠ 0 := by simp [z, p.ne', p'.ne']
  obtain ⟨C, h⟩ := exists_matrix l
  refine ⟨⟨b - c - l 1, c / m, ρ, z⁻¹ • C⟩, fun a a' g g' s s' => ?_⟩
  have : ρ.H j (m * (1 + a), g) (m' * (1 + a'), g') = z • ((minus j ρ a g + 1) * (plus j ρ a' g' + 1)) := by
    rw [Irrep.H, Complex.ofReal_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg p.le (by linarith [neg_abs_le a]),
      Complex.mul_cpow_ofReal_nonneg p'.le (by linarith [neg_abs_le a'])]
    simp [minus, plus, tilt, ρ.star_eq, z]; module
  simp only [Tower.Term.eval, this, smul_mul_smul, inv_mul_cancel₀ z0, one_smul, h]
  simp only [add_mul, mul_add, one_mul, mul_one, map_add]
  field_simp; ring

variable {j}

noncomputable def Rule.eval (r : Rule j) (a : ℝ) (g : G) : ℝ := r.c * a + r.form (minus j r.rep a g)

theorem harmonic_smul {T : Tower j} {u} (h : T.Harmonic u) (c : ℝ) : T.Harmonic (c • u) := by
  induction h with
  | add _ _ a b => rw [smul_add]; exact a.add b
  | term φ l =>
    convert Tower.Harmonic.term (T := T) ⟨c * φ.b, c * φ.b', φ.rep, c • φ.C⟩ l using 1
    ext; simp [Tower.Term.eval]; ring

theorem exists_mean (t : Towers G j) (T : Tower j) : ∃ (Ω : Type u) (M : Mean Ω) (s : Ω → ℕ → ℝ × G), (∀ x, T.Solves (s x) ∧ |(s x 1).1 - 1| ≤ 1 / 4) ∧
    (∀ u, T.Harmonic u → u ∘ s ∈ M.null.set) ∧ HasSecondFourthMomentBounds M (fun x => (s x 1).1 - 1) ∧ M.E (fun x => ((s x 1).1 - 1) ^ 2) = 1 := by
  let Ω := {s // T.Solves s ∧ |(s 1).1 - 1| ≤ 1 / 4}
  let U : Submodule ℝ ((ℕ → ℝ × G) → ℝ) :=
    { carrier := {u | T.Harmonic u}
      zero_mem' := by simpa using harmonic_smul (.term (T := T) (T.h 0) one_pos) 0
      add_mem' := .add
      smul_mem' := fun c _ h => harmonic_smul h c }
  let p (x : Ω) := ((x.1 1).1 - 1) ^ 2
  obtain ⟨M, a, b, c⟩ := Mean.exists_of (U.map (.funLeft ℝ ℝ Subtype.val) ⊔ ℝ ∙ fun x => p x ^ 2) (p := p) (fun _ => sq_nonneg _) (by
    intro f m l
    obtain ⟨_, ⟨u, h, rfl⟩, _, k, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 k
    obtain ⟨δ, d, e⟩ := exists_pos_mul_lt one_pos |c|
    obtain ⟨η, e0, e1⟩ := exists_rat_btwn (lt_min d (show (0 : ℝ) < (1 / 4 : ℚ) by norm_num))
    obtain ⟨e1, e2⟩ := lt_min_iff.1 e1
    obtain ⟨s, ⟨v, r⟩, n⟩ := t.existsMemBoundary T u h η (Rat.cast_pos.1 e0) (Rat.cast_lt.1 e2)
    have r : |(s 1).1 - 1| = η := by rcases r with r | r <;> simpa [r] using e0.le
    push_cast at e2
    have l : ((s 1).1 - 1) ^ 2 ≤ u s + c * (((s 1).1 - 1) ^ 2) ^ 2 := l ⟨s, v, r.trans_le e2.le⟩
    rw [← sq_abs, r] at l
    have : c * η * η < 1 := by grw [le_abs_self c]; nlinarith [mul_le_mul_of_nonneg_left e1.le (abs_nonneg c)]
    linarith [mul_lt_mul_of_pos_right this (pow_pos e0 2)])
  exact ⟨Ω, M, Subtype.val, Subtype.prop, fun u h => a (Submodule.mem_sup_left ⟨u, h, rfl⟩),
    ⟨by simpa [Solid.NormSqMem] using b, by simpa [Solid.NormSqMem] using a (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩, c⟩

variable (k : ℕ → ℕ) (r : ℕ → Rule j)

theorem exists_tower (le : ∀ i, k i ≤ i) : ∃ T : Tower j, (∀ i, T.mid i = 2 ^ i / 2) ∧ (∀ i, T.k (i + 2) = k i + 1) ∧
    ∀ i a g, |a| ≤ 1 / 4 → (T.h (i + 2)).eval j (2 ^ (k i + 1) / 2 * (1 + a), g) (1 / 2, 1) = 2 ^ (i + 2) / 2 * (1 + (r i).eval a g) := by
  have (i : ℕ) : ∃ φ : Tower.Term G, ∀ a g, |a| ≤ 1 / 4 → φ.eval j (2 ^ (k i + 1) / 2 * (1 + a), g) (1 / 2, 1) = 2 ^ (i + 2) / 2 * (1 + (r i).eval a g) := by
    generalize (2 : ℝ) ^ (i + 2) / 2 = m
    obtain ⟨φ, h⟩ := exists_term j (m := 2 ^ (k i + 1) / 2) (by positivity) one_half_pos m (m * (r i).c) _ (m • (r i).form)
    refine ⟨φ, fun a g s => ?_⟩
    convert h a 0 g 1 s (by simp) using 1 <;> simp [Rule.eval]
    ring
  choose φ h using this
  refine ⟨⟨fun i => k (i - 2) + 1, fun i => φ (i - 2), fun i => if i = 0 then 1 / 2 else 2 ^ i / 2 * (3 / 4), fun i => 2 ^ i / 2,
    fun i => if i = 0 then 1 / 2 else 2 ^ i / 2 * (5 / 4), by simp, fun i _ => by have := le (i - 2); omega, by simp, by simp, ?_, ?_, ?_⟩, fun _ => rfl, fun _ => rfl, h⟩
  · rintro (_ | i)
    · norm_num
    · simp [pow_succ]; linarith [show (0 : ℚ) < 2 ^ i by positivity]
  · rintro i l ⟨y, g⟩ m
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' l
    obtain ⟨a, rfl⟩ : ∃ a, y = 2 ^ (k i + 1) / 2 * (1 + a) := ⟨y / (2 ^ (k i + 1) / 2) - 1, by field_simp; ring⟩
    have s : |a| ≤ 1 / 4 := by simp at m; rw [abs_le]; constructor <;> linarith
    have : |(r i).eval a g| < 1 / 4 := (r i).small a g s
    rw [abs_lt] at this
    rw [Nat.add_sub_cancel, h i a g s]
    simp; constructor <;> linarith
  · intro i l
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' l
    simpa [Rule.eval] using (h i 0 1 (by simp)).symm

structure Law {Ω : Type*} (M : Mean Ω) (a : ℕ → Ω → ℝ) (ℓ : ℕ → Ω → G) : Prop where
  le (i) : k i ≤ i
  small (i x) : |a i x| ≤ 1 / 4
  first : HasSecondFourthMomentBounds M (a 0)
  unit : M.E (a 0 * a 0) = 1
  succ (i x) : a (i + 1) x = (r i).eval (a (k i) x) (ℓ (k i) x)
  mean (i) : a i ∈ M.null.set
  harmonic (ρ i) : M.Zero fun x => minus j ρ (a i x) (ℓ i x)
  pair (ρ) {i l} : l < i → M.Zero fun x => minus j ρ (a i x) (ℓ i x) * plus j ρ (a l x) (ℓ l x) + plus j ρ (a l x) (ℓ l x) + minus j ρ (a i x) (ℓ i x)

theorem exists_law (t : Towers G j) (le : ∀ i, k i ≤ i) : ∃ (Ω : Type u) (M : Mean Ω) (a : ℕ → Ω → ℝ) (ℓ : ℕ → Ω → G), Law k r M a ℓ := by
  obtain ⟨T, tm, tk, th⟩ := exists_tower k r le
  obtain ⟨Ω, M, s, v, h, d, e⟩ := exists_mean t T
  obtain ⟨a, ℓ, rfl⟩ : ∃ (a : ℕ → Ω → ℝ) (ℓ : ℕ → Ω → G), s = fun x i => (2 ^ i / 2 * (1 + a i x), ℓ i x) :=
    ⟨fun i x => (s x i).1 / (2 ^ i / 2) - 1, fun i x => (s x i).2, by ext <;> simp; field_simp⟩
  have z (x) : a 0 x = 0 ∧ ℓ 0 x = 1 := by simpa using (v x).1.zero
  have step (i x) (s : |a (k i + 1) x| ≤ 1 / 4) : a (i + 2) x = (r i).eval (a (k i + 1) x) (ℓ (k i + 1) x) := by
    have := (v x).1.eq (i + 2) (by omega)
    rw [tk, th _ _ _ s] at this
    simpa using this
  have small (i x) : |a i x| ≤ 1 / 4 := by
    induction i using Nat.strong_induction_on with | _ i ih
    match i with
    | 0 => simp [z]
    | 1 => simpa using (v x).2
    | i + 2 =>
      have := ih (k i + 1) (by have := le i; omega)
      exact step i x this ▸ ((r i).small _ _ this).le
  have key (c : ℝ) (ρ) (f : Mat ρ →ₗ[ℝ] ℝ) {i l} (lt : l < i) : (fun x => c * a i x +
      f (minus j ρ (a i x) (ℓ i x) * plus j ρ (a l x) (ℓ l x) + plus j ρ (a l x) (ℓ l x) + minus j ρ (a i x) (ℓ i x))) ∈ M.null.set := by
    obtain ⟨φ, e⟩ := exists_term j (m := 2 ^ i / 2) (m' := 2 ^ l / 2) (by positivity) (by positivity) 0 c ρ f
    have : φ.eval j (T.centre i) (T.centre l) = 0 := by simpa [Tower.centre, tm] using e 0 0 1 1
    convert h _ (.term φ lt) using 1
    ext x; simp only [Function.comp, this, e _ _ _ _ (small i x) (small l x), zero_add, sub_zero]
  exact ⟨Ω, M, fun i => a (i + 1), fun i => ℓ (i + 1), le, fun _ => small _, by simpa using d, by simpa [sq, Pi.mul_def] using e, fun i x => step i x (small ..),
    fun i => by simpa using key 1 (r 0).rep 0 i.succ_pos, fun ρ i f => by simpa [z] using key 0 ρ f i.succ_pos,
    fun ρ _ _ lt f => by simpa using key 0 ρ f (Nat.succ_lt_succ lt)⟩

end GaussianFoundations.Laurent.Clifford
