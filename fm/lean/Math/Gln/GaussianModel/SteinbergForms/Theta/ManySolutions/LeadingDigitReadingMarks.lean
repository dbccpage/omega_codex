import Gln.GaussianModel.SteinbergRankThree.Line.BalancedPatterns.GaussianModel
import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.DigitReading

noncomputable section
namespace SteinbergForms.Theta
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives.Readings.Values Filter Topology Finset
open scoped BigOperators

variable {L : Lin} [World L] {T T' β : Type} [Fintype T] [Fintype T'] [Fintype β] {ϱ δ c η : ℝ}

structure Balanced (Y : T → L.Sub Unit) (ϱ δ : ℝ) : Prop where
  neutral (a) : Neutral (Y a)
  le {K : Lin} [Ranked K] {C : Class L} (j : PartialRankEmbedding C K) (X : K.Sub Unit) : (∀ a, C (Y a)) → 𝔼 a, rk (X ⊓ j (Y a)) ≤ ϱ * rk X + δ

namespace Many

theorem expect_comp {χ : T' → T} (u : Uniform χ) (f : T → ℝ) : 𝔼 a, f (χ a) = 𝔼 a, f a := by
  classical
  calc _ = ∑ b, f b * pr (χ · = b) := by simp [prob_eq_expect₃, mul_expect, ← expect_sum_comm]
    _ = _ := by simp [u.fibre, expect_eq_sum_div_card, sum_mul, div_eq_mul_inv]

theorem _root_.SteinbergForms.Theta.Balanced.comp {Y : T → L.Sub Unit} (h : Balanced Y ϱ δ) {χ : T' → T} (u : Uniform χ) : Balanced (fun a => Y (χ a)) ϱ δ :=
  ⟨fun _ => h.neutral _, fun j X m => (expect_comp u fun a => rk (X ⊓ j (Y a))).trans_le (h.le j X (u.surjective.forall.2 m))⟩

variable (β) in
def Tilts {T : Type} [AddCommGroup T] (Y : T → L.Sub Unit) (R c η : ℝ) : Prop :=
  ∀ a₀ (a : β → T), ∃ Z, rk Z = c ∧ ∀ k : β → ℤ, (∀ i, |(k i : ℝ)| ≤ R) → exc Z (Y (a₀ + ∑ i, k i • a i)) ≤ η * c

namespace Marks
open Maass.Legs.Patterns (uniform_of_dvd exists_near_uniform exists_sorting uniform_eval)

variable (Q : ℕ) [NeZero Q] {q : ℕ} [NeZero q]

def digits : ZMod (Q * Q) ≃ Fin Q × Fin Q := (⟨fun x => ⟨x.val, x.val_lt⟩, fun x => x.1, fun _ => by simp, fun x => Fin.ext (ZMod.val_cast_of_lt x.2)⟩ :
  ZMod (Q * Q) ≃ Fin (Q * Q)).trans finProdFinEquiv.symm

def lead (x : ZMod (Q * Q)) : Fin Q := (digits Q x).1

theorem uniform_lead (u) : Uniform fun x => lead Q (x + u) := Uniform.fst.comp (.equiv ((Equiv.addRight u).trans (digits Q)))

theorem prob_leadingDigit_succ_ne_le (u) : pr (fun x => lead Q (x + (u + 1)) ≠ lead Q (x + u)) ≤ 1 / Q := by
  have p := NeZero.pos Q
  refine (prob_mono₈ fun x n => ?_).trans (((Uniform.snd.comp (.equiv ((Equiv.addRight u).trans (digits Q)))).fibre ⟨Q - 1, by omega⟩).trans (by simp)).le
  rw [← add_assoc] at n
  refine Fin.ext (by_contra fun (h : ¬(x + u).val % Q = Q - 1) => n (Fin.ext ?_))
  generalize x + u = y at h
  have e : (y.val + 1) / Q = y.val / Q := Nat.div_eq_of_lt_le ((Nat.div_mul_le_self ..).trans (by omega)) (by
    have := Nat.div_add_mod' y.val Q; have := Nat.mod_lt y.val p; rw [add_mul]; omega)
  change (y + 1).val / Q = y.val / Q
  rw [← e, ← ZMod.val_cast_of_lt (n := Q * Q) (a := y.val + 1) ((Nat.div_lt_iff_lt_mul p).1 (e ▸ Nat.div_lt_of_lt_mul y.val_lt))]; simp

theorem prob_leadingDigit_add_ne_le (u) (k : ℤ) : pr (fun x => lead Q (x + (u + k)) ≠ lead Q (x + u)) ≤ |(k : ℝ)| / Q := by
  have h (u) (k : ℕ) : pr (fun x => lead Q (x + (u + k)) ≠ lead Q (x + u)) ≤ k / Q := by
    induction k with
    | zero => simp
    | succ k ih => exact (prob_le_add₄ fun x => by push_cast; rw [add_assoc u]; grind).trans ((add_le_add ih (prob_leadingDigit_succ_ne_le Q (u + k))).trans_eq (by push_cast; ring))
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using h u k
  · simpa [eq_comm] using h (u + -k) k

def two (x : ZMod q) : ZMod (Q * Q) := ⌊(Q * Q : ℝ) * x.val / q⌋

omit [NeZero Q] in
theorem two_cast (k : ℤ) : two Q (k : ZMod q) = ⌊(Q * Q : ℝ) * k / q⌋ := by
  have : (q : ℝ) ≠ 0 := NeZero.ne _
  have e : (Q * Q : ℝ) * (k : ZMod q).val / q = Q * Q * k / q - ((Q * Q : ℕ) * (k / q) : ℤ) := by
    rw [← Int.cast_natCast (ZMod.val _), ZMod.val_intCast, Int.emod_def]; push_cast; field
  rw [two, e, Int.floor_sub_intCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self]; simp

theorem uniform_digits (d : ℕ) [NeZero d] : Uniform fun x : ZMod q × Fin d => (x.2.1 + d * x.1 : ZMod q) := by
  let e : ZMod q ≃ Fin q := ⟨fun x => ⟨x.val, x.val_lt⟩, fun x => x.1, fun _ => by simp, fun x => Fin.ext (ZMod.val_cast_of_lt x.2)⟩
  simpa [e, Fin.modNat] using (Uniform.equiv e.symm).comp (Uniform.snd.comp (.equiv
    ((e.prodCongr (.refl (Fin d))).trans (finProdFinEquiv.trans ((finCongr (mul_comm q d)).trans finProdFinEquiv.symm)))))

theorem prob_two_affine_eq_le (d : ℕ) [NeZero d] (b : ZMod q) (y) : pr (fun x : ZMod q => two Q (d * x + b : ZMod q) = y) ≤ 1 / (Q * Q) + (1 + d) / q := by
  classical
  have : (0 : ℝ) < q := mod_cast NeZero.pos q
  have : (0 : ℝ) < Q := mod_cast NeZero.pos Q
  let u := ⌈(y.val * q / (Q * Q) : ℝ)⌉₊
  have l (x : ZMod q) (m : two Q x = y) : u ≤ x.val ∧ x.val < u + ⌈(q / (Q * Q) : ℝ)⌉₊ := by
    have e := congrArg (fun y : ZMod (Q * Q) => (y.val : ℤ)) m
    simp only [two, ZMod.val_intCast] at e
    rw [Int.emod_eq_of_lt (by positivity) (Int.floor_lt.2 (by push_cast; field_simp; exact mod_cast x.val_lt)), Int.floor_eq_iff, Int.cast_natCast] at e
    refine ⟨Nat.ceil_le.2 ?_, (Nat.lt_ceil.2 ?_).trans_le (Nat.ceil_add_le ..)⟩ <;> field_simp at e ⊢ <;> linarith
  let S := (Ico u (u + (⌈(q / (Q * Q) : ℝ)⌉₊ + d))).image fun k : ℕ => k - b
  rw [← Uniform.fst (Ω' := Fin d)]
  refine (prob_mono₈ fun x h => ?_).trans ((uniform_digits d (· ∈ S)).trans_le ?_)
  · exact mem_image.2 ⟨(d * x.1 + b).val + x.2, mem_Ico.2 (by have := l _ h; omega), by rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring⟩
  rw [pr, Nat.card_eq_finsetCard, Nat.card_zmod]
  grw [card_image_le, Nat.card_Ico, Nat.add_sub_cancel_left, Nat.cast_add, Nat.ceil_lt_add_one (by positivity)]; exact le_of_eq (by field)

theorem prob_leadingDigit_eq_le (d : ℕ) [NeZero d] (b : ZMod q) (φ y) : pr (fun x : ZMod q => lead Q (φ + two Q (d * x + b : ZMod q)) = y) ≤ 1 / Q + Q * (1 + d) / q := by
  classical
  have : (Q : ℝ) ≠ 0 := NeZero.ne _
  have e := (uniform_lead Q φ).fibre y
  rw [prob_eq_expect₃, expect_eq_sum_div_card, div_eq_iff (by simp [NeZero.ne])] at e
  rw [← sum_prob_fiber fun x : ZMod q => two Q (d * x + b : ZMod q)]
  calc _ ≤ ∑ u, (if lead Q (u + φ) = y then 1 else 0) * (1 / (Q * Q) + (1 + d) / q : ℝ) := sum_le_sum fun u _ => by
        split
        · simpa using (prob_mono₈ fun _ => And.right).trans (prob_two_affine_eq_le Q d b u)
        · simpa using prob_mono₈ (q := fun _ : ZMod q => False) (by grind)
    _ = _ := by rw [← sum_mul, e]; simp; field

def reading {M : ℕ} (s : ZMod q × ZMod q) (x : ZMod (Q * Q) × Fin M) : Fin Q := lead Q (x.1 + two Q (x.2.1 * s.1 + s.2 : ZMod q))

variable {M : ℕ} [NeZero M]

theorem uniform_leadingDigitReading (s : ZMod q × ZMod q) : Uniform (reading Q (M := M) s) := by
  simpa using! (uniform_lead Q 0).comp (Uniform.fst.comp (.equiv (.prodCongrLeft fun l : Fin M => .addRight (two Q (l.1 * s.1 + s.2 : ZMod q)))))

omit [NeZero M] in
theorem prob_leadingDigit_reading_collision_le {x y : ZMod (Q * Q) × Fin M} (n : x.2 ≠ y.2) : pr (fun s : ZMod q × ZMod q => reading Q s y = reading Q s x) ≤ 1 / Q + Q * M / q := by
  wlog l : x.2 < y.2
  · simpa only [eq_comm] using this Q (q := q) n.symm (by omega)
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 l.le)
  have : NeZero d := ⟨by omega⟩
  have i : Function.Injective fun s : ZMod q × ZMod q => ((x.2.1 * s.1 + s.2 : ZMod q), s.1) := fun s t e => by
    obtain ⟨a, b⟩ := Prod.mk.inj e
    exact Prod.ext b (by simpa [b] using a)
  refine le_trans (le_of_eq ?_) ((Uniform.equiv (.ofBijective _ i.bijective_of_finite) fun s => lead Q (y.1 + two Q (d * s.2 + s.1 : ZMod q)) = lead Q (x.1 + two Q s.1)).trans_le ?_)
  · simp only [reading, Equiv.ofBijective_apply, e]; congr! 6; push_cast; ring
  rw [fubini_pr_prod_eq_expect_pr]
  exact expect_le univ_nonempty fun a _ => (prob_leadingDigit_eq_le Q d a y.1 (lead Q (x.1 + two Q a))).trans (by gcongr; norm_cast; omega)

def spread {Ω G : Type} [Fintype G] (f : Ω → G) : ℝ := ∑ y, (pr (f · = y) - (Nat.card G : ℝ)⁻¹) ^ 2

theorem spread_eq {Ω G : Type} [Fintype G] [Fintype Ω] [Nonempty Ω] (f : Ω → G) : spread f = 𝔼 x, pr (f · = f x) - (Nat.card G : ℝ)⁻¹ := by
  classical
  have : Nonempty G := .map f ‹_›
  have a : ∑ y, pr (f · = y) = 1 := by simpa using sum_prob_fiber f fun _ => True
  have b : ∑ y, pr (f · = y) ^ 2 = 𝔼 x, pr (f · = f x) := by
    conv_lhs => enter [2, y]; rw [sq]; rhs; rw [prob_eq_expect₃]
    simp [mul_expect, ← expect_sum_comm]
  simp only [spread, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, a, b]; simp; field

theorem expect_spread_le (j : ℕ) : 𝔼 s : Fin j → ZMod q × ZMod q, spread (fun x i => reading Q (M := M) (s i) x) ≤ 1 / M + j * (Q * M / q) := by
  classical
  have o : (1 / Q : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast NeZero.one_le) Q.cast_nonneg
  have each (x y : ZMod (Q * Q) × Fin M) : pr (fun s : Fin j → ZMod q × ZMod q => (fun i => reading Q (s i) y) = fun i => reading Q (s i) x) ≤
      (if y.2 = x.2 then 1 else 0) + (j * (Q * M / q) + (1 / Q) ^ j) := by
    simp only [funext_iff]
    rw [prob_pi₃ fun _ s => reading Q s y = reading Q s x, prod_const, card_univ, Fintype.card_fin]
    have le : pr (fun s : ZMod q × ZMod q => reading Q s y = reading Q s x) ≤ 1 := (prob_mono₈ fun _ _ => trivial).trans prob_true₃.le
    split
    · exact le_add_of_le_of_nonneg (pow_le_one₀ (prob_nonneg₇ _) le) (by positivity)
    have k := prob_leadingDigit_reading_collision_le Q (q := q) (Ne.symm ‹_›)
    have z := prob_nonneg₇ fun s : ZMod q × ZMod q => reading Q s y = reading Q s x
    generalize pr (fun s : ZMod q × ZMod q => reading Q s y = reading Q s x) = p at *
    induction j with
    | zero => simp
    | succ j ih =>
      have := pow_le_one₀ (n := j) z le; have := pow_nonneg z j; have : (0 : ℝ) ≤ Q * M / q := by positivity
      have := mul_le_mul_of_nonneg_right ih (show (0 : ℝ) ≤ 1 / Q by positivity)
      have := mul_le_of_le_one_right (show (0 : ℝ) ≤ j * (Q * M / q) by positivity) o
      push_cast; rw [pow_succ, pow_succ]; nlinarith
  simp only [spread_eq, expect_sub_distrib, Fintype.expect_const, sub_le_iff_le_add]
  rw [expect_comm]
  refine expect_le univ_nonempty fun x _ => ?_
  simp only [prob_eq_expect₃] at each ⊢
  rw [expect_comm]
  refine (expect_le_expect fun y _ => each x y).trans ?_
  rw [expect_add_distrib, ← prob_eq_expect₃, Uniform.snd.fibre]; simp [add_assoc]

theorem exists_list (a₀ : ZMod q × ZMod q) (a : β → ZMod q × ZMod q) {R : ℝ} : ∃ f : ZMod (Q * Q) × Fin M → ZMod (Q * Q) × (β → ZMod (Q * Q)),
    ∀ k : β → ℤ, (∀ i, |(k i : ℝ)| ≤ R) → ∃ ψ : _ → _, pr (fun x => reading Q (a₀ + ∑ i, k i • a i) x ≠ ψ (f x)) ≤ (Fintype.card β * R + 1) / Q := by
  let v (l : Fin M) (s : ZMod q × ZMod q) : ZMod q := l.1 * s.1 + s.2
  refine ⟨fun x => (x.1 + two Q (v x.2 a₀), fun i => two Q (v x.2 (a i))), fun k h => ⟨fun p => lead Q (p.1 + ∑ i, k i * p.2 i), ?_⟩⟩
  rw [← Uniform.equiv (.prodComm ..) _, fubini_pr_prod_eq_expect_pr]
  refine expect_le univ_nonempty fun l _ => ?_
  choose n e using fun s => ZMod.intCast_surjective (v l s)
  have sum : v l (a₀ + ∑ i, k i • a i) = (n a₀ + ∑ i, k i * n (a i) : ℤ) := by
    push_cast; simp [e, v, Prod.fst_sum, Prod.snd_sum, mul_add, sum_add_distrib, mul_sum, mul_left_comm]; ring
  let t (n : ℤ) : ℝ := Q * Q * n / q
  refine le_trans (le_of_eq (prob_congr₈ fun φ => ?_)) ((prob_leadingDigit_add_ne_le Q (two Q (v l a₀) + ∑ i, k i * two Q (v l (a i)))
    (⌊t (n a₀ + ∑ i, k i * n (a i))⌋ - (⌊t (n a₀)⌋ + ∑ i, k i * ⌊t (n (a i))⌋))).trans ?_)
  · change lead Q (φ + two Q (v l _)) ≠ lead Q (φ + _ + _) ↔ _
    rw [sum]; simp only [Equiv.prodComm_apply, Prod.swap, ← e, two_cast]; simp [t, add_assoc]
  have lin : t (n a₀ + ∑ i, k i * n (a i)) = t (n a₀) + ∑ i, k i * t (n (a i)) := by
    simp only [t]; push_cast; simp only [mul_add, add_div, mul_sum, sum_div]; congr! 2; ring
  have b i : |k i * (t (n (a i)) - ⌊t (n (a i))⌋)| ≤ R := by
    rw [abs_mul, Int.self_sub_floor, Int.abs_fract]; exact (mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le).trans (h i)
  have := abs_le.1 ((abs_sum_le_sum_abs _ univ).trans (sum_le_card_nsmul _ _ _ fun i _ => b i))
  simp only [mul_sub, sum_sub_distrib, card_univ, nsmul_eq_mul] at this
  gcongr; rw [lin, abs_le]; push_cast
  constructor <;> linarith [Int.floor_le (t (n a₀)), Int.lt_floor_add_one (t (n a₀)), Int.floor_le (t (n a₀) + ∑ i, k i * t (n (a i))),
    Int.lt_floor_add_one (t (n a₀) + ∑ i, k i * t (n (a i)))]

open SteinbergRankThree.Line.Patterns (Model) in
theorem balanced {Ω G H : Type} [Fintype Ω] [Nonempty Ω] [Fintype G] [Nonempty G] [Nonempty T] {j ε} (m : Model L Ω G H j ϱ c η ε δ) {f : T → Ω → G} (u : ∀ s, Uniform (f s))
    (d : Nat.card (Fin j → G) ∣ Nat.card Ω) (pj : 0 < j) (p : 0 < δ) (pε : 0 ≤ ε) (r : 0 ≤ ϱ)
    (h : 𝔼 s : Fin j → T, spread (fun x i => f (s i) x) ≤ ε * (δ / Nat.card (Fin j → G)) ^ 2) : Balanced (fun s => m.Y (f s)) ϱ (3 * ε) := by
  refine ⟨fun _ => m.neutral (u _), fun e X mem => ?_⟩
  have z : 0 < δ / Nat.card (Fin j → G) := div_pos p (mod_cast Nat.card_pos)
  have := rk_nonneg X
  have each (s : Fin j → T) : ∑ i, rk (X ⊓ e (m.Y (f (s i)))) ≤ j * (ϱ * rk X + 2 * ε + spread (fun x i => f (s i) x) / (δ / Nat.card (Fin j → G)) ^ 2) := by
    obtain l | l := le_total 1 (spread (fun x i => f (s i) x) / (δ / Nat.card (Fin j → G)) ^ 2)
    · grw [← l, sum_le_card_nsmul _ _ 1 fun i _ => by simpa using rk_mono (le_top (a := X ⊓ e (m.Y (f (s i)))))]
      simpa using le_mul_of_one_le_right (α := ℝ) j.cast_nonneg (le_add_of_nonneg_left (by positivity))
    rw [div_le_one (by positivity)] at l
    obtain ⟨g, v, near⟩ := exists_near_uniform d p.le (f := fun x i => f (s i) x) fun y => by
      have := abs_le_of_sq_le_sq' ((single_le_sum (fun _ _ => sq_nonneg _) (mem_univ y)).trans l) z.le
      linear_combination this.2
    have k := m.indep e X (M := fun i => m.Y (f (s i))) v fun _ => mem _
    grw [sum_sub_distrib, sum_le_sum fun i _ => (excess_le_dist₂ ..).trans (m.rare (u (s i)) (q' := (g · i)) ((uniform_eval i).comp v)
      ((prob_mono₈ fun x => mt (congrFun · i)).trans near))] at k
    grw [← show 0 ≤ spread fun x i => f (s i) x from sum_nonneg fun _ _ => sq_nonneg _]
    simp at k ⊢; linarith
  have main := expect_le_expect (s := univ) fun s _ => each s
  simp only [expect_sum_comm, fun i : Fin j => expect_comp (uniform_eval i) fun s : T => rk (X ⊓ e (m.Y (f s))), ← mul_expect, expect_add_distrib, ← expect_div,
    Fintype.expect_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at main
  linarith [le_of_mul_le_mul_left main (Nat.cast_pos.2 pj), (div_le_iff₀ (pow_pos z 2)).2 h]

end Marks

open Marks Maass.Legs.Patterns in
variable (L β) in
theorem exists_marks [Motives.HasReadings L] (r : 0 < ϱ) (pη : 0 < η) : ∃ c > 0, ∀ δ > 0, ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) [NeZero q], 2 ^ (J * k) ≤ q →
    ∃ Y : ZMod q × ZMod q → L.Sub Unit, Balanced Y ϱ δ ∧ Many.Tilts β Y (2 ^ k) c η := by
  classical
  let b := Fintype.card β
  have r' : min ϱ 2⁻¹ ∈ Set.Ioo 0 1 := ⟨by positivity, min_lt_of_right_lt (by norm_num)⟩
  obtain ⟨c, pc, h⟩ := SteinbergRankThree.Line.Patterns.exists_model L (b := 2 * b + 2) (by omega) r' (half_pos pη)
  refine ⟨c, pc, fun κ pκ => ?_⟩
  obtain ⟨ε, p, l⟩ := exists_between (show 0 < min (η / 2 * c) (κ / 3) by positivity)
  obtain ⟨l, l'⟩ := lt_min_iff.1 l
  obtain ⟨j, pj, δ, pδ, h⟩ := h ε p
  have big (x : ℝ) : ∀ᶠ k : ℕ in atTop, x ≤ 2 ^ k := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop x
  use 4 * (2 * j + 2 * b + 3)
  filter_upwards [(tendsto_id.const_mul_atTop' two_pos).eventually h, big ((1 + j) / (ε * δ ^ 2)), big (4 * (b + 1) / δ), big (8 / δ)] with k h b₁ b₂ b₃ q _ le
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = 2 ^ (2 * k) := ⟨_, rfl⟩
  have : NeZero Q := ⟨by simp [hQ]⟩
  have one : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have sq : (Q : ℝ) = 2 ^ k * 2 ^ k := by rw [hQ]; push_cast; ring
  have o : (1 : ℝ) ≤ Q := mod_cast NeZero.one_le
  let M := Q ^ (2 * j + 2 * b + 3)
  have := NeZero.pos M
  replace le : M * M ≤ q := le_trans (by simp only [M, hQ]; ring_nf; rfl) le
  have dvd {i} (l : i ≤ 2 * j + 2 * b + 3) : Q ^ i ∣ Nat.card (ZMod (Q * Q) × Fin M) := by simpa using (pow_dvd_pow Q l).mul_left _
  have : Power 2 (ZMod (Q * Q) × Fin M) := ⟨2 * k * (2 * j + 2 * b + 5), by simp [M, hQ]; ring⟩
  obtain ⟨m⟩ := h (ZMod (Q * Q) × Fin M) (Fin Q) (Fin (Q ^ (2 * b + 3))) (by simpa) (by simp [hQ]; ring)
  have bal := balanced m (f := Marks.reading Q (q := q)) (Marks.uniform_leadingDigitReading Q) (by simpa using dvd (i := j) (by omega)) pj pδ p.le r'.1.le <| by
    have u : (Q : ℝ) ^ (2 * j + 2) ≤ M := by simpa [M] using pow_le_pow_right₀ o (by omega)
    replace b₁ : (1 + j) / (ε * δ ^ 2) ≤ Q := by nlinarith
    grw [expect_spread_le Q, ← show (M * M : ℝ) ≤ q from mod_cast le, mul_div_mul_right _ _ (NeZero.ne _), ← u]
    simp only [Nat.card_eq_fintype_card, Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow, pow_add, pow_mul']
    field_simp at b₁ ⊢; nlinarith
  refine ⟨_, ⟨bal.1, fun e X n => (bal.2 e X n).trans (by have := rk_nonneg X; grw [min_le_left]; linarith)⟩, fun a₀ a => ?_⟩
  obtain ⟨f, hf⟩ := Marks.exists_list Q (M := M) a₀ a (R := 2 ^ k)
  obtain ⟨P, φ, u, small⟩ := exists_sorting (β := Fin (Q ^ (2 * b + 3))) (δ := δ / 8) (by simpa using dvd (i := 2 * b + 3) (by omega)) (by positivity) f <| by
    have : 1 ≤ δ / 8 * 2 ^ k := by field_simp at b₃ ⊢; exact b₃
    calc _ = (1 : ℝ) ^ 2 * Q ^ (2 * b + 2) := by simp [b]; ring
      _ ≤ (δ / 8 * 2 ^ k) ^ 2 * Q ^ (2 * b + 2) := by gcongr
      _ = _ := by simp [sq]; ring
  obtain ⟨Z, -, rank, gain⟩ := m.factor u
  refine ⟨Z, rank, fun n hn => ?_⟩
  obtain ⟨χ, e⟩ := hf n hn
  obtain ⟨g, v⟩ := uniform_of_dvd (Ω := Fin (Q ^ (2 * b + 3))) (α := Fin Q) (by simp)
  have w := Marks.uniform_leadingDigitReading Q (M := M) (a₀ + ∑ i, n i • a i)
  obtain ⟨ψ, v, near⟩ := exists_uniform w u v fun y => χ (φ y)
  replace e := e.trans (show (b * 2 ^ k + 1) / Q ≤ δ / 4 by rw [sq]; field_simp at b₂ ⊢; nlinarith)
  have rare := m.rare w (v.comp u) (near.trans (by
    grw [prob_le_add₄ (q := fun x => f x ≠ φ (P x)) (r := fun x => Marks.reading Q (a₀ + ∑ i, n i • a i) x ≠ χ (f x)) (by grind), small, e]; linarith))
  rw [dist_comm] at rare
  grw [excess_triangle₄ Z (m.Y fun x => ψ (P x)), gain ψ v, excess_le_dist₂, rare]; linarith

end Many
end SteinbergForms.Theta
