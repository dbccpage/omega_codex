import Gln.GaussianModel.TensorProducts.Cycles.LabelTest

open Grand.Limit GaussianTensorProducts.Cycle Finset
namespace GaussianTensorProducts.Theory

variable {I P ι J : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R : ι → ℝ} {𝒯 : Theory R P} {x y z e u E U V W : ι → P → ℝ} {T S : ι → Set P}
  {X Z : ι → Loc P} {s : Finset J} {a b : J → ι → P → ℝ}

theorem NullOff.beside (h : 𝒯.NullOff (fun i => (S i)ᶜ) fun i => cut (W i) * Z i) (l : 𝒯.Lives S X) : 𝒯.Null fun i => X i * cut (W i) * Z i :=
  ((h.mul_lives l).null fun _ _ _ z => z.1 z.2).congr fun _ => by ring

variable (𝒯 T W z u) in
structure Traces : Prop where
  slim : 𝒯.Slim u
  off : 𝒯.NullOff T fun i => cut (fun p => max (W i p - u i p) 0) * (dv (z i) - dv (u i))

namespace Traces
variable (h : 𝒯.Traces z u W T)
include h

theorem mono (s : 𝒯.Slim V) (l : ∀ i, ∀ p ∈ 𝒯.good i, V i p ≤ W i p) : 𝒯.Traces z u V T :=
  have := h.slim; ⟨this, h.off.lower (by tame) (by tame) fun i p m => by grw [l i p m]⟩

theorem shift (k : 𝒯.Slim e) (le : ∀ i, ∀ p ∈ 𝒯.good i, e i p ≤ u i p) :
    𝒯.Traces (fun i p => z i p - e i p) (fun i p => u i p - e i p) (fun i p => W i p - e i p) T :=
  ⟨h.slim.sub k le, by simpa only [divisor_sub₂, sub_sub_sub_cancel_right] using h.off⟩

theorem step (g : 𝒯.Good z) (t : 𝒯.IsTest W Z) (t' : 𝒯.Tame Z) (k : 𝒯.NullOff T fun i => cut (fun p => min (W i p) (u i p)) * Z i) :
    𝒯.NullOff T fun i => cut (W i) * (dv (z i) * Z i) := by
  have a := h.slim
  have b := t.slim
  have := (((IsTest.dv b g).sub (.dv b a.good)).mul t).off_add (b.min a) (V := fun i p => max (W i p - u i p) 0) (by tame)
    ((k.mul ((Tame.dv g).sub (.dv a.good))).congr fun _ => by ring) ((h.off.mul t').congr fun _ => mul_assoc ..) (Below.refl.congr (by grind))
  exact (this.add (t.off_mul a.good a.nonneg k)).congr fun _ => by ring

end Traces

theorem Slim.off_pow (w : 𝒯.Slim W) (g : 𝒯.Good z) (h : ∀ k ∈ s, 𝒯.Traces z (b k) W T)
    (zero : ∀ i, ∀ p ∈ 𝒯.good i, p ∉ T i → 0 < W i p → ∃ k ∈ s, b k i p = 0) : 𝒯.NullOff T fun i => cut (W i) * dv (z i) ^ #s := by
  induction s using Finset.cons_induction generalizing W with
  | empty => simpa using ((Lives.cut w).mono (T := T) fun i p m z => by_contra fun n => by simpa using zero i p m n z).off
  | cons t s _ ih =>
    obtain ⟨k, h⟩ := (forall_mem_cons ..).1 h
    refine (k.step g (by tame) (by tame) (ih (w.min k.slim) (fun l m => (h l m).mono (w.min k.slim) (by simp)) fun i p m n z => ?_)).congr (by simp [pow_succ'])
    simpa [(lt_min_iff.1 z).2.ne'] using zero i p m n (lt_min_iff.1 z).1

theorem NullOff.of_neg_pow {j : ℕ} (h : 𝒯.NullOff T fun i => cut (W i) * dv (fun p => -x i p) ^ j) : 𝒯.NullOff T fun i => cut (W i) * dv (x i) ^ j :=
  (h.mul (Tame.one.neg.pow j)).congr fun i => by rw [mul_assoc, ← mul_pow, divisor_neg₂, neg_mul_neg, mul_one]

theorem Slim.exists_least (w : 𝒯.Slim W) (h : ∀ k ∈ s, 𝒯.Slim (a k)) :
    ∃ e, 𝒯.Slim e ∧ ∀ i p, e i p ≤ W i p ∧ (∀ k ∈ s, e i p ≤ a k i p) ∧ (e i p = W i p ∨ ∃ k ∈ s, e i p = a k i p) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨W, w, by simp⟩
  | cons t s _ ih =>
    obtain ⟨k, h⟩ := (forall_mem_cons ..).1 h
    obtain ⟨e, x, y⟩ := ih h
    exact ⟨_, x.min k, fun i p => by have := y i p; clear ih h y; grind⟩

theorem Slim.off_theta (w : 𝒯.Slim W) (gx : 𝒯.Good x) (gy : 𝒯.Good y) (ha : ∀ k ∈ s, 𝒯.Traces y (a k) W T) (hb : ∀ k ∈ s, 𝒯.Traces (fun i p => -x i p) (b k) W T)
    (h : ∀ i, ∀ p ∈ 𝒯.good i, p ∉ T i → 0 < W i p → (∃ k ∈ s, a k i p = 0) ∧ (∃ k ∈ s, b k i p = 0) ∧
      ∀ k ∈ s, a k i p + b k i p < W i p → ∃ l ∈ s, l ≠ k ∧ a l i p + b l i p ≤ a k i p + b k i p) :
    𝒯.NullOff T fun i => cut (W i) * theta (dv (x i)) (dv (y i)) #s := by
  induction s using Finset.cons_induction generalizing W y a with
  | empty => simpa [theta] using NullOff.zero
  | cons t s out ih =>
    have pos (i : ι) (p : P) (m : p ∈ 𝒯.good i) (k : J) (n : k ∈ cons t s out) := And.intro ((ha k n).slim.nonneg i p m) ((hb k n).slim.nonneg i p m)
    rw [forall_mem_cons] at ha hb
    obtain ⟨e, se, least⟩ := (w.min hb.1.slim).exists_least fun k m => (ha.2 k m).slim
    have w' := w.sub se fun i p _ => (le_min_iff.1 (least i p).1).1
    have ha' (k : J) (m : k ∈ s) := (ha.2 k m).shift se fun i p _ => (least i p).2.1 k m
    have hb' := hb.1.shift se fun i p _ => (le_min_iff.1 (least i p).1).2
    have zero : ∀ i, ∀ p ∈ 𝒯.good i, p ∉ T i → 0 < W i p - e i p → ∃ k ∈ s, a k i p - e i p = 0 := fun i p m n z => by
      obtain ⟨⟨k, x, y⟩, -, two⟩ := h i p m n (by linarith [se.nonneg i p m])
      have a := two t (mem_cons_self ..); have b := least i p; have c := pos i p m; have d := se.nonneg i p m
      clear * - a b c d x y z; grind
    have first : 𝒯.NullOff T fun i => cut (e i) * dv (y i) := by
      simpa using se.off_pow (s := {t}) (b := a) (T := T) gy (by simpa using ha.1.mono se fun i p _ => (le_min_iff.1 (least i p).1).1) fun i p m n z => by
        have a := least i p; have b := (h i p m n (by grind)).1
        clear * - a b z; grind
    have second := (se.off_pow gx.neg (fun k m => (hb.2 k m).mono se fun i p _ => (le_min_iff.1 (least i p).1).1) fun i p m n z => by
      have a := (least i p).1; have b := (h i p m n (z.trans_le (le_min_iff.1 a).1)).2.1
      clear * - a b z; grind).of_neg_pow
    have third := hb'.step (gx.neg.sub se.good) (by tame) (by tame) <| ih (w'.min hb'.slim) (gy.sub se.good) (fun k m => (ha' k m).mono (w'.min hb'.slim) (by simp))
      (fun k m => (hb.2 k m).mono (w'.min hb'.slim) fun i p m => (min_le_left ..).trans (sub_le_self _ (se.nonneg i p m))) fun i p m n z => by
        have d := se.nonneg i p m
        obtain ⟨-, x, two⟩ := h i p m n (by linarith [(lt_min_iff.1 z).1])
        refine ⟨zero i p m n (lt_min_iff.1 z).1, by clear * - x z d; grind, fun k mem lt => ?_⟩
        obtain ⟨l, x, y⟩ := two k (mem_cons_of_mem mem) (by linarith [(lt_min_iff.1 lt).1])
        have c := pos i p m l x
        exact ⟨l, by clear * - x y c lt; grind⟩
    have fourth := (IsTest.dv w' gy).off_mul se.good se.nonneg (first.lower (w'.min se) (by tame) (by simp))
    obtain ⟨H, tH, eq⟩ : ∃ H, 𝒯.Tame H ∧ ∀ i, theta (dv (x i)) (dv (y i)) #s - theta (dv (x i)) (dv (y i) - dv (e i)) #s = dv (e i) * H i := by
      induction #s with
      | zero => exact ⟨_, .zero, by simp [theta]⟩
      | succ j k =>
        obtain ⟨H, t, eq⟩ := k
        exact ⟨_, ((Tame.dv gy).mul t).add ((Tame.dv gx).theta ((Tame.dv gy).sub (.dv se.good)) j), fun i => by
          simp only [theta_succ]; linear_combination dv (y i) * eq i⟩
    refine ((IsTest.dv w gx).theta (.dv w gy) _).off_add se w' (((first.mul ((Tame.dv gx).theta (.dv gy) #s)).add second).congr fun i => ?_)
      ((((w'.off_pow (gy.sub se.good) ha' zero).sub third).add (fourth.mul tH)).congr fun i => ?_) (Below.refl.congr (by simp))
    · rw [card_cons, theta_succ]; ring
    simp only [card_cons, theta_succ, divisor_sub₂, divisor_neg₂]
    linear_combination cut (fun p => W i p - e i p) * (mul_theta (dv (x i)) (dv (y i) - dv (e i)) #s - dv (y i) * eq i)

variable (𝒯) in
def IsAge (U x u : ι → P → ℝ) : Prop := ∃ A, 𝒯.Good A ∧ (𝒯.Null fun i => cut (U i) * (dv (A i) - dv (x i))) ∧
  ∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ A i p ∧ (0 < U i p → A i p = u i p)

variable (𝒯) in
def IsTailHalfBelow (U x u : ι → P → ℝ) : Prop := ∃ (B θ : ι → P → ℝ) (δ : ι → ℝ), 𝒯.Good B ∧ 𝒯.Label U (fun i p => θ i p) ∧ 𝒯.Label U (fun i p => ((θ i p)⁻¹ : ℝ)) ∧
  (𝒯.Null fun i => cut (U i) * (dv (B i) + lab (fun p => θ i p) * dv (x i))) ∧ Negligible R δ ∧ ∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ B i p ∧
    (0 < U i p → 0 < θ i p ∧ 0 ≤ u i p ∧ |min (U i p) (B i p / θ i p) - min (U i p) (u i p)| ≤ δ i * U i p)

theorem IsAge.traces (h : 𝒯.IsAge U x u) (s : 𝒯.Slim U) (e : 𝒯.Slim E) (le : ∀ i, ∀ p ∈ 𝒯.good i, p ∉ T i → 0 < U i p → E i p ≤ u i p) :
    ∃ v, 𝒯.Traces (fun i p => x i p - E i p) v U T ∧ ∀ i, ∀ p ∈ 𝒯.good i, p ∉ T i → 0 < U i p → v i p = min (U i p) (u i p - E i p) := by
  obtain ⟨A, g, null, h⟩ := h
  have m := (s.add e).min_good g fun i p m => (h i p m).1
  have v := Slim.posPart (m.good.sub e.good) (m.vertical.sub e.vertical)
  have d := Slim.posPart (s.good.sub v.good) (s.vertical.sub v.vertical)
  have := ((Lives.cut d).mul (.signed ((g.sub e.good).sub v.good) (e.vertical.of_le fun i p m => by
    have a := (h i p m).1; have b := e.nonneg i p m; clear * - a b; grind))).mono (T := T) fun i p m z => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at z
      have a := h i p m; have b := le i p m; clear * - a b z; grind
  refine ⟨_, ⟨v, (this.off.sub (null.lower d (by tame) fun i p m => by simp [s.nonneg i p m]).off).congr fun i => ?_⟩, fun i p m n z => ?_⟩
  · simp only [divisor_sub₂]; ring
  have a := (h i p m).2 z; have b := le i p m n z; clear * - a b z; grind

theorem IsTailHalfBelow.traces (h : 𝒯.IsTailHalfBelow U x u) (T) :
    ∃ v, 𝒯.Traces (fun i p => -x i p) v U T ∧ ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → 0 ≤ u i p ∧ v i p = min (U i p) (u i p) := by
  obtain ⟨B, θ, δ, g, l, k, null, d, h⟩ := h
  have s := l.isTest.slim
  obtain ⟨Q, q, le⟩ := l.exists_le
  have t : 𝒯.Slim fun i p => θ i p * U i p := ⟨l.goodComplex_label_mul.re.congr (by simp), l.vertical.of_le (by simp), fun i p m =>
    (s.nonneg i p m).eq_or_lt.elim (fun e => by simp [← e]) fun z => (mul_pos ((h i p m).2 z).1 z).le⟩
  have b := t.min_good g fun i p m => (h i p m).1
  have le' : ∀ i, ∀ p ∈ 𝒯.good i, |min (θ i p * U i p) (B i p)| ≤ Q i * U i p := fun i p m => by
    grw [abs_of_nonneg (b.nonneg i p m), min_le_left, ← le i p m]; simpa using le_abs_self (θ i p * U i p)
  have near : 𝒯.Near (fun i p => (θ i p)⁻¹ * min (θ i p * U i p) (B i p)) fun i p => min (U i p) |u i p| := by
    obtain ⟨K, ε, a, e, size⟩ := s.good.size
    refine ⟨_, d.abs.mul_bounded (a.add e.bounded), fun i p m => le_trans (b := |δ i| * |U i p|) ?_ ?_⟩
    · obtain e | z := (s.nonneg i p m).eq_or_lt
      · simp [← e, (h i p m).1]
      obtain ⟨x, y, w⟩ := (h i p m).2 z
      dsimp only
      rw [mul_min_of_nonneg _ _ (inv_pos.2 x).le, inv_mul_cancel_left₀ x.ne', inv_mul_eq_div, abs_of_nonneg y, ← abs_mul]
      exact w.trans (le_abs_self _)
    grw [size i p m, abs_of_pos (majorant_pos p)]; exact le_of_eq (by ring)
  have v : 𝒯.Slim fun i p => min (U i p) |u i p| :=
    have z (i : ι) (p : P) (m : p ∈ 𝒯.good i) := le_min (s.nonneg i p m) (abs_nonneg (u i p))
    ⟨((k.good b.good q le').re.congr fun _ _ _ => by norm_cast).near near.symm, s.vertical.of_le fun i p m => by simp [abs_of_nonneg (z i p m)], z⟩
  have w := Slim.posPart (s.good.sub v.good) (s.vertical.sub v.vertical)
  have one : 𝒯.Null fun i => cut (U i) * (lab (fun p => ((θ i p)⁻¹ : ℝ)) * (dv (B i) - dv fun p => min (θ i p * U i p) (B i p)) + dv (x i) +
      dv fun p => min (U i p) |u i p|) := by
    have e : 𝒯.Null fun i => cut (U i) * (lab (fun p => ((θ i p)⁻¹ : ℝ) * (θ i p : ℂ)) - 1) * dv (x i) := .of_zero (by tame) fun i p m t => by
      by_cases z : t < U i p
      · simp [((h i p m).2 (t.2.trans_lt z)).1.ne']
      simp [cut, z]
    refine ((((k.mul_null null fun i p _ t z => by simp [cut, z.not_gt]).sub (k.exchange b.good q le')).sub ((Null.near near).mul (.cut s))).sub e).congr fun i => ?_
    rw [label_mul₃]; simp only [← Complex.ofReal_mul, complexDivisor_ofReal]; ring
  have two := Null.apart (s := {()}) w .zero (fun _ _ => g.sub b.good) (by simp) near.abs fun i p m => by
    obtain z | z := le_total (B i p) (θ i p * U i p)
    · exact .inr (by simp [z])
    obtain e | y := (s.nonneg i p m).eq_or_lt
    · exact .inl (by simp [← e, (h i p m).1])
    exact .inl (by simp [z, ((h i p m).2 y).1.ne'])
  have low (i : ι) (p : P) (m : p ∈ 𝒯.good i) : max (U i p - min (U i p) |u i p|) 0 ≤ U i p := by simp [s.nonneg i p m]
  refine ⟨_, ⟨v, (((k.mul_null two fun i p m t z => ?_).sub (one.lower w (by tame) low)).congr fun i => ?_).off⟩, fun i p m z => ?_⟩
  · simp only [Pi.mul_apply, cut_zero, sub_zero, cut_apply, ((low i p m).trans z).not_gt, ite_false, zero_mul]
  · simp only [prod_singleton, cut_zero, divisor_sub₂, divisor_neg₂]; ring
  have := ((h i p m).2 z).2.1
  exact ⟨this, by rw [abs_of_nonneg this]⟩

theorem Slim.off_stop (u : 𝒯.Slim U) (g : 𝒯.Good x) (hb : ∀ k ∈ s, 𝒯.IsTailHalfBelow U x (b k))
    (zero : ∀ i, ∀ p ∈ 𝒯.good i, p ∉ T i → 0 < U i p → ∃ k ∈ s, b k i p = 0) : 𝒯.NullOff T fun i => cut (U i) * dv (x i) ^ #s := by
  choose! v t e using fun k m => (hb k m).traces T
  exact (u.off_pow g.neg t fun i p m n z => (zero i p m n z).imp fun k h => ⟨h.1, by rw [(e k h.1 i p m z).2, h.2, min_eq_right z.le]⟩).of_neg_pow

theorem Slim.off_start (u : 𝒯.Slim U) (g : 𝒯.Good x) (se : 𝒯.Slim E) (ha : ∀ k ∈ s, 𝒯.IsAge U x (a k))
    (h : ∀ i, ∀ p ∈ 𝒯.good i, p ∉ T i → 0 < U i p → (∀ k ∈ s, E i p ≤ a k i p) ∧ ∃ k ∈ s, a k i p = E i p) :
    𝒯.NullOff T fun i => cut (U i) * (dv (x i) - dv (E i)) ^ #s := by
  choose! v t e using fun k x => (ha k x).traces u se fun i p m n z => (h i p m n z).1 k x
  simpa only [divisor_sub₂] using u.off_pow (g.sub se.good) t fun i p m n z => (h i p m n z).2.imp fun k h => ⟨h.1, by simp [e k h.1 i p m n z, h.2, z.le]⟩

theorem Slim.off_wall (u : 𝒯.Slim U) (g : 𝒯.Good x) (se : 𝒯.Slim E) (ha : ∀ k ∈ s, 𝒯.IsAge U x (a k)) (hb : ∀ k ∈ s, 𝒯.IsTailHalfBelow U x (b k))
    (h : ∀ i, ∀ p ∈ 𝒯.good i, p ∉ T i → 0 < U i p → (∀ k ∈ s, E i p ≤ a k i p) ∧ (∃ k ∈ s, a k i p = E i p) ∧ (∃ k ∈ s, b k i p = 0) ∧
      ∀ k ∈ s, a k i p + b k i p < E i p + U i p → ∃ l ∈ s, l ≠ k ∧ a l i p + b l i p ≤ a k i p + b k i p) :
    𝒯.NullOff T fun i => cut (U i) * theta (dv (x i)) (dv (x i) - dv (E i)) #s := by
  choose! v t e using fun k x => (ha k x).traces u se fun i p m n z => (h i p m n z).1 k x
  choose! v' t' e' using fun k m => (hb k m).traces T
  refine (u.off_theta g (g.sub se.good) t t' fun i p m n z => ?_).congr fun _ => by rw [divisor_sub₂]
  obtain ⟨le, x, y, two⟩ := h i p m n z
  refine ⟨x.imp fun k h => ⟨h.1, by simp [e k h.1 i p m n z, h.2, z.le]⟩, y.imp fun k h => ⟨h.1, by simp [(e' k h.1 i p m z).2, h.2, z.le]⟩, fun k mem lt => ?_⟩
  have f (k : J) (x : k ∈ s) := And.intro (le k x) (And.intro (e k x i p m n z) (e' k x i p m z))
  have c := f k mem
  obtain ⟨l, x, y, w⟩ := two k mem (by clear * - c lt z; grind)
  have d := f l x
  exact ⟨l, x, y, by clear * - c d lt w; grind⟩

end GaussianTensorProducts.Theory
