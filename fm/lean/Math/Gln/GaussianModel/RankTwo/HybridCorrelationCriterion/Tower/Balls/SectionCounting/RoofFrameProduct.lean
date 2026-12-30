import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.SectionCounting.VanishingSections

namespace RankTwoForms.Hybrid.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] (𝓕 : Varieties Ω ι)

structure CoversSameClass (V W : ∀ n, Sys (Ω n)) : Prop where
  left : 𝓕.Rational V
  right : 𝓕.Rational W
  covers : 𝓕.Covers W V
  cls : NS.cls 𝓕 W = NS.cls 𝓕 V

variable {𝓕} [∀ n, Complete (Ω n)] [Nonempty ι] {K g X Y : ∀ n, SubsystemClass (Ω n)} {P Q Q' V W : ∀ n, Sys (Ω n)}

theorem CoversSameClass.refl (v : 𝓕.Rational V) : CoversSameClass 𝓕 V V := ⟨v, v, .refl _, rfl⟩

theorem CoversSameClass.trans (h : CoversSameClass 𝓕 V W) (k : CoversSameClass 𝓕 W P) : CoversSameClass 𝓕 V P := ⟨h.1, k.2, k.3.trans h.3, k.4.trans h.4⟩

theorem CoversSameClass.mul (h : CoversSameClass 𝓕 V W) (k : CoversSameClass 𝓕 P Q) : CoversSameClass 𝓕 (V * P) (W * Q) :=
  ⟨h.1.mul k.1, h.2.mul k.2, h.3.mul k.3 k.2.over h.1.over, by rw [NS.cls_mul h.1 k.1, NS.cls_mul h.2 k.2, h.4, k.4]⟩

theorem CoversSameClass.null (v : 𝓕.Rational V) (q : 𝓕.Rational Q ∧ NS.cls 𝓕 Q = 0) : CoversSameClass 𝓕 V (V * Q) :=
  ⟨v, v.mul q.1, covers_mul v.over q.1.over, by rw [NS.cls_mul v q.1, q.2, add_zero]⟩

theorem Shifts.fuller (h : Shifts 𝓕 V W) (v : 𝓕.Rational V) (o : 𝓕.Over W) : CoversSameClass 𝓕 V W :=
  ⟨v, (h.rational v o).1, (Shifts.incl h.symm).covers v.over o, (h.rational v o).2⟩

theorem fuller_whole (x : IsIdeal 𝓕 X) (z : divisor 𝓕 X = 0) : CoversSameClass 𝓕 (fun n => (X n).sub) fun n => (X n).whole := by
  refine ⟨x.sub, x.whole, Incl.covers ?_ x.sub.over x.whole.over, sub_eq_zero.1 (x.divisor_eq ▸ z)⟩
  obtain ⟨X, N, A, rfl⟩ := exists_subsystemClassMk X
  have r : 𝓕.Rational fun n => sys (N n) (A n) := by simpa using x.whole
  simpa using ((isIdeal_iff r).1 x).incl r.over

theorem rational_and_nonempty_vanishing_of_roof (k : IsIdeal 𝓕 K) (ig : IsIdeal 𝓕 g) (x : IsIdeal 𝓕 X) (y : IsIdeal 𝓕 Y) (gk : ∀ n, (g n).whole = (K n).whole)
    (yx : ∀ n, (Y n).whole = (X n).whole) (w : 𝓕.Rational W) (p : 𝓕.Rational P) (q : 𝓕.Rational Q ∧ NS.cls 𝓕 Q = 0) (q' : 𝓕.Rational Q' ∧ NS.cls 𝓕 Q' = 0)
    (sx : Shifts 𝓕 (W * Q) fun n => (X n).sub) (sy : Shifts 𝓕 ((fun n => (K n).whole) * Q') fun n => (Y n).sub) (g0 : (NS.cls 𝓕 fun n => (g n).sub) = 0)
    (roof : (NS.cls 𝓕 fun n => (X n).whole) = NS.cls 𝓕 W) (scalar : localShare 𝓕 K K ≤ 0) (cy : divisor 𝓕 (K + Y) ≤ 0) (cg : divisor 𝓕 (K + g) ≤ 0)
    (mass : ∀ η, (NS.cls 𝓕 W + η).vol + (η - divisor 𝓕 K).vol ≤ (NS.cls 𝓕 W + η - divisor 𝓕 K).vol + η.vol)
    (level : ∀ a b c : ℕ, Level 𝓕 (P * (W ^ a * (fun n => (K n).whole) ^ b * (fun n => (K n).sub) ^ c)))
    (F : Padding 𝓕) (Good : ℕ → ∀ n, Sys (Ω n) → Prop) (good : ∀ m, ∀ᶠ T in F.late, ∀ᶠ n in 𝓕.𝒰, Good m n (F.sys T n)) :
    ∃ T : ∀ n, Sys (Ω n), (∃ j : I → ℕ, Tendsto j 𝓕.𝒰 atTop ∧ ∀ᶠ n in 𝓕.𝒰, Good (j n) n (T n)) ∧
      ∀ M, 𝓕.Over M → Shifts 𝓕 (T * P) M → 𝓕.Rational M ∧ Nonempty (Vanishing 𝓕 K g (W * Q * M)) := by
  have kq := k.mul (isIdeal_full q'.1)
  obtain ⟨C, move, whole, o⟩ := Shifts.exists_moves (by simpa [Shifts] using sy) kq y.sub.over
  obtain ⟨c, ck, sc⟩ := move.isIdeal kq o
  rw [divisor_mul_full k q'.1] at ck
  have fx := (CoversSameClass.null w q).trans (sx.fuller (w.mul q.1) x.sub.over)
  have fy := (CoversSameClass.null k.whole q').trans (sy.fuller (k.whole.mul q'.1) y.sub.over)
  have fc := (CoversSameClass.null k.sub q').trans (Shifts.fuller (by simpa [Shifts] using sc) (k.sub.mul q'.1) c.sub.over)
  have x0 : divisor 𝓕 X = 0 := by rw [x.divisor_eq, roof, fx.cls, sub_self]
  have key {Z Z'} (f : CoversSameClass 𝓕 Z Z') (a b c : ℕ) (e : W ^ a * (fun n => (K n).whole) ^ b * (fun n => (K n).sub) ^ c = Z) : Level 𝓕 (P * Z') :=
    have f := (CoversSameClass.refl p).mul f
    (e ▸ level a b c).of_covers f.2.over f.3 f.4
  obtain ⟨T, κ, t, null, count, good⟩ := exists_counted (X := fun a => P * ![fun n => (X n).whole * (K n).whole, fun n => (X n).sub * (g n).sub,
    fun n => (X n).sub * (K n).sub, fun n => (Y n).sub * (g n).sub, fun n => (C n).sub * (g n).sub] a) (fun a => by
      fin_cases a
      exacts [key ((fx.trans (fuller_whole x x0)).mul (.refl k.whole)) 1 1 0 (by simp), key (fx.trans (.null x.sub ⟨ig.sub, g0⟩)) 1 0 0 (by simp),
        key (fx.mul (.refl k.sub)) 1 0 1 (by simp), key (fy.trans (.null y.sub ⟨ig.sub, g0⟩)) 0 1 0 (by simp), key (fc.trans (.null c.sub ⟨ig.sub, g0⟩)) 0 0 1 (by simp)]) F Good good
  refine ⟨T, good, fun M o s => ?_⟩
  have tp := t.mul p
  obtain ⟨m, e⟩ := s.rational tp o
  have f := isIdeal_full tp
  refine ⟨m, exists_vanishing (κ := κ) k ig (x.mul f) (y.mul f) (c.mul f) gk (by simp [yx]) (by simp [whole]) ((w.mul q.1).mul m)
    (by simpa [Shifts] using sx.times s.symm) g0 ((divisor_mul_full x tp).trans x0) ((divisor_mul_full c tp).trans ck) scalar ?_ ?_ ?_ fun a => ?_⟩
  · refine (localShare_mul_right k c.1 f.1).trans (le_trans (le_of_eq ?_) ((localShare_mul_right k k.1 (isIdeal_full q'.1).1).trans scalar))
    rw [localShare, localShare, divisor_add_comm K, divisor_add_comm K, ((move.add K).isIdeal (kq.add k.1) (c.add k.1).isOver).2.1]
  · class_combination divisor_add_mul_le k (y.mul f) ig + divisor_add_mul_le k y f + cy + cg + (divisor_add_comm K _).trans_le (divisor_add_le f k.1) + (divisor_full tp).le
  · have : (NS.cls 𝓕 fun n => ((Y * fun n => full ((T * P) n)) n).sub) = (NS.cls 𝓕 fun n => (K n).whole) + NS.cls 𝓕 M := by
      rw [e, ← fy.cls, ← NS.cls_fun_mul y.sub tp]; simp
    rw [this, NS.cls_mul (w.mul q.1) m, (CoversSameClass.null w q).cls, add_assoc (NS.cls 𝓕 W), add_comm (NS.cls 𝓕 M)]
    exact mass _
  · convert count a using 1
    fin_cases a <;> funext n <;> simp <;> ac_rfl

end RankTwoForms.Hybrid.Count
