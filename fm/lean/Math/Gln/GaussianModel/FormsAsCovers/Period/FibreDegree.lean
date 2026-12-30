import Gln.GaussianModel.FormsAsCovers.SheafTests.NullPolynomials
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SignedRestrictions
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.Defs

namespace FormsAsCovers.Period

open FormsAsCovers.Tests Filter Topology Space Sheaves

variable {P : Type} {Y : Space P} {T : Sheaves P} {u D J U V W : P → ℝ} {M : T.Ob} {t : T.Ob → ℝ} {a ρ δ : ℝ}

theorem test_twist {Q} (q : T.IsThick Q) (h : u ∈ T.Div) (b : ∀ M, Q M → ∃ b, ∀ n : ℕ, T.mass (T.twist (n • -u) M) ≤ b) :
    ∀ ⦃a t M⦄, T.IsTest Q a t → Q M → t (T.twist (-u) M) = t M := by
  suffices ∀ j, (1 - T.shift (-u)) * (1 - T.shift (-u)) ^ j ∈ q.kernel → 1 - T.shift (-u) ∈ q.kernel from fun _ _ _ t m =>
    .symm (by simpa [act_shift (neg_mem h), sub_eq_zero] using this _ (Ideal.mul_mem_left _ _ (q.triv_le (pow_mem_triv _))) t m)
  refine Nat.rec (by simp) fun j i k => i fun c χ t M m => ?_
  obtain ⟨⟨a, s⟩, b, hb⟩ := And.intro (q.exists_act t ((1 - T.shift (-u)) ^ j)) (b M m)
  replace k := k t
  simp only [pow_succ', map_mul, Module.End.mul_apply] at k ⊢
  generalize T.act ((1 - T.shift (-u)) ^ j) χ = g at *
  simp only [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, act_shift (neg_mem h)] at k ⊢
  have e (n : ℕ) : ∀ M, Q M → n * (g M - g (T.twist (-u) M)) = g M - g (T.twist (n • -u) M) := by
    induction n with
    | zero => simp [T.twist_zero]
    | succ n i =>
      intro M m
      rw [succ_nsmul, T.twist_add (nsmul_mem (neg_mem h) n) (neg_mem h), Nat.cast_succ]
      linear_combination i _ (q.twist (-u) m) + n * k m
  exact eq_zero_of_bounded (b := |g M| + a * b) fun n => by have := s.2; grw [e n M m, abs_sub, s.le (q.twist _ m), hb]

variable (T ρ) in
structure HasSummands : Prop where
  nonneg : 0 ≤ ρ
  le {D : P → ℝ} {M : T.Ob} : T.Eff D → T.Kills D M → T.mass M ≤ ρ * T.mass (T.cone D M)

variable (T D U) in
structure FlatAt : Prop where
  eff : T.Eff U
  le (n : ℕ) {M : T.Ob} : T.LiesOn D M → T.mass (T.twist (n • -U) M) ≤ T.cost 1 * T.mass M

theorem eventually_flatAt (d : D ∈ Y.Div) (h : U ∈ Y.Div) (p : 0 ≤ U) (f : Y.FlatOn {p | 0 < D p} U) : ∀ᶠ T in Y.rich, FlatAt T D U := by
  obtain ⟨⟨v, a, e⟩, w, b, e'⟩ := f
  filter_upwards [eventually_div h, eventually_nef a, eventually_nef b, eventually_countable_forall.2 fun n : ℕ =>
    eventually_twist d (nsmul_mem (neg_mem h) n) (nsmul_mem (mem_div b) n) fun p q => by simp [← e' q], eventually_countable_forall.2 fun n : ℕ =>
    eventually_twist d (nsmul_mem (neg_mem h) n) (nsmul_mem (neg_mem (mem_div a)) n) fun p q => by simp [← e q]] with T h a b x y
  refine ⟨⟨h, p⟩, fun n M m => x n M m ▸ T.mass_twist le_rfl ?_ ?_ ((x n M m).symm.trans (y n M m))⟩
  · simpa only [one_smul] using add_mem T.nef (nsmul_mem b n)
  · simpa only [one_smul, smul_neg, sub_neg_eq_add] using add_mem T.nef (nsmul_mem a n)

namespace FlatAt

variable (h : FlatAt T D U)
include h

theorem nsmul (n : ℕ) : FlatAt T D (n • U) := ⟨⟨nsmul_mem h.1.1 n, nsmul_nonneg h.1.2 n⟩, fun k _ m => by rw [← smul_neg, smul_smul]; exact h.le _ m⟩

theorem mass_twist (m : T.LiesOn D M) : T.mass (T.twist (-U) M) ≤ T.cost 1 * T.mass M := by simpa using h.le 1 m

theorem mass_cone (m : T.LiesOn D M) : T.mass (T.cone U M) ≤ (T.cost 1 + 1) * T.mass M := by linarith [mass_third (T.ext_cone h.1 M), h.mass_twist m]

theorem test (k : T.IsTest (T.LiesOn D) a t) (m : T.LiesOn D M) : t (T.twist (-U) M) = t M :=
  test_twist (thick_liesOn D) h.1.1 (fun _ m => ⟨_, (h.le · m)⟩) k m

theorem multiples (k : T.IsTest (T.LiesOn D) a t) (m : T.LiesOn D (T.cone U M)) (n : ℕ) : T.LiesOn D (T.cone (n • U) M) ∧
    t (T.cone (n • U) M) = n * t (T.cone U M) ∧ T.mass (T.cone (n • U) M) ≤ n * (T.cost 1 * T.mass (T.cone U M)) := by
  induction n with
  | zero =>
    have z := (liesOn_cone (h.nsmul 0).1 M).mass_eq (by simp)
    have o := (thick_liesOn D).zero z
    exact ⟨o, by rw [k.1.zero o z]; simp, by rw [z]; simp⟩
  | succ n i =>
    have e := T.cone_add h.1 (h.nsmul n).1 M
    have w := (thick_liesOn D).twist (-(n • U)) m
    have o := (thick_liesOn D).ext₂ e w i.1
    rw [succ_nsmul', k.1 e w o i.1, (h.nsmul n).test k m, i.2.1, Nat.cast_succ]
    exact ⟨o, by ring, by linarith [T.mass_ext e, (h.nsmul n).mass_twist m, i.2.2]⟩

end FlatAt

variable (Y U W) in
structure IsPart : Prop where
  div : U ∈ Y.Div
  nonneg : 0 ≤ U
  below : Below U W

theorem IsPart.add (h : IsPart Y U W) (k : IsPart Y V W) : IsPart Y (U + V) W := ⟨add_mem h.1 k.1, add_nonneg h.2 k.2, h.3.add k.3⟩

theorem IsPart.mono (h : IsPart Y U W) (d : V ∈ Y.Div) (p : 0 ≤ V) (l : V ≤ U) : IsPart Y V W := ⟨d, p, h.3.mono fun q => abs_le_abs_of_nonneg (p q) (l q)⟩

theorem IsPart.self (d : W ∈ Y.Div) (p : 0 ≤ W) : IsPart Y W W := ⟨d, p, 1, zero_le_one, fun q => by simp [abs_of_nonneg (p q)]⟩

theorem _root_.FormsAsCovers.Tests.Objects.LiesOn.of_isBelow (m : T.LiesOn U M) : Below U W → T.LiesOn W M := fun ⟨c, p, l⟩ => m.of_le c (fun q _ => le_of_abs_le (l q)) p

section

variable (j : J ∈ Y.Div) (pos : 0 ≤ J) (w : W ∈ Y.Div)
include j pos w

theorem liesOn_box (u : IsPart Y U W) : ∀ᶠ T in Y.rich, T.Eff U ∧ ∀ M, T.LiesOn (J ⊓ W) (T.cone U (T.cone J M)) := by
  filter_upwards [eventually_div u.1, eventually_div j, eventually_inf j w] with T d j i
  exact ⟨⟨d, u.2⟩, fun M => i _ ((thick_liesOn J).cone ⟨d, u.2⟩ (liesOn_cone ⟨j, pos⟩ M)) ((liesOn_cone ⟨d, u.2⟩ _).of_isBelow u.3)⟩

theorem box_add (u : IsPart Y U W) (v : IsPart Y V W) (f : Y.FlatOn {p | 0 < (J ⊓ W) p} V) : ∀ᶠ T in Y.rich, ∀ ⦃a t⦄, T.IsTest (T.LiesOn (J ⊓ W)) a t →
    ∀ M, t (T.cone (U + V) (T.cone J M)) = t (T.cone U (T.cone J M)) + t (T.cone V (T.cone J M)) := by
  filter_upwards [liesOn_box j pos w u, liesOn_box j pos w v, liesOn_box j pos w (u.add v), eventually_flatAt (inf_div j w) v.1 v.2 f] with T u v s f a t k M
  rw [k.1 (T.cone_add u.1 v.1 _) ((thick_liesOn _).twist _ (u.2 M)) (s.2 M) (v.2 M), f.test k (u.2 M)]

theorem box_eq (u : IsPart Y U W) (v : IsPart Y V W) (d : IsPart Y D W) (f : Y.FlatOn {p | 0 < (J ⊓ W) p} U) (g : Y.FlatOn {p | 0 < (J ⊓ W) p} V)
    (e : ∀ p, 0 < J p → V p = D p + U p) : ∀ᶠ T in Y.rich, ∀ ⦃a t⦄, T.IsTest (T.LiesOn (J ⊓ W)) a t →
      ∀ M, t (T.cone V (T.cone J M)) = t (T.cone D (T.cone J M)) + t (T.cone U (T.cone J M)) := by
  have zero {U V} (u : IsPart Y U W) (v : IsPart Y V W) (f : Y.FlatOn {p | 0 < (J ⊓ W) p} V) (e : ∀ p, 0 < J p → U p = V p) :
      ∀ᶠ T in Y.rich, ∀ ⦃a t⦄, T.IsTest (T.LiesOn (J ⊓ W)) a t → ∀ M, t (T.cone (U ⊔ V) (T.cone J M)) = t (T.cone V (T.cone J M)) := by
    have x : IsPart Y (U ⊔ V - V) W := u.mono (sub_mem (sup_div u.1 v.1) v.1) (by simp) (by simpa using And.intro v.2 u.2)
    filter_upwards [box_add j pos w x v f, liesOn_box j pos w x, liesOn_box j pos x.1 (.self x.1 x.2)] with T add on z a t k M
    have := k.1.zero (on.2 M) ((z.2 M).mass_eq fun p => not_lt.1 fun q => by simpa [e p (lt_min_iff.1 q).1] using (lt_min_iff.1 q).2)
    simpa [this] using add k M
  have eq : Set.EqOn (D + U) V {p | 0 < (J ⊓ W) p} := fun p q => (e p (lt_min_iff.1 q).1).symm
  filter_upwards [box_add j pos w d u f, zero (d.add u) v g fun p q => (e p q).symm, zero v (d.add u)
    ⟨g.1.imp fun _ h => ⟨h.1, eq.trans h.2⟩, g.2.imp fun _ h => ⟨h.1, (eq.comp_left (g := Neg.neg)).trans h.2⟩⟩ e] with T add x y a t k M
  rw [← x k, sup_comm, y k, add k]

theorem box_near (nonneg : 0 ≤ W) (u : IsPart Y U W) (v : IsPart Y V W) (f : Y.FlatOn {p | 0 < (J ⊓ W) p} U) (g : Y.FlatOn {p | 0 < (J ⊓ W) p} V)
    (flat : Y.FlatOn {p | 0 < (J ⊓ W) p} W) (hδ : 0 ≤ δ) {k : ℝ} (hk : 0 ≤ k) (e : ∀ p, k * W p < J p → U p ≤ V p ∧ V p ≤ U p + δ * W p) :
    ∀ᶠ T in Y.rich, ∀ ⦃ρ a t⦄, HasSummands T ρ → T.IsTest (T.LiesOn (J ⊓ W)) a t → ∀ M,
      |t (T.cone V (T.cone J M)) - t (T.cone U (T.cone J M))| ≤ a * ρ * (T.cost 1 + 1) * (2 * δ * (T.cost 1 * T.mass (T.cone W (T.cone J M)))) := by
  obtain ⟨E, hE⟩ : ∃ E, E = J ⊓ k • W := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ((V - U) ⊔ 0) ⊓ δ • W := ⟨_, rfl⟩
  have ed : E ∈ Y.Div := by subst E; divisor
  have ep : 0 ≤ E := hE ▸ le_inf pos (smul_nonneg hk nonneg)
  have jp : 0 ≤ J - E := by simp [hE]
  have le : (J - E) ⊓ W ≤ J ⊓ W := inf_le_inf_right _ (sub_le_self _ ep)
  have sub : {p | 0 < ((J - E) ⊓ W) p} ⊆ {p | 0 < (J ⊓ W) p} := fun p q => lt_of_lt_of_le q (le p)
  have d : IsPart Y D W := v.mono (by have := u.1; have := v.1; subst D; divisor) (hD ▸ le_inf le_sup_right (smul_nonneg hδ nonneg))
    (hD ▸ inf_le_left.trans (sup_le (sub_le_self _ u.2) v.2))
  have eq (p) (q : 0 < (J - E) p) : V p = D p + U p := by
    obtain ⟨x, y⟩ := e p (by simpa [hE] using q)
    simp [hD, x, sub_le_iff_le_add'.2 y]
  have df : Y.FlatOn {p | 0 < ((J - E) ⊓ W) p} D := by
    obtain ⟨⟨⟨_, a, x⟩, _, a', x'⟩, ⟨_, b, y⟩, _, b', y'⟩ := And.intro (f.mono sub) (g.mono sub)
    exact ⟨⟨_, add_mem b a', fun p q => by simp [← y q, ← x' q, eq p (lt_min_iff.1 q).1]⟩, _, add_mem b' a, fun p q => by
      simp [← y' q, ← x q, eq p (lt_min_iff.1 q).1]⟩
  filter_upwards [eventually_div ed, eventually_div (sub_mem j ed), eventually_flatAt (inf_div j w) u.1 u.2 f, eventually_flatAt (inf_div j w) v.1 v.2 g,
    eventually_flatAt (inf_div j w) w nonneg flat, eventually_flatAt (inf_div (sub_mem j ed) w) d.1 d.2 df, liesOn_box j pos w u, liesOn_box j pos w v,
    liesOn_box j pos w (.self w nonneg), liesOn_box (sub_mem j ed) jp w (.self w nonneg), liesOn_box (sub_mem j ed) jp w d,
    box_eq (sub_mem j ed) jp w u v d (f.mono sub) (g.mono sub) eq] with T ed jd f g flat df onU onV onW onW' onD add ρ a t sum test M
  have test' : T.IsTest (T.LiesOn ((J - E) ⊓ W)) a t := test.mono fun _ m => m.mono fun p _ => le p
  have tri := T.cone_add ⟨ed, ep⟩ ⟨jd, jp⟩ M
  have on : T.LiesOn (J ⊓ W) (T.twist (-(J - E)) (T.cone E M)) := (thick_liesOn _).twist _ <| (liesOn_cone ⟨ed, ep⟩ M).of_le (k + 1) fun p _ => by
    have x : 0 ≤ J p := pos p; have y : 0 ≤ W p := nonneg p
    simp only [hE, Pi.inf_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_min_of_nonneg _ _ (by positivity)]; exact min_le_min (by nlinarith) (by linarith)
  rw [add_sub_cancel] at tri
  generalize T.twist (-(J - E)) (T.cone E M) = A at tri on
  have strict {U} (f : FlatAt T (J ⊓ W) U) (m : T.LiesOn (J ⊓ W) (T.cone U (T.cone J M))) : t (T.cone U (T.cone J M)) = t (T.cone U (T.cone (J - E) M)) := by
    have o := (thick_liesOn _).cone f.1 on
    linarith [test.1 (T.cone_ext f.1 tri) o m ((thick_liesOn _).ext₃ (T.cone_ext f.1 tri) o m),
      test.1 (T.ext_cone f.1 A) ((thick_liesOn _).twist _ on) on o, f.test test on]
  rw [strict f (onU.2 M), strict g (onV.2 M), add test', add_sub_cancel_right]
  have := T.cost_cut_constant_pos le_rfl; have := sum.1; have := test.2; have := T.mass_nonneg (T.cone W (T.cone J M))
  set μ := T.cost 1 * T.mass (T.cone W (T.cone J M))
  have key (n : ℕ) : n * |t (T.cone D (T.cone (J - E) M))| ≤ a * (ρ * ((T.cost 1 + 1) * ((T.cost 1 + 1) * T.mass A + (2 * n * δ + 1) * μ))) := by
    obtain ⟨o, e, -⟩ := df.multiples test' (onD.2 M) n
    have x := flat.nsmul ⌈2 * n * δ⌉₊
    have kills : T.Kills (⌈2 * n * δ⌉₊ • W) (T.cone (n • D) (T.cone (J - E) M)) := T.kills_mono (T.kills_cone (df.nsmul n).1 _) fun p _ => by
      have l : D p ≤ δ * W p := hD ▸ min_le_right ..
      have : 0 ≤ W p := nonneg p
      simp only [Pi.smul_apply]; simp only [smul_eq_mul, nsmul_eq_mul]; grw [l, ← Nat.le_ceil]; linarith
    have flat' : FlatAt T ((J - E) ⊓ W) W := ⟨flat.1, fun n _ m => flat.le n (m.mono fun p _ => le p)⟩
    nth_rw 1 [← Nat.abs_cast n]
    grw [← abs_mul, ← e, test'.le o, sum.le x.1 kills, T.cone_comm x.1 (df.nsmul n).1, (df.nsmul n).mass_cone (flat'.multiples test' (onW'.2 M) _).1,
      mass_third (T.cone_ext x.1 tri), x.mass_cone on, (flat.multiples test (onW.2 M) _).2.2, Nat.ceil_lt_add_one (by positivity)]
  by_contra! lt
  obtain ⟨n, l⟩ := exists_lt_nsmul (sub_pos.2 lt) (a * (ρ * ((T.cost 1 + 1) * ((T.cost 1 + 1) * T.mass A + μ))))
  rw [nsmul_eq_mul] at l
  linarith [key n]

end

end FormsAsCovers.Period
