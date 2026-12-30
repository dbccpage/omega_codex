import Gln.GaussianModel.FormsAsCovers.SheafTests.NullPolynomials
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Restrictions

namespace FormsAsCovers.Near
open Filter Tests Tests.Sheaves Tests.Space
open MvPolynomial (X)
variable {P : Type} {Y : Space P} {B S R D D' τ z : P → ℝ}

theorem eventually_liesOn (b : B ∈ Y.Div) (d : D ∈ Y.Div) (c : ℝ) (hc : 0 ≤ c) (l : ∀ p, 0 < B p → 0 < D p → min (B p) (D p) ≤ c * S p) :
    ∀ᶠ T in Y.rich, ∀ M, T.LiesOn B M → T.LiesOn D M → T.LiesOn S M :=
  (eventually_inf b d).mono fun _ h M m n => (h M m n).of_le c fun p q => l p (lt_inf_iff.1 q).1 (lt_inf_iff.1 q).2

theorem res_eq_of_zero {T : Sheaves P} {Q : T.Ob → Prop} {t M} (q : T.IsThick Q) (e : T.Eff D) (e' : T.Eff D') (s : D ⊔ D' ∈ T.Div)
    (add : T.Additive (fun N => Q N ∧ T.LiesOn (D ⊔ D') N) t) (zero : ∀ N, Q N → T.LiesOn |D - D'| N → t N = 0) (m : Q M) :
    T.res D t M = T.res D' t M := by
  have key {A} (a : T.Eff A) (l : A ≤ D ⊔ D') (k : D ⊓ D' ≤ A) : T.res (D ⊔ D') t M = T.res A t M := by
    have f : T.Eff (D ⊔ D' - A) := ⟨sub_mem s a.1, sub_nonneg.2 l⟩
    have := q.res_add a f (t := t) (by simpa using add) m
    rw [q.res_congr f (s := 0) (fun N n h => zero N n (h.mono fun p _ =>
      ((sub_le_sub_left k _).trans ((sup_sub_inf_eq_abs_sub D D').trans (abs_sub_comm ..)).le) p)) m] at this
    simpa using this
  rw [← key e le_sup_left inf_le_left, key e' le_sup_right inf_le_right]

structure IsNode (Y : Space P) (B τ z S R : P → ℝ) : Prop where
  near : B ∈ Y.Div
  far : τ ∈ Y.Div ∧ 0 ≤ τ
  leg : z ∈ Y.Div ∧ 0 ≤ z
  fibre : S ∈ Y.Div ∧ 0 ≤ S
  rest : R ∈ Y.Div ∧ 0 ≤ R
  disjoint (p) : S p = 0 ∨ R p = 0
  meet : ∃ c ≥ 0, ∀ p, min (B p) (τ p) ≤ c * (S p + R p) ∧ min (B p) (z p) ≤ c * S p
  deep : ∃ c ≥ 0, ∀ p, 0 < S p → c * S p < B p → τ p = z p
  flat : Y.FlatOn {p | 0 < (B ⊓ S) p} (τ - z)

structure AtNodes (T : Sheaves P) (B S R : P → ℝ) (t : T.Ob → ℝ) : Prop where
  additive : T.Additive (T.LiesOn (B ⊓ (S + R))) t
  bounded : ∃ c, T.IsTest (T.LiesOn (B ⊓ S)) c t
  zero {M} : T.LiesOn (B ⊓ R) M → t M = 0

namespace IsNode
variable (h : IsNode Y B τ z S R)
include h

theorem eventually_extend : ∀ᶠ T in Y.rich, ∀ c χ, T.IsTest (T.LiesOn (B ⊓ S)) c χ →
    ∃ t, AtNodes T B S R t ∧ ∀ M, T.LiesOn (B ⊓ S) M → t M = χ M := by
  have s := inf_div h.near h.fibre.1
  have r := inf_div h.near h.rest.1
  filter_upwards [eventually_eff s, eventually_eff r, eventually_inf s r] with T e e' both c χ test
  obtain ⟨t, add, on, off⟩ := T.glue (t := χ) (t' := 0) e e' (by rw [liesOn_sup_zero]; exact test.additive) (fun _ _ _ _ _ _ _ => by simp) (by
    simp only [liesOn_sup_zero]
    exact fun M m n => test.additive.zero m ((both M m n).mass_eq fun p => by rcases h.disjoint p with k | k <;> simp [k]))
  simp only [liesOn_sup_zero] at on off
  refine ⟨t, ⟨add.mono fun M m => m.mono fun p _ => ?_, ⟨c, fun _ _ _ x a b c => ?_, test.nonneg, fun m => on _ m ▸ test.le m⟩, off _⟩, on⟩
  · rcases h.disjoint p with k | k <;> simp [k]
  · rw [on _ a, on _ b, on _ c]; exact test.additive x a b c

theorem eventually_res : ∀ᶠ T in Y.rich, ∀ t, AtNodes T B S R t → ∀ M, T.LiesOn B M → T.res τ t M = T.res z t M := by
  obtain ⟨b, ⟨f, f0⟩, ⟨l, l0⟩, ⟨s, s0⟩, ⟨r, r0⟩, disjoint, ⟨c, c0, meet⟩, ⟨k, k0, deep⟩, flat⟩ := h
  have top (p) : min (B p) (max (τ p) (z p)) ≤ (c + 1) * min (B p) (S p + R p) ∨ B p ≤ 0 := by
    have : 0 ≤ S p := s0 p; have : 0 ≤ R p := r0 p
    refine or_iff_not_imp_right.2 fun n => ?_
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ((min_le_left ..).trans (by nlinarith)) ?_
    rw [min_max_distrib_left]
    exact max_le ((meet p).1.trans (by nlinarith)) ((meet p).2.trans (by nlinarith))
  have null : X τ - X z ∈ Y.null (B ⊓ S) := by
    rw [Space.mem_null, map_sub, mk_X, mk_X, ← cls_sub f l]; exact cls_flat flat
  have far : B ⊓ (B - k • S) ∈ Y.Div := by divisor
  have abs : |τ - z| ∈ Y.Div := sup_div (by divisor) (by divisor)
  filter_upwards [eventually_div f, eventually_div l, eventually_div (sup_div f l), eventually_null null (inf_div b s),
    eventually_liesOn (S := B ⊓ (S + R)) b (sup_div f l) (c + 1) (by positivity) fun p q _ => (top p).resolve_right q.not_ge,
    eventually_liesOn (S := B ⊓ R) far abs (c + 1) (by positivity) (fun p q n => by
      obtain ⟨q, q'⟩ : 0 < B p ∧ k * S p < B p := by simpa using q
      have e : S p = 0 := le_antisymm (not_lt.1 fun o => by simp [deep p o q'] at n) (s0 p)
      refine le_trans (min_le_min inf_le_left ?_) (by simpa only [e, zero_add, Pi.inf_apply] using (top p).resolve_right q.not_ge)
      exact abs_sub_le_of_nonneg_of_le (f0 p) (le_max_left ..) (l0 p) (le_max_right ..)),
    eventually_cover (Y := Y) ![S, B - k • S] b (by simp [s]; divisor) (k + 1) (fun p _ => by
      by_cases o : B p ≤ (k + 1) * S p
      exacts [⟨0, o⟩, ⟨1, show B p ≤ (k + 1) * (B p - k * S p) by nlinarith⟩])] with T hf hl sup null lies off cover t a M m
  have e : T.Eff τ := ⟨hf, f0⟩
  have e' : T.Eff z := ⟨hl, l0⟩
  have add {A} (o : A ≤ τ ⊔ z) : T.Additive (fun N => T.LiesOn B N ∧ T.LiesOn A N) t := a.additive.mono fun N n => lies N n.1 (n.2.mono fun p _ => o p)
  refine sub_eq_zero.1 (cover (T.res τ t - T.res z t)
    (((thick_liesOn B).additive_res e (add le_sup_left)).sub ((thick_liesOn B).additive_res e' (add le_sup_right)))
    (Fin.forall_fin_two.2 ⟨fun N n => ?_, fun N n => sub_eq_zero.2 ?_⟩) M m)
  · obtain ⟨_, test⟩ := a.bounded
    rw [Pi.sub_apply, (thick_liesOn _).res_eq_op e test.additive n, (thick_liesOn _).res_eq_op e' test.additive n]
    simpa using null test n
  · exact res_eq_of_zero (thick_liesOn _) e e' sup ((add le_rfl).mono fun N n => ⟨n.1.mono fun p _ => inf_le_left, n.2⟩)
      (fun N n o => a.zero (off N n o)) n

theorem eventually_share {z₀ : P → ℝ} {d : ℝ} (o : z₀ ∈ Y.Div) (unit : Y.FlatOn {p | 0 < B p} (z - d • z₀)) :
    ∀ᶠ T in Y.rich, ∀ c χ t, T.IsTest (T.LiesOn B) c χ → AtNodes T B S R t → (∀ M, T.LiesOn (B ⊓ S) M → t M = χ M) →
      ∀ M, T.LiesOn B M → T.res τ t M = d * T.op (X z₀) χ M := by
  obtain ⟨c, c0, meet⟩ := h.meet
  have l := h.leg.1
  have null : X z - .C d * X z₀ ∈ Y.null B := by
    rw [Space.mem_null, map_sub, map_mul, mk_X, mk_X, mk_C, ← cls_smul d o, ← cls_sub l (by divisor)]; exact cls_flat unit
  filter_upwards [h.eventually_res, eventually_div l, eventually_null null h.near,
    eventually_liesOn (S := B ⊓ S) h.near l (c + 1) (by positivity) (fun p q _ => by
      have : 0 ≤ S p := h.fibre.2 p
      rw [Pi.inf_apply, mul_min_of_nonneg _ _ (by positivity)]
      exact le_min ((min_le_left ..).trans (by nlinarith)) ((meet p).2.trans (by nlinarith)))] with T res hl null lies _ χ t test a same M m
  have e : T.Eff z := ⟨hl, h.leg.2⟩
  rw [res t a M m, (thick_liesOn B).res_congr e (fun N n k => same N (lies N n k)) m, (thick_liesOn B).res_eq_op e test.additive m]
  simpa [sub_eq_zero] using null test m

end IsNode
end FormsAsCovers.Near
