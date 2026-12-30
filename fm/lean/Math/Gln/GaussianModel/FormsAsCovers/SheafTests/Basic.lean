import Gln.GaussianModel.FormsAsCovers.SheafTests.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace FormsAsCovers.Tests
open Filter
variable {P : Type} {u v H D D' : P → ℝ} {R R' a b c : ℝ}

theorem mem_span_cone {K : PointedCone ℝ (P → ℝ)} : u ∈ Submodule.span ℝ (K : Set (P → ℝ)) ↔ ∃ v ∈ K, v + u ∈ K := by
  have s {v} (h : v ∈ K) : v ∈ Submodule.span ℝ (K : Set (P → ℝ)) := Submodule.subset_span h
  refine ⟨fun h => ?_, fun ⟨v, a, b⟩ => add_sub_cancel_left v u ▸ Submodule.sub_mem _ (s b) (s a)⟩
  induction h using Submodule.span_induction with
  | mem x h => exact ⟨0, zero_mem _, by simpa using h⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ h k =>
    obtain ⟨⟨v, a, b⟩, w, c, d⟩ := And.intro h k
    exact ⟨v + w, add_mem a c, add_add_add_comm v x w y ▸ add_mem b d⟩
  | smul r x _ h =>
    obtain ⟨v, a, b⟩ := h
    rcases le_total 0 r with l | l
    · exact ⟨r • v, K.smul_mem l a, smul_add r v x ▸ K.smul_mem l b⟩
    · exact ⟨-r • (v + x), K.smul_mem (neg_nonneg.2 l) b, by convert K.smul_mem (neg_nonneg.2 l) a using 1; module⟩

theorem cone_smul {K : PointedCone ℝ (P → ℝ)} (h : H + u ∈ K ∧ H - u ∈ K) (l : |c| ≤ a) : a • H + c • u ∈ K ∧ a • H - c • u ∈ K := by
  have p : 0 ≤ (a + c) / 2 := by linarith [neg_abs_le c]
  have q : 0 ≤ (a - c) / 2 := by linarith [le_abs_self c]
  constructor
  · convert add_mem (K.smul_mem p h.1) (K.smul_mem q h.2) using 1; module
  · convert add_mem (K.smul_mem q h.1) (K.smul_mem p h.2) using 1; module

theorem cone_mid {K : PointedCone ℝ (P → ℝ)} (h : H + u ∈ K ∧ H - u ∈ K) : H ∈ K := by
  simpa using (cone_smul (c := 0) (a := 1) h (by simp)).1

namespace Space
variable {Y : Space P}

theorem mem_div (h : u ∈ Y.Convex) : u ∈ Y.Div := Submodule.subset_span h
theorem Dominates.convex (h : Y.Dominates H u) : H ∈ Y.Convex := cone_mid h
theorem Dominates.div (h : Y.Dominates H u) : u ∈ Y.Div := mem_span_cone.2 ⟨H, h.convex, h.1⟩
theorem Dominates.smul (h : Y.Dominates H u) (l : |c| ≤ a) : Y.Dominates (a • H) (c • u) := cone_smul h l

theorem Dominates.mono {H'} (h : Y.Dominates H u) (l : H' - H ∈ Y.Convex) : Y.Dominates H' u :=
  ⟨by convert add_mem l h.1 using 1; abel, by simpa using add_mem l h.2⟩

theorem exists_dominates (h : u ∈ Y.Div) : ∃ H, Y.Dominates H u := by
  obtain ⟨v, a, b⟩ := mem_span_cone.1 h
  exact ⟨v + (v + u), by convert add_mem b b using 1; abel, by convert add_mem a a using 1; abel⟩

theorem sup_div (h : u ∈ Y.Div) (k : v ∈ Y.Div) : u ⊔ v ∈ Y.Div := by
  obtain ⟨x, a, b⟩ := mem_span_cone.1 h
  obtain ⟨y, c, d⟩ := mem_span_cone.1 k
  refine mem_span_cone.2 ⟨x + y, add_mem a c, ?_⟩
  convert Y.sup_mem (add_mem b c) (add_mem a d) using 1
  ext p; simp only [Pi.add_apply, Pi.sup_apply]; grind

theorem inf_div (h : u ∈ Y.Div) (k : v ∈ Y.Div) : u ⊓ v ∈ Y.Div := by
  convert sub_mem (add_mem h k) (sup_div h k) using 1
  ext p; simp only [Pi.add_apply, Pi.sup_apply, Pi.inf_apply, Pi.sub_apply]; grind

theorem eventually_div (h : u ∈ Y.Div) : ∀ᶠ T in Y.rich, u ∈ T.Div := by
  obtain ⟨v, a, b⟩ := mem_span_cone.1 h
  filter_upwards [eventually_nef a, eventually_nef b] with T a b using mem_span_cone.2 ⟨v, a, b⟩

theorem Dominates.eventually (h : Y.Dominates H u) : ∀ᶠ T in Y.rich, ∀ R : ℝ, R • T.H - H ∈ T.Nef → T.Dom R u := by
  filter_upwards [eventually_nef h.1, eventually_nef h.2] with T a b R l
  exact ⟨by convert add_mem l a using 1; abel, by simpa using add_mem l b⟩

end Space

macro "divisor" : tactic => `(tactic| repeat' with_reducible first
  | assumption
  | apply Space.sup_div | apply Space.inf_div | apply Submodule.add_mem | apply Submodule.sub_mem | apply Submodule.neg_mem
  | apply Submodule.smul_mem | apply Submodule.zero_mem | refine Submodule.sum_mem _ fun _ _ => ?_ | solve_by_elim (maxDepth := 2) (transparency := .reducible) -exfalso -symm -intro -constructor only [*])

variable {T : Sheaves P} {Q Q' : T.Ob → Prop} {A B C M : T.Ob} {t s : T.Ob → ℝ}

structure Sheaves.IsThick (T : Sheaves P) (Q : T.Ob → Prop) : Prop where
  zero {M : T.Ob} : T.mass M = 0 → Q M
  twist {M : T.Ob} (u : P → ℝ) : Q M → Q (T.twist u M)
  ext₂ {A B C : T.Ob} : T.Ext A B C → Q A → Q C → Q B
  ext₃ {A B C : T.Ob} : T.Ext A B C → Q A → Q B → Q C

theorem Sheaves.kills_of_zero (h : T.mass M = 0) : T.Kills D M := T.kills_mono (T.kills_zero.2 h) (by simp)

namespace Objects

theorem Dom.mono (h : T.Dom R u) (l : R ≤ R') : T.Dom R' u := by
  have := T.Nef.smul_mem (sub_nonneg.2 l) T.nef
  exact ⟨by convert add_mem this h.1 using 1; module, by convert add_mem this h.2 using 1; module⟩

theorem Dom.smul (h : T.Dom R u) (l : |c| ≤ a) : T.Dom (a * R) (c • u) := by simpa only [Dom, mul_smul] using cone_smul h l
theorem Dom.neg (h : T.Dom R u) : T.Dom R (-u) := by simpa using h.smul (c := -1) (a := 1) (by simp)
theorem Dom.div (h : T.Dom R u) : u ∈ T.Div := mem_span_cone.2 ⟨_, cone_mid h, h.1⟩
theorem Dom.mass_le (h : T.Dom R u) (l : 1 ≤ R) (M) : T.mass (T.twist u M) ≤ T.cost R * T.mass M := T.mass_twist l h.1 h.2 rfl

theorem Dom.add (h : T.Dom R u) (k : T.Dom R' v) : T.Dom (R + R') (u + v) :=
  ⟨by convert add_mem h.1 k.1 using 1; module, by convert add_mem h.2 k.2 using 1; module⟩

theorem Kills.liesOn (h : T.Kills D M) : T.LiesOn D M := ⟨1, by simpa⟩

theorem LiesOn.of_le (h : T.LiesOn D M) (c : ℝ) (l : ∀ p, 0 < D p → D p ≤ c * D' p) (hc : 0 ≤ c := by positivity) : T.LiesOn D' M := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, hm⟩ := exists_nat_ge c
  refine ⟨n * m, T.kills_mono h fun p q => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc] at q ⊢
  have d := pos_of_mul_pos_right q n.cast_nonneg
  have := pos_of_mul_pos_right (d.trans_le (l p d)) hc
  grw [l p d, hm]

theorem LiesOn.mono (h : T.LiesOn D M) (l : ∀ p, 0 < D p → D p ≤ D' p) : T.LiesOn D' M := h.of_le 1 (by simpa)
theorem LiesOn.of_smul (h : T.LiesOn (c • D) M) (hc : 0 ≤ c := by positivity) : T.LiesOn D M := h.of_le c (by simp) hc
theorem LiesOn.mass_eq (h : T.LiesOn D M) (l : D ≤ 0) : T.mass M = 0 := by
  simpa [LiesOn, T.kills_zero] using h.mono fun p _ => l p

theorem LiesOn.inf (h : T.LiesOn D M) (k : T.LiesOn D' M) (e : T.Eff D) (e' : T.Eff D') (d : D ⊓ D' ∈ T.Div) : T.LiesOn (D ⊓ D') M := by
  obtain ⟨⟨n, h⟩, m, k⟩ := And.intro h k
  have p : (0 : ℝ) ≤ n + m := by positivity
  have q : (n + m : ℝ) • D ⊓ (n + m : ℝ) • D' = (n + m : ℝ) • (D ⊓ D') := by ext x; simp [mul_min_of_nonneg _ _ p]
  have := T.kills_inf (M := M) ⟨T.Div.smul_mem _ e.1, smul_nonneg p e.2⟩ ⟨T.Div.smul_mem _ e'.1, smul_nonneg p e'.2⟩ (q ▸ T.Div.smul_mem _ d)
    (T.kills_mono h fun x _ => mul_le_mul_of_nonneg_right (by simp) (e.2 x))
    (T.kills_mono k fun x _ => mul_le_mul_of_nonneg_right (by simp) (e'.2 x))
  exact (q ▸ this).liesOn.of_smul.of_smul

theorem Additive.mono (h : T.Additive Q t) (l : ∀ M, Q' M → Q M) : T.Additive Q' t := fun _ _ _ e a b c => h e (l _ a) (l _ b) (l _ c)
theorem Additive.add (h : T.Additive Q t) (k : T.Additive Q s) : T.Additive Q (t + s) := fun _ _ _ e a b c => by
  simp only [Pi.add_apply, h e a b c, k e a b c]; ring
theorem Additive.smul (h : T.Additive Q t) (r : ℝ) : T.Additive Q (r • t) := fun _ _ _ e a b c => by simp [h e a b c, mul_add]
theorem Additive.sub (h : T.Additive Q t) (k : T.Additive Q s) : T.Additive Q (t - s) := by simpa [sub_eq_add_neg] using h.add (k.smul (-1))
theorem Additive.zero (h : T.Additive Q t) (q : Q M) (z : T.mass M = 0) : t M = 0 := by linarith [h ((T.ext_zero z).2 rfl) q q q]

theorem IsTest.mono (h : T.IsTest Q c t) (l : ∀ M, Q' M → Q M) : T.IsTest Q' c t := ⟨h.1.mono l, h.2, fun q => h.le (l _ q)⟩
theorem IsTest.of_le (h : T.IsTest Q c t) (l : c ≤ a) : T.IsTest Q a t :=
  ⟨h.1, h.2.trans l, fun q => (h.le q).trans (mul_le_mul_of_nonneg_right l (T.mass_nonneg _))⟩
theorem IsTest.add (h : T.IsTest Q a t) (k : T.IsTest Q b s) : T.IsTest Q (a + b) (t + s) :=
  ⟨h.1.add k.1, add_nonneg h.2 k.2, fun q => (abs_add_le ..).trans (by linarith [h.le q, k.le q])⟩
theorem IsTest.smul (h : T.IsTest Q a t) (r : ℝ) : T.IsTest Q (|r| * a) (r • t) :=
  ⟨h.1.smul r, mul_nonneg (abs_nonneg r) h.2, fun q => by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (h.le q) (abs_nonneg r)⟩

theorem Built.mono (h : T.Built Q c M) (l : ∀ N, Q N → Q' N) : T.Built Q' c M := by
  induction h with
  | zero a b => exact .zero a b
  | of a b => exact .of (l _ a) b
  | ext e _ _ c a b => exact .ext e a b c

theorem Built.mem (h : T.Built Q c M) (k : T.IsThick Q') (l : ∀ N, Q N → Q' N) : Q' M := by
  induction h with
  | zero a => exact k.zero a
  | of a => exact l _ a
  | ext e _ _ _ a b => exact k.ext₂ e a b

theorem Built.abs_le (h : T.Built Q c M) (k : T.IsThick Q') (l : ∀ N, Q N → Q' N) (add : T.Additive Q' t) (p : 0 ≤ a)
    (le : ∀ N, Q N → |t N| ≤ a * T.mass N) : |t M| ≤ a * c := by
  induction h with
  | zero z b => simpa [add.zero (k.zero z) z] using mul_nonneg p b
  | of q b => grw [le _ q, b]
  | ext e x y c i j =>
    rw [add e (x.mem k l) (k.ext₂ e (x.mem k l) (y.mem k l)) (y.mem k l)]
    grw [abs_add_le, i, j, ← mul_add, c]

theorem Built.eq_zero (h : T.Built Q c M) (k : T.IsThick Q') (l : ∀ N, Q N → Q' N) (add : T.Additive Q' t) (z : ∀ N, Q N → t N = 0) : t M = 0 := by
  simpa using h.abs_le k l add le_rfl (by simpa)

end Objects

namespace Sheaves

theorem cost_two_le_sheavesConstant (l : 1 ≤ R) : 2 ≤ T.cost R := le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.one_le_iff_ne_zero.1 T.one_le))
theorem cost_cut_constant_pos (l : 1 ≤ R) : 0 < T.cost R := two_pos.trans_le (cost_two_le_sheavesConstant l)
theorem cost_auxFunction_mono_of_nonneg (p : 0 ≤ R) (l : R ≤ R') : T.cost R ≤ T.cost R' := by unfold Objects.cost; gcongr
theorem mem_div (h : u ∈ T.Nef) : u ∈ T.Div := Submodule.subset_span h

theorem eventually_dom (h : u ∈ T.Div) : ∀ᶠ R in atTop, T.Dom R u := by
  have k {v} (h : v ∈ T.Nef) : ∃ R, T.Dom R v := (T.absorbs h).imp fun R k => ⟨by simpa using add_mem k (add_mem h h), k⟩
  obtain ⟨v, a, b⟩ := mem_span_cone.1 h
  obtain ⟨⟨R, a⟩, S, b⟩ := And.intro (k a) (k b)
  exact eventually_atTop.2 ⟨S + R, fun _ l => by simpa using (b.add a.neg).mono l⟩

theorem exists_dom (h : u ∈ T.Div) : ∃ R, 1 ≤ R ∧ T.Dom R u := ((eventually_ge_atTop 1).and (eventually_dom h)).exists

theorem thick_top : T.IsThick fun _ => True := by constructor <;> simp
theorem IsThick.and (h : T.IsThick Q) (k : T.IsThick Q') : T.IsThick fun M => Q M ∧ Q' M :=
  ⟨fun z => ⟨h.zero z, k.zero z⟩, fun u q => ⟨h.twist u q.1, k.twist u q.2⟩, fun e a b => ⟨h.ext₂ e a.1 b.1, k.ext₂ e a.2 b.2⟩,
    fun e a b => ⟨h.ext₃ e a.1 b.1, k.ext₃ e a.2 b.2⟩⟩
theorem IsThick.cone (h : T.IsThick Q) (e : T.Eff D) (q : Q M) : Q (T.cone D M) := h.ext₃ (T.ext_cone e M) (h.twist _ q) q

theorem liesOn_sup_zero : T.LiesOn (D ⊔ 0) = T.LiesOn D := by
  ext M; constructor <;> exact fun h => h.mono fun p => by simp +contextual [le_of_lt]

theorem thick_liesOn (D : P → ℝ) : T.IsThick (T.LiesOn D) := by
  have two {A B C} (e : T.Ext A B C) : T.LiesOn D A → T.LiesOn D C → T.LiesOn D B := by
    rw [← liesOn_sup_zero]
    exact fun ⟨n, a⟩ ⟨m, c⟩ => ⟨n + m, by
      simpa [add_smul] using T.kills_ext e (smul_nonneg n.cast_nonneg le_sup_right) (smul_nonneg m.cast_nonneg le_sup_right) a c⟩
  refine ⟨fun z => (kills_of_zero z).liesOn, fun u h => h.imp fun _ => T.kills_twist u, two, fun e a b => ?_⟩
  obtain ⟨A', e, -, k⟩ := T.rotate e
  exact two e b (a.imp fun _ => (k _).2)

theorem liesOn_cone (e : T.Eff D) (M) : T.LiesOn D (T.cone D M) := (T.kills_cone e M).liesOn.of_smul

theorem twist_congr (h : T.LiesOn D M) (e : T.Eff D) (hu : u ∈ T.Div) (hv : v ∈ T.Div) (s : u ⊔ v ∈ T.Div) (eq : ∀ p, 0 < D p → u p = v p) :
    T.twist u M = T.twist v M := by
  have k {w} (hw : w ∈ T.Div) (l : w ≤ u ⊔ v) (eq : ∀ p, 0 < D p → w p = (u ⊔ v) p) : T.twist w M = T.twist (u ⊔ v) M := by
    have e' : T.Eff (u ⊔ v - w) := ⟨sub_mem s hw, sub_nonneg.2 l⟩
    have z : D ⊓ (u ⊔ v - w) = 0 := by
      ext p; have := eq p; have := l p; have := e.2 p
      simp only [Pi.inf_apply, Pi.sub_apply, Pi.zero_apply] at *; grind
    have := (((thick_liesOn D).cone e' ((thick_liesOn D).twist (u ⊔ v) h)).inf (liesOn_cone e' _) e e' (z ▸ zero_mem _)).mass_eq z.le
    rw [← (T.ext_zero this).1 (T.ext_cone e' _), ← T.twist_add (neg_mem e'.1) s]; simp
  rw [k hu le_sup_left (by simp +contextual [eq]), k hv le_sup_right (by simp +contextual [eq])]

theorem cut_sets {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Finset ι → P → ℝ) (l : 1 ≤ R) (z : F ∅ = 0) (m : Monotone F) (d : ∀ s, T.Dom R (F s))
    (k : T.Kills (F .univ) M) : T.Built (fun N => ∃ s, ∃ i ∉ s, T.Kills (F (insert i s) - F s) N) (T.cost R * T.mass M) M := by
  let e := Fintype.equivFin ι
  refine (T.cut (k := Fintype.card ι) (D := fun n => F {i | e i < n}) l (by simpa) (fun a b l => m fun i => by simp; omega) (fun _ _ => d _)
    (by simpa)).mono fun N ⟨n, h, k⟩ => ⟨({i | e i < n} : Finset ι), e.symm ⟨n, h⟩, by simp, ?_⟩
  convert k using 3
  ext i; simp [e.eq_symm_apply, Fin.ext_iff]; omega

theorem cut_sum {ι : Type*} [Fintype ι] {D : ι → P → ℝ} (l : 1 ≤ R) (p : ∀ i, 0 ≤ D i) (d : ∀ s : Finset ι, T.Dom R (∑ i ∈ s, D i))
    (k : T.Kills (∑ i, D i) M) : T.Built (fun N => ∃ i, T.Kills (D i) N) (T.cost R * T.mass M) M := by
  classical
  exact (cut_sets (fun s => ∑ i ∈ s, D i) l rfl (fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => p i) d k).mono
    fun N ⟨s, i, h, k⟩ => ⟨i, by simpa [h] using k⟩

theorem exists_built {ι : Type*} [Fintype ι] {D : ι → P → ℝ} (e : ∀ i, T.Eff (D i)) (h : T.LiesOn (∑ i, D i) M) :
    ∃ c, T.Built (fun N => ∃ i, T.LiesOn (D i) N) c M := by
  obtain ⟨n, h⟩ := h
  obtain ⟨R, l, d⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun s : Finset ι =>
    eventually_dom (sum_mem fun i (_ : i ∈ s) => T.Div.smul_mem (n : ℝ) (e i).1))).exists
  exact ⟨_, (cut_sum l (fun i => smul_nonneg n.cast_nonneg (e i).2) d (by rwa [← Finset.smul_sum])).mono fun N => .imp fun i k => k.liesOn.of_smul⟩

theorem isTest_of_concave {ι : Type*} [Fintype ι] {D : ι → P → ℝ} (e : ∀ i, T.Eff (D i)) (n : -u ∈ T.Nef) (n' : -u ⊔ 0 ∈ T.Nef)
    (s : u ⊔ 0 = ∑ i, D i) (add : T.Additive (T.LiesOn u) t) (p : 0 ≤ a) (le : ∀ i N, T.LiesOn (D i) N → |t N| ≤ a * T.mass N) :
    T.IsTest (T.LiesOn u) (a * T.cost 1 ^ 2) t := by
  have o := cost_cut_constant_pos (T := T) le_rfl
  obtain ⟨R, l, d⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun s : Finset ι => eventually_dom (sum_mem fun i (_ : i ∈ s) => (e i).1))).exists
  have r : 0 ≤ R⁻¹ := by positivity
  refine ⟨add, by positivity, fun {M} m => ((T.layers (A := R⁻¹ • u) (by simpa using T.Nef.smul_mem r n) ?_ (m.of_le R (by simp [l.ne']))).abs_le
    (thick_liesOn u) (fun _ k => k.liesOn.of_smul) add (a := a * T.cost 1) (by positivity) fun N k => ?_).trans_eq (by ring)⟩
  · convert T.Nef.smul_mem r n' using 1; ext p; simp [mul_max_of_nonneg _ _ r]
  refine ((cut_sum le_rfl (fun i => smul_nonneg r (e i).2) (fun s => by simpa [l.ne', Finset.smul_sum] using (d s).smul (abs_of_nonneg r).le)
    (T.kills_mono k fun p _ => by rw [← Finset.smul_sum, ← s]; simp [l])).abs_le (thick_liesOn u) (fun N ⟨i, k⟩ => ?_) add p
    fun N ⟨i, k⟩ => le i N k.liesOn.of_smul).trans_eq (by ring)
  rw [← liesOn_sup_zero, s]
  exact k.liesOn.of_smul.mono fun p _ => Finset.single_le_sum (fun i _ => (e i).2) (Finset.mem_univ i) p

end Sheaves

namespace Space
variable {Y : Space P}

theorem eventually_eff (h : D ∈ Y.Div) : ∀ᶠ T in Y.rich, T.Eff (D ⊔ 0) := (eventually_div (u := D ⊔ 0) (by divisor)).mono fun _ h => ⟨h, le_sup_right⟩

theorem eventually_inf (h : D ∈ Y.Div) (k : D' ∈ Y.Div) : ∀ᶠ T in Y.rich, ∀ M, T.LiesOn D M → T.LiesOn D' M → T.LiesOn (D ⊓ D') M := by
  filter_upwards [eventually_eff h, eventually_eff k, eventually_div (Y := Y) (u := (D ⊔ 0) ⊓ (D' ⊔ 0)) (by divisor)] with T a b c M x y
  rw [← T.liesOn_sup_zero] at x y ⊢
  exact sup_inf_right D D' 0 ▸ x.inf y a b c

theorem eventually_twist (h : D ∈ Y.Div) (hu : u ∈ Y.Div) (hv : v ∈ Y.Div) (e : ∀ p, 0 < D p → u p = v p) :
    ∀ᶠ T in Y.rich, ∀ M, T.LiesOn D M → T.twist u M = T.twist v M := by
  filter_upwards [eventually_eff h, eventually_div hu, eventually_div hv, eventually_div (sup_div hu hv)] with T a b c d M x
  exact T.twist_congr (T.liesOn_sup_zero.symm ▸ x) a b c d (by simpa)

theorem eventually_cover {ι : Type*} [Fintype ι] (F : ι → P → ℝ) (h : D ∈ Y.Div) (k : ∀ i, F i ∈ Y.Div) (c : ℝ)
    (l : ∀ p, 0 < D p → ∃ i, D p ≤ c * F i p) (hc : 0 ≤ c := by positivity) :
    ∀ᶠ T in Y.rich, ∀ t, T.Additive (T.LiesOn D) t → (∀ i N, T.LiesOn (D ⊓ F i) N → t N = 0) → ∀ M, T.LiesOn D M → t M = 0 := by
  filter_upwards [eventually_all.2 fun i => eventually_eff (inf_div h (k i))] with T e t a z M m
  obtain ⟨r, b⟩ := T.exists_built e (m.of_le (c + 1) fun p q => by
    obtain ⟨i, hi⟩ := l p q
    have f := pos_of_mul_pos_right (q.trans_le hi) hc
    grw [Finset.sum_apply, ← Finset.single_le_sum (f := fun i => (D ⊓ F i ⊔ 0) p) (fun i _ => (e i).2 p) (Finset.mem_univ i)]
    grw [Pi.sup_apply, ← le_max_left, Pi.inf_apply]
    rcases min_cases (D p) (F i p) with e | e <;> rw [e.1] <;> nlinarith)
  simp only [T.liesOn_sup_zero] at b
  exact b.eq_zero (T.thick_liesOn D) (fun N ⟨i, h⟩ => h.mono (by simp)) a fun N ⟨i, h⟩ => z i N h

end Space
end FormsAsCovers.Tests
