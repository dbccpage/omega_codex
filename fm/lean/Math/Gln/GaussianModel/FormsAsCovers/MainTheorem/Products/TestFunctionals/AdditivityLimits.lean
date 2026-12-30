import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.FlawBoundOnRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.FormulaCopies

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} [NeZero d] {E E' : Stage F} {w g e : Point}
  {τ : ι → Transport.Test H} {A η : ℝ} {U Z U' Z' : E.Sub} {x : ℕ × ι}

open Stage

namespace Frame

variable (F)

def ruleCostThreshold (w : Point) : ℕ := (((Rough.eventually_rules d).and (eventually_gt_atTop (Rough.exists_move d).choose)).exists.choose_spec.1 (F.centre w + 1)).exists.choose

theorem rules (w x) : Rough.Rules X (half d) (F.centre w + 1) (F.ruleCostThreshold w) (F.step w x) (F.step w x) :=
  (((Rough.eventually_rules d).and (eventually_gt_atTop (Rough.exists_move d).choose)).exists.choose_spec.1 (F.centre w + 1)).exists.choose_spec ..

def ruleNearThresholdCost (w : Point) : ℕ := F.ruleCostThreshold w * F.nearCostConst₂ w

variable {F}

theorem Slight.window {s} (h : F.Slight x s) (w) : Rough.Window X (half d) (F.centre w + 1) (F.step w x) (F.step w x) (F.centre w • F.step w x + s) := by
  obtain ⟨c, p, k⟩ := F.ample x.2
  have r := F.convex_sub (g := Dir.rest.by 1) (e := 1) (s := 1) (t := 1) (fun i => by cases i <;> simp) x.2
  have cv {t : ℝ} (z : 0 ≤ t) := Divisors.smul_mem z (F.convex_deg (w + reciprocalStep x.1) x.2)
  refine ⟨F.big, ⟨(x.1 + 1 : ℝ)⁻¹ * c, by positivity, conv (V := (F.step w x).1 - ((x.1 + 1 : ℝ)⁻¹ * c) • H.1)
    (Divisors.add_mem (F.convex_deg w x.2) (Divisors.smul_mem (c := (x.1 + 1)⁻¹) (by positivity) (Divisors.add_mem k r))) ?_⟩,
    by simp, conv (cv (F.centre w).cast_nonneg), conv (Divisors.add_mem (Divisors.add_mem h.1 (F.convex_deg w x.2)) (cv (t := 2 * F.margin w) (by positivity))) ?_,
    conv (Divisors.add_mem h.2 (F.convex_deg w x.2)) ?_⟩ <;>
    simp only [step, F.deg_add, F.deg_eq_inv_smul_deg_one, F.deg_by, dir, centre] <;> push_cast <;> module

theorem window (w x) : Rough.Window X (half d) (F.centre w + 1) (F.step w x) (F.step w x) (F.centre w • F.step w x) := by simpa only [add_zero] using (F.slight_zero x).window w

variable (F) in
def rates : Filter (ℝ × ℝ × ι) := (𝓝[>] 0).curry (atTop.curry F.𝒰)

omit [NeZero d] in
theorem _root_.FormsAsCovers.Summit.Products.Lat.Stage.eventually_isSlim_twist (E : Stage F) (w g) :
    ∀ᶠ r in F.rates, ∀ k, Rough.IsSlim ((E.M r.2.2).twist (F.deg g r.2.2)) (F.step w (k, r.2.2)) r.1 (r.2.1 * E.unit r.2.2) :=
  eventually_curry_iff.2 ((E.eventually_isSlim g (w + 1)).mono fun _ h => eventually_curry_iff.2 (h.mono fun _ h => h.mono fun _ h k =>
    h _ fun _ => add_le_add le_rfl (inv_le_one_of_one_le₀ (by simp))))

theorem le_of_mul_eta {x y : ℝ} (C : ℝ) (h : ∀ η > 0, x ≤ y + C * η) : x ≤ y :=
  le_of_forall_pos_le_add fun _ p => let ⟨η, p, l⟩ := exists_pos_mul_lt p C; by linarith [h η p]

theorem abs_le_of_unit {n} {a b : ℝ} (h : |a| ≤ b * E.unit n) : |(E.unit n)⁻¹ * a| ≤ b := by
  rwa [abs_mul, abs_inv, abs_of_pos (E.pos n), inv_mul_le_iff₀' (E.pos n)]

namespace Bounds

variable (h : F.Bounds w τ A)
include h

theorem ready (p : 0 < η) {q : ℝ × ℝ × ι → Prop} (k : ∀ᶠ r in F.rates, q r) : ∀ᶠ x in F.𝒱, ∃ κ ω B, B * ω = η ∧ Rough.IsTest X (τ x.2) (F.step w x) A B κ ∧ q (κ, ω, x.2) := by
  obtain ⟨κ, a, k⟩ := (eventually_mem_nhdsWithin.and (eventually_curry_iff.1 k)).exists
  obtain ⟨ω, b, k⟩ := ((eventually_gt_atTop 0).and (eventually_curry_iff.1 k)).exists
  exact F.eventually_𝒱 (h.le.mono fun _ t => ((t κ a _ (div_pos p b)).and k).mono fun _ l => ⟨κ, ω, _, div_mul_cancel₀ η b.ne', ⟨⟨h.nonneg, (div_pos p b).le⟩, l.1⟩, l.2⟩)

theorem eventually_pair (g) (l : U ≤ Z) (p : 0 < η) : ∀ᶠ x in F.𝒱, letI q := poly w g Z x.1 x.2 - poly w g U x.1 x.2
    letI m := F.ruleNearThresholdCost w * A * (quotientIrregularity w g U + quotientIrregularity w g Z + apart w g U Z + η) + F.ruleCostThreshold w * η
    |τ x.2 q| ≤ m ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ ⦃s⦄, Transport.Dom (X.self.all.rich H) (ε • F.step w x) s → |τ x.2 (Rough.shift s q) - τ x.2 q| ≤ ε * m := by
  filter_upwards [h.ready p (E.eventually_isSlim_twist w g), eventually_isNear h.plain g U p, eventually_isNear h.plain g Z p,
    (F.tendsto_width w).eventually ((F.wideBox w).eventually_all.2 fun o _ => excess_le_of_within (g + o) Z U p)] with x ⟨κ, ω, B, e, t, s⟩ a b rows
  have z : 0 ≤ quotientIrregularity w g U ∧ 0 ≤ quotientIrregularity w g Z ∧ 0 ≤ apart w g U Z := ⟨quotientIrregularity_nonneg, quotientIrregularity_nonneg, apart_nonneg⟩
  have key := (F.rules w x).size (U := GradedSubmodules.twist (U x.2) _) (Z := GradedSubmodules.twist (Z x.2) _) (m := F.nearCostConst₂ w * (quotientIrregularity w g U + quotientIrregularity w g Z + apart w g U Z + η) * E.unit x.2)
    (window w x) t (s x.1) ⟨fun _ => l _ _, by simpa only [add_zero] using a (F.slight_zero x) (by linarith), by simpa only [add_zero] using b (F.slight_zero x) (by linarith)⟩
    fun a m => by
      obtain ⟨o, m, _, i, e⟩ := of_mem_ray m
      refine ((e g).symm ▸ rows o m i :).trans (mul_le_mul_of_nonneg_right ?_ (E.pos _).le)
      nlinarith [excess_principal_le_apart (g := g) (Z := U) (Z' := Z) m, jump_le_defect (g := g) (Z := Z) m, F.le_nearCostConst₂ w]
  simp only [poly, ← smul_sub, map_smul, smul_eq_mul, ← mul_sub, ruleNearThresholdCost, Nat.cast_mul]
  exact ⟨abs_le_of_unit (key.1.trans_eq (by rw [← e]; ring)), fun ε i s k =>
    abs_le_of_unit ((key.2 ε ⟨i.1, i.2.trans (by simp)⟩ k).trans_eq (by rw [← e]; ring))⟩

omit h in
theorem poly_bot (w g k n) : poly w g (⊥ : E.Sub) k n = 0 :=
  smul_eq_zero_of_right _ ((F.rules w (k, n)).ends (window ..) (isSheaf_of ((E.sheaf n).twist _ (F.convex_deg g n)))).1

theorem tendsto (g) (Z : E.Sub) : Tendsto (fun x => τ x.2 (poly w g Z x.1 x.2)) (F.𝒱 : Filter (ℕ × ι)) (𝓝 (test τ w g Z)) :=
  tendsto_limUnder_of_abs ((h.eventually_pair g (bot_le (a := Z)) one_pos).mono fun _ k => by simpa only [poly_bot, sub_zero] using k.1)

theorem test_bot : test τ w g (⊥ : E.Sub) = 0 := tendsto_nhds_unique (h.tendsto ..) (by simp [poly_bot])

theorem test_top {S : ∀ n, (E.Y n).Sheaf H} (eq : ∀ n, (S n).M = E.M n) (g) :
    Tendsto (fun n => τ n (Rough.shift (F.deg g n) (S n).cx.obj.chi) / E.unit n) F.𝒰 (𝓝 (test τ w g (⊤ : E.Sub))) := fun s m => by
  obtain ⟨k, l⟩ := (hyperfilter ℕ).nonempty_of_mem (h.tendsto g (⊤ : E.Sub) m)
  refine mem_of_superset (f := F.𝒰.1) l fun n l => Set.mem_of_eq_of_mem (s := s) (y := τ n (poly w g (⊤ : E.Sub) k n)) ?_ l
  dsimp only
  have e : S n = E.sheaf n := by have := eq n; generalize S n = T at this; cases T; cases this; rfl
  rw [e, poly, map_smul, smul_eq_mul, inv_mul_eq_div]; congr 2
  exact (((F.rules w (k, n)).ends (window ..) (isSheaf_of ((E.sheaf n).twist _ (F.convex_deg g n)))).2 _ rfl |>.trans congr(⇑$((E.sheaf n).hilbert_twist ..))).symm

theorem pair (g) (l : U ≤ Z) : |test τ w g Z - test τ w g U| ≤ F.ruleNearThresholdCost w * A * (quotientIrregularity w g U + quotientIrregularity w g Z + apart w g U Z) :=
  le_of_mul_eta (F.ruleNearThresholdCost w * A + F.ruleCostThreshold w) fun _ p => le_of_tendsto ((h.tendsto g Z).sub (h.tendsto g U)).abs
    ((h.eventually_pair g l p).mono fun _ k => by rw [← map_sub]; linarith [k.1])

theorem iso (u : E.Endo e) (g) (Z V : E.Sub) : |test τ w (g + e) (u.push Z ⊔ V) - test τ w (g + e) V - (test τ w g Z - test τ w g (Z ⊓ u.pull V))| ≤
    3 * F.ruleNearThresholdCost w * A * (quotientIrregularity w g (Z ⊓ u.pull V) + quotientIrregularity w g Z + quotientIrregularity w (g + e) V + quotientIrregularity w (g + e) (u.push Z ⊔ V)) := by
  refine le_of_mul_eta (3 * (F.ruleNearThresholdCost w * A + F.ruleCostThreshold w) + 1) fun η p =>
    le_of_tendsto (((h.tendsto ..).sub (h.tendsto ..)).sub ((h.tendsto ..).sub (h.tendsto ..))).abs ?_
  have size := h.eventually_pair g (inf_le_left (a := Z) (b := u.pull V)) one_pos
  generalize (F.ruleNearThresholdCost w) * A * (_ + 1) + _ = m at size
  obtain ⟨ε, q, small, one⟩ := ((((continuous_mul_const m).tendsto' 0 0 (zero_mul m)).eventually_le_const p).and (eventually_le_nhds one_pos)).exists_gt
  have tiny {ε : ℝ} (q : 0 < ε) := F.eventually_𝒱 (p := fun x => IsConvex ((ε * (x.1 + 1 : ℝ)⁻¹) • F.deg 1 x.2 + (u.shift - F.deg e) x.2).1 ∧
    IsConvex ((ε * (x.1 + 1 : ℝ)⁻¹) • F.deg 1 x.2 - (u.shift - F.deg e) x.2).1) (.of_forall fun k => u.near (ε * (k + 1 : ℝ)⁻¹) (by positivity))
  filter_upwards [h.ready p ((E.eventually_isSlim_twist w g).and (E.eventually_isSlim_twist w (g + e))), eventually_isNear h.plain g (Z ⊓ u.pull V) p, eventually_isNear h.plain g Z p,
    eventually_isNear h.plain (g + e) V p, eventually_isNear h.plain (g + e) (u.push Z ⊔ V) p, size, tiny q, tiny one_pos] with x ⟨κ, ω, B, hη, t, s₁, s₂⟩ a b c f size t₁ t₂
  set s := (u.shift - F.deg e) x.2
  have slight {r : ℝ} (z : 0 ≤ r) (l : r ≤ 1) : F.Slight x (r • s) := by
    have := Divisors.smul_mem (sub_nonneg.2 l) (F.convex_deg (reciprocalStep x.1) x.2)
    simp only [Slight, F.deg_eq_inv_smul_deg_one] at this ⊢
    exact ⟨conv (Divisors.add_mem this (Divisors.smul_mem z t₂.1)), conv (Divisors.add_mem this (Divisors.smul_mem z t₂.2))⟩
  have last := one_smul ℝ s ▸ slight zero_le_one le_rfl
  set r := quotientIrregularity w g (Z ⊓ u.pull V) + quotientIrregularity w g Z + quotientIrregularity w (g + e) V + quotientIrregularity w (g + e) (u.push Z ⊔ V) with hr
  have z : 0 ≤ quotientIrregularity w g (Z ⊓ u.pull V) ∧ 0 ≤ quotientIrregularity w g Z ∧ 0 ≤ quotientIrregularity w (g + e) V ∧ 0 ≤ quotientIrregularity w (g + e) (u.push Z ⊔ V) := by simp only [quotientIrregularity_nonneg, and_self]
  have row a : a + F.deg g x.2 + u.shift x.2 = a + s + F.deg (g + e) x.2 := by simp only [s, F.deg_add, Pi.sub_apply]; abel
  have main := (F.rules w x).compare (U := GradedSubmodules.twist ((Z ⊓ u.pull V) x.2) _) (Z := GradedSubmodules.twist (Z x.2) _) (U' := GradedSubmodules.twist (V x.2) _) (Z' := GradedSubmodules.twist ((u.push Z ⊔ V) x.2) _)
    (f := ⟨fun _ => ModuleCat.ofHom ((u.u x.2).app _ _), fun a b y => ModuleCat.hom_ext (LinearMap.ext ((u.u x.2).comm (row a) (row b) y))⟩)
    (δ := F.nearCostConst₂ w * (r + η) * E.unit x.2) (window w x) (last.window w) t (s₁ x.1) (s₂ x.1)
    ⟨fun _ => inf_le_left, by simpa only [add_zero] using a (F.slight_zero x) (by linarith), by simpa only [add_zero] using b (F.slight_zero x) (by linarith)⟩
    ⟨fun _ => le_sup_right, c last (by linarith), f last (by linarith)⟩ (by
      have pos : 0 ≤ F.nearCostConst₂ w * (r + η) * E.unit x.2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (E.pos _).le
      have up a := (u.u x.2).map_apply (row a) (Z x.2)
      have down a := (u.u x.2).comap_apply (row a) (V x.2)
      exact ⟨fun a => Submodule.map_le_iff_le_comap.2 (inf_le_right.trans (down a).le), fun a => le_sup_of_le_left (up a).ge,
        fun a _ => (relLength_eq_zero_of_le (inf_le_inf_left _ (down a).ge)).trans_le pos, fun a _ => (relLength_eq_zero_of_le (sup_le (le_sup_of_le_right (up a).le) le_sup_left)).trans_le pos⟩)
  have part {j} (l : j ≤ F.ruleCostThreshold w) := slight (r := j / F.ruleCostThreshold w) (by positivity) (div_le_one_of_le₀ (mod_cast l) (Nat.cast_nonneg _))
  have m₁ := (F.rules w x).move (window w x) (last.window w) t (s₂ x.1) fun j l => by rw [add_sub_cancel_left]; exact c (part l) (r := r + η) (by linarith)
  have m₂ := (F.rules w x).move (window w x) (last.window w) t (s₂ x.1) fun j l => by rw [add_sub_cancel_left]; exact f (part l) (r := r + η) (by linarith)
  have e : F.ruleCostThreshold w * (A * (F.nearCostConst₂ w * (r + η) * E.unit x.2) + B * (ω * E.unit x.2)) = (F.ruleNearThresholdCost w * A * (r + η) + F.ruleCostThreshold w * η) * E.unit x.2 := by
    rw [ruleNearThresholdCost, ← hη]; push_cast; ring
  replace main := abs_le_of_unit (main.trans_eq e)
  replace m₁ := abs_le_of_unit (m₁.trans_eq e)
  replace m₂ := abs_le_of_unit (m₂.trans_eq e)
  have cw := Divisors.smul_mem q.le (F.convex_deg w x.2)
  replace size := size.2 ε ⟨q.le, one⟩ (s := -s) ⟨conv (Divisors.add_mem cw t₁.2) (by simp [F.deg_add, F.deg_eq_inv_smul_deg_one]; module),
    conv (Divisors.add_mem cw t₁.1) (by simp [F.deg_add, F.deg_eq_inv_smul_deg_one]; module)⟩
  simp only [poly, map_sub, map_smul, smul_eq_mul, abs_le] at main m₁ m₂ size ⊢
  constructor <;> linarith

set_option maxHeartbeats 600000 in
theorem chain (R : ℕ) {V U Z : ℕ → E.Sub} {c e : ℕ → Point} {u : ∀ j, E.Endo (e j)} (mono : Monotone V)
    (maps : ∀ j < R, c j + e j = g ∧ (u j).shift = F.deg (e j) ∧ U j ≤ Z j ∧ (u j).push (U j) ≤ V j ∧ (u j).push (Z j) ⊔ V j = V (j + 1)) :
    |test τ w g (V R) - test τ w g (V 0) - ∑ j ∈ .range R, (test τ w (c j) (Z j) - test τ w (c j) (U j))| ≤ F.ruleNearThresholdCost w * A * (quotientIrregularity w g (V 0) + quotientIrregularity w g (V R) +
      ∑ j ∈ .range R, (quotientIrregularity w (c j) (U j) + quotientIrregularity w (c j) (Z j) + apart w (c j) (U j) (Z j ⊓ (u j).pull (V j)) + ∑ o ∈ F.wideBox w, jump (g + o) (V j))) := by
  let r j := quotientIrregularity w (c j) (U j) + quotientIrregularity w (c j) (Z j) + apart w (c j) (U j) (Z j ⊓ (u j).pull (V j)) + ∑ o ∈ F.wideBox w, jump (g + o) (V j)
  have z j : 0 ≤ quotientIrregularity w (c j) (U j) ∧ 0 ≤ quotientIrregularity w (c j) (Z j) ∧ 0 ≤ apart w (c j) (U j) (Z j ⊓ (u j).pull (V j)) ∧ 0 ≤ ∑ o ∈ F.wideBox w, jump (g + o) (V j) :=
    ⟨quotientIrregularity_nonneg, quotientIrregularity_nonneg, apart_nonneg, Finset.sum_nonneg fun _ _ => jump_nonneg ..⟩
  refine le_of_mul_eta ((R + 1) * (F.ruleNearThresholdCost w * A + F.ruleCostThreshold w)) fun η p =>
    le_of_tendsto (((h.tendsto ..).sub (h.tendsto ..)).sub (tendsto_finsetSum _ fun _ _ => (h.tendsto ..).sub (h.tendsto ..))).abs ?_
  filter_upwards [h.ready p ((E.eventually_isSlim_twist w g).and ((Finset.range R).eventually_all.2 fun j _ => E.eventually_isSlim_twist w (c j))),
    eventually_isNear h.plain g (V 0) p, eventually_isNear h.plain g (V R) p,
    (Finset.range R).eventually_all.2 fun j _ => (eventually_isNear h.plain (c j) (U j) p).and ((eventually_isNear h.plain (c j) (Z j) p).and
      ((F.tendsto_width w).eventually ((F.wideBox w).eventually_all.2 fun o _ => ((narrow_upper (c j + o) (Z j) p).and (narrow_lower (c j + o) (U j) p)).and
        ((narrow_upper (g + o) (V j) p).and (narrow_lower (g + o) (V (j + 1)) p)))))] with x ⟨κ, ω, B, hη, t, s, ss⟩ a b all
  have row {j} (l : j < R) a : a + F.deg (c j) x.2 + (u j).shift x.2 = a + 0 + F.deg g x.2 := by rw [(maps j l).2.1, ← (maps j l).1, F.deg_add]; abel
  have main := (F.rules w x).long (R := R) (s := 0) (V := fun j => GradedSubmodules.twist (V j x.2) _) (U := fun j => GradedSubmodules.twist (U j x.2) (F.deg (c j) x.2))
    (Z := fun j => GradedSubmodules.twist (Z j x.2) _) (δ := fun j => F.nearCostConst₂ w * (r j + η) * E.unit x.2) (δ' := F.nearCostConst₂ w * (quotientIrregularity w g (V 0) + quotientIrregularity w g (V R) + η) * E.unit x.2)
    (f := fun j => if l : j < R then ⟨fun _ => ModuleCat.ofHom (((u j).u x.2).app _ _),
      fun a b y => ModuleCat.hom_ext (LinearMap.ext (((u j).u x.2).comm (row l a) (row l b) y))⟩ else 0) (window w x) t (s x.1) (fun _ _ l _ => mono l _ _)
    ⟨fun _ => mono R.zero_le _ _, by simpa only [add_zero] using a (F.slight_zero x) (by simp [quotientIrregularity_nonneg]),
      by simpa only [add_zero] using b (F.slight_zero x) (by simp [quotientIrregularity_nonneg])⟩ fun j l => by
      obtain ⟨a, b, rows⟩ := all j (Finset.mem_range.2 l)
      obtain ⟨sum, sharp, le, low, top⟩ := maps j l
      have up N a := ((u j).u x.2).map_apply (row l a) N
      rw [dite_eq_left l]
      refine ⟨by simpa using window w x, ss j (Finset.mem_range.2 l) x.1, ⟨fun _ => le _ _, by simpa using a (F.slight_zero x) (r := r j + η) (by linarith [z j]),
        by simpa using b (F.slight_zero x) (r := r j + η) (by linarith [z j])⟩, fun a => (up _ a).ge.trans (low _ _), fun a => (up _ a).ge.trans ((le_sup_left.trans top.le) _ _),
        fun a m => ?_, fun a _ => (relLength_eq_zero_of_le ((top.ge _ _).trans (sup_le (le_sup_of_le_right (up _ a).le) le_sup_left))).trans_le
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith [z j])) (E.pos _).le)⟩
      obtain ⟨o, m, _, i, k⟩ := of_mem_ray (F := F) (w := w) (x := x) (a := a) (by simpa using m)
      have index := relLength_map_left (((u j).u x.2).app _ _) ((Z j x.2).1 (a + F.deg (c j) x.2)) ((V j x.2).1 (a + 0 + F.deg g x.2))
      rw [← up, excess_eq_sup_bot_sub_bot, relLength_eq_sub_inf _ (.comap _ _), ← GradedSubmodules.sup_apply, show ((u j).u x.2).map (Z j x.2) ⊔ V j x.2 = _ from congrFun top x.2] at index
      have limit := Endo.endo_excess_map_eq_comap sharp (c j + o) (.principal (Z j)) (.principal (V j))
      rw [Endo.map_principal, Endo.comap_principal, excess_principal, top, excess_eq_size_sub_size_inf, ← principal_inf, add_right_comm, sum] at limit
      have ap := excess_principal_le_apart (g := c j) (Z := U j) (Z' := Z j ⊓ (u j).pull (V j)) m
      rw [excess_eq_size_sub_size_of_le (Order.Ideal.principal_le_iff.2 (le_inf le ((u j).gc_push.le_u low)))] at ap
      simp only [Sub.size_principal] at ap limit
      obtain ⟨⟨r₁, r₂⟩, r₃, r₄⟩ := rows o m
      replace r₁ := r₁ i; replace r₂ := r₂ i; replace r₃ := r₃ i; replace r₄ := r₄ i
      dsimp +instances only [width] at r₁ r₂ r₃ r₄
      rw [← k] at r₁ r₂ r₃ r₄
      rw [← add_zero a] at r₃ r₄
      refine (relLength_of_le₂ (le_inf (le _ _) (Submodule.map_le_iff_le_comap.1 ((up _ a).ge.trans (low _ _))))).trans_le ?_
      have : (Z j ⊓ (u j).pull (V j)).size (c j + o) - (U j).size (c j + o) + jump (c j + o) (Z j) + jump (g + o) (V j) + 8 * η ≤ F.nearCostConst₂ w * (r j + η) := by
        nlinarith only [ap, p, jump_le_defect (g := c j) (Z := Z j) m, jump_le_jumps (g := g) (Z := V j) m, z j, F.le_nearCostConst₂ w]
      linarith only [index, r₁, r₂, r₃, r₄, mul_le_mul_of_nonneg_right this (E.pos x.2).le, congrArg (· * E.unit x.2) limit]
  simp only [Pi.zero_apply, neg_zero, sub_zero, show Rough.shift (0 : Deg H) = .id by ext; simp, LinearMap.id_apply, map_sub, ← Finset.sum_mul, ← Finset.mul_sum] at main
  simp only [poly, map_smul, smul_eq_mul, ← mul_sub, ← Finset.mul_sum]
  refine abs_le_of_unit (main.trans_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ruleNearThresholdCost, ← hη]; push_cast; simp only [r]; ring

end Bounds

end Frame

end FormsAsCovers.Summit.Products.Lat
