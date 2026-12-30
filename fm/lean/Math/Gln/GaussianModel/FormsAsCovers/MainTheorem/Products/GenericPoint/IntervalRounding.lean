import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.RoundedQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.AsymptoticLinearity

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps
open Rough (IsNear ray hilbert convex_add convex_nsmul)
open Rough.Remote (Agrees)
open Transport (Dom)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {g w : Lat.Point} {r η : ℝ}
  {Z : W.Sub} {S : ℕ}

def IsBoxed (w g : Lat.Point) (Z : W.Sub) (S : ℕ) (r : ℝ) : Prop := ∀ q : Dir → ℕ, (∀ i, q i ≤ S) → letI o := g + fun i => q i * w i
  jump o Z ≤ r ∧ ∀ j, w (F.axis j).i ≠ 0 → fault (W.vertex (F.axis j) (w (F.axis j).i)) o Z ⊤ ≤ r

omit [NeZero d] in
theorem eventually_exists_within_of_narrow (S : ℕ) {p : ℚ≥0 × ι → Prop} (h : ∀ᶠ x in F.narrow, p x) : ∀ᶠ x : ℕ × ι in F.𝒱, ∃ c, p (c, x.2) ∧ ∀ j ≤ S, F.Within (c, x.2) (j • F.deg (reciprocalStep x.1) x.2) := by
  obtain ⟨c, h, pos : 0 < c⟩ := ((eventually_curry_iff.1 h).and self_mem_nhdsWithin).exists
  refine F.eventually_𝒱 ((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (S : ℝ)).eventually_le_const (show (S : ℝ) * 0 < c by rw [mul_zero]; positivity)).mono fun k l => h.mono fun n h =>
    ⟨c, h, fun j m => ⟨convex_nsmul (F.convex_deg ..) j, Rough.convex_of (Rough.convex_smul (F.convex_deg 1 n) (sub_nonneg.2 (show j * (1 / (k + 1 : ℝ)) ≤ c by grw [m, l])))
      (by rw [F.deg_eq_inv_smul_deg_one]; module)⟩⟩)

variable (F) in
def node (w : Lat.Point) (x : ℕ × ι) (q : Option Dir → ℕ) : Deg H := F.deg (fun i => q i * w i) x.2 + q none • F.deg (reciprocalStep x.1) x.2

variable (F) in
def knot (w : Lat.Point) (n : ι) (ν : Deg H) (q : Option Dir → ℕ) : Deg H := F.deg (fun i => q i * w i) n + q none • ν

theorem IsBoxed.isNear_narrow (h : IsBoxed w g Z S r) (plain : w .round = 0 ∧ w .rest = 0) (p : 0 < r) {m} (le : F.span w ≤ m) : letI C := (Rough.eventually_isNear d m).exists.choose
    ∀ᶠ x in F.narrow, ∀ ν : Deg H, IsConvex ν.1 → (∀ j ≤ S, F.Within x (j • ν)) → ∀ u v, (∀ i, u i ≤ m ∧ C * u i + C ≤ v i ∧ v i + C * u i + C + F.span w ≤ S) →
      IsNear (GradedSubmodules.mod (GradedSubmodules.twist (Z x.2) (F.deg g x.2))) (knot F w x.2 ν u) {knot F w x.2 ν v} (C * (8 * 2 ^ F.span w * r * W.unit x.2)) := by
  have spec := @(Rough.eventually_isNear d m).exists.choose_spec
  generalize (Rough.eventually_isNear d m).exists.choose = C at spec
  refine (((Iic fun _ : Dir => S).eventually_all.2 fun q _ => (narrow_single (g + fun i => q i * w i) Z p).and
    (eventually_all.2 fun j => narrow_fault (g + fun i => q i * w i) Z (F.axis j) (w (F.axis j).i) p))).mono ?_
  intro x rows ν cv within u v fit
  obtain ⟨z, mem, inv⟩ := (W.Y x.2).exists_central cv
  let J := {j // w (F.axis j).i ≠ 0}
  let e (l : Option J) := l.elim ν fun j => F.deg ((F.axis j).i.by (w (F.axis j).i)) x.2
  let π : Option J → Option Dir := .map (F.axis · |>.i)
  have inj : π.Injective := Option.map_injective (F.axis_injective.comp Subtype.val_injective)
  have sum (q : Option Dir → ℕ) : ∑ l, q (π l) • e l = knot F w x.2 ν q := by
    refine (Fintype.sum_option _).trans ((add_comm ..).trans (congrArg (· + _) ((sum_congr rfl fun _ _ => (F.deg_nsmul ..).symm).trans
      ((map_sum (AddMonoidHom.mk' (F.deg · x.2) (F.deg_add · · _)) ..).symm.trans (congrArg (F.deg · _) (funext fun i => (Finset.sum_apply ..).trans ?_))))))
    by_cases n : w i = 0
    · rw [n, mul_zero]; exact sum_eq_zero fun j _ => by simp [Pi.single_eq_of_ne fun e : i = (F.axis j).i => j.2 (e ▸ n)]
    obtain ⟨j, rfl⟩ : ∃ j, (F.axis j).i = i := by cases i; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, (n plain.1).elim, (n plain.2).elim]
    exact (Fintype.sum_eq_single (⟨j, n⟩ : J) fun k h => by simp [Pi.single_eq_of_ne' fun e => h (Subtype.ext (F.axis_injective e))]).trans (by simp [π])
  have unit := W.pos x.2; have five : 5 ≤ F.span w := by simp [Frame.span]
  refine spec (M := GradedSubmodules.mod (GradedSubmodules.twist (Z x.2) (F.deg g x.2))) (e := e) (k := fun l => l.elim 1 fun j => (F.axis j).r + 1)
    (fun | none, _ => (W.Y x.2).all.cen (e none) z | some j, k => (W.Y x.2).all.cen (e j) ((W.vertex (F.axis j) (w (F.axis j).i) k).1 x.2))
    (fun _ => (Rk.top_bot_subtype _).trans_ne (Rk_finite _ _)) (by have := Fintype.card_subtype_le fun j => w (F.axis j).i ≠ 0; simp [J] at this ⊢; omega)
    (fun | none => by simp; omega | some j => (F.axis_le j.2).trans le) (fun | none, _ | some _, _ => Tests.Filtration.of_mem ..)
    (convex_add (F.convex_deg ..) (convex_nsmul cv _) rfl) (by
      rw [← sum, smul_sum, ← sum_sub_distrib, Submodule.coe_sum]
      exact (convex P).Convex.sum_mem fun l _ => Rough.convex_of (convex_nsmul (show IsConvex (e l).1 from l.casesOn cv fun _ => F.convex_deg ..) (m - u (π l))) (by rw [sub_nsmul _ (fit _).1]; rfl)) (by positivity) ?_
  rintro _ ⟨i, l, rfl⟩ n small k
  choose q high eq using fun k => show ∃ q : ℕ, q + F.span w ≤ S ∧ n k = q - v (π k) - i * u (π k) from ⟨(v (π k) + i * u (π k) + n k).toNat, by
    have := abs_le.1 (small k); have := fit (π k)
    have := abs_le.1 (show |i * u (π k)| ≤ (C * u (π k) : ℕ) by grw [abs_mul, l]; simp); omega⟩
  let t := Function.extend π q 0
  have top i : t i + F.span w ≤ S := by simp only [t, Function.extend]; split; exacts [high _, by have := fit i; simp; omega]
  have row : knot F w x.2 ν v + i • knot F w x.2 ν u + ∑ l, n l • e l + F.deg g x.2 = F.deg (g + fun i : Dir => t i * w i) x.2 + t none • ν := by
    simp only [eq, sub_smul, mul_smul, natCast_zsmul, sum_sub_distrib, ← smul_sum, ← inj.extend_apply q 0, sum, F.deg_add g]; rw [knot.eq_1 F w x.2 ν t]; module
  have one := mul_le_mul_of_nonneg_right (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ F.span w) p.le
  have box (i : Dir) : t i ≤ S := le_of_add_le_left (top i)
  have := top none; replace rows := rows _ (mem_Iic.2 box)
  cases k with
  | none =>
    exact (rows.1 (within _ (by omega)) (by simpa only [one_nsmul] using within 1 (by omega)) (by rw [← succ_nsmul]; exact within _ (by omega)) mem inv row).trans
      (mul_le_mul_of_nonneg_right (by linarith [(h _ box).1]) unit.le)
  | some j =>
    refine (rows.2 j (within _ (by omega)) row).trans (mul_le_mul_of_nonneg_right ((add_le_add le_rfl (sum_le_span (r := 6 * r) j.2 (by positivity) fun T => ?_)).trans
      (by linarith [(h _ box).2 j j.2])) unit.le)
    refine (add_le_add (le_of_eq_of_le (congrArg (jump · Z) (funext fun i => ?_)) (h (fun i => t i + if i = (F.axis j).i then #T else 0) fun i => by
      have := top i; have := card_le_span j.2 T; beta_reduce; split <;> omega).1) le_rfl).trans_eq (by ring)
    by_cases e : i = (F.axis j).i <;> simp [e]; ring

theorem IsBoxed.isNear (h : IsBoxed w g Z S r) (plain : w .round = 0 ∧ w .rest = 0) (p : 0 < r) {m} (le : F.span w ≤ m) : letI C := (Rough.eventually_isNear d m).exists.choose
    ∀ᶠ x in F.𝒱, ∀ u v, (∀ i, u i ≤ m ∧ C * u i + C ≤ v i ∧ v i + C * u i + C + F.span w ≤ S) →
      IsNear (GradedSubmodules.mod (GradedSubmodules.twist (Z x.2) (F.deg g x.2))) (node F w x u) {node F w x v} (C * (8 * 2 ^ F.span w * r * W.unit x.2)) :=
  (eventually_exists_within_of_narrow S (h.isNear_narrow plain p le)).mono fun _ ⟨_, k, l⟩ => k _ (F.convex_deg ..) l

variable (d) in
def centreOf (σ : ℕ) : ℕ := half d + 2 * (Rough.eventually_isNear d σ).exists.choose + 1

variable (d) in
theorem cost_exists_constants_of_span_eq (σ) : ∃ μ ρ ν, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Lat.Frame ι X H} {w}, F.span w = σ → F.margin w = μ ∧ F.ruleCostThreshold w = ρ ∧ F.nearCostConst₂ w = ν :=
  let μ := (Rough.eventually_isNear d σ).exists.choose
  ⟨μ, (((Rough.eventually_rules d).and (eventually_gt_atTop (Rough.exists_move d).choose)).exists.choose_spec.1 (centreOf d σ + 1)).exists.choose, μ * (5 * 2 ^ σ + 6) + 8,
    fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩

theorem node_eq (flat : w .fast = 0) (t : ℚ≥0) (x) (a b : ℕ) :
    node F (w + Dir.fast.by t) x (fun i => if i = some .fast then b else a) = a • F.step w x + b • F.deg (Dir.fast.by t) x.2 := by
  rw [node, show (fun i => _ : Lat.Point) = a • w + b • Dir.fast.by t by ext1 i; cases i <;> simp [flat]]
  simp only [Frame.step, F.deg_add, F.deg_nsmul, reduceCtorEq, ↓reduceIte]; module

omit [NeZero d] in
theorem dom_of {Y : X.Over} {h a : Deg H} (p : IsConvex (h + a).1) (q : IsConvex (h - a).1) : Dom (Y.all.rich H) h a := ⟨p, q⟩

omit [NeZero d] in
theorem dom_step_nsmul_deg (w x) {j k : ℕ} (l : j ≤ k) : Dom (X.self.all.rich H) ((k : ℝ) • F.step w x) (j • F.deg (reciprocalStep x.1) x.2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  have a := convex_nsmul (F.convex_deg w x.2) (j + k); have b := convex_nsmul (F.convex_deg (reciprocalStep x.1) x.2)
  rw [Frame.step, F.deg_add]; generalize F.deg w x.2 = u, F.deg (reciprocalStep x.1) x.2 = v at a b
  exact dom_of (convex_add a (b (2 * j + k))) (convex_add a (b k))

theorem within_width {x} {j : ℕ} (l : j ≤ 2 * F.centre w + 1) : F.Within (F.width w x) (j • F.deg (reciprocalStep x.1) x.2) :=
  ⟨convex_nsmul (F.convex_deg ..) j, Rough.convex_of (convex_nsmul (F.convex_deg (reciprocalStep x.1) x.2) (2 * F.centre w + 1 - j)) (by
    rw [sub_nsmul _ l, F.deg_eq_inv_smul_deg_one, Frame.width]; push_cast; module)⟩

omit [NeZero d] in
theorem narrow_step (g) (Z : W.Sub) (pos : Point.Pos g) (p : 0 < η) : ∀ᶠ x in F.narrow, ∀ ⦃a v⦄, F.Within x a → F.Within x v → F.Within x (a + v) → ∀ ⦃s⦄,
    s ∈ (W.Y x.2).all.sec v → IsUnit s → ∀ ⦃b c⦄, F.deg g x.2 + a = b → b + v = c → letI f := ((W.M x.2).act b c ((W.Y x.2).all.of v s)).hom
      xs (((Z x.2).1 c).comap f) ((Z x.2).1 b) ≤ (jump g Z + 6 * η) * W.unit x.2 ∧ xs ⊤ (.map f ⊤) ≤ (jump g Z + 6 * η) * W.unit x.2 := by
  filter_upwards [W.narrow_ker g p, narrow_lower g Z p, narrow_upper g Z p, narrow_lower g (⊤ : W.Sub) p, narrow_upper g (⊤ : W.Sub) p] with x ker l u l' u'
  rintro a v i j k s mem inv _ _ rfl rfl
  replace ker := ker i j mem inv rfl rfl; replace u := u k; replace u' := u' k; replace l' := l' i
  rw [← add_assoc] at u u'; rw [(Sub.IsTame.top pos).jump] at u'; rw [Pi.top_apply, GradedSubmodules.top_apply] at l' u'
  constructor
  · grw [excess_comap_le₂, relLength_of_le₂ (Submodule.map_le_iff_le_comap.2 ((Z x.2).2 _ _ _))]
    linarith [l i, excess_bot_le_map_add_ker ((W.M x.2).act (F.deg g x.2 + a) (F.deg g x.2 + a + v) ((W.Y x.2).all.of v s)).hom ((Z x.2).1 _)]
  · rw [relLength_of_le₂ le_top]
    linarith [excess_bot_le_map_add_ker ((W.M x.2).act (F.deg g x.2 + a) (F.deg g x.2 + a + v) ((W.Y x.2).all.of v s)).hom ⊤, mul_nonneg (jump_nonneg g Z) (W.pos x.2).le, mul_pos p (W.pos x.2)]

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_centre (σ n : ℕ) (A : ℝ) : ∃ C ≥ (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Lat.Frame ι X H} {W : Lat.Stage F} {Z : W.Sub} {w g r τ},
    F.span w = σ → F.Bounds w τ A → g.Pos → IsBoxed w g Z (2 * F.centre w + n + F.span w) r → quotientIrregularity w g Z ≤ r → 0 < r →
    ∀ᶠ x in F.𝒱, letI p (Z : W.Sub) := hilbert (F.step w x) ((F.centre w + n) • F.step w x + F.deg g x.2) (Z x.2)
      |τ x.2 (Rough.shift ((F.centre w + n) • F.deg (reciprocalStep x.1) x.2 + F.deg g x.2) (p ⊤ - p Z)) - (test τ w g (⊤ : W.Sub) - test τ w g Z) * W.unit x.2| ≤ C * (r * W.unit x.2) := by
  have := move_lt_half (d := d); have c := centreOf.eq_1 d σ
  obtain ⟨C, C0, walk⟩ := Rough.Remote.exists_walk d (centreOf d σ) n (by omega)
  obtain ⟨D, D0, back⟩ := Rough.exists_slight d (K := (centreOf d σ + n : ℕ)) (by norm_cast; omega)
  obtain ⟨μ, ρ, ν, costs⟩ := cost_exists_constants_of_span_eq d σ
  refine ⟨D * (|A| * C * μ * (8 * 2 ^ σ) + C + (centreOf d σ + n : ℕ) * (2 * ρ * (|A| * ν * 2 + 1))) + 1, by positivity, fun {P ι _ X H F W Z w g r τ} span b pos h f p => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := costs span
  subst span; replace c := Frame.centre.eq_1 F w; rw [show centreOf d (F.span w) = F.centre w from rfl] at walk back ⊢
  filter_upwards [b.ready p (W.eventually_isSlim_twist w g), h.isNear b.plain p le_rfl, ((b.tendsto g (⊤ : W.Sub)).sub (b.tendsto g Z)).eventually (eventually_abs_sub_lt _ p),
    eventually_isNear b.plain g Z p, eventually_isNear b.plain g (⊤ : W.Sub) p, (F.tendsto_width w).eventually ((F.wideBox w).eventually_all.2 fun o _ => narrow_step (g + o) Z (pos.add o) p)]
    with x ⟨κ, ω, B, e, t, s⟩ near lim left right rows
  have w₀ := Frame.window (F := F) w x; have u := W.pos x.2; replace s := s x.1
  have eq (k : ℕ) : node F w x (fun _ => k) = k • F.step w x := by rw [node, Frame.step, F.deg_add, smul_add, ← F.deg_nsmul k w]; simp; rfl
  have shift {y m q} (k : Rough.IsSlight X (F.step w x) κ y m q) j (l : j ≤ F.centre w + n) :=
    back (k := F.step w x) (q := Rough.shift (j • F.deg (reciprocalStep x.1) x.2) q) (-(j • F.deg (reciprocalStep x.1) x.2)) w₀.big s.mem (w₀.am _) (F.convex_deg ..) (Rough.convex_of (convex_nsmul (F.convex_deg (w + reciprocalStep x.1) x.2) (half d + 2 * F.margin w + n)) (by rw [c]; push_cast; module))
      (dom_step_nsmul_deg w x l).neg k (fun a => congrArg q (neg_add_cancel_right ..).symm) t
  have far := shift (walk (Z := GradedSubmodules.twist (Z x.2) _) (δ := F.margin w * (8 * 2 ^ F.span w * r * W.unit x.2)) w₀.big s (w₀.am _) (by
    rintro j l 𝔸 _ deg _ ⟨i, m, rfl⟩
    obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (a := F.centre w + j + i) (by have := abs_le.1 m; omega)
    have := near (fun _ => 1) (fun _ => k) fun _ => by have := abs_le.1 m; have := Frame.span.eq_1 F w; rw [← Frame.margin]; omega
    rw [eq, eq, one_smul] at this; exact this 𝔸 deg _ (by rw [← natCast_zsmul _ k, ← e, Set.mem_singleton_iff]; module))) _ le_rfl
  have slight {y : ℝ} (z : 0 ≤ y) (l : y ≤ 1) : F.Slight x (y • F.deg (reciprocalStep x.1) x.2) :=
    ⟨Rough.convex_of (Rough.convex_smul (F.convex_deg (reciprocalStep x.1) x.2) (add_nonneg zero_le_one z)), Rough.convex_of (Rough.convex_smul (F.convex_deg (reciprocalStep x.1) x.2) (sub_nonneg.2 l))⟩
  have last := one_smul ℝ (F.deg (reciprocalStep x.1) x.2) ▸ slight zero_le_one le_rfl
  replace left {s} k := @left s (2 * r) k (by linarith); replace right {s} k := @right s (2 * r) k (by linarith [irregularity_top_eq_zero (W := W) (w := w) pos])
  obtain ⟨z, mem, inv⟩ := (W.Y x.2).exists_central (F.convex_deg (reciprocalStep x.1) x.2)
  have top {c} (k : IsConvex (c - F.step w x).1) : hilbert (F.step w x) c (GradedSubmodules.twist ((⊤ : W.Sub) x.2) (F.deg g x.2)) = _ := (Rough.hilbert_ends (w₀.am _) s.toIsSheaf.toSheaf k).2
  let q := hilbert (F.step w x) (F.centre w • F.step w x) (GradedSubmodules.twist ((⊤ : W.Sub) x.2) (F.deg g x.2)) - hilbert (F.step w x) (F.centre w • F.step w x) (GradedSubmodules.twist (Z x.2) (F.deg g x.2))
  have first (k : ℕ) : IsConvex ((F.centre w + k) • F.step w x - F.step w x).1 := Rough.convex_of (convex_nsmul (F.convex_deg (w + reciprocalStep x.1) x.2) (half d + 2 * F.margin w + k)) (by rw [c]; module)
  have one : Rough.IsSlight X (F.step w x) κ (2 * F.ruleCostThreshold w * (F.nearCostConst₂ w * (2 * r) * W.unit x.2)) (2 * F.ruleCostThreshold w * (ω * W.unit x.2))
      (q - Rough.shift (-F.deg (reciprocalStep x.1) x.2) q) := fun t A B k => by
    have small {o} (m : o ∈ F.wideBox w) : (jump (g + o) Z + 6 * r) * W.unit x.2 ≤ F.nearCostConst₂ w * (2 * r) * W.unit x.2 := by
      grw [jump_le_defect m, f, ← F.le_nearCostConst₂ w]; gcongr; linarith
    have a := (F.rules w x).compare (U := GradedSubmodules.twist (Z x.2) _) (Z := GradedSubmodules.twist ((⊤ : W.Sub) x.2) _) (U' := GradedSubmodules.twist (Z x.2) _) (Z' := GradedSubmodules.twist ((⊤ : W.Sub) x.2) _)
      (f := (Shifted.central _ _ ((W.Y x.2).all.cen (F.deg (reciprocalStep x.1) x.2) z)).toHom) w₀ (last.window w) k s s
      ⟨fun _ => le_top, by simpa only [add_zero] using left (F.slight_zero x), by simpa only [add_zero] using right (F.slight_zero x)⟩ ⟨fun _ => le_top, left last, right last⟩
      ⟨fun _ => Submodule.map_le_iff_le_comap.2 ((Z x.2).2 _ _ _), fun _ => le_top, fun a m => by
        obtain ⟨o, m, j, -, e⟩ := Frame.of_mem_ray m; rw [F.deg_nsmul] at e
        exact (relLength_mono₂ inf_le_right le_rfl).trans ((rows o m (within_width j.2.le) (one_nsmul (F.deg _ x.2) ▸ within_width (w := w) (by omega))
          (succ_nsmul (F.deg _ x.2) j ▸ within_width (w := w) j.2) mem inv (e g).symm (add_right_comm ..)).1.trans (small m)), fun a m => by
        obtain ⟨o, m, j, -, e⟩ := Frame.of_mem_ray m; rw [F.deg_nsmul] at e
        exact (relLength_mono₂ le_top le_sup_right).trans ((rows o m (within_width j.2.le) (one_nsmul (F.deg _ x.2) ▸ within_width (w := w) (by omega))
          (succ_nsmul (F.deg _ x.2) j ▸ within_width (w := w) j.2) mem inv (e g).symm (add_right_comm ..)).2.trans (small m))⟩
    have b := (F.rules w x).move w₀ (last.window w) k s fun j l => by
      rw [add_sub_cancel_left]; exact left (slight (by positivity) (div_le_one_of_le₀ (mod_cast l) (Nat.cast_nonneg _)))
    rw [top (convex_add (first 0) (F.convex_deg (reciprocalStep x.1) x.2)), ← top (first 0)] at a
    simp only [q, map_sub, abs_le, add_zero] at a b ⊢; constructor <;> linarith
  replace one := (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul (range (F.centre w + n)) _ _ fun j l => shift one (j + 1) (mem_range.1 l))
  rw [sum_congr rfl fun j _ => show _ = τ x.2 (Rough.shift ((j + 1) • F.deg (reciprocalStep x.1) x.2) q) - τ x.2 (Rough.shift (j • F.deg (reciprocalStep x.1) x.2) q) by
    rw [← map_sub]; congr 1; ext a; simp [succ_nsmul, add_assoc], sum_range_sub fun j => τ x.2 (Rough.shift (j • F.deg (reciprocalStep x.1) x.2) q), card_range, nsmul_eq_mul,
    show Rough.shift (0 • F.deg (reciprocalStep x.1) x.2) q = q by ext; simp] at one
  rw [← map_sub, poly, poly, ← smul_sub, map_smul, smul_eq_mul, ← mul_lt_mul_iff_left₀ u, ← abs_of_pos u, ← abs_mul, abs_of_pos u, sub_mul, inv_mul_eq_div, div_mul_cancel₀ _ u.ne'] at lim
  have twist (Z : GradedSubmodules (W.M x.2)) := Rough.Remote.hilbert_twist (M := W.M x.2) (isSheaf_of (W.sheaf x.2)) (w₀.am _) (first n) (F.convex_deg g x.2) Z
  rw [show ∀ a b (p : Deg H → ℝ), Rough.shift (a + b) p = Rough.shift a (Rough.shift b p) by intros; ext; simp [add_assoc], map_sub, ← twist, ← twist, abs_of_nonneg b.nonneg]
  erw [top (first n), ← top (first 0)]
  subst e; simp only [q, map_sub, abs_le, abs_lt, add_zero, show Rough.twist (Z x.2) (F.deg g x.2) = GradedSubmodules.twist (Z x.2) (F.deg g x.2) from rfl] at far one lim ⊢; constructor <;> linarith

end FormsAsCovers.Summit.Products.Generic
