import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.IntervalRounding

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps
open Rough (IsNear ray hilbert convex_add convex_nsmul)
open Rough.Remote (Agrees)
open Transport (Dom)

section

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {p q : ∀ n, (W.Y n).Cx H → Prop}

variable (W p) in
def Tamely : Prop := ∃ κ > 0, ∃ μ, ∀ᶠ n in F.𝒰, ∃ Q, Rough.IsTame (F.deg 1 n) κ (μ * W.unit n) Q ∧ p n Q

theorem Tamely.mp (h : Tamely W p) (k : ∀ᶠ n in F.𝒰, ∀ Q, p n Q → q n Q) : Tamely W q :=
  let ⟨κ, a, μ, h⟩ := h; ⟨κ, a, μ, h.mp (k.mono fun _ k => .imp fun Q => .imp_right (k Q))⟩

theorem Tamely.mono (h : Tamely W p) (k : ∀ n Q, p n Q → q n Q) : Tamely W q := h.mp (.of_forall k)

end

variable (d : ℕ) [NeZero d] (σ N : ℕ)

def lead : ℕ := (Rough.Remote.exists_quotient d).choose + (Rough.exists_move d).choose + 2 * (Rough.eventually_isNear d (σ + N + 1)).exists.choose

def start : ℕ := centreOf d σ + lead d σ N * (N + 1)

def side : ℕ := 2 * max (start d σ N) (start d σ σ) + σ

set_option maxHeartbeats 800000 in
theorem exists_complex (A : ℝ) : ∃ C ≥ (1 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Lat.Frame ι X H} {W : Lat.Stage F} {Z : W.Sub} {w g r t}
    (𝒯 : Finset (ι → Transport.Test H)), letI G (i : ℕ) := g + (lead d σ N + i) • Dir.fast.by t; F.span w = σ → w .fast = 0 → w .round = 0 ∧ w .rest = 0 →
    (∀ τ ∈ 𝒯, F.Bounds w τ A) → g.Pos → 0 < r → IsBoxed (w + Dir.fast.by t) g Z (side d σ N) r → (∀ i ≤ 1, IsBoxed w (G i) Z (side d σ N) r ∧ quotientIrregularity w (G i) Z ≤ r) →
    Tamely W fun n Q => ∃ p : W.M n ⟶ Transport.Frame.rowsOf Q, Transport.IsThick Q ∧
      (∀ q : Dir → ℕ, (∀ i, q i ≤ N + 1) → q .fast ≤ 1 → ∀ a, F.deg (G 0 + start d σ N • w + fun i => q i * (w + Dir.fast.by t) i) n = a → Agrees p a ((Z n).1 a) (C * (r * W.unit n))) ∧
      ∀ τ ∈ 𝒯, ∀ i ≤ 1, |τ n (Rough.shift (F.deg (G i) n) Q.obj.chi) - (test τ w (G i) (⊤ : W.Sub) - test τ w (G i) Z) * W.unit n| ≤ C * (r * W.unit n) := by
  obtain ⟨N₁, C₁, one, quotient⟩ := (Rough.Remote.exists_quotient d).choose_spec
  obtain ⟨C₂, p₂, move⟩ := (Rough.exists_move d).choose_spec
  obtain ⟨C₃, p₃, centre⟩ := exists_centre d σ (lead d σ N * (N + 1)) A
  have hb := lead.eq_1 d σ N; have ha := start.eq_1 d σ N; have hc := centreOf.eq_1 d σ
  unfold side; generalize start d σ N = a at ha; generalize lead d σ N = b at ha hb centre
  obtain ⟨μ, hμ⟩ : ∃ μ, (Rough.eventually_isNear d (σ + N + 1)).exists.choose = μ := ⟨_, rfl⟩
  rw [hμ] at hb
  have few : N + 1 ≤ b * (N + 1) ∧ b ≤ b * (N + 1) := ⟨Nat.le_mul_of_pos_left _ (by omega), Nat.le_mul_of_pos_right _ N.succ_pos⟩
  have big : (1 : ℝ) ≤ (a + b : ℕ) := by norm_cast; omega
  obtain ⟨C₄, p₄, move⟩ := move _ big
  obtain ⟨C₅, -, base⟩ := Rough.exists_base d big
  obtain ⟨D, D0, back⟩ := Rough.exists_slight d (K := (a + 1 : ℕ)) (by simp)
  obtain ⟨C, l₀, l₁, l₂⟩ := ((eventually_ge_atTop 14).and <| (eventually_ge_atTop (2 * C₁ * μ * (8 * 2 ^ σ))).and (eventually_ge_atTop (D * (A * C₂ * μ * (8 * 2 ^ σ) + C₄) + C₃))).exists
  refine ⟨C, by linarith, fun {P ι _ X H F W Z w g r t} 𝒯 span flat plain bounds pos r0 boxed ends => ?_⟩
  have span' : F.span (w + Dir.fast.by t) = σ := by simpa [Frame.span, Frame.others] using span
  have hc' : F.centre w = centreOf d σ := span ▸ rfl
  let row (q : Dir → ℕ) := g + fun i => ((if i = .fast then b else a) + q i : ℕ) * (w + Dir.fast.by t) i
  obtain ⟨κ, κ0, slim₀⟩ := (eventually_mem_nhdsWithin.and (eventually_curry_iff.1 (W.eventually_isSlim_twist (w + Dir.fast.by t) g))).exists
  obtain ⟨ω, slim₀⟩ := (eventually_curry_iff.1 slim₀).exists
  obtain ⟨G, above⟩ := Finite.exists_le fun i => ⌈g i⌉₊
  choose T _ change using fun k : ℕ => Rough.exists_change d (K := ((k + 1) * (G + 1) + a + b + (Rough.constants d).o + 1 : ℕ)) (by norm_cast; omega)
  have pick {p : ℕ → ι → Prop} (h : ∀ᶠ x : ℕ × ι in F.𝒱, p x.1 x.2) : ∃ k, ∀ᶠ n in F.𝒰, p k n := by
    by_contra! k
    exact (F.eventually_𝒱 (p := fun x => ¬p x.1 x.2) (.of_forall k)).frequently (h.mono fun _ => not_not.2)
  refine ⟨κ, κ0, Exists.imp' (fun k => T k * ((2 * |Transport.Frame.cutCostErrorConstant d (Rough.constants d).C₀| + 1) * (C₅ * ω))) (fun _ => id) (pick ?_)⟩
  filter_upwards [F.tendsto_𝒱.eventually slim₀, boxed.isNear (by simpa using plain) r0 (m := σ + N + 1) (by omega),
    (eventually_all_finset 𝒯).2 fun τ m => ((bounds τ m).ready r0 (W.eventually_isSlim_twist (w + Dir.fast.by t) g)).and <| (eventually_all_finset (Iic 1)).2 fun i k =>
      centre span (bounds τ m) (pos.add _) (fun q l => (ends i (mem_Iic.1 k)).1 q fun i => (l i).trans (by omega)) (ends i (mem_Iic.1 k)).2 r0,
    eventually_exists_within_of_narrow a ((eventually_all_finset (Iic fun _ : Dir => N + 1)).2 fun q _ => narrow_step (row q) Z (pos.add _) r0)] with x s near tests ⟨_, rows, within⟩
  rw [hμ, span'] at near; rw [hc', ← ha] at tests; replace s := s x.1
  have am := (Frame.window (F := F) w x).am (W.Y x.2); have wide := Frame.window (F := F) (w + Dir.fast.by t) x; have u := mul_pos r0 (W.pos x.2)
  have sum : F.step (w + Dir.fast.by t) x = F.step w x + F.deg (Dir.fast.by t) x.2 := by simp only [Frame.step, F.deg_add]; abel
  have parts : F.step w x = F.deg w x.2 + F.deg (reciprocalStep x.1) x.2 := F.deg_add ..
  have node := node_eq (F := F) flat t x; have cθ := F.convex_deg (Dir.fast.by t) x.2
  have corner (i : ℕ) : F.deg (g + (b + i) • Dir.fast.by t) x.2 = (b + i) • F.deg (Dir.fast.by t) x.2 + F.deg g x.2 := by rw [F.deg_add, F.deg_nsmul, add_comm]
  have cv (i j : ℕ) {c : Deg H} (e : c = i • F.step w x + j • F.deg (Dir.fast.by t) x.2) : IsConvex c.1 := convex_add (convex_nsmul am.cv i) (convex_nsmul cθ j) e
  obtain ⟨h, hh⟩ : ∃ h, h = (N + 1) • F.step w x + 1 • F.deg (Dir.fast.by t) x.2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = a • F.step w x + b • F.deg (Dir.fast.by t) x.2 := ⟨_, rfl⟩
  have am' : Transport.IsAmple ((W.Y x.2).all.rich H) h := am.imp fun y k =>
    ⟨k.1, convex_add (show IsConvex (F.step w x - y • ((W.Y x.2).all.axes H).h).1 from k.2) (cv N 1 rfl) (show h - y • ((W.Y x.2).all.axes H).h = _ by rw [hh]; module)⟩
  have first {k} (l : k ≤ b) : IsConvex (c - k • h).1 := by
    obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le l
    exact cv (centreOf d σ + j * (N + 1)) j (by rw [hc, hh, ha, e]; module)
  have low := one_nsmul h ▸ first (k := 1) (by omega)
  have high := cv b a (show ((a + b : ℕ) : ℝ) • F.step (w + Dir.fast.by t) x - c = _ by rw [sum, hc]; module)
  have reg {k} (l : k + 2 * μ ≤ b) : IsNear (GradedSubmodules.mod (GradedSubmodules.twist (Z x.2) (F.deg g x.2))) h (ray h c k) (μ * (8 * 2 ^ σ * r * W.unit x.2)) := by
    rintro 𝔸 _ deg _ ⟨i, m, rfl⟩
    obtain ⟨j, j₁, j₂, rfl⟩ : ∃ j : ℕ, 2 * μ ≤ j ∧ j + 2 * μ ≤ 2 * b ∧ i = j - b := ⟨(b + i).toNat, by have := abs_le.1 m; omega⟩
    have := near (fun i => if i = some .fast then 1 else N + 1) (fun i => if i = some .fast then j else centreOf d σ + j * (N + 1)) fun i => by
      beta_reduce; split; · omega
      exact ⟨by omega, by nlinarith only [j₁, (centreOf d σ).zero_le, (μ * N).zero_le], by nlinarith only [j₂, ha, le_max_left a (start d σ σ), (centreOf d σ).zero_le, (μ * N).zero_le]⟩
    rw [node, node, ← hh] at this; exact this 𝔸 deg _ (by rw [Set.mem_singleton_iff, hc, hh, ha]; module)
  obtain ⟨B, v, ⟨thick, tame⟩, chi, agrees⟩ := quotient (base s (wide.am _) am'.cv low high) am' (first (by omega)) (reg (by omega))
  obtain ⟨z, mem, inv⟩ := (W.Y x.2).exists_central (convex_nsmul (F.convex_deg (reciprocalStep x.1) x.2) a)
  have deg (y : Deg H) : y + a • F.deg (reciprocalStep x.1) x.2 = y + (a • F.deg (reciprocalStep x.1) x.2 - F.deg g x.2 + (h - c)) + (c - h) + F.deg g x.2 := by abel
  let f := Shifted.central (W.M x.2) (a • F.deg (reciprocalStep x.1) x.2) ((W.Y x.2).all.cen (a • F.deg (reciprocalStep x.1) x.2) z)
  obtain ⟨p, last⟩ := Rough.Remote.exists_comp (M := W.M x.2) (e := a • F.deg (reciprocalStep x.1) x.2 - F.deg g x.2 + (h - c)) v
    ⟨fun _ => ModuleCat.ofHom (f.app _ _), fun a b y => ModuleCat.hom_ext (LinearMap.ext (f.comm (deg a) (deg b) y))⟩
  refine ⟨_, ?_, p, thick.twist _, ?_, fun τ m i l => ?_⟩
  · have whole : F.deg 1 x.2 = (x.1 + 1) • F.deg (reciprocalStep x.1) x.2 := by rw [F.deg_eq_inv_smul_deg_one]; match_scalars; field_simp
    have c₁ : IsConvex (h - F.deg (reciprocalStep x.1) x.2).1 := convex_add (cv N 1 rfl) (F.convex_deg w x.2) (by rw [hh, parts]; module)
    obtain ⟨o, rest⟩ := exists_add_of_le (show g ≤ G • 1 from fun i => by simpa using above i)
    have c₂ : IsConvex (F.deg (G • 1) x.2 - F.deg g x.2).1 := by rw [rest, F.deg_add, add_sub_cancel_left]; exact F.convex_deg ..
    have c₃ := cv (a * N + b * (N + 1)) a (show (a + b) • h - c = _ by rw [hh, hc]; module)
    rw [F.deg_nsmul, whole] at c₂
    exact ((change x.1 (g := a • F.deg (reciprocalStep x.1) x.2 - F.deg g x.2 + (h - c) - (Rough.constants d).o • h) s.mem am'.cv (F.convex_deg 1 x.2)
      (convex_add (convex_nsmul c₁ (x.1 + 1)) (convex_nsmul am'.cv ((x.1 + 1) * G + a + b + (Rough.constants d).o + 1)) (by rw [whole]; module))
      (dom_of (convex_add (convex_add (convex_add (convex_nsmul c₁ ((x.1 + 1) * G)) c₂ rfl) c₃ rfl)
        (convex_add (convex_nsmul am'.cv (x.1 + 3)) (convex_nsmul (F.convex_deg (reciprocalStep x.1) x.2) a) rfl))
        (convex_add (convex_add (convex_nsmul c₁ a) (F.convex_deg g x.2) rfl) (convex_add (cv a b hc) (convex_nsmul am'.cv ((x.1 + 1) * (G + 1) + b + 2 * (Rough.constants d).o)) rfl)))
      tame).2.iso (Shear.twAdd (add_sub_cancel ..) B)).mono (by linarith only [])
  · rintro q l₃ l₄ y eq
    have e : F.deg (row q) x.2 + 0 • F.deg (reciprocalStep x.1) x.2 = y := by
      rw [← eq, zero_smul, add_zero]; congr 1; ext1 i; cases i <;> simp [row, flat] <;> ring
    obtain ⟨into, onto⟩ := rows q (mem_Iic.2 l₃) (within 0 a.zero_le) (within a le_rfl) (by simpa using within a le_rfl) mem inv e (deg y)
    have small : (jump (row q) Z + 6 * r) * W.unit x.2 ≤ C / 2 * (r * W.unit x.2) := by
      have := W.pos x.2
      grw [show jump (row q) Z ≤ r from (boxed _ fun i => by have := l₃ i; split <;> omega).1, ← l₀]; linarith only []
    obtain ⟨o, rest⟩ := exists_add_of_le (a := fun i => q i * (w + Dir.fast.by t) i) (b := (N + 1) • w + Dir.fast.by t) fun i => by
      by_cases e : i = .fast
      · simpa [e, flat] using mul_le_of_le_one_left (zero_le (a := t)) (Nat.cast_le_one.2 l₄)
      · simpa [e] using mul_le_mul_left (Nat.cast_le (α := ℚ≥0) |>.2 (l₃ i)) (w i)
    replace rest := congrArg (F.deg · x.2) rest
    have co := F.convex_deg (fun i => q i * (w + Dir.fast.by t) i) x.2
    simp only [F.deg_add, F.deg_nsmul] at rest eq
    have k := agrees (y + (a • F.deg (reciprocalStep x.1) x.2 - F.deg g x.2 + (h - c))) <| dom_of (convex_add am'.cv co (by rw [← eq, hc, parts]; module))
      (convex_add (F.convex_deg o x.2) (convex_nsmul (F.convex_deg (reciprocalStep x.1) x.2) (N + 1)) (by rw [← eq, hc, hh, parts]; linear_combination (norm := module) rest))
    have le : C₁ * (μ * (8 * 2 ^ σ * r * W.unit x.2)) ≤ C / 2 * (r * W.unit x.2) := by linarith only [mul_le_mul_of_nonneg_right l₁ u.le]
    rw [show C * _ = 2 * (C / 2 * (r * W.unit x.2)) by ring]
    exact last ⟨k.1.trans le, k.2.trans le, k.3.trans le⟩ ((congrArg (xs ⊤) (Submodule.map_top _)).ge.trans (onto.trans small)) ((Z x.2).2 _ _ _) (into.trans small)
  obtain ⟨⟨κ, ω, E, e, test, s⟩, near⟩ := tests τ m
  obtain ⟨c', hc'⟩ : ∃ c', c' = a • F.step w x + (b + i) • F.deg (Dir.fast.by t) x.2 := ⟨_, rfl⟩
  have low' := cv (a - 1) (b + i) (show c' - F.step w x = _ by rw [hc', sub_nsmul _ (by omega)]; module)
  have far := back (k := F.step w x) (q := Rough.shift (c' - a • F.deg w x.2)
    (hilbert (F.step w x) c' (GradedSubmodules.twist (Z x.2) (F.deg g x.2)) - hilbert h c (GradedSubmodules.twist (Z x.2) (F.deg g x.2)))) (a • F.deg w x.2) wide.big (s 0).mem am am.cv (cv a 0 (by module))
    (dom_of (convex_add (cv (a + 1) 0 rfl) (convex_nsmul (F.convex_deg w x.2) a)) (convex_add am.cv (convex_nsmul (F.convex_deg (reciprocalStep x.1) x.2) a) (by rw [parts]; module)))
    (move (c' := c') wide.big (s x.1) (wide.am _) am (cv N 1 (by rw [hh]; module))
      (dom_of (cv (N + 1) (1 + i) (by rw [hh, hc, hc']; module)) (cv (N + 1) (1 - i) (by rw [hh, hc, hc', sub_nsmul _ l]; module))) (first (by omega)) high (reg (by omega)))
    (fun y => by rw [Rough.shift_apply, Rough.shift_apply, add_add_sub_cancel]) test
  replace near := near i (mem_Iic.2 l)
  have sheaf : Rough.IsSheaf (W.M x.2) := isSheaf_of (W.sheaf x.2)
  rw [corner, ← add_assoc (a • F.step w x), ← hc'] at near; rw [corner]
  refine (le_of_eq_of_le (congrArg _ ?_) ((abs_add_le _ _).trans (add_le_add far near))).trans (by subst e; linarith only [mul_le_mul_of_nonneg_right l₂ u.le])
  rw [← add_sub_assoc (τ x.2 _), ← map_add]; congr 2; rw [Rough.chi_twist]; ext y
  have twist Z := congrFun (Rough.Remote.hilbert_twist sheaf am low' (F.convex_deg g x.2) Z) (y + (c' - a • F.deg w x.2))
  have top := congrFun ((Rough.hilbert_ends am (s 0).toIsSheaf.toSheaf low').2.trans (Rough.hilbert_ends am' _ low).2.symm) (y + (c' - a • F.deg w x.2))
  replace chi := congrFun chi (y + (c' - a • F.deg w x.2))
  simp only [Rough.shift_apply, Pi.add_apply, Pi.sub_apply] at twist chi ⊢
  rw [show y + ((b + i) • F.deg (Dir.fast.by t) x.2 + F.deg g x.2) + (a • F.deg (reciprocalStep x.1) x.2 - F.deg g x.2 + (h - c)) = y + (c' - a • F.deg w x.2) + (h - c) by rw [hc', parts]; module,
    show y + (a • F.deg (reciprocalStep x.1) x.2 + ((b + i) • F.deg (Dir.fast.by t) x.2 + F.deg g x.2)) = y + (c' - a • F.deg w x.2) + F.deg g x.2 by rw [hc', parts]; module, chi]
  exact (sub_add_sub_cancel' ..).symm.trans (congrArg _ (congrArg₂ _ (top.symm.trans (twist ⊤)) (twist (Z x.2))))

end FormsAsCovers.Summit.Products.Generic
