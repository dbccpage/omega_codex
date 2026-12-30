import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ExactOperationValuation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.SubmoduleRounding

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)
open Spans (Slide)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a c e g h : Deg H} {δ : ℝ}
  {M' : Y'.Mod H} {h' c' : Deg H} {n R N : ℕ} {γ κ x y m m' C : ℝ} {p q : Deg H → ℝ}

open scoped Topology

theorem IsSlight.mono (s : IsSlight X h κ x m p) (l : x ≤ y) (k : m ≤ m') : IsSlight X h κ y m' p := fun _ _ _ t => have ⟨_, _⟩ := t.nonneg; (s t).trans (by gcongr)

theorem IsSlight.sub (s : IsSlight X h κ x m p) (r : IsSlight X h κ y m' q) : IsSlight X h κ (x + y) (m + m') (p - q) := fun _ _ _ t => by
  grw [map_sub, abs_sub, s t, r t]; linarith

variable [NeZero d]

structure Transfer.Fits (Φ : Transfer M M' h c h' c' n N γ) (R : ℕ) (κ ω : ℝ) {I : Type} [Fintype I] (w : I → ℝ) (g : I → Deg H) : Prop where
  sheaf : IsSheaf M'
  ample : IsAmple (Y'.all.rich H) h'
  narrow : IsConvex (h - h').1
  nonneg : 0 ≤ γ ∧ 0 ≤ ω
  base ⦃o : Deg H⦄ : Dom (Y.all.rich H) ((N : ℝ) • h) o → ∀ (ι : Type) [Fintype ι], IsBase (power M' ι) h' (o + c') κ (Fintype.card ι * ω)
  nodes (i : I) : Dom (Y.all.rich H) ((n : ℝ) • h) (g i)
  tiny ⦃e o : Deg H⦄ : Dom (Y.all.rich H) ((d + 1 : ℝ) • h) e → Dom (Y.all.rich H) h (o - e) → ∃ γ' : ℝ, ∀ (ι : Type) [Fintype ι] (T : GradedSubmodules (power M ι)) η,
    IsNear (GradedSubmodules.mod T) h {a | Dom (Y.all.rich H) ((R : ℝ) • h) (a - c)} η → |dm ((Φ.map e T).1 (o + c')) - ∑ i, w i * dm (T.1 (o + g i + c))| ≤ γ' * η

def Carries (n R N : ℕ) (C : ℝ) (h c : Deg H) (δ : ℝ) (U Z : GradedSubmodules M) (p : Deg H → ℝ) : Prop := ∀ ⦃Y' : X.Over⦄ ⦃M' : Y'.Mod H⦄ ⦃h' c' γ κ ω⦄ ⦃I : Type⦄ [Fintype I] ⦃w g⦄
  (Φ : Transfer M M' h c h' c' n N γ), Φ.Fits R κ ω w g → IsSlight X h' κ (C * (γ * δ)) (C * ω)
    (centred h' c' (Φ.map 0 (GradedSubmodules.pow Unit Z)) - centred h' c' (Φ.map 0 (GradedSubmodules.pow Unit U)) - ∑ i : I, w i • shift (origin d h' 0 + g i) p)

def IsBehind (s : IsSheaf M) (h : Deg H) (m : ℝ) (p : Deg H → ℝ) : Prop := ∃ (𝔹 : _) (A : Language.Rich 𝔹) (_ : Same (Y.all.axes H) 𝔹) (Q : 𝔹.Mod Y.Cᵐᵒᵖ),
  A.nef = (Y.all.rich H).nef ∧ Q.obj.chi = p ∧ size h Q ≤ m ∧ ∀ T T', IsClass s T → IsSolid ⟨A, ⟨Y.Cᵐᵒᵖ⟩⟩ T' → (∀ E, T E → T' ((switch 𝔹).obj E)) → T' Q

theorem IsTiny.abs_le {𝔸 𝔹 : Axes (Y.all.deg H) d} {A : Language.Rich 𝔹} [HasLengths M] {O Q : 𝔹.Mod Y.Cᵐᵒᵖ} {s : Span M (rowsOf O)} {μ η q} (t : IsTiny A 𝔸 s Q N C μ η q)
    (m : Dom A ((N : ℝ) • 𝔸.h) a) : |dm (s.top.1 a) - dm (s.bot.1 a) - O.obj.chi a| ≤ 3 * (C * μ * η) := by
  have := t.near m
  simp only [List.forall_mem_cons] at this
  rw [← ex_of_le (s.bot_le a), _root_.abs_le]
  constructor <;> linarith only [this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, s.ex_le a, s.le_ex a, length_top_rowModule (Language.Thick.coh 0 O) a, _root_.abs_le.1 (Transport.Frame.abs_chi_le O a)]

theorem weigh_le {I : Type} {s : Finset I} {w x : I → ℝ} (l : ∀ i ∈ s, |x i| ≤ δ) : |∑ i ∈ s, w i * x i| ≤ (∑ i ∈ s, |w i|) * δ := by
  grw [abs_sum_le_sum_abs, sum_mul]; exact sum_le_sum fun j m => by grw [abs_mul, l j m]

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_combines (long : n + (d + 1) ≤ R) : ∃ W ≥ R, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y Y' : X.Over} {H} {M : Y.Mod H} {M' : Y'.Mod H} (𝔸)
    [Same (Y.all.axes H) 𝔸] {c h' c' a N γ κ ω j} {I : Type} [Fintype I] {w : I → ℝ} {g} (Φ : Transfer M M' 𝔸.h c h' c' n N γ), Φ.Fits R κ ω w g → IsSheaf M →
    IsAmple (Y.all.rich H) 𝔸.h → IsConvex (c - W • 𝔸.h).1 → d + 1 ≤ N → Dom (Y'.all.rich H) h' a → j ∈ range (d + 1) → ∃ Γ : ℝ, ∀ {ι : Type} [Fintype ι]
      (U : GradedSubmodules (power (M.twist c) ι)) η, (∀ a, Dom (Y.all.rich H) ((W : ℝ) • 𝔸.h) a → submoduleKoszulLength 𝔸.cen 𝔸.h U a ≤ η) →
      |centred h' (j • 𝔸.h + c') (Φ.map (j • 𝔸.h) (untwist (M := power M _) U)) (a - origin d h' 0) - ∑ i, w i * dm (U.1 (a + j • 𝔸.h + g i))| ≤ Γ * η := by
  obtain ⟨W, wide, B, B1, spread⟩ := exists_window d R
  obtain ⟨F, dims⟩ := ((exists_long d (26 * width d)).and (eventually_dim d)).exists.choose_spec.2.exists
  rw [← reach_def] at dims
  refine ⟨W, wide, ?_⟩
  intro P _ X Y Y' H M M' 𝔸 _ c h' c' a N γ κ ω j I _ w g Φ fit s am first le near l
  have step : Dom (Y.all.rich H) ((d + 1 : ℝ) • 𝔸.h) (j • 𝔸.h) :=
    (Dom.of_abs (x := j) am.nef (by simpa using Nat.cast_le (α := ℝ).2 (mem_range.1 l).le)).congr rfl (by module)
  have far := step.of_le (y := N) am.nef (by simpa using Nat.cast_le (α := ℝ).2 le)
  have short := Dom.mono (A := Y.all.rich H) near fit.narrow
  obtain ⟨γ', lin⟩ := fit.tiny (o := a + j • 𝔸.h) step (by rwa [add_sub_cancel_right])
  refine ⟨(F * γ + γ') * B, fun {ι _} U η r => ?_⟩
  obtain ⟨U, rfl⟩ := twist_surjective (M := power M ι) U
  have all : IsNear (GradedSubmodules.mod U) 𝔸.h {a | Dom (Y.all.rich H) ((R : ℝ) • 𝔸.h) (a - c)} (B * η) := fun 𝔸' _ e a m =>
    (spread 𝔸 (s.pow _) am first (fun b k => by simpa [submoduleKoszulLength_twist] using r _ (dom_ray am.cv k)) m).1 am.cv
      (convex_of (convex_smul am.cv (t := R - 1) (sub_nonneg.2 (by norm_cast; omega)))) 𝔸' e a rfl
  have on := Φ.near (Z := U) (δ := B * η) far
    (all.mono fun b k => dom_trans am.cv (dom_ray am.cv k) step (mod_cast long))
  have u := dims fit.ample (fit.sheaf.pow _) (fit.base far Unit).first (on (by simpa using Dom.zero am.nef))
    (a + j • 𝔸.h + c') (.inr ⟨near.congr rfl (by module), on (short.congr rfl (by module))⟩)
  rw [untwist_twist, centred, shift_apply, show a - origin d h' 0 + origin d h' (j • 𝔸.h + c') = a + j • 𝔸.h + c' by simp only [origin]; module]
  exact (abs_sub_le ..).trans ((add_le_add u (lin _ U _ all)).trans (by linarith only))

set_option maxHeartbeats 2400000 in
variable (d) in
theorem exists_carries (long : n + (d + 1) ≤ R) : ∃ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h c : Deg H} {Z : GradedSubmodules M}
    {δ} (s : IsSheaf M), X.IsBig H → IsAmple (Y.all.rich H) h → IsConvex (c - N • h).1 → 0 < δ → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ →
    ∃ p, IsBehind s h (C * (∑ j ∈ range (d + 1), dim M (j • h + c) + δ)) p ∧ Carries n R N C h c δ Z ⊤ p := by
  obtain ⟨m, big, V, V0, valuation⟩ := exists_valuation d n
  obtain ⟨W, wide, combines⟩ := exists_combines d long
  obtain ⟨L, L0, K, T, T0, T', T0', tiny⟩ := exists_tiny d big W
  obtain ⟨N, le, D, D0, input⟩ := exists_input d (K + m + (d + 1) + W)
  obtain ⟨G, G0, hG⟩ : ∃ G > 0, G = (1 + 2 * 2 ^ (d + 1)) * (D + 1) := ⟨_, by positivity, rfl⟩
  have g := eventually_ge_atTop (α := ℝ)
  obtain ⟨C, C0, l₁, l₂, l₃⟩ := ((g 0).and ((g (2 * ((T + 2) * (V * G)))).and ((g (2 * limitClosureConstantCost d * ((T + 2) * V))).and
    (g (cost d 1 * (cost d L * (1 + (d + 1) * (2 * D)) + T' * G)))))).exists
  refine ⟨N, C, C0, fun {P _ X Y H M h c Z δ} s big am first δ0 reg => ?_⟩
  have := s.lengths
  obtain ⟨𝔹, A, same, eq, nef⟩ : ∃ (𝔹 : _) (A : Language.Rich 𝔹), Same (Y.all.axes H) 𝔹 ∧ 𝔹.h = L • h ∧ A.nef = (Y.all.rich H).nef :=
    have k := am.smul (Nat.cast_pos.2 L0); ⟨k.axes, k.rich, inferInstance, Nat.cast_smul_eq_nsmul .., rfl⟩
  have dom : Dom A = Dom (Y.all.rich H) := by unfold Dom; rw [nef]
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = h := ⟨am.axes, inferInstance, rfl⟩
  have _ : Same 𝔹 𝔸 := same_trans same.symm ‹_›
  obtain ⟨U, E, Q, e, π, t, keeps, rows⟩ := input 𝔹 s am first reg
  have less : D * δ ≤ (1 + 2 * 2 ^ (d + 1)) * ((D + 1) * δ) := by rw [← sub_nonneg]; ring_nf; positivity
  obtain ⟨Q', -, small, solid, tiny⟩ := tiny (𝔸 := 𝔸) A e π eq (t.map (switch 𝔹)) fun a k => by
    rw [dom] at k; obtain ⟨x, y, z, -⟩ := rows a (k.of_le am.nef (by norm_cast; omega))
    simp only [irreg_switch]
    exact ⟨x.1, x.2.antisymm (ex_nonneg ..), (submoduleKoszulLength_twist (Z := ⊤)).trans (s.submoduleKoszulLength_top_eq_zero 𝔸 am.cv (convex_dom first am.cv (k.congr rfl (by module)) (by norm_cast; omega))),
      ⟨y.1.trans less, y.2.trans less⟩, z.trans less⟩
  refine ⟨Q'.obj.chi, ⟨𝔹, A, same, Q', nef, rfl, ?_, fun T T' k l f => solid T' l (f _ (keeps T k).1) (f _ (keeps T k).2)⟩, fun Y' M' h' c' γ κ ω I _ w g Φ fit => ?_⟩
  · have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d L
    have : 0 ≤ ∑ j ∈ range (d + 1), dim M (j • 𝔸.h + c) := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have each (j) (l : j ∈ range (d + 1)) : Tests.Mods.row ((switch 𝔹).obj Q) (j • 𝔸.h) ≤ dim M (j • 𝔸.h + c) + 2 * D * δ := by
      obtain ⟨-, ⟨-, y⟩, z, -⟩ := rows (j • 𝔸.h) ((Dom.of_abs (x := j) am.nef (by rw [mem_range] at l; norm_cast; omega)).congr rfl (by module))
      rw [← irreg_switch 𝔹] at y
      have k : dim M (j • 𝔸.h + c) - _ = _ := rowLen_eq π (j • 𝔸.h)
      rw [rowLen, length_top_rowModule] at k; rw [irreg] at y; linarith only [y, z, k, ex_nonneg (π.app (j • 𝔸.h)).hom.ker ⊥]
    grw [size_le (K := 1) A.mem (dom ▸ (Dom.of_abs (x := 1) (y := L) am.nef (by simpa)).congr (by rw [eq]; module) (one_smul ..)), size_polar, small, ← size_polar,
      size_le (K := L) (A := A) (h := 𝔸.h) (nef ▸ am.nef) (dom ▸ (Dom.of_abs (x := L) am.nef (by simp)).congr rfl (by rw [eq]; module)), size_eq_sum, sum_le_sum each, sum_add_distrib,
      ← l₃, sum_const, card_range, nsmul_eq_mul, hG, ← sub_nonneg]
    push_cast; generalize ∑ j ∈ range (d + 1), dim M (j • 𝔸.h + c) = x at this; ring_nf; positivity
  obtain ⟨γ0, ω0⟩ := fit.nonneg
  have zero : Dom (Y.all.rich H) ((N : ℝ) • 𝔸.h) 0 := .zero (convex_smul am.cv N.cast_nonneg)
  obtain ⟨v, has, val⟩ := valuation 𝔸 Φ (Γ := ray 𝔸.h 0 K) (δ := (1 + 2 * 2 ^ (d + 1)) * ((D + 1) * δ)) big s fit.sheaf am.cv fit.ample (by positivity) γ0 ω0 fun o k =>
    have k := (sub_zero o ▸ dom_ray (Y := Y) am.cv k).of_le (y := N) am.nef (by norm_cast; omega); ⟨k, fit.base k⟩
  have close := v.near (Z := twist Z c) (U := pre π ⊥) mem_ray (by positivity) fun a k => by
    obtain ⟨-, -, -, x, y⟩ := rows a ((sub_zero a ▸ dom_ray (Y := Y) am.cv k).of_le am.nef (by norm_cast; omega))
    obtain ⟨j, l, rfl⟩ := k
    exact ⟨submoduleKoszulLength_twist.trans_le ((isNear_iff.1 reg 𝔸 rfl _ ⟨j, by omega, by module⟩).trans (le_mul_of_one_le_left δ0.le (by linarith only [D0]))), x.trans (by positivity),
      y.trans (by linarith only [δ0])⟩
  obtain ⟨η, -, mem, lim⟩ := exists_seq_strictAnti_tendsto' (show 0 < (1 + 2 * 2 ^ (d + 1)) * ((D + 1) * δ) by positivity)
  choose O o S μ q tiny main using fun k => tiny (η k) (Set.Ioo_subset_Ioc_self (mem k))
  let x (k j : ℕ) := centred h' (j • 𝔸.h + c') (Φ.map (j • 𝔸.h) (untwist (M := power M _) (S k).top)) - centred h' (j • 𝔸.h + c') (Φ.map (j • 𝔸.h) (untwist (M := power M _) (S k).bot))
  have all (k) : v.Has (T + 2) (centred h' c' (Φ.map 0 (GradedSubmodules.pow Unit ⊤)) - centred h' c' (Φ.map 0 (GradedSubmodules.pow Unit Z)) - (μ k)⁻¹ • ∑ j ∈ range (d + 1), q k j • x k j) := by
    have μ0 := (tiny k).pos
    have val' {ι : Type} [Fintype ι] (W : GradedSubmodules (power (M.twist c) ι)) (o) : v.u W o = centred h' (o + c') (Φ.map o (untwist (M := power M ι) W)) := by
      obtain ⟨W, rfl⟩ := twist_surjective (M := power M ι) W; rw [untwist_twist, val]
    have := v.add (v.smul (μ k)⁻¹ (main k v)) close
    rw [abs_inv, abs_of_pos μ0, mul_comm T, inv_mul_cancel_left₀ μ0.ne', smul_sub, inv_smul_smul₀ μ0.ne'] at this
    have e₁ := (congrArg (v.u · 0) (Span.of_top π)).trans (val Unit _ 0); have e₂ := (congrArg (v.u · 0) (pow_twist (c := c) Z Unit)).trans (val Unit _ 0)
    rw [zero_add] at e₁ e₂
    have last {a b b' c s a' c' s' : Deg H → ℝ} (h₁ : a = a') (h₂ : c = c') (h₃ : b = b') (h₄ : s = s') : a - b - s + (b' - c) = a' - c' - s' := by subst h₁ h₂ h₃ h₄; abel
    exact (congrArg _ (last e₁ e₂ (congrArg (v.u · 0) (Span.of_bot π))
      (congrArg _ (sum_congr rfl fun j _ => congrArg (q k j • ·) (congrArg₂ (· - ·) (val' (S k).top _) (val' (S k).bot _)))))).mp this
  simp only [has] at all
  obtain ⟨f, poly, slight, limit⟩ := IsSmall.limit all big fit.ample (fit.base zero Unit).mem (by simp [width])
  refine (congrArg _ ?_).mp (slight.mono (by grw [← l₁, hG]; linarith only) (by grw [← l₂]; linarith only))
  have isPoly {M : Y'.Mod H} (Z : GradedSubmodules M) : IsPoly (centred h' c' Z) := let ⟨E, e⟩ := exists_hilbert_eq h' c' Z; IsPoly.shift (e ▸ .chi E) _
  have _ := same.symm
  have chi : IsPoly Q'.obj.chi := chi_switch (Y.all.axes H) Q' ▸ IsPoly.chi (Y := Y) _
  refine poly.ext_at (((isPoly _).sub (isPoly _)).sub (sum_induction _ _ (fun _ _ => IsPoly.add) ⟨0, rfl⟩ fun _ _ => (chi.shift _).smul _)) fit.ample (-origin d h' 0) fun b near => ?_
  obtain ⟨a, rfl⟩ : ∃ a, a - origin d h' 0 = b := ⟨_, add_sub_cancel_right ..⟩
  rw [sub_neg_eq_add, sub_add_cancel] at near
  refine tendsto_nhds_unique (limit _ (dom_trans fit.ample.cv (x := 1) (near.congr (one_smul ..).symm rfl) (.of_abs (x := 1 - (constants d).o) (y := (constants d).o) fit.ample.nef
    (by have := (constants d).two; rw [abs_le]; constructor <;> linarith only [show (2 : ℝ) ≤ (constants d).o from mod_cast this])) (by simp [width]) (by rw [origin]; module)))
    (Tendsto.const_sub _ (Tendsto.comp (g := fun k => ((μ k)⁻¹ • ∑ j ∈ range (d + 1), q k j • x k j) (a - origin d h' 0)) ?_
      (tendsto_stage.mono_right Nat.hyperfilter_le_atTop)))
  have inside {j} (l : j ∈ range (d + 1)) : Dom (Y.all.rich H) ((d + 1 : ℝ) • 𝔸.h) (a + j • 𝔸.h) :=
    dom_trans am.cv (x := 1) ((Dom.mono (A := Y.all.rich H) near fit.narrow).congr (one_smul ..).symm rfl) (.refl (convex_smul am.cv j.cast_nonneg)) (by rw [mem_range] at l; norm_cast; omega)
  have each (j) (l : j ∈ range (d + 1)) : ∀ᶠ Γ : ℝ in atTop, ∀ k, |x k j (a - origin d h' 0) - ∑ i, w i * (((O k).apply Q')⟦o k⟧).obj.chi (a + g i + j • 𝔸.h)| ≤ Γ * (T * μ k * η k) := by
    obtain ⟨γ', one⟩ := combines 𝔸 Φ fit s am (convex_ray (n := 0) first am.cv mem_ray W) (by omega) near l
    filter_upwards [eventually_ge_atTop (2 * γ' + (∑ i, |w i|) * 3)] with Γ large k
    have μ0 := (tiny k).pos; have η0 := (mem k).1
    have good := (tiny k).near; rw [dom] at good
    have top := abs_le.1 (one (S k).top _ fun a m => good m _ List.mem_cons_self); have bot := abs_le.1 (one (S k).bot _ fun a m => good m _ (.tail _ List.mem_cons_self))
    have rest := weigh_le (s := univ) (w := w) (δ := 3 * (T * μ k * η k)) (x := fun i => dm ((S k).top.1 (a + j • 𝔸.h + g i)) - dm ((S k).bot.1 (a + j • 𝔸.h + g i)) -
        (((O k).apply Q')⟦o k⟧).obj.chi (a + g i + j • 𝔸.h)) fun i _ => by
      rw [add_right_comm a (g i)]; exact (tiny k).abs_le (dom ▸ dom_trans am.cv (inside l) (fit.nodes i) (by norm_cast; omega) rfl)
    simp only [mul_sub, sum_sub_distrib] at rest
    grw [← large]; rw [abs_le] at rest ⊢; constructor <;> simp only [x, Pi.sub_apply] <;> linarith only [top, bot, rest]
  obtain ⟨Γ, Γ0, each⟩ := ((eventually_ge_atTop 0).and ((range (d + 1)).eventually_all.2 each)).exists
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun k => ?_) (mul_zero (T * Γ * T) ▸ lim.const_mul _))
  have μ0 := (tiny k).pos; have η0 := (mem k).1
  have last := (weigh_le (w := q k) fun j l => each j l k).trans (mul_le_mul_of_nonneg_right (tiny k).coeff (by positivity))
  have swap {q : ℕ → ℝ} {f : I → ℕ → ℝ} {g : I → ℝ} {μ} (e : ∀ i, ∑ j ∈ range (d + 1), q j * f i j = μ * g i) :
      ∑ j ∈ range (d + 1), q j * ∑ i, w i * f i j = μ * ∑ i, w i * g i := by
    simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [mul_left_comm μ, ← e, mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..
  simp only [mul_sub, sum_sub_distrib] at last
  rw [swap fun i => (tiny k).chi (a + g i)] at last
  rw [Real.norm_eq_abs, ← mul_le_mul_iff_right₀ μ0, ← abs_of_pos μ0, ← abs_mul, abs_of_pos μ0]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, shift_apply, mul_sub, mul_inv_cancel_left₀ μ0.ne', ← add_assoc, sub_add_cancel]
  exact last.trans (by linarith only)

end FormsAsCovers.Summit.Products.Rough
