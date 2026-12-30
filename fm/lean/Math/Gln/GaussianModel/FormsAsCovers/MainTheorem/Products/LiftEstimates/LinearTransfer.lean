import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.TransferWithSupports

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter Topology FormsAsCovers.Summit.Transport
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand (PolyFun)
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d n N : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M' : Y'.Mod H} {c h h' : Deg H} {γ : ℝ} {p : Deg H → ℝ}

def smear (Λ : Test H) : (Deg H → ℝ) →ₗ[ℝ] Deg H → ℝ := .pi fun a => Λ ∘ₗ shift a

theorem IsPoly.smear (k : IsPoly p) (Λ : Test H) : IsPoly (smear Λ p) := by
  obtain ⟨p, rfl⟩ := k
  refine ⟨.mk (Rough.smear Λ p) fun g => (p.exists_iterate g).imp fun n e => ?_, rfl⟩
  have : Function.Semiconj (Rough.smear Λ) (fwdDiff g) (fwdDiff g) := fun f => funext fun a =>
    .trans (congrArg Λ (funext fun x => by simp [fwdDiff, add_assoc])) (Λ.map_sub (Rough.shift (a + g) f) (Rough.shift a f))
  rw [← (this.iterate_right n).eq, e, map_zero]

variable [NeZero d]

structure Transfer.Suits (Φ : Transfer M M' h c h' c n N γ) (R : ℕ) (κ ω : ℝ) (Λ : Test H) : Prop where
  sheaf : IsSheaf M'
  ample : IsAmple (Y'.all.rich H) h'
  narrow : IsConvex (h - h').1
  nonneg : 0 ≤ γ ∧ 0 ≤ ω
  base ⦃o : Deg H⦄ : Dom (Y.all.rich H) ((N : ℝ) • h) o → ∀ (ι : Type) [Fintype ι], IsBase (power M' ι) h' (o + c) κ (Fintype.card ι * ω)
  tiny ⦃e o : Deg H⦄ : e ∈ ball h 0 d → o ∈ ball h e 1 → ∃ γ' : ℝ, ∀ ⦃𝔹⦄ [Same 𝔹 (Y.all.axes H)] ⦃O : 𝔹.Mod Y.Cᵐᵒᵖ⦄ ⦃S : Span (M.twist c) (rowsOf O)⦄ ⦃η⦄, S.Tight h R η →
    |dm ((Φ.map e (untwist (M := power M S.κ) S.top)).1 (o + c)) - dm ((Φ.map e (untwist (M := power M S.κ) S.bot)).1 (o + c)) - Λ (shift o O.obj.chi)| ≤ γ' * η

structure Stands (O : Y.Cx H) (Z : GradedSubmodules M) (h : Deg H) (ε m : ℝ) : Prop where
  thick : IsThick O
  size : size h O ≤ m
  lies {x D} : x.1 ∈ Y.all.deg H D → Dom (Y.all.rich H) (ε • h) D → Killed x D Z → Shear.sec (x * x) (D + D) O = 0

set_option maxHeartbeats 3200000 in
variable (d n) in
theorem exists_behind (R : ℕ) : ∃ ε > (0 : ℝ), ∃ N ≥ d, ∃ C ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h c : Deg H} {Z : GradedSubmodules M}
    {δ} (s : IsSheaf M), X.IsBig H → IsAmple (Y.all.rich H) h → IsConvex (c - N • h).1 → 0 < δ → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ →
    ∃ O, Stands O Z h ε (C * (∑ j ∈ range (d + 1), Model.dim M (j • h + c) + δ)) ∧ ∀ ⦃Y' : X.Over⦄ ⦃M' : Y'.Mod H⦄ ⦃h' γ κ ω Λ⦄ (Φ : Transfer M M' h c h' c n N γ), Φ.Suits R κ ω Λ →
      IsSlight X h' κ (C * (γ * δ)) (C * ω) (centred h' c (Φ.map 0 (GradedSubmodules.pow Unit ⊤)) - centred h' c (Φ.map 0 (GradedSubmodules.pow Unit Z)) -
        shift (origin d h' 0) (smear Λ (shift c s.toSheaf.cx.obj.chi - O.obj.chi))) := by
  obtain ⟨m, big, V, V0, valuation⟩ := exists_valuation d n
  obtain ⟨W, wide, B, B1, spread⟩ := exists_window d (R + n + d + 1)
  obtain ⟨L, L0, K, T, T0, T', T0', tiny⟩ := exists_tiny d big W
  obtain ⟨ε, ε0, N, le, D, D0, input⟩ := exists_source d (K + m + (d + 1) + W)
  obtain ⟨F, dims⟩ := ((exists_long d (26 * width d)).and (eventually_dim d)).exists.choose_spec.2.exists
  rw [← reach_def] at dims
  obtain ⟨G, G0, hG⟩ : ∃ G > 0, G = (1 + 2 * 2 ^ (d + 1)) * (D + 1) := ⟨_, by positivity, rfl⟩
  have g := eventually_ge_atTop (α := ℝ)
  obtain ⟨C, C0, l₁, l₂, l₃⟩ := ((g 0).and ((g (2 * ((T + 2) * (V * G)))).and ((g (2 * limitClosureConstantCost d * ((T + 2) * V))).and
    (g (cost d 1 * (2 * cost d L * (1 + (d + 1) * (2 * D)) + T' * G)))))).exists
  refine ⟨min ε 2⁻¹, by positivity, N, by omega, C, C0, fun {P _ X Y H M h c Z δ} s big am first δ0 reg => ?_⟩
  have := s.lengths
  obtain ⟨𝔹, A, same, eq, nef⟩ : ∃ (𝔹 : _) (A : Language.Rich 𝔹), Same (Y.all.axes H) 𝔹 ∧ 𝔹.h = L • h ∧ A.nef = (Y.all.rich H).nef :=
    have k := am.smul (Nat.cast_pos.2 L0); ⟨k.axes, k.rich, inferInstance, Nat.cast_smul_eq_nsmul .., rfl⟩
  have dom : Dom A = Dom (Y.all.rich H) := by unfold Dom; rw [nef]
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = h := ⟨am.axes, inferInstance, rfl⟩
  have _ : Same 𝔹 𝔸 := same_trans same.symm ‹_›
  have _ := same.symm
  obtain ⟨U, E, Q, e, π, t, ⟨thickU, thickE⟩, whole, kills, rows⟩ := input 𝔹 s am first reg
  have less : D * δ ≤ (1 + 2 * 2 ^ (d + 1)) * ((D + 1) * δ) := by rw [← sub_nonneg]; ring_nf; positivity
  obtain ⟨Q', ⟨U', w, large, ext, moved⟩, small, solid, tiny⟩ := tiny (𝔸 := 𝔸) A e π eq (t.map (switch 𝔹)) fun a k => by
    rw [dom] at k; obtain ⟨x, y, z, -⟩ := rows a (k.of_le am.nef (by norm_cast; omega))
    simp only [irreg_switch]
    exact ⟨x.1, x.2.antisymm (ex_nonneg ..), (submoduleKoszulLength_twist (Z := ⊤)).trans (s.submoduleKoszulLength_top_eq_zero 𝔸 am.cv (convex_dom first am.cv (k.congr rfl (by module)) (by norm_cast; omega))),
      ⟨y.1.trans less, y.2.trans less⟩, z.trans less⟩
  have twice {E : Y.Cx H} (t : IsThick E) : IsThick ((switch (Y.all.axes H)).obj ((switch 𝔹).obj E)) := by simpa only [IsThick, thinAt, thin_switch] using t
  have thick : IsThick ((switch (Y.all.axes H)).obj Q') :=
    solid _ (isSolid_thick nef (by rw [eq, ← Nat.cast_smul_eq_nsmul ℝ]; exact am.smul (Nat.cast_pos.2 L0))) (twice thickU) (twice (.ext₃ t thickU thickE))
  refine ⟨(switch (Y.all.axes H)).obj U', ⟨.ext₁ (ext.map _) (twice thickE) thick, ?_, fun {x D} deg k z => ?_⟩, fun Y' M' h' γ κ ω Λ Φ fit => ?_⟩
  · have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d L
    have : 0 ≤ ∑ j ∈ range (d + 1), Model.dim M (j • 𝔸.h + c) := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have norm {Q : Y.Cx H} (π : M.twist c ⟶ rowsOf ((switch 𝔹).obj Q)) (k : ∀ a, Dom (Y.all.rich H) (((K + m + (d + 1) + W : ℕ) : ℝ) • 𝔸.h) a → irreg Q a ≤ D * δ ∧ cokerLen π a ≤ D * δ) :
        ‖(switch 𝔹).obj Q‖ ≤ cost d L * ∑ j ∈ range (d + 1), (Model.dim M (j • 𝔸.h + c) + 2 * D * δ) := by
      grw [← size_polar, size_le (K := L) (A := A) (h := 𝔸.h) (nef ▸ am.nef) (dom ▸ (Dom.of_abs (x := L) am.nef (by simp)).congr rfl (by rw [eq]; module)), size_eq_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j l => ?_) (cost_twist_constant_pos ..).le
      obtain ⟨y, z⟩ := k (j • 𝔸.h) ((Dom.of_abs (x := j) am.nef (by rw [mem_range] at l; norm_cast; omega)).congr rfl (by module))
      rw [← irreg_switch 𝔹] at y
      have k : Model.dim M (j • 𝔸.h + c) - _ = _ := rowLen_eq π (j • 𝔸.h)
      rw [rowLen, length_top_rowModule] at k; rw [irreg] at y; linarith only [y, z, k, ex_nonneg (π.app (j • 𝔸.h)).hom.ker ⊥]
    grw [size_switch, size_le (K := 1) A.mem (dom ▸ (Dom.of_abs (x := 1) (y := L) am.nef (by simpa)).congr (by rw [eq]; module) (one_smul ..)), size_polar, FinPart.isNorm.le₁ ext, small,
      norm π fun a k => ⟨(rows a k).2.1.2, (rows a k).2.2.1⟩, norm e fun a k => ⟨(rows a k).1.1.trans_le (by positivity), (rows a k).1.2.trans (by positivity)⟩, sum_add_distrib,
      ← l₃, sum_const, card_range, nsmul_eq_mul, hG, ← sub_nonneg]
    push_cast; generalize ∑ j ∈ range (d + 1), Model.dim M (j • 𝔸.h + c) = x at this; ring_nf; positivity
  · have wider {g} (k : Dom (Y.all.rich H) ((1 : ℝ) • 𝔸.h) g) : Dom A (w • 𝔹.h) g := dom ▸ (k.of_le am.nef large).congr (by rw [eq]; module) rfl
    have half := k.of_le am.nef (min_le_right ..)
    exact sec_switch (moved.sec (t.map (switch 𝔹)) deg (wider (half.of_le am.nef (by norm_num))) (wider (dom_trans am.cv half half (by norm_num) rfl))
      (sec_switch (kills x D (k.of_le am.nef (min_le_left ..)) z)))
  rw [show shift c s.toSheaf.cx.obj.chi - ((switch (Y.all.axes H)).obj U').obj.chi = Q'.obj.chi by
    rw [← whole, chi_switch, ← chi_switch 𝔹 E]; exact funext fun a => sub_eq_of_eq_add' (additive_chi a ext)]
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
  let x (k j : ℕ) := centred h' (j • 𝔸.h + c) (Φ.map (j • 𝔸.h) (untwist (M := power M _) (S k).top)) - centred h' (j • 𝔸.h + c) (Φ.map (j • 𝔸.h) (untwist (M := power M _) (S k).bot))
  have all (k) : v.Has (T + 2) (centred h' c (Φ.map 0 (GradedSubmodules.pow Unit ⊤)) - centred h' c (Φ.map 0 (GradedSubmodules.pow Unit Z)) - (μ k)⁻¹ • ∑ j ∈ range (d + 1), q k j • x k j) := by
    have μ0 := (tiny k).pos
    have val' {ι : Type} [Fintype ι] (W : GradedSubmodules (power (M.twist c) ι)) (o) : v.u W o = centred h' (o + c) (Φ.map o (untwist (M := power M ι) W)) := by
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
  have isPoly {M : Y'.Mod H} (Z : GradedSubmodules M) : IsPoly (centred h' c Z) := let ⟨E, e⟩ := exists_hilbert_eq h' c Z; IsPoly.shift (e ▸ .chi E) _
  have _ := same.symm
  have chi : IsPoly Q'.obj.chi := chi_switch (Y.all.axes H) Q' ▸ IsPoly.chi (Y := Y) _
  refine poly.ext_at (((isPoly _).sub (isPoly _)).sub ((chi.smear Λ).shift _)) fit.ample (-origin d h' 0) fun b near => ?_
  obtain ⟨a, rfl⟩ : ∃ a, a - origin d h' 0 = b := ⟨_, add_sub_cancel_right ..⟩
  rw [sub_neg_eq_add, sub_add_cancel] at near
  refine tendsto_nhds_unique (limit _ (dom_trans fit.ample.cv (x := 1) (near.congr (one_smul ..).symm rfl) (.of_abs (x := 1 - (constants d).o) (y := (constants d).o) fit.ample.nef
    (by have := (constants d).two; rw [abs_le]; constructor <;> linarith only [show (2 : ℝ) ≤ (constants d).o from mod_cast this])) (by simp [width]) (by rw [origin]; module)))
    (Tendsto.const_sub _ (Tendsto.comp (g := fun k => ((μ k)⁻¹ • ∑ j ∈ range (d + 1), q k j • x k j) (a - origin d h' 0)) ?_
      (tendsto_stage.mono_right Nat.hyperfilter_le_atTop)))
  have each (j) (l : j ∈ range (d + 1)) : ∀ᶠ Γ : ℝ in atTop, ∀ k, |x k j (a - origin d h' 0) - Λ (shift (a + j • 𝔸.h) (((O k).apply Q')⟦o k⟧).obj.chi)| ≤ Γ * (μ k * η k) := by
    have step : j • 𝔸.h ∈ ball 𝔸.h 0 d := ball_congr (ball_step (a := 0) am.cv (mem_range_succ_iff.1 l))
    have far : Dom (Y.all.rich H) ((N : ℝ) • 𝔸.h) (j • 𝔸.h) := sub_zero (j • 𝔸.h) ▸ ball_mono (R := N) am.cv step
    have short := Dom.mono (A := Y.all.rich H) near fit.narrow
    obtain ⟨γ', lin⟩ := fit.tiny (o := a + j • 𝔸.h) step (show Dom (Y.all.rich H) _ _ from short.congr (by module) (by module))
    filter_upwards [eventually_ge_atTop ((2 * F * γ + γ') * B * (T + 1))] with Γ large k
    have μ0 := (tiny k).pos; have η0 := (mem k).1
    have good {a} (m : Dom (Y.all.rich H) ((W : ℝ) • 𝔸.h) a) (x) (i) : x ≤ (T + 1) * μ k * η k := ((tiny k).near (dom ▸ m) x i).trans (by gcongr; simp)
    have all (U : GradedSubmodules (power (M.twist c) (S k).κ)) (r : ∀ a, Dom (Y.all.rich H) ((W : ℝ) • 𝔸.h) a → submoduleKoszulLength 𝔸.cen 𝔸.h U a ≤ (T + 1) * μ k * η k) :
        IsNear (GradedSubmodules.mod (untwist (M := power M (S k).κ) U)) 𝔸.h (ball 𝔸.h c (R + n + d + 1)) (B * ((T + 1) * μ k * η k)) := by
      obtain ⟨U, rfl⟩ := twist_surjective (M := power M (S k).κ) U
      rw [untwist_twist]
      exact fun 𝔸' _ e a m => (spread 𝔸 (s.pow _) am (convex_less am.cv first W) (fun b k => by simpa [submoduleKoszulLength_twist] using r _ (dom_ray am.cv k)) m).1 am.cv
        (convex_of (convex_nsmul am.cv (R + n + d))) 𝔸' e a rfl
    have one {U : GradedSubmodules (power M (S k).κ)} {η} (all : IsNear (GradedSubmodules.mod U) 𝔸.h (ball 𝔸.h c (R + n + d + 1)) η) :
        |centred h' (j • 𝔸.h + c) (Φ.map (j • 𝔸.h) U) (a - origin d h' 0) - dm ((Φ.map (j • 𝔸.h) U).1 (a + j • 𝔸.h + c))| ≤ F * (γ * η) := by
      have on := Φ.near far (all.mono fun b k => ball_trans am.cv (ball_congr (b := j • 𝔸.h + c) step) (ball_ray am.cv convex_zero k))
      rw [centred, shift_apply, show a - origin d h' 0 + origin d h' (j • 𝔸.h + c) = a + j • 𝔸.h + c by simp only [origin]; module]
      exact dims fit.ample (fit.sheaf.pow _) (fit.base far Unit).first (on (by simpa using Dom.zero am.nef))
        (a + j • 𝔸.h + c) (.inr ⟨near.congr rfl (by module), on (short.congr rfl (by module))⟩)
    have top := all (S k).top fun a m => good m _ (by simp); have bot := all (S k).bot fun a m => good m _ (by simp)
    have rest := abs_le.1 <| lin (S := S k) ⟨by positivity, isTriClass_switch.shift _ (isThick_apply _ thick), top.mono fun _ m => ball_mono am.cv m, bot.mono fun _ m => ball_mono am.cv m,
      fun b m => have le x i := (good (sub_zero b ▸ ball_mono (R := W) am.cv m : Dom _ _ b) x i).trans (le_mul_of_one_le_left (by positivity) B1)
        ⟨le _ (by simp), le _ (by simp), le _ (by simp)⟩⟩
    grw [← large]; rw [abs_le]; constructor <;> simp only [x, Pi.sub_apply] <;> linarith only [abs_le.1 (one top), abs_le.1 (one bot), rest]
  obtain ⟨Γ, Γ0, each⟩ := ((eventually_ge_atTop 0).and ((range (d + 1)).eventually_all.2 each)).exists
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun k => ?_) (mul_zero (T * Γ) ▸ lim.const_mul _))
  have μ0 := (tiny k).pos; have η0 := (mem k).1
  have last := (weigh_le (w := q k) fun j l => each j l k).trans (mul_le_mul_of_nonneg_right (tiny k).coeff (by positivity))
  have sum := congrArg Λ (show ∑ j ∈ range (d + 1), q k j • shift (a + j • 𝔸.h) (((O k).apply Q')⟦o k⟧).obj.chi = μ k • shift a Q'.obj.chi from
    funext fun b => by simpa only [Finset.sum_apply, Pi.smul_apply, shift_apply, smul_eq_mul, add_assoc] using (tiny k).chi (b + a))
  simp only [map_sum, map_smul, smul_eq_mul] at sum
  simp only [mul_sub, sum_sub_distrib, sum] at last
  rw [Real.norm_eq_abs, ← mul_le_mul_iff_right₀ μ0, ← abs_of_pos μ0, ← abs_mul, abs_of_pos μ0]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, shift_apply, mul_sub, mul_inv_cancel_left₀ μ0.ne', sub_add_cancel]
  exact last.trans (by linarith only)

end FormsAsCovers.Summit.Products.Rough
