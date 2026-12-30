import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.LinearTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.LargestSubmodule

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter Topology FormsAsCovers.Summit.Transport
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand (PolyFun)
open Grand.Limit (Divisors IsConvex)
open First (mat mat_apply entries mat_entries entries_mat mat_comp range_mat limAll limAll_mat limAll_comp copied subspaceCopy_mono subspaceCopy_le_of_excess_eq_zero subspaceCopy_range exists_le_range_excess_eq_zero subspaceCopy_map
  subspaceCopy_bot subspaceCopy_sup length_subspaceCopy excess_subspaceCopy subspaceCopy_subspaceCopy)
open Spans (Slide)

variable {P κ ι α β : Type} [Divisors P] {d m n R : ℕ} {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M₁ : Y₁.Mod H} {M' : Y'.Mod H} {w δ ε : ℝ}
  {a b c h s t : Deg H} [Fintype κ] [Fintype ι] [Fintype α] [Fintype β]

variable [NeZero d]

theorem IsSlight.plus {κ x y m n} {p q : Deg H → ℝ} (s : IsSlight X h κ x m p) (r : IsSlight X h κ y n q) : IsSlight X h κ (x + y) (m + n) (p + q) := fun t _ _ k => by
  grw [map_add, abs_add_le, s k, r k]; linarith only

variable (M) in
def Bases (h h' c : Deg H) (N : ℕ) (x ω : ℝ) : Prop := ∀ ⦃o⦄, Dom (Y.all.rich H) ((N : ℝ) • h) o → ∀ (ι : Type) [Fintype ι], IsBase (power M ι) h' (o + c) x (Fintype.card ι * ω)

theorem Bases.centre {h' N x ω} (k : Bases M h h' c N x ω) (nef : IsConvex h.1) : IsBase (power M Unit) h' c x ω := by
  simpa using k (.zero (convex_smul nef N.cast_nonneg)) Unit

structure Lifting.Acts (L : Lifting m M₁ M' h) (f : Copy w M M₁) (N R : ℕ) (C : ℝ) (Λ : Test H) : Prop where
  sheaves : IsSheaf M₁ ∧ IsSheaf M' ∧ 0 < w
  sound : L.Sound f N R C
  adds : L.Adds f N C
  tiny ⦃c o : Deg H⦄ : IsConvex (c - N • h).1 → o ∈ ball h 0 (d + 1) → ∃ γ : ℝ, ∀ ⦃𝔹⦄ [Same 𝔹 (Y.all.axes H)] ⦃O : 𝔹.Mod Y.Cᵐᵒᵖ⦄ ⦃S : Span (M.twist c) (rowsOf O)⦄ ⦃η⦄, S.Tight h N η →
    |dm (L.row (f.rows (untwist (M := power M S.κ) S.top)) (o + c)) - dm (L.row (f.rows (untwist (M := power M S.κ) S.bot)) (o + c)) - Λ (shift o O.obj.chi)| ≤ γ * η

set_option maxHeartbeats 3200000 in
variable (d m) in
theorem exists_acts (K : ℕ) : ∃ R, ∀ N₀ ≥ R, ∀ C₀ ≥ 0, ∃ ε > (0 : ℝ), ∃ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h c : Deg H}
    {Z : GradedSubmodules M} {δ}, IsSheaf M → X.IsBig H → IsAmple (Y.all.rich H) h → IsConvex (c - N • h).1 → 0 < δ → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ →
    ∃ O : Bool → _, (∀ i, Stands (O i) Z h ε (C * (∑ j ∈ range (d + 1), Model.dim M (j • h + c) + δ))) ∧ ∀ ⦃Y₁ Y' : X.Over⦄ ⦃M₁ : Y₁.Mod H⦄ ⦃M' : Y'.Mod H⦄ ⦃w h' x ω Λ⦄
      ⦃L : Lifting m M₁ M' h⦄ ⦃f : Copy w M M₁⦄, L.Acts f N₀ R C₀ Λ → IsAmple (Y'.all.rich H) h' → IsConvex (h - h').1 → Bases M' h h' c N x ω →
        ∃ V : GradedSubmodules (power M' Unit), Fills V.1 (L.row (f.rows (GradedSubmodules.pow Unit Z))) h c K (C * (w * δ)) ∧ IsNear (GradedSubmodules.mod V) h (ray h c K) (C * (w * δ)) ∧
          IsSlight X h' x (C * (w * δ)) (C * ω) (shift c (hilbert h' c V) - smear Λ ((O true).obj.chi - (O false).obj.chi)) := by
  obtain ⟨r, nearby⟩ := (eventually_nearby d).exists
  obtain ⟨E, nearby⟩ := nearby.exists
  obtain ⟨R, wide, B, B1, full⟩ := Lifting.exists_full d (K + r + reach d + 1)
  obtain ⟨S, S0, back⟩ := exists_isSlight_of_shift d
  refine ⟨R, fun N₀ long C₀ C0 => ?_⟩
  obtain ⟨n, longer, γ, γ0, transfer⟩ := Lifting.exists_transfer d m N₀ R (C := B * C₀) (by positivity)
  obtain ⟨ε, ε0, N, far, D, D0, behind⟩ := exists_behind d n (N₀ + d)
  have g := eventually_ge_atTop (α := ℝ)
  obtain ⟨C, l₀, l₁, l₂, l₃⟩ := ((g D).and ((g (B * C₀)).and ((g (2 * S * D * γ)).and (g (2 * S * D + E))))).exists
  refine ⟨ε, ε0, N + n, C, D0.trans l₀, fun {P _ X Y H M h c Z δ} s big am first δ0 reg => ?_⟩
  have := s.lengths
  obtain ⟨O, stands, top⟩ := behind s big am (convex_less am.cv first N) δ0 (reg.mono ray_mono)
  obtain ⟨O', stands', bot⟩ := behind s big am (convex_less am.cv first N) δ0 (isNear_bot δ0.le)
  have more := mul_le_mul_of_nonneg_right l₀ (add_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg : 0 ≤ ∑ j ∈ range (d + 1), Model.dim M (j • h + c)) δ0.le)
  refine ⟨(cond · O O'), Bool.rec ⟨stands'.1, stands'.2.trans more, fun x y _ => stands'.3 x y fun _ _ _ _ _ _ m => (congrArg _ m).trans (map_zero _)⟩
    ⟨stands.1, stands.2.trans more, stands.3⟩, fun Y₁ Y' M₁ M' w h' x ω Λ L f acts am' le bases => ?_⟩
  obtain ⟨s₁, s', w0⟩ := acts.sheaves
  have := s'.lengths; have := s.plain.space; have := s₁.plain.space
  have base := bases.centre am.cv; have ω0 := base.tame.nonneg
  replace full := full acts.sound long s s' am
  obtain ⟨Φ, eq⟩ := transfer full (fun _ _ _ _ _ _ _ _ _ _ _ _ p q u v t => (acts.adds p q u v t).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left C0 B1) (mul_nonneg w0.le (u.left.nonneg am)))) (by omega) s s₁ s' w0 am am'.cv le first
  have suits : Φ.Suits (N₀ + d) x ω Λ := by
    refine ⟨s', am', le, ⟨by positivity, ω0⟩, fun _ m => bases (m.of_le am.nef (by simp)), fun e o p q => ?_⟩
    obtain ⟨γ, tiny⟩ := acts.tiny (convex_less am.cv first N₀) (ball_trans am.cv p q)
    refine ⟨γ + B * C₀ * w, fun 𝔹 _ O S η t => ?_⟩
    have one {U : GradedSubmodules (power M S.κ)} (near : IsNear (GradedSubmodules.mod U) h (ball h c (N₀ + d)) η) :
        dm (L.row (f.rows U) (o + c)) - dm ((Φ.map e U).1 (o + c)) ∈ Set.Icc 0 (B * C₀ * (w * η)) := by
      have p : e + c ∈ ball h c d := ball_congr p
      have k := (full (convex_above am.cv first p.1 N₀) (near.mono fun _ m => ball_trans am.cv p (ball_ray am.cv convex_zero m))).1
      have m : o + c ∈ ball h (e + c) _ := ball_mono (R := K + r + reach d + 1) am.cv (ball_congr q) le_add_self
      rw [eq, ← ex_of_le (k.le m.1)]; exact ⟨ex_nonneg .., k.dense m⟩
    have := abs_le.1 (tiny (S := S) ⟨t.1, t.2, t.3.mono fun _ m => ball_mono am.cv m, t.4.mono fun _ m => ball_mono am.cv m, fun a m => t.5 a (ball_mono am.cv m)⟩)
    rw [abs_le]; constructor <;> linarith only [this, (one t.top).1, (one t.top).2, (one t.bot).1, (one t.bot).2]
  obtain ⟨fills, near⟩ := full (Z := GradedSubmodules.pow Unit Z) (δ := δ) (convex_less am.cv first N₀)
    (isNear_iff.2 fun 𝔸 _ e a m => by simpa [koszulDefect_pow] using isNear_iff.1 reg 𝔸 e a (ray_mono (by omega) m))
  have large : B * C₀ * (w * δ) ≤ C * (w * δ) := by gcongr
  refine ⟨_, fills.mono am.cv large, (near am.cv convex_zero).mono (fun _ m => ball_mono am.cv (ball_ray am.cv convex_zero m)) large, ?_⟩
  have zero := nearby (Z := L.sub f c R (GradedSubmodules.pow Unit ⊥)) big am' base (isNear_bot le_rfl) fun a m => by
    replace m := (ball_mono (R := R) am.cv (ball_ray am'.cv le m)).1
    refine ⟨(Rk.real_eq_zero ((inner_le m).trans ((L.row_congr fun b k => ?_).trans (L.row_bot (convex_of (convex_above am.cv first m 1 ?_)))).le)).le, (Rk.real_eq_zero bot_le).le⟩
    exacts [(congrArg _ Submodule.pi_univ_bot).trans (subspaceCopy_bot f (convex_add (convex_row am.cv first m) k)), by have := NeZero.pos d; omega]
  rw [show hilbert h' c (⊥ : GradedSubmodules (power M' Unit)) = 0 from (hilbert_ends am' (s'.pow Unit).toSheaf base.first).1, sub_zero] at zero
  have main := (bot Φ suits).sub (top Φ suits)
  simp only [eq, zero_add, centred_shift, ← map_sub] at main
  convert ((back big base.mem am' main).plus zero).mono (y := C * (w * δ)) (m' := C * ω) (by grw [← l₂]; linarith only) (by grw [← l₃]; linarith only) using 1
  simp only [map_sub, cond]; abel

end FormsAsCovers.Summit.Products.Rough
