import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.LiftRanks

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

variable [NeZero d] (N : ℕ → ℕ) (C : ℕ → ℝ) (q : ℕ) (Γ A : ℝ)

def Lifting.Weighs (L : Lifting m M₁ M' h) (f : Copy w M M₁) (ν : PolyFun (Deg H) →ₗ[ℝ] ℝ) (N : ℕ) (C : ℝ) : Prop := ∀ ⦃κ : Type⦄ [Fintype κ] ⦃Z : GradedSubmodules (power M κ)⦄ ⦃a : Deg H⦄ ⦃δ⦄,
  IsConvex (a - N • h).1 → IsNear (GradedSubmodules.mod Z) h (ray h a N) δ → |dm (L.row (f.rows Z) a) - w * expectedLiftLength ν h Z a| ≤ C * (w * δ)

structure Lifting.IsTrue (L : Lifting m M₁ M' h) (f : Copy w M M₁) (ν : PolyFun (Deg H) →ₗ[ℝ] ℝ) : Prop where
  big : X.IsBig H
  deep : f.Deep N C (d + 2 + (d + 2) + 1)
  trim : IsTrim M ∧ IsTrim M₁
  sheaf : IsSheaf M'
  ample : IsAmple (Y.all.rich H) h
  testsBoundedBy₂ : TestsBoundedBy X ν h A
  ranked : L.Ranked ν q Γ
  laws : Lawful M h ν q Γ ∧ Lawful M₁ h ν q Γ
  nonneg : 0 ≤ Γ

variable (d m R)

set_option maxHeartbeats 3200000 in
theorem eventually_weighs : ∀ᶠ n : ℕ in atTop, ∀ᶠ B : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H} {M : Y.Mod H} {M₁ : Y₁.Mod H} {M' : Y'.Mod H}
    {h w ν} {L : Lifting m M₁ M' h} {f : Copy w M M₁}, L.IsTrue N C q Γ A f ν → L.Sound f n R B ∧ L.Weighs f ν n B := by
  obtain ⟨k, D, -, kept⟩ := exists_kept d N C
  obtain ⟨R', wide⟩ : ∃ R', R + (d + 2) * (d + 1) + (q + (d + 1)) + (d + 2) * (d + 1) + k ≤ R' := ⟨_, le_rfl⟩
  obtain ⟨n₀, E, E0, resolves⟩ := exists_resolves (d := d) N C (d + 2 + (d + 2)) R'
  filter_upwards [eventually_ge_atTop (n₀ + R')] with n long
  have g := eventually_ge_atTop (α := ℝ)
  filter_upwards [g (m * E), g (5 * Γ * (1 + 2 * 2 ^ (d + 1)) * ((d + 2) * 2 ^ (d + 1)) ^ 2 * E), g (m * E + Γ * ((d + 2) * 2 ^ (d + 1)) * E + A * D * (E + 1))]
    with B l₁ l₂ l₃ P _ X Y Y₁ Y' H M M₁ M' h w ν L f ⟨big, deep, trim, s', am, test, ranked, laws, Γ0⟩
  obtain ⟨s, s₁, w0⟩ := deep.sheaves
  have := s.lengths; have := s'.lengths; have := s.plain.space; have := s₁.plain.space; have := s'.plain.space
  refine ⟨fun κ _ Z c δ δ0 first near => ?_, fun κ _ Z c δ first near => le_of_larger fun ε lt => ?_⟩
  · obtain ⟨α, _, t, u, cv, start, fills, r⟩ := resolves deep am δ0 (convex_less am.cv first n₀) (near.mono ray_mono)
    replace fills := (L.fills (fills.mono (n := R + 1) am.cv le_rfl) (convex_less am.cv first _)).mono (n := R) (ε := B * (w * δ)) am.cv (by grw [← l₁, mul_assoc])
    have eq {b : Deg H} (p : IsConvex ((R : ℝ) • h + (b - c)).1) :=
      L.row_range (b := b) u (convex_add (convex_less am.cv start (R + 1)) p) (convex_of (convex_above am.cv first p 1))
    exact ⟨(L.slide u).range, ⟨fun p => (eq p).ge.trans (fills.le p), fun p => by rw [← eq p.1]; exact fills.dense p⟩,
      ((r.lift (K := R + (d + 2) * (d + 1)) ranked laws.2 s₁ Γ0 am cv (by positivity) (by omega)).isNear s' am.cv R).mono
        (fun _ m => ball_congr (ball_ray am.cv convex_zero m)) (by grw [← l₂]; linarith only)⟩
  have ε0 := (near.nonneg am).trans_lt lt
  obtain ⟨α, _, t, u, cv, start, fills, r⟩ := resolves deep am ε0 (convex_less am.cv first n₀) (near.mono ray_mono lt.le)
  have dense := L.fills (fills.mono (n := 0 + 1) am.cv le_rfl) (convex_less am.cv first _)
  have reg := r.isNear s₁ am.cv q
  rw [sub_add_cancel] at reg
  have next : IsConvex (c + h - (k + 1) • h).1 := convex_of (convex_less am.cv first k)
  obtain ⟨x, b, b'⟩ := (((trim.1.pow κ).bases am.cv next).and ((trim.2.pow κ).bases am.cv next)).exists
  obtain ⟨ω, b, b'⟩ := (b.and ((tendsto_id.const_mul_atTop w0).eventually b')).exists
  have := Classical.decEq κ
  have same := kept (Z := Z) (Z' := u.range) (δ := (E + 1) * ε) (.deep (deep.pow κ)) big (s.pow κ) (s₁.pow κ) am (convex_less am.cv next k) b b'
    (near.mono ray_next (lt.le.trans (le_mul_of_one_le_left ε0.le (by simpa)))) (fun a m v l z => by
      replace m : a ∈ ball h c R' := ball_ray am.cv convex_zero (ray_next (by omega) m)
      have p := convex_row am.cv first m.1
      rw [pow_lim, ← subspaceCopy_range f p p v, ← (subspaceCopy_mono f l).antisymm (subspaceCopy_le_of_excess_eq_zero f z)]
      exact ⟨(Rk.real_eq_zero (fills.le m.1)).trans_le (by positivity), (fills.dense m).trans (by linarith only [mul_pos w0 ε0])⟩) (test x)
  simp only [map_sub, map_smul, extend_hilbert_eq_expectedLiftLength, smul_eq_mul] at same
  have mem : c ∈ ball h c 0 := mem_ball am.cv
  have rank := ranked (u := u) (convex_of (convex_less am.cv start 1)) (convex_of (convex_less am.cv first 1)) reg
  grw [← l₃]; rw [abs_le] at same rank ⊢
  constructor <;> linarith only [same, rank, dense.dense mem, ex_of_le (dense.le mem.1), dim_submodule_mono (dense.le mem.1)]

set_option maxHeartbeats 1600000 in
theorem eventually_lifts (J : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ᶠ B : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H} {M : Y.Mod H} {M₁ : Y₁.Mod H}
    {M' : Y'.Mod H} {h s : Deg H} {w ν} {L : Lifting m M₁ M' h} {f : Copy w M M₁} {ρ : Hall.Angles.RankFn (Y.Cx H)}, L.IsTrue N C q Γ A f ν → Near.Second.IsHeart J s ν ρ →
    IsConvex s.1 → IsConvex (h - (J + d + 1) • s).1 → L.Acts f n R B (w • extend ν) := by
  obtain ⟨k, weighs⟩ := (eventually_weighs d m R N C q Γ A).exists
  obtain ⟨D, weighs⟩ := weighs.exists
  obtain ⟨r, T, tight⟩ := exists_tight d J
  filter_upwards [eventually_ge_atTop (d + 1 + k + q + r), eventually_weighs d m R N C q Γ A] with n long sound
  filter_upwards [eventually_ge_atTop (4 * D + Γ), sound] with B large sound P _ X Y Y₁ Y' H M M₁ M' h s w ν L f ρ t heart nef wide
  obtain ⟨sheaf, s₁, w0⟩ := t.deep.sheaves
  have am := t.ample; have := sheaf.lengths
  replace weighs {κ} [Fintype κ] {Z : GradedSubmodules (power M κ)} {a δ} (p) (r : IsNear (GradedSubmodules.mod Z) h (ray h a k) δ) := abs_le.1 ((weighs t).2 p r)
  refine ⟨⟨s₁, t.sheaf, w0⟩, (sound t).1, fun α κ _ _ e a u U Z V V' δ p p' x y step => ?_, fun c o first m => ⟨2 * D * w + w * T, fun 𝔹 _ O S η small => ?_⟩⟩
  · have := x.left.nonneg am
    have main := abs_le.1 (t.laws.1.step (convex_add p (convex_nsmul am.cv n)) (convex_add p' (convex_nsmul am.cv n)) ⟨x.1, x.2.mono ray_mono, x.3.mono ray_mono⟩
      ⟨y.1, y.2.mono ray_mono, y.3.mono ray_mono⟩ (step.mono ray_mono))
    replace p := convex_less am.cv p k; replace p' := convex_less am.cv p' k
    grw [← large]
    linarith only [mul_le_mul_of_nonneg_left main.1 w0.le, weighs p (x.2.mono ray_mono), weighs p (x.3.mono ray_mono), weighs p' (y.2.mono ray_mono), weighs p' (y.3.mono ray_mono)]
  have mem : o + c ∈ ball h c (d + 1) := ball_congr m
  have on : ray h (o + c) k ⊆ ball h c n := fun _ i => ball_trans am.cv mem (ball_ray am.cv convex_zero i)
  have p := convex_above am.cv first mem.1 k
  have main := abs_le.1 (tight small sheaf am heart nef wide (convex_row am.cv first mem.1) m (by omega))
  rw [abs_le, LinearMap.smul_apply, smul_eq_mul]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left main.1 w0.le, mul_le_mul_of_nonneg_left main.2 w0.le, weighs p (small.top.mono on), weighs p (small.bot.mono on)]

variable {d}

theorem subspaceCopy_pow_map_once [DecidableEq κ] [∀ a, IsLat Y.C (M.obj a)] (f : Copy w M M') (p : IsConvex a.1) (V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)) :
    copied (f.pow κ) (Submodule.map (once (power M κ) a) V) = (copied f V).map (once (power M' κ) a) := by
  obtain ⟨u, l, z, e⟩ := exists_le_range_excess_eq_zero f p V
  rw [e, subspaceCopy_map_once_eq_range_lim (f.pow κ) p l z, pow_lim]

end FormsAsCovers.Summit.Products.Rough
