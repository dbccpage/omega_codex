import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.ResolutionLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.FunctionalPreservation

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
open First (Raise lifted)

variable [NeZero d] {ν : PolyFun (Deg H) →ₗ[ℝ] ℝ} {N C : ℕ} {Γ : ℝ}

def lifting (L : Raise m C M M' s ν) (nef : IsConvex s.1) (wide : IsConvex (h - m • s).1) : Lifting m M M' h where
  nef := convex_add wide (convex_nsmul nef m)
  copy := L.copy
  node k a := a + (k.1 + 1) • s
  node_add _ _ _ := add_right_comm ..
  between k _ := ⟨convex_of (convex_nsmul nef (k + 1)), convex_of (convex_wide (n := k + 1) nef wide)⟩
  hom := L.hom
  cover := L.cover
  natural u p q := L.natural u (convex_add p wide) (convex_add q wide)
  onto {a} p v := by
    replace p : IsConvex (a - m • s).1 := convex_add p wide
    have cv : IsConvex a.1 := convex_add p (convex_nsmul nef m)
    obtain ⟨x, e⟩ : (L.hom (.central M 0 1)).app a a v ∈ (∑ k, L.cover k a ∘ₗ .proj (φ := fun k : Fin m => M'.obj (a + (k.1 + 1) • s)) k).range :=
      (L.onto p).ge.trans (iSup_le fun k => by rintro _ ⟨x, rfl⟩; exact ⟨Pi.single k x, by rw [LinearMap.sum_apply, Fintype.sum_eq_single k fun _ n => by simp [n]]; simp⟩) ⟨v, rfl⟩
    refine ⟨x, fun t b u q eq => (congrArg _ ((LinearMap.sum_apply ..).symm.trans e)).trans ?_⟩
    have := L.hom_comp (α := Unit) (b := fun _ => a) (fun _ => .central M 0 1) (fun _ => u) u cv q eq (fun _ => ⟨cv, add_zero a, eq⟩) (by simp)
    rw [Fintype.sum_unique] at this; exact LinearMap.congr_fun this v

set_option maxHeartbeats 1600000 in
variable (d C) in
theorem exists_rank_hom : ∃ q : ℕ, ∃ Γ ≥ (0 : ℝ), ∀ {P α κ : Type} [Divisors P] [Fintype α] [Fintype κ] {X : Summit.Model P d} {Y Y' : X.Over} {H} {M : Y.Mod H} {M' : Y'.Mod H} {m ν δ}
    {s t b : Deg H} (L : Raise m C M M' s ν) (𝔸) [Same (Y.all.axes H) 𝔸] (u : κ → α → Shifted M t), IsSheaf M → IsAmple (Y.all.rich H) 𝔸.h → IsConvex s.1 → IsConvex (𝔸.h - C • s).1 →
    IsConvex (b - t).1 → IsConvex b.1 → (∀ a : Deg H, IsConvex a.1 → IsConvex (q • 𝔸.h - a).1 → submoduleKoszulLength 𝔸.cen 𝔸.h (slides u).range (a + b) ≤ δ) →
    |dm ((slides fun j i => L.hom (u j i)).range.1 b) - expectedLiftLength ν 𝔸.h (slides u).range b| ≤ Γ * δ := by
  obtain ⟨q, Γ, Γ0, rank⟩ := exists_rank d C
  refine ⟨q, Γ, Γ0, fun {P α κ _ _ _ X Y Y' H M M' m ν δ s t b} L 𝔸 _ u sheaf am nef wide p cv reg => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, b - a = t := ⟨_, sub_sub_cancel ..⟩
  rw [sub_sub_cancel] at p
  let A := (sheaf.pow α).toSheaf.twist a p; let E := (sheaf.pow κ).toSheaf.twist b cv
  rw [Slide.range_apply _ (add_sub_cancel a b), expectedLiftLength, shift_hilbert am (sheaf.pow κ) cv]
  refine (congrArg (|· - _|) (L.rank (a := fun _ => a) (b := fun _ => b) u A.cx.2 E.cx.2 (fun _ => p) fun _ => cv)).trans_le ?_
  exact rank 𝔸 am A E (Near.Second.matrix (a := fun _ => a) (b := fun _ => b) u) (Z := twist (slides u).range b) L.isHeart nef wide
    (GradedSubmodules.ext fun x => (Submodule.map_top _).trans ((slides u).range_apply (a := x + a) (b := x + b) (by module)).symm) fun x y z => submoduleKoszulLength_twist.trans_le (reg x y z)

namespace Lifting

variable (L : Lifting m M M' h) (ι) [DecidableEq ι]

def pow : Lifting m (power M ι) (power M' ι) h where
  __ := L
  copy := L.copy.pow ι
  hom u := letI v := L.slide ⟨u.app, u.comm⟩; ⟨v.app, v.comm⟩
  cover k a := (L.cover k a).compLeft ι
  natural {k _ _ _} u p q e := by rw [pow_lim]; exact (LinearMap.ext (L.slide_cover ⟨u.app, u.comm⟩ p q e k)).symm
  onto p v := by
    choose x k using fun i => L.onto p (v i)
    refine ⟨fun k i => x i k, fun t b u q e => funext fun j => (L.slide_apply ⟨u.app, u.comm⟩ _ j).trans (.trans (sum_congr rfl fun i _ => ?_) (L.slide_apply ⟨u.app, u.comm⟩ v j).symm)⟩
    rw [← k i _ q e, Finset.sum_apply]; rfl

variable {ι}

theorem row_pow [∀ a, IsLat Y.C (M.obj a)] (V : Rows κ (power M ι)) (p : IsConvex (a - h).1) :
    ((L.pow ι).row V a).map ((uncurry M' κ ι).app a).hom = L.row (fun b => (V b).map ((uncurry M κ ι).app b).hom) a :=
  (Submodule.map_iSup ..).trans (iSup_congr fun k => by rw [← subspaceCopy_pow_map_uncurry L.copy (L.convex_node p k), ← Submodule.map_comp, ← Submodule.map_comp]; rfl)

set_option maxHeartbeats 800000 in
variable {L} (ι) in
theorem Ranked.pow (k : L.Ranked ν N Γ) (s : IsSheaf M) (am : IsAmple (Y.all.rich H) h) : (L.pow ι).Ranked ν N Γ := fun α κ _ _ t a u δ p q near => by
  have := s.lengths; have := s.plain.space
  let i (κ) : power (power M ι) κ ≅ power M (κ × ι) := ⟨uncurry M κ ι, tuple fun k => tuple fun i => entry (k, i), rfl, rfl⟩
  obtain ⟨v, e⟩ : ∃ v : Slide (power M (α × ι)) (power M (κ × ι)) t, v.range = GradedSubmodules.map (uncurry M κ ι) u.range :=
    ⟨Rough.between (i α).inv u (i κ).hom, GradedSubmodules.ext fun _ => (LinearMap.range_comp ..).trans
      (congrArg _ (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun v => ⟨fun q => v q.1 q.2, rfl⟩)))⟩
  have main := k (u := v) p q (e ▸ isNear_uncurry.2 near)
  rw [e, expectedLiftLength, hilbert_iso ((s.pow ι).pow κ) (s.pow _) am (convex_add q am.cv) (i κ) (Z := u.range)
    (V := GradedSubmodules.map (uncurry M κ ι) u.range) (fun _ _ m => ⟨_, m, rfl⟩) (by rintro _ _ ⟨_, m, rfl⟩; exact m)] at main
  rw [← length_map_of_injective (uncurry_injective a), L.row_pow _ q]; exact main

end Lifting

variable (d C) in
theorem eventually_ranked : ∀ᶠ N : ℕ in atTop, ∀ᶠ Γ : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y Y' : X.Over} {H} {M : Y.Mod H} {M' : Y'.Mod H} {m ν} {s h : Deg H}
    (L : Raise m C M M' s ν) (nef wide), IsSheaf M → IsAmple (Y.all.rich H) h → IsConvex (h - C • s).1 → (lifting (h := h) L nef wide).Ranked ν N Γ := by
  obtain ⟨n, B, -, rank⟩ := exists_rank_hom d C
  filter_upwards [eventually_ge_atTop n] with N l
  filter_upwards [eventually_ge_atTop B] with Γ large P _ X Y Y' H M M' m ν s h L nef wide sheaf am wider α κ _ _ t a u δ p q near
  have := sheaf.lengths; have := sheaf.plain.space
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = h := ⟨am.axes, inferInstance, rfl⟩
  have main := rank (b := a) (δ := δ) L 𝔸 (cells u) sheaf am nef wider (convex_add p am.cv) (convex_add q am.cv)
  rw [show (slides (cells u)).range = u.range from GradedSubmodules.ext fun _ => congrArg LinearMap.range (mat_entries (u.app ..))] at main
  rw [Lifting.row_range _ u p q]
  exact (main fun x y z => isNear_iff.1 near 𝔸 rfl _ (ball_mono am.cv (ball_above (R := n) am.cv (convex_of y) (convex_of z)))).trans
    (mul_le_mul_of_nonneg_right large ((submoduleKoszulLength_nonneg 𝔸.mem ..).trans (isNear_iff.1 near 𝔸 rfl _ (mem_ball am.cv))))

set_option maxHeartbeats 1600000 in
theorem _root_.FormsAsCovers.Summit.Products.First.Raise.length_range_lift_hom (L : Raise m C M₁ M' s ν) (sheaf : IsSheaf M₁) (nef : IsConvex s.1) (π : Shifted M₁ 0) (E : Y.Sheaf H)
    (rows : ∀ b : Deg H, IsConvex b.1 → π.app b b ∘ₗ π.app b b = π.app b b ∧ dm (π.app b b).range = w * Model.dim E.M b) (p : IsConvex a.1) :
    dm ((L.hom π).app a a).range = w * lifted ν E.cx a := by
  have := sheaf.lengths
  obtain ⟨𝔸, _, am, wide⟩ : ∃ 𝔸, Same (Y₁.all.axes H) 𝔸 ∧ IsAmple (Y₁.all.rich H) 𝔸.h ∧ IsConvex (𝔸.h - C • s).1 :=
    have am := (IsAmple.polar (A := Y₁.all.rich H)).add (show C • s ∈ _ from convex_nsmul nef C)
    ⟨am.axes, inferInstance, am, by rw [IsAmple.axes_h, add_sub_cancel_right]; exact H.2⟩
  have size {Y : X.Over} {M : Y.Mod H} (π : Shifted M 0) (b) : dm ((slides fun _ _ : Unit => π).range.1 b) = dm (π.app b b).range := by
    rw [Slide.range_apply _ (add_zero b), ← length_map_of_injective (f := once M b) fun _ _ e => congrFun e (), ← LinearMap.range_comp]
    exact congrArg dm ((range_mat fun _ _ : Unit => π.app b b).trans iSup_const)
  have reg {x : Deg H} (q : IsConvex x.1) : submoduleKoszulLength 𝔸.cen 𝔸.h (slides fun _ _ : Unit => π).range (x + a) ≤ 0 :=
    have q := convex_add q p rfl
    koszulDefect_summand_of_regular 𝔸 _ ((sheaf.pow Unit).submoduleKoszulLength_top_eq_zero 𝔸 am.cv q) fun n => (mat_comp (fun _ _ : Unit => π.app _ _) fun _ _ : Unit => π.app _ _).trans
      (congrArg (mat (α := Unit) (γ := Unit)) (funext₂ fun _ _ => (Fintype.sum_unique _).trans (rows _ (convex_add q (convex_nsmul am.cv n) rfl)).1))
  obtain ⟨_, _, -, rank⟩ := exists_rank_hom d C
  obtain ⟨_, _, -, near⟩ := exists_near_span d
  replace rank := rank L 𝔸 (fun _ _ : Unit => π) sheaf am nef wide (convex_of p) p fun _ q _ => reg q
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero, size, expectedLiftLength, shift_hilbert am (sheaf.pow Unit) p] at rank
  rw [rank, lifted_eq, ← smul_eq_mul, ← map_smul]
  refine congrArg _ ((IsPoly.chi _).ext_at (((IsPoly.chi _).shift _).smul _) (am.smul (inv_pos.2 two_pos)) ((2 : ℝ)⁻¹ • 𝔸.h) fun x dom => ?_)
  have q : IsConvex x.1 := convex_of dom.plus
  have := (near 𝔸 am ((sheaf.pow Unit).toSheaf.twist a p) (Z := twist (slides fun _ _ : Unit => π).range a) (fun _ q _ => submoduleKoszulLength_twist.trans_le (reg q)) x q (convex_of dom.minus)).chi
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero, dim_map_eq_of_kerLen_eq_zero (lens_unit _ q).1] at this
  exact this.trans ((size π (x + a)).trans ((rows _ (convex_add q p rfl)).2.trans (congrArg _ (E.hilbert_eq (convex_add q p rfl)).symm)))

end FormsAsCovers.Summit.Products.Rough
