import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.TwistQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.BallEstimates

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

def inner (h c : Deg H) (R : ℕ) (V : Rows κ M) : GradedSubmodules (power M κ) := sSup {W | ∀ ⦃b : Deg H⦄, IsConvex ((R : ℝ) • h + (b - c)).1 → W.1 b ≤ V b}

variable {V : Rows κ M} {W : GradedSubmodules (power M κ)}

theorem le_inner (l : ∀ ⦃b : Deg H⦄, IsConvex ((R : ℝ) • h + (b - c)).1 → W.1 b ≤ V b) : W ≤ inner h c R V := le_sSup l

theorem inner_le (p : IsConvex ((R : ℝ) • h + (b - c)).1) : (inner h c R V).1 b ≤ V b := by
  simp only [inner, CompleteSublattice.coe_sSup', iSup_apply, iSup_le_iff]; exact fun _ k => k p

variable [NeZero d]

theorem inner_copies {V' : Rows (Fin n × κ) M} (k : ∀ b v, v ∈ V' b ↔ ∀ j, (fun i => v (j, i)) ∈ V b) : inner h c R V' = copies n (inner h c R V) :=
  le_antisymm (fun a v m => mem_copies.2 fun j => le_inner (W := GradedSubmodules.map (tuple fun i => entry (j, i)) (inner h c R V'))
    (by rintro b p _ ⟨v, m, rfl⟩; exact (k b v).1 (inner_le p m) j) a ⟨v, m, rfl⟩) (le_inner fun b p v m => (k b v).2 fun j => inner_le p (mem_copies.1 m j))

def pick (φ : κ → Option α) : (α → M.obj a) →ₗ[Y.Cᵐᵒᵖ] κ → M.obj a := .pi fun j => (φ j).elim 0 (.proj (φ := fun _ => M.obj a))

theorem pick_apply (φ : κ → Option α) (v : α → M.obj a) (j) : pick φ v j = (φ j).elim 0 v := by rw [pick, LinearMap.pi_apply]; cases φ j <;> rfl

theorem copied_le_comap_pick [HasLengths M] (f : Copy w M M') (φ : κ → Option α) {U : Submodule Y.Cᵐᵒᵖ (α → M.obj a)} {V} (l : U ≤ .comap (pick φ) V) :
    copied f U ≤ (copied f V).comap (pick φ) := iSup₂_le fun u z => by
  rintro _ ⟨v, rfl⟩
  refine Submodule.mem_iSup_of_mem (fun j => (φ j).elim 0 u) (Submodule.mem_iSup_of_mem ?_ ⟨v, funext fun j => by simp only [pick_apply, LinearMap.pi_apply]; cases φ j <;> simp⟩)
  rw [show LinearMap.pi (fun j => (φ j).elim 0 u) = pick φ ∘ₗ .pi u from LinearMap.ext fun v => funext fun j => by
    rw [LinearMap.comp_apply, pick_apply, LinearMap.pi_apply]; cases φ j <;> rfl, LinearMap.range_comp, ex_map]
  exact ((ex_mono le_rfl l).trans z.le).antisymm (ex_nonneg ..)

theorem le_of_larger {x C : ℝ} (l : ∀ ε > δ, x ≤ C * (w * ε)) : x ≤ C * (w * δ) :=
  ge_of_tendsto (((tendsto_id.const_mul w).const_mul C).mono_left (nhdsWithin_le_nhds (s := .Ioi δ))) (eventually_mem_nhdsWithin.mono l)

namespace Lifting

variable (L : Lifting m M₁ M' h) (f : Copy w M M₁)

theorem mem_copies [HasLengths M] [HasLengths M₁] (Z : GradedSubmodules (power M κ)) (a v) : v ∈ L.row (f.rows (copies n Z)) a ↔ ∀ j, (fun i => v (j, i)) ∈ L.row (f.rows Z) a := by
  have key {α κ} [Fintype α] [Fintype κ] (φ : κ → Option α) {U : GradedSubmodules (power M α)} {Z : GradedSubmodules (power M κ)} (l : ∀ a, ∀ v ∈ U.1 a, pick φ v ∈ Z.1 a) :
      L.row (f.rows U) a ≤ (L.row (f.rows Z) a).comap (pick φ) := iSup_le fun k => by
    rintro _ ⟨v, m, rfl⟩
    exact Submodule.mem_iSup_of_mem k ⟨_, copied_le_comap_pick L.copy φ (copied_le_comap_pick f φ (l _)) m, funext fun j => by
      rw [pick_apply, LinearMap.compLeft_apply, Function.comp_apply, pick_apply]; cases φ j <;> simp⟩
  refine ⟨fun m j => key (fun i => some (j, i)) (fun _ _ m => Rough.mem_copies.1 m j) m, fun m => ?_⟩
  convert Submodule.sum_mem (L.row (f.rows (copies n Z)) a) (t := univ) fun j _ => key (fun p : Fin n × κ => if p.1 = j then some p.2 else none) (Z := copies n Z)
    (fun a v m => Rough.mem_copies.2 fun k => by simp only [pick_apply]; split; exacts [m, zero_mem _]) (m j)
  ext p; rw [Finset.sum_apply, Fintype.sum_eq_single p.1 fun _ n => by simp [pick_apply, n.symm]]; simp [pick_apply]

abbrev sub (c : Deg H) (R : ℕ) (Z : GradedSubmodules (power M κ)) : GradedSubmodules (power M' κ) := inner h c R (L.row (f.rows Z))

def Sound (N R : ℕ) (C : ℝ) : Prop := ∀ ⦃κ : Type⦄ [Fintype κ] ⦃Z : GradedSubmodules (power M κ)⦄ ⦃c : Deg H⦄ ⦃δ⦄, 0 < δ → IsConvex (c - N • h).1 → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ →
  ∃ W : GradedSubmodules (power M' κ), Fills W.1 (L.row (f.rows Z)) h c R (C * (w * δ)) ∧ IsNear (GradedSubmodules.mod W) h (ray h c R) (C * (w * δ))

def Full (N R K : ℕ) (C : ℝ) : Prop := ∀ ⦃κ : Type⦄ [Fintype κ] ⦃Z : GradedSubmodules (power M κ)⦄ ⦃c : Deg H⦄ ⦃δ⦄, IsConvex (c - N • h).1 → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ →
  Fills (L.sub f c R Z).1 (L.row (f.rows Z)) h c K (C * (w * δ)) ∧ ∀ ⦃e : Deg H⦄, IsConvex e.1 → IsConvex (h - e).1 → IsNear (GradedSubmodules.mod (L.sub f c R Z)) e (ball h c K) (C * (w * δ))

def Adds (N : ℕ) (C : ℝ) : Prop := ∀ ⦃α κ : Type⦄ [Fintype α] [Fintype κ] ⦃e a : Deg H⦄ ⦃u : Slide (power M α) (power M κ) e⦄ ⦃U Z V V' δ⦄, IsConvex (a - N • h).1 →
  IsConvex (a + e - N • h).1 → IsPair U Z h (ray h a N) δ → IsPair V V' h (ray h (a + e) N) δ → Step u U Z V V' (ray h a N) δ →
    dm (L.row (f.rows Z) a) - dm (L.row (f.rows U) a) - (dm (L.row (f.rows V') (a + e)) - dm (L.row (f.rows V) (a + e))) ≤ C * (w * δ)

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_full (K : ℕ) : ∃ R ≥ K, ∃ B ≥ (1 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H} {M : Y.Mod H} {M₁ : Y₁.Mod H} {M' : Y'.Mod H} {m h w N C}
    {L : Lifting m M₁ M' h} {f : Copy w M M₁}, L.Sound f N R C → R ≤ N → IsSheaf M → IsSheaf M' → IsAmple (Y.all.rich H) h → L.Full f N R K (B * C) := by
  obtain ⟨n, l, spread⟩ := ((eventually_ge_atTop K).and (eventually_ball d K)).exists
  obtain ⟨B, one, spread⟩ := ((eventually_ge_atTop 1).and spread).exists
  have big : 1 ≤ B * (1 + 2 * 2 ^ (d + 1)) := one_le_mul_of_one_le_of_one_le one (by simp)
  refine ⟨n + (d + 1), by omega, _, big, fun {P _ X Y Y₁ Y' H M M₁ M' m h w N C L f} sound long s s' am κ _ Z c δ first near => ?_⟩
  have := s.lengths; have := s'.lengths
  have key ε (lt : δ < ε) : Fills (L.sub f c (n + (d + 1)) Z).1 (L.row (f.rows Z)) h c K (B * (1 + 2 * 2 ^ (d + 1)) * C * (w * ε)) ∧
      IsNear (GradedSubmodules.mod (L.sub f c (n + (d + 1)) Z)) h (ray h c n) ((1 + 2 * 2 ^ (d + 1)) * (C * (w * ε))) := by
    obtain ⟨W, fills, reg⟩ := sound ((near.nonneg am).trans_lt lt) first (near.mono subset_rfl lt.le)
    have le := le_inner fun _ => fills.le
    refine ⟨Fills.mono (R := n + (d + 1)) ⟨inner_le, fun m => (ex_mono le_rfl (le _)).trans (fills.dense m)⟩ am.cv
      ((le_mul_of_one_le_left (reg.nonneg am) big).trans (mul_assoc ..).ge), reg.close fun a m => ?_⟩
    replace m := ball_ray (h := h) am.cv convex_zero m
    exact ⟨(ex_mono (inner_le m.1) le_rfl).trans (fills.dense m), (Rk.real_eq_zero (le a)).trans_le (reg.nonneg am)⟩
  exact ⟨⟨(key _ (lt_add_one δ)).1.le, fun m => le_of_larger fun ε l => (key ε l).1.dense m⟩, fun e nef le 𝔸 _ eq a m => le_of_larger fun ε l =>
    (spread (s'.pow κ) am (convex_less am.cv first n) (key ε l).2 nef le 𝔸 eq a m).trans_eq (by ring)⟩

theorem ex_sup_le {K V : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [Finite' K V] (A B A' B' : Submodule Kᵐᵒᵖ V) : ex (A ⊔ B) (A' ⊔ B') ≤ ex A A' + ex B B' := by
  grw [sup_eq_iSup A, ex_iSup_le, Fintype.sum_bool]; exact add_le_add (ex_mono le_rfl le_sup_left) (ex_mono le_rfl le_sup_right)

theorem map_rows [∀ a, IsLat Y.C (M.obj a)] [∀ a, IsLat Y₁.C (M₁.obj a)] (u : Slide (power M α) (power M κ) t) (p : IsConvex (a - h).1) (q : IsConvex (a + t - h).1) (Z) :
    L.row (f.rows (twistedMap u Z)) (a + t) = (L.row (f.rows Z) a).map ((L.slide (f.slide u)).app a _) := L.row_map _ p q rfl <| by
  rintro x _ c rfl
  have p : IsConvex x.1 := convex_add (convex_add p c rfl) L.nef; have q : IsConvex (x + t).1 := convex_add (convex_add q c rfl) L.nef
  rw [Copy.rows, twistedMap_apply u Z rfl, subspaceCopy_map f p q, f.slide_app u p q rfl]

set_option maxHeartbeats 3200000 in
variable (d) in
theorem exists_transfer (m N R : ℕ) {C : ℝ} (C0 : 0 ≤ C) : ∃ n ≥ N, ∃ γ ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H} {M : Y.Mod H} {M₁ : Y₁.Mod H}
    {M' : Y'.Mod H} {h h' c : Deg H} {w K N'} {L : Lifting m M₁ M' h} {f : Copy w M M₁}, L.Full f N R K C → L.Adds f N C → reach d + 1 ≤ K → IsSheaf M → IsSheaf M₁ → IsSheaf M' → 0 < w →
    IsAmple (Y.all.rich H) h → IsConvex h'.1 → IsConvex (h - h').1 → IsConvex (c - (N' + n) • h).1 →
    ∃ Φ : Transfer M M' h c h' c n N' (γ * w), ∀ o (ι : Type) [Fintype ι] Z, Φ.map o (ι := ι) Z = L.sub f (o + c) R Z := by
  obtain ⟨n, long, spread, steps⟩ := ((eventually_ge_atTop (reach d + N + R + 1)).and ((eventually_ball d (reach d + N + 1)).and (eventually_step d (reach d + N + 1)))).exists
  obtain ⟨B, B0, spread, steps⟩ := ((eventually_ge_atTop 0).and (spread.and steps)).exists
  refine ⟨n, by omega, m * B + C * B + 2 * C, by positivity, fun {P _ X Y Y₁ Y' H M M₁ M' h h' c w K N' L f} full adds wide s s₁ s' w0 am nef le first => ?_⟩
  have := s.lengths; have := s₁.lengths; have := s'.lengths; have := s.plain.space; have := s₁.plain.space; have := s'.plain.space
  have start {o} (m : Dom (Y.all.rich H) ((N' : ℝ) • h) o) : IsConvex (o + c - n • h).1 := convex_add first m.plus
  replace full {κ} [Fintype κ] {Z : GradedSubmodules (power M κ)} {c δ} (p : IsConvex (c - n • h : Deg H).1) (r : IsNear (GradedSubmodules.mod Z) h (ray h c n) δ) := full (convex_less am.cv p N) (r.mono ray_mono)
  refine ⟨⟨fun o _ _ Z => L.sub f (o + c) R Z, fun _ _ _ _ Z => inner_copies (L.mem_copies f Z), fun {ι _ Z o δ} m r a k => ?_, fun {ι ι' _ _ o e δ u U Z V V'} _ p q x y t => ?_⟩, fun _ _ _ _ => rfl⟩
  · have := r.nonneg am
    exact ((full (start m) r).2 nef le).mono (fun b i => ball_trans (m := 1) am.cv (show Dom (Y.all.rich H) _ _ from k.congr (by module) rfl) (ball_ray nef le i))
      (by rw [← sub_nonneg]; ring_nf; positivity)
  replace p := start p; replace q := start q; have δ0 := x.left.nonneg am
  rw [add_right_comm] at q y ⊢
  generalize o + c = c at p q x y t ⊢
  replace t := steps (s.pow ι) (s.pow ι') am p q x.left y.right t
  have mono {κ} [Fintype κ] {U Z : GradedSubmodules (power M κ)} (l : U ≤ Z) (c) : L.sub f c R U ≤ L.sub f c R Z :=
    le_inner fun _ p => (inner_le p).trans (L.row_mono fun b _ => subspaceCopy_mono f (l b))
  have maps {U V} (l : ∀ a, (U.1 a).map (u.app a (a + e)) ≤ V.1 _) (a) : ((L.sub f c R U).1 a).map ((L.slide (f.slide u)).app a (a + e)) ≤ (L.sub f (c + e) R V).1 _ := by
    refine (twistedMap_apply _ _ rfl).ge.trans (le_inner (fun b k => ?_) _)
    obtain ⟨b, rfl⟩ : ∃ a, a + e = b := ⟨_, sub_add_cancel ..⟩
    have k' : IsConvex ((R : ℝ) • h + (b - c)).1 := convex_of k
    rw [twistedMap_apply _ _ rfl]
    refine (Submodule.map_mono (inner_le k')).trans ((L.map_rows f u (convex_of (convex_above am.cv p k' 1)) (convex_of (convex_above am.cv q k 1)) U).ge.trans
      (L.row_mono fun b _ => subspaceCopy_mono f ?_))
    obtain ⟨b, rfl⟩ : ∃ a, a + e = b := ⟨_, sub_add_cancel ..⟩
    exact (twistedMap_apply _ _ rfl).trans_le (l b)
  refine ⟨L.slide (f.slide u), ⟨mono t.le.1 _, mono t.le.2 _⟩, fun a => ⟨maps (t.maps · |>.1) a, maps (t.maps · |>.2) a⟩, fun a i => ?_, fun a i => ?_⟩
  all_goals
    replace i := ball_ray nef le i
    have j : a + e ∈ ball h (c + e) (reach d) := ball_congr i
    have k : a ∈ ball h c K := ball_mono am.cv i; have l : a + e ∈ ball h (c + e) K := ball_mono am.cv j
  · have cv : IsConvex (a + e - h).1 := convex_of (convex_above am.cv q j.1 1)
    have main := L.ex_row (U := f.rows V') (V := fun b => f.rows V b ⊔ f.rows (twistedMap u Z) b) (δ := w * (B * δ)) cv fun b m => by
      obtain ⟨b, rfl⟩ : ∃ a, a + e = b := ⟨_, sub_add_cancel ..⟩
      have cv : IsConvex (b + e).1 := convex_add cv m.1
      simp only [Copy.rows]; rw [← subspaceCopy_sup f cv, excess_subspaceCopy f cv, twistedMap_apply u Z rfl]
      exact mul_le_mul_of_nonneg_left (t.coker b (ball_trans am.cv i (ball_congr m))) w0.le
    rw [L.row_sup cv, L.map_rows f u (convex_of (convex_above am.cv p i.1 1)) cv] at main
    refine (ex_mono ((full q y.right).1.le l.1) le_rfl).trans ((ex_triangle ..).trans ((add_le_add main ((ex_sup_le ..).trans
      (add_le_add ((full q y.left).1.dense l) ((ex_map_le ..).trans ((full p x.right).1.dense k))))).trans ?_))
    rw [← sub_nonneg]; ring_nf; positivity
  have on {c a} (i : a ∈ ball h c (reach d)) : ray h a N ⊆ ball h c (reach d + N + 1) := fun _ m => ball_trans am.cv i (ball_ray am.cv convex_zero m)
  have pair {κ} [Fintype κ] {U Z : GradedSubmodules (power M κ)} {c a} (p : IsConvex (c - n • h : Deg H).1) (x : IsPair U Z h (ray h c n) δ) (i : a ∈ ball h c (reach d)) : IsPair U Z h (ray h a N) (B * δ) :=
    ⟨x.le, (spread (s.pow κ) am p x.left am.cv convex_zero).mono (on i), (spread (s.pow κ) am p x.right am.cv convex_zero).mono (on i)⟩
  have main := adds (convex_above am.cv p i.1 N) (convex_above am.cv q j.1 N) (pair p x i) (pair q y j) (t.mono (on i))
  have : 0 ≤ m * B * w * δ := by positivity
  linarith only [this, main, ex_of_le (mono t.le.1 c a), ex_of_le (mono t.le.2 (c + e) (a + e)), dim_submodule_mono ((full p x.right).1.le k.1), dim_submodule_mono ((full q y.left).1.le l.1),
    (ex_of_le ((full p x.left).1.le k.1)).ge.trans ((full p x.left).1.dense k), (ex_of_le ((full q y.right).1.le l.1)).ge.trans ((full q y.right).1.dense l)]

end Lifting

end FormsAsCovers.Summit.Products.Rough
