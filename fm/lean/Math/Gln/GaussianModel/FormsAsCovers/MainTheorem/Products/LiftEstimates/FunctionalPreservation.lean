import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.LiftTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.ResolutionFromCovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.LagrangeEstimates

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

variable [NeZero d] {N : ℕ → ℕ} {C : ℕ → ℝ} (f : Copy w M M')

theorem isNear_twisted [HasLengths M] {Z : GradedSubmodules (power M κ)} :
    IsNear (GradedSubmodules.mod (M := power (M.twist t) κ) (twist Z t)) h (ray h c n) δ ↔ IsNear (GradedSubmodules.mod Z) h (ray h (c + t) n) δ := by
  rw [isNear_iff, isNear_iff]
  refine ⟨?_, fun k 𝔸 _ e a m => (submoduleKoszulLength_twist (Z := Z)).trans_le (k 𝔸 e _ (ray_add m t))⟩
  rintro k 𝔸 _ e _ ⟨j, l, rfl⟩
  rw [add_right_comm]; exact (submoduleKoszulLength_twist (Z := Z)).ge.trans (k 𝔸 e _ ⟨j, l, rfl⟩)

variable (N C) in
inductive Copy.Fine : ∀ {w : ℝ} {Y' : X.Over} {M : Y.Mod H} {M' : Y'.Mod H}, Copy w M M' → Prop
  | itself {M : Y.Mod H} : IsSheaf M → Fine (.itself M)
  | deep {w : ℝ} {Y' : X.Over} {M : Y.Mod H} {M' : Y'.Mod H} {f : Copy w M M'} : f.Deep N C (d + 2 + (d + 2) + 1) → Fine f
  | twist {w : ℝ} {Y' : X.Over} {M : Y.Mod H} {M' : Y'.Mod H} {f : Copy w M M'} {g : Deg H} (c : IsConvex g.1) : Fine f → Fine (f.twist c)

theorem Copy.Fine.pos {f : Copy w M M'} (k : f.Fine N C) : 0 < w := by
  induction k with
  | itself => exact one_pos
  | deep k => exact k.sheaves.2.2
  | twist _ _ ih => exact ih

set_option maxHeartbeats 800000 in
variable (d N C R) in
theorem eventually_fine : ∀ᶠ L : ℕ in atTop, ∀ᶠ Γ : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y Y' : X.Over} {H} {M : Y.Mod H} {M' : Y'.Mod H} {w} {f : Copy w M M'},
    f.Fine N C → (HasLengths M ∧ HasLengths M') ∧ ∀ ⦃κ : Type⦄ [Fintype κ] ⦃Z : GradedSubmodules (power M κ)⦄ ⦃h c : Deg H⦄ ⦃δ⦄, IsAmple (Y.all.rich H) h → 0 < δ → IsConvex (c - L • h).1 →
      IsNear (GradedSubmodules.mod Z) h (ray h c L) δ → ∃ W : GradedSubmodules (power M' κ), Fills W.1 (f.rows Z) h c R (Γ * (w * δ)) ∧ IsNear (GradedSubmodules.mod W) h (ray h c R) (Γ * (w * δ)) := by
  obtain ⟨n, B, B0, resolves⟩ := exists_resolves (d := d) N C (d + 2) (R + (d + 2) * (d + 1))
  filter_upwards [eventually_ge_atTop (n + R)] with L l
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop B, eventually_ge_atTop ((d + 2) * 2 ^ (d + 1) * B)] with Γ one x y P _ X Y Y' H M M' w f k
  induction k with
  | @itself M s =>
    have := s.plain.space
    refine ⟨⟨s.lengths, s.lengths⟩, fun κ _ Z h c δ am δ0 first near => ?_⟩
    have more : δ ≤ Γ * (1 * δ) := by grw [← one]; simp
    have key {b : Deg H} (p : IsConvex ((R : ℝ) • h + (b - c)).1) : Z.1 b ≤ copied (.itself M) (Z.1 b) ∧ ex (copied (.itself M) (Z.1 b)) (Z.1 b) = 0 := by
      obtain ⟨u, x, y, e⟩ := exists_le_range_excess_eq_zero (.itself M) (convex_row am.cv first p) (Z.1 b)
      rw [e, show limAll (.itself M) u = u from mat_entries u]; exact ⟨x, y⟩
    exact ⟨Z, ⟨(key · |>.1), fun m => (key m.1).2.trans_le (δ0.le.trans more)⟩, near.mono ray_mono more⟩
  | deep k =>
    obtain ⟨s, s', w0⟩ := k.sheaves
    refine ⟨⟨s.lengths, s'.lengths⟩, fun κ _ Z h c δ am δ0 first near => ?_⟩
    obtain ⟨α, _, t, u, -, -, fills, r⟩ := resolves k.mono am δ0 (convex_less am.cv first n) (near.mono ray_mono)
    exact ⟨u.range, fills.mono am.cv (by gcongr), (r.isNear s' am.cv R).mono (fun _ m => ball_congr (ball_ray am.cv convex_zero m)) (by rw [← mul_assoc]; gcongr)⟩
  | @twist w Y' M M' f g p _ ih =>
    obtain ⟨⟨_, _⟩, ih⟩ := ih
    refine ⟨⟨inferInstance, inferInstance⟩, fun κ _ Z h c δ am δ0 first near => ?_⟩
    obtain ⟨Z, rfl⟩ := twist_surjective (M := power M κ) Z
    obtain ⟨W, fills, reg⟩ := ih (c := c + g) am δ0 (convex_add first p) (isNear_twisted.1 near)
    use twist (M := power M' κ) W g
    exact ⟨⟨fun {b} m => fills.le (b := b + g) (convex_of m), fun {b} m => fills.dense (b := b + g) (ball_congr m)⟩, isNear_twisted.2 reg⟩

set_option maxHeartbeats 800000 in
variable (d N C R) in
theorem eventually_acts : ∀ᶠ L : ℕ in atTop, ∀ᶠ Γ : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y Y' : X.Over} {H} {M : Y.Mod H} {M' : Y'.Mod H} {w h} {f : Copy w M M'}
    (am : IsAmple (Y.all.rich H) h), f.Fine N C → IsSheaf M → IsSheaf M' → (Lifting.itself M' am.cv).Acts f L R Γ (w • .proj (φ := fun _ => ℝ) 0) := by
  filter_upwards [eventually_ge_atTop (R + (d + 1)), eventually_fine d R N C] with L l fine
  filter_upwards [eventually_ge_atTop 1, fine] with Γ one fine P _ X Y Y' H M M' w h f am k s s'
  have := s.lengths; have := s.plain.space; have := s'.plain.space; have w0 := k.pos
  have row {κ} [Fintype κ] (Z : GradedSubmodules (power M κ)) {a : Deg H} (p : IsConvex a.1) : (Lifting.itself M' am.cv).row (f.rows Z) a = copied f (Z.1 a) :=
    (Lifting.row_itself ..).trans (subspaceCopy_subspaceCopy f p _ f (fun _ => rfl) _)
  refine ⟨⟨s', s', w0⟩, fun κ _ Z c δ δ0 first near => ?_,
    fun α κ _ _ e a u U Z V V' δ p q x y t => ?_, fun c o first m => ⟨3 * w, fun 𝔹 _ O S η t => ?_⟩⟩
  · obtain ⟨W, k, r⟩ := (fine k).2 am δ0 first near
    exact ⟨W, ⟨fun m => by rw [row Z (convex_row am.cv first m)]; exact k.le m, fun m => by rw [row Z (convex_row am.cv first m.1)]; exact k.dense m⟩, r⟩
  · replace p : IsConvex a.1 := convex_add p (convex_nsmul am.cv L); replace q : IsConvex (a + e).1 := convex_add q (convex_nsmul am.cv L)
    have := x.left.nonneg am
    rw [row Z p, row U p, row V q, row V' q, length_subspaceCopy f p, length_subspaceCopy f p, length_subspaceCopy f q, length_subspaceCopy f q]
    grw [← one, ← t.size a mem_ray, ex_of_le (x.le a), ex_of_le (y.le _)]; linarith only
  have p := convex_row am.cv first (ball_congr (b := o + c) (s := c) m).1
  have := S.fin
  rw [row _ p, row _ p, length_subspaceCopy f p, length_subspaceCopy f p, untwist_apply, untwist_apply, ← mul_sub, show (w • LinearMap.proj 0 : Test H) (shift o O.obj.chi) = w * O.obj.chi o by simp,
    ← mul_sub, abs_mul, abs_of_pos w0, mul_comm 3, mul_assoc]
  refine mul_le_mul_of_nonneg_left (?_ : |dm (S.top.1 o) - dm (S.bot.1 o) - O.obj.chi o| ≤ _) w0.le
  rw [← ex_of_le (S.bot_le o), abs_le]
  constructor <;> linarith only [t.rows o (ball_mono am.cv m), S.ex_le o, S.le_ex o, t.pos, length_top_rowModule (Language.Thick.coh 0 O) o, abs_le.1 (Transport.Frame.abs_chi_le O o)]

variable (M a) in
abbrev once : M.obj a →ₗ[Y.Cᵐᵒᵖ] Unit → M.obj a := .pi fun _ => .id

theorem ex_once (U V) : ex (Submodule.map (once M a) U) (Submodule.map (once M a) V) = ex U V := ex_injective (fun _ _ e => congrFun e ()) ..

theorem pow_once (Z : GradedSubmodules M) (a) : (GradedSubmodules.pow Unit Z).1 a = (Z.1 a).map (once M a) := Submodule.ext fun v => ⟨fun m => ⟨v (), m () trivial, rfl⟩, fun ⟨_, m, e⟩ _ _ => e ▸ m⟩

theorem subspaceCopy_map_once_eq_range_lim [∀ a, IsLat Y.C (M.obj a)] (p : IsConvex a.1) {V} {u : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj a} (l : V ≤ u.range) (z : ex u.range V = 0) :
    copied f (V.map (once M a)) = (f.lim a a u).range.map (once M' a) := by
  have k {Y : X.Over} {M : Y.Mod H} (u : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj a) : u.range.map (once M a) = (mat fun _ _ : Unit => u).range := by
    rw [range_mat, iSup_const, ← LinearMap.range_comp]; rfl
  rw [(subspaceCopy_mono f (Submodule.map_mono l)).antisymm (subspaceCopy_le_of_excess_eq_zero f ((ex_once ..).trans z)), k, k, subspaceCopy_range f p p, limAll_mat]

def Copy.Close (V : Submodule Y.Cᵐᵒᵖ (M.obj a)) (V' : Submodule Y'.Cᵐᵒᵖ (M'.obj a)) (δ : ℝ) : Prop :=
  ∀ u : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj a, V ≤ u.range → ex u.range V = 0 → ex V' (f.lim a a u).range ≤ δ ∧ ex (f.lim a a u).range V' ≤ δ

theorem Copy.Tracks.close {Z Z' Γ} (k : f.Tracks Z Z' Γ δ) (s : IsSheaf M) (s' : IsSheaf M') (w0 : 0 < w) (p : IsConvex a.1) (m : a ∈ Γ) : f.Close (Z.1 a) (Z'.1 a) δ := fun u l z => by
  have := s.plain.space; have := s'.plain.space
  refine ⟨(ex_mono le_rfl (iSup₂_le fun v i => ?_)).trans (k a m).1, (ex_triangle ..).trans ((add_le_add (le_of_larger (C := 1) (w := w) (δ := 0) fun ε pos => ?_) (k a m).2).trans (by simp))⟩
  · obtain ⟨t, rfl⟩ := First.exists_through (Rk.real_eq_zero (i.trans l))
    rw [f.comp p p]; exact LinearMap.range_comp_le_range ..
  obtain ⟨V, le, fg, small⟩ := Rk.exists_fg_near (Rk_finite (Z.1 a) ⊥) (ENNReal.ofReal_pos.2 pos).ne'
  obtain ⟨v, x, y⟩ := First.exists_hull V
  refine (ex_mono le_rfl (le_iSup₂_of_le v ((saturated_iff_fg.2 fg (Rk.real_eq_zero_iff.1 y)).trans le) le_rfl)).trans ?_
  rw [← ex_once, ← subspaceCopy_map_once_eq_range_lim f p l z, ← subspaceCopy_map_once_eq_range_lim f p x y, excess_subspaceCopy f p, ex_once, one_mul]
  exact mul_le_mul_of_nonneg_left (sup_bot_eq V ▸ ENNReal.toReal_lt_of_lt_ofReal small).le w0.le

set_option maxHeartbeats 1600000 in
variable (d N C) in
theorem exists_kept : ∃ L : ℕ, ∃ Γ ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y Y' : X.Over} {H} {M : Y.Mod H} {M' : Y'.Mod H} {w} {f : Copy w M M'} {h c : Deg H}
    {Z : GradedSubmodules M} {Z' : GradedSubmodules M'} {δ x ω}, f.Fine N C → X.IsBig H → IsSheaf M → IsSheaf M' → IsAmple (Y.all.rich H) h → IsConvex (c - L • h).1 → Bases M h h c L x ω → Bases M' h h c L x (w * ω) →
    IsNear (GradedSubmodules.mod Z) h (ray h c L) δ → (∀ a ∈ ray h c L, f.Close (Z.1 a) (Z'.1 a) (w * δ)) →
    IsSlight X h x (Γ * w * δ) (Γ * w * ω) (shift c (hilbert (M := M') h c Z' - w • hilbert h c Z)) := by
  obtain ⟨K, nearby⟩ := (eventually_nearby d).exists
  obtain ⟨E, E0, nearby⟩ := ((eventually_ge_atTop 0).and nearby).exists
  obtain ⟨R, main⟩ := exists_acts d 1 K
  obtain ⟨n, l, acts⟩ := ((eventually_ge_atTop R).and (eventually_acts d R N C)).exists
  obtain ⟨B, B0, acts⟩ := ((eventually_ge_atTop 0).and acts).exists
  obtain ⟨_, -, L, D, D0, main⟩ := main n l B B0
  refine ⟨L + K, 2 * (D + E * (D + 1)), by positivity, fun {P _ X Y Y' H M M' w f h c Z Z' δ x ω} fine big s s' am first b b' reg close => .of_lt fun ε lt => ?_⟩
  have := s.lengths; have ε0 := (reg.nonneg am).trans_lt lt; have ω0 := (b.centre am.cv).tame.nonneg
  obtain ⟨O, -, main⟩ := main s big am (convex_less am.cv first L) ε0 (reg.mono ray_mono lt.le)
  have key {Y' : X.Over} {M' : Y'.Mod H} {w} {f : Copy w M M'} {Z' : GradedSubmodules M'} (fine : f.Fine N C) (s' : IsSheaf M') (b : Bases M' h h c (L + K) x (w * ω))
      (close : ∀ a ∈ ray h c (L + K), f.Close (Z.1 a) (Z'.1 a) (w * δ)) :
      IsSlight X h x ((D + E * (D + 1)) * (w * ε)) ((D + E * (D + 1)) * (w * ω)) (shift c (hilbert h c Z') - w • ((O true).obj.chi - (O false).obj.chi)) := by
    have := s'.lengths; have := s.plain.space; have w0 := fine.pos
    obtain ⟨V, fills, near, slight⟩ := main (acts am fine s s') am convex_zero fun _ m => b (m.of_le am.nef (by simp))
    have more : w * δ ≤ w * ε := by gcongr
    have pos : 0 ≤ w * ε := by positivity
    convert (slight.plus (nearby (Z := GradedSubmodules.pow Unit Z') (δ := w * ε + D * (w * ε)) big am (b.centre am.cv) (near.mono subset_rfl (by linarith only [pos])) fun a m => ?_)).mono
      (y := (D + E * (D + 1)) * (w * ε)) (m' := (D + E * (D + 1)) * (w * ω)) (by linarith only) (by rw [← sub_nonneg]; ring_nf; positivity) using 1
    · rw [hilbert_unit s' am (b.centre am.cv).first]; ext; simp [smear, mul_sub]
    obtain ⟨u, l, z⟩ := First.exists_hull (Z.1 a)
    obtain ⟨p, q⟩ := close a (ray_mono (by omega) m) u l z
    rw [← ex_once, ← pow_once, ← subspaceCopy_map_once_eq_range_lim f (convex_row am.cv first (ball_ray am.cv convex_zero m).1) l z, ← pow_once] at p q
    replace m := ball_ray (h := h) am.cv convex_zero m
    have := s'.plain.space
    rw [← subspaceCopy_subspaceCopy f (convex_row am.cv first m.1) (.itself M') f fun _ => rfl, ← Lifting.row_itself am.cv (f.rows (GradedSubmodules.pow Unit Z))] at p q
    exact ⟨(ex_triangle ..).trans (add_le_add (p.trans more) (fills.dense m)), (ex_mono (fills.le m.1) le_rfl).trans (le_add_of_le_of_nonneg (q.trans more) (by positivity))⟩
  intro t A B test
  have u := key fine s' b' close test
  have v := mul_le_mul_of_nonneg_left (key (Z' := Z) (.itself s) s (by rwa [one_mul]) (fun a _ u l z =>
    ⟨(Rk.real_eq_zero l).trans_le (by simpa using reg.nonneg am), z.trans_le (by simpa using reg.nonneg am)⟩) test) (abs_nonneg w)
  rw [← abs_mul, abs_of_pos fine.pos] at v
  simp only [map_sub, map_smul, smul_eq_mul, abs_le] at u v ⊢
  constructor <;> linarith only [u, v]

set_option maxHeartbeats 800000 in
variable (d N C) in
theorem eventually_kept : ∀ᶠ L in atTop, ∀ K, ∀ᶠ Γ : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} {k h : Deg H}
    {Y Y' : X.Over} {M : Y.Mod H} {M' : Y'.Mod H} {Z : GradedSubmodules M} {Z' : GradedSubmodules M'} {w c t A B κ ω δ} {f : Copy w M M'}, Window X L K k h c → IsTest X t k A B κ →
    IsSlim M k κ ω → IsSlim M' k κ (w * ω) → f.Fine N C → IsNear (GradedSubmodules.mod Z) h (ray h c L) δ → f.Tracks Z Z' (ray h c L) (w * δ) →
    |t (hilbert h c Z') - w * t (hilbert h c Z)| ≤ w * Γ * (A * δ + B * ω) := by
  obtain ⟨n, D, D0, kept⟩ := exists_kept d N C
  filter_upwards [eventually_ge_atTop (n + 1)] with L l K
  obtain ⟨E, E0, bases⟩ := exists_bases d (le_max_left 1 K)
  obtain ⟨S, S0, back⟩ := exists_return d K
  have real := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
  filter_upwards [real (S * D), real (S * D * E)] with Γ x y P _ X H k h Y Y' M M' Z Z' w c t A B κ ω δ f win test s s' fine near tracks
  have := s.lengths; have am := win.am Y; have w0 := fine.pos; have δ0 := near.nonneg am; have ω0 := s.nonneg
  rw [max_eq_right win.one_le] at bases
  have main := (back 0 0 (q := hilbert h c Z' - w • hilbert h c Z) win s.mem (.zero (convex_smul am.cv (by simp))) (.zero (convex_smul win.ample.cv (by linarith only [win.one_le, d.cast_nonneg (α := ℝ)])))
    (kept fine win.big s.toIsSheaf s'.toIsSheaf am (win.start n) (fun _ => bases s win.ample am.cv convex_zero (win.start (n + 1)) win.centre)
      (by rw [mul_left_comm]; exact fun _ => bases s' win.ample am.cv convex_zero (win.start (n + 1)) win.centre) (near.mono ray_mono)
      fun a m => tracks.close f s.toIsSheaf s'.toIsSheaf w0 (convex_row am.cv win.first (ball_ray am.cv convex_zero m).1) (ray_mono (by omega) m)) (by simp)).mono
        (y := Γ * (w * δ)) (m' := Γ * (w * ω)) (by grw [← x]; linarith only) (by grw [← y]; linarith only) test
  rw [map_sub, map_smul] at main; exact main.trans_eq (by ring)

end FormsAsCovers.Summit.Products.Rough
