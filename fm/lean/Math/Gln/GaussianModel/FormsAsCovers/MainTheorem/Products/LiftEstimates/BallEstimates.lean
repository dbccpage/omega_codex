import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.TwistedMapCopies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ChangeOfStep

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

theorem ray_add (m : a ∈ ray h c n) (t) : a + t ∈ ray h (c + t) n := m.imp fun _ => .imp_right fun e => by rw [← e]; module

theorem isNear_bot [HasLengths M] {Γ} (p : 0 ≤ δ) : IsNear (GradedSubmodules.mod (⊥ : GradedSubmodules M)) h Γ δ := isNear_iff.2 fun _ _ _ _ _ => by simpa

theorem centred_shift (h c) (Z : GradedSubmodules M) : centred h c Z = shift (origin d h 0) (shift c (hilbert h c Z)) := funext fun _ => congrArg (hilbert h c Z) (by simp only [origin]; module)

theorem IsNear.close [HasLengths M] {U Z : GradedSubmodules M} (r : IsNear (GradedSubmodules.mod U) h (ray h c R) δ) (l : ∀ a ∈ ray h c R, ex (Z.1 a) (U.1 a) ≤ δ ∧ ex (U.1 a) (Z.1 a) ≤ δ)
    (k : n + (d + 1) ≤ R := by omega) : IsNear (GradedSubmodules.mod Z) h (ray h c n) ((1 + 2 * 2 ^ (d + 1)) * δ) := isNear_iff.2 <| by
  rintro 𝔸 _ rfl a m
  have x := abs_submoduleKoszulLength_sub_le_of_ray (a := a) (δ := δ) 𝔸 (le_sup_left (a := U) (b := Z)) fun b i => by rw [GradedSubmodules.sup_apply, ex_of_le le_sup_left, sup_comm, ← ex_eq']; exact (l b (ray_trans m k i)).1
  have y := abs_submoduleKoszulLength_sub_le_of_ray (a := a) (δ := δ) 𝔸 (le_sup_right (a := U) (b := Z)) fun b i => by rw [GradedSubmodules.sup_apply, ex_of_le le_sup_right, ← ex_eq']; exact (l b (ray_trans m k i)).2
  linarith only [abs_le.1 x, abs_le.1 y, isNear_iff.1 r 𝔸 rfl a (ray_mono (by omega) m)]

variable (d)

theorem eventually_ball (R : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ᶠ B : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h c e : Deg H} {Z : GradedSubmodules M} {δ},
    IsSheaf M → IsAmple (Y.all.rich H) h → IsConvex (c - N • h).1 → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ → IsConvex e.1 → IsConvex (h - e).1 →
    IsNear (GradedSubmodules.mod Z) e (ball h c R) (B * δ) := by
  obtain ⟨n, -, B, -, spread⟩ := exists_window d (R + 1)
  filter_upwards [eventually_ge_atTop n] with N l
  filter_upwards [eventually_ge_atTop B] with B' k P _ X Y H M h c e Z δ s am first reg nef le 𝔹 _ eq a m
  have := s.lengths
  exact ((spread am.axes s am (convex_less am.cv first n) (isNear_iff.1 (reg.mono ray_mono) am.axes rfl) (ball_mono (R := R + 1) am.cv m)).1 nef
    (convex_add (g := (R + 1) • h - e) le (convex_nsmul am.cv R)) 𝔹 eq a rfl).trans (mul_le_mul_of_nonneg_right k (reg.nonneg am))

theorem eventually_step (R : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ᶠ B : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M M' : Y.Mod H} {h c e : Deg H}
    {f : Slide M M' e} {U Z V V' δ}, IsSheaf M → IsSheaf M' → IsAmple (Y.all.rich H) h → IsConvex (c - N • h).1 → IsConvex (c + e - N • h).1 →
    IsNear (GradedSubmodules.mod U) h (ray h c N) δ → IsNear (GradedSubmodules.mod V') h (ray h (c + e) N) δ → Step f U Z V V' (ray h c N) δ → Step f U Z V V' (ball h c R) (B * δ) := by
  obtain ⟨n, -, B, -, spread⟩ := exists_window d R
  filter_upwards [eventually_ge_atTop (n + (d + 1))] with N l
  filter_upwards [eventually_ge_atTop (B * (2 + 2 * 2 ^ (d + 1))), eventually_ge_atTop B] with B' k k' P _ X Y H M M' h c e f U Z V V' δ s s' am p q u v t
  have := s.lengths; have := s'.lengths; have δ0 := u.nonneg am
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = h := ⟨am.axes, inferInstance, rfl⟩
  have less : 0 ≤ 2 ^ (d + 1) * δ := by positivity
  refine ⟨t.le, t.maps, fun a m => ?_, fun a m => ?_⟩
  · rw [← twistedMap_apply f Z rfl]
    refine ((spread 𝔸 s' am (convex_less am.cv q n) (isNear_iff.1 (v.mono ray_mono) 𝔸 rfl) (ball_congr (b := a + e) (s := c + e) m)).2 (V ⊔ twistedMap f Z) ?_).trans (by gcongr)
    rintro _ ⟨j, l, rfl⟩
    rw [add_right_comm, GradedSubmodules.sup_apply, twistedMap_apply f Z rfl]; exact t.coker _ ⟨j, by omega, rfl⟩
  refine (ex_sub_le U Z V V' (t.maps a).2).trans (((spread 𝔸 (δ := (2 + 2 * 2 ^ (d + 1)) * δ) s am (convex_less am.cv p n) (fun b i => ?_) m).2 U
    fun b i => (t.ker (ray_mono (by omega) i)).trans (by linarith only [less])).trans (by rw [← mul_assoc]; gcongr))
  linarith only [δ0, isNear_iff.1 u 𝔸 rfl b (ray_mono (by omega) i), le_of_abs_le (abs_submoduleKoszulLength_sub_le_of_ray (a := b) (Z := Z ⊓ twistedComap f V) 𝔸
    (le_inf t.le.1 fun a => Submodule.map_le_iff_le_comap.1 (t.maps a).1) fun _ j => t.ker (ray_trans i l j))]

theorem exists_isSlight_of_shift : ∃ S ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} {h : Deg H} {κ x m p}, X.IsBig H → κ ∈ Set.Ioc 0 1 → IsAmple (X.self.all.rich H) h →
    IsSlight X h κ x m (shift (origin d h 0) p) → IsSlight X h κ (S * x) (S * m) p :=
  (exists_slight d (K := (constants d).o + 1) (by simp)).imp fun _ => .imp_right fun k _ _ _ _ h _ _ _ _ big mem am s => k (origin d h 0) big mem am am.cv
    (convex_of (convex_nsmul am.cv (constants d).o)) ((dom_origin am.cv).of_le am.nef (by simp)) s fun _ => rfl

theorem eventually_stepWeightPower : ∀ᶠ N : ℕ in atTop, ∀ᶠ C : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M M' : Y.Mod H} {h c c' e : Deg H}
    {f : Slide M M' e} {U Z V V' δ κ ω}, X.IsBig H → IsAmple (Y.all.rich H) h → IsBase M h c κ ω → IsBase M' h c' κ ω → c + e = c' → IsPair U Z h (ray h c N) δ →
    IsPair V V' h (ray h c' N) δ → Step f U Z V V' (ray h c N) δ →
    IsSlight X h κ (C * δ) (C * ω) (shift c' (hilbert h c' V' - hilbert h c' V) - shift c (hilbert h c Z - hilbert h c U)) := by
  obtain ⟨S, S0, back⟩ := exists_isSlight_of_shift d
  filter_upwards [exists_long d 1] with N ⟨C, C0, long⟩
  filter_upwards [eventually_ge_atTop (S * (3 * C)), eventually_ge_atTop (S * C)] with B l k P _ X Y H M M' h c c' e f U Z V V' δ κ ω big am b b' eq u v t
  have := b.sheaf.lengths; have δ0 := u.left.nonneg am; have ω0 := b.tame.nonneg
  obtain ⟨φ, small, long⟩ := long big am b'
  refine (back (x := 3 * C * δ) (m := C * ω) big b.mem am ?_).mono (by rw [← mul_assoc]; gcongr) (by rw [← mul_assoc]; gcongr)
  simpa only [centred_shift, map_sub] using ((long eq b u.left u.right t).mono (by linarith only [abs_le.1 (small v.left), abs_le.1 (small v.right)]) le_rfl).isSlight am.cv le_rfl

theorem eventually_nearby : ∀ᶠ N : ℕ in atTop, ∀ᶠ C : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h c : Deg H} {U Z : GradedSubmodules M} {δ κ ω},
    X.IsBig H → IsAmple (Y.all.rich H) h → IsBase M h c κ ω → IsNear (GradedSubmodules.mod U) h (ray h c N) δ → (∀ a ∈ ray h c N, ex (Z.1 a) (U.1 a) ≤ δ ∧ ex (U.1 a) (Z.1 a) ≤ δ) →
    IsSlight X h κ (C * δ) (C * ω) (shift c (hilbert h c Z - hilbert h c U)) := by
  obtain ⟨n, stepWeightPower⟩ := (eventually_stepWeightPower d).exists
  obtain ⟨C, stepWeightPower⟩ := stepWeightPower.exists
  filter_upwards [eventually_ge_atTop (n + (d + 1))] with N l
  filter_upwards [eventually_ge_atTop (2 * C * (1 + 2 * 2 ^ (d + 1))), eventually_ge_atTop (2 * C)] with B x y P _ X Y H M h c U Z δ κ ω big am b r near
  have := b.sheaf.lengths; have δ0 := r.nonneg am; have ω0 := b.tame.nonneg
  have more : δ ≤ (1 + 2 * 2 ^ (d + 1)) * δ := le_mul_of_one_le_left δ0 (by simp)
  have sup (U Z : GradedSubmodules M) (a) : ex ((Z ⊔ U).1 a) (U.1 a) = ex (Z.1 a) (U.1 a) := (ex_of_le le_sup_right).trans (ex_eq' ..).symm
  have top := r.close (Z := Z ⊔ U) (n := n) fun a m => ⟨(sup ..).trans_le (near a m).1, (Rk.real_eq_zero le_sup_right).trans_le δ0⟩
  have key {V} (le : V ≤ Z ⊔ U) (r) (small : ∀ a ∈ ray h c N, ex ((Z ⊔ U).1 a) (V.1 a) ≤ δ) := stepWeightPower big am b b (add_zero c) ⟨bot_le, isNear_bot (δ0.trans more), r⟩
    ⟨bot_le, isNear_bot (δ0.trans more), top⟩ (.of_hom (𝟙 M) ⟨bot_le, bot_le⟩ ⟨fun _ => (Submodule.map_id _).le, fun a => (Submodule.map_id _).trans_le (le a)⟩ fun a m =>
      ⟨(ex_mono le_rfl (le_sup_of_le_right (Submodule.map_id _).ge)).trans ((small a (ray_mono (by omega) m)).trans more), (sub_nonpos.2 (dim_submodule_mono (le a))).trans (δ0.trans more)⟩)
  convert ((key le_sup_right (r.mono ray_mono more) fun a m => (sup ..).trans_le (near a m).1).sub (key le_sup_left (r.close near) fun a m =>
    sup_comm U Z ▸ (sup ..).trans_le (near a m).2)).mono (y := B * δ) (m' := B * ω) (by grw [← x]; linarith only) (by grw [← y]; linarith only) using 1
  simp only [map_sub]; abel

end FormsAsCovers.Summit.Products.Rough
