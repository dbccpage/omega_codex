import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.QuotientLiftLeak
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.BaseTransport
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Pairs.TwoQuotients

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model Summit.Model.Over Submodule
open Grand.Limit (Divisors IsConvex)
open Weak (ample terms)
open GaussianFoundations.TestsBoundedBy (spare)
open Values (grow grow_img)
open Summit.Prime.StrongRankDescent (Stiff Termwise)
open scoped ENNReal
variable {P K α β γ : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {n : Deg H → ℕ} {a b c : Deg H} {ε : ℝ}
local notation "I" => ℕ × ℕ × ℕ
local notation "𝐡" => FormsAsCovers.Tests.Space.polar H

variable {S : Submonoid X.self.Fn} {R : Weak.Rows K (ample H) n X.self.all.sec} {W : Weak.Rows (Power K) (ample H) n X.self.wideSec}
  {M : RamanujanBound.GrMod (X.self.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {k : Deg H → ℕ} (ι : ∀ a, M.obj a →ₗ[Kᵐᵒᵖ] Fin (k a) → K) (N : Bool → ∀ a, Submodule Kᵐᵒᵖ (M.obj a))
  (U : ∀ a, Submodule Kᵐᵒᵖ (M.obj a)) (T : Set (Deg H)) (O : Compare.Order X H)

theorem map_row (tw : Termwise (.id _) R W) {A : Submodule Kᵐᵒᵖ (Fin (n a) → K)} (fg : A.FG) (le : grow diag A ≤ Mx.img (W.act a a 1)) : A.map (Mx.lin (R.act a a 1)) = A := by
  rw [← map_one X.self.seq, act_seq tw (t := 1) fun _ => R.one a] at le
  replace le : A ≤ Mx.img (R.act a a 1) := le_of_zero (fg_img _) (by rw [← Rk_grow fg (fg_img _), grow_img]; exact Rk.eq_zero le)
  refine SetLike.coe_injective ((Set.image_congr fun v m => ?_).trans (Set.image_id _))
  obtain ⟨v, rfl⟩ := le m
  rw [Mx.lin_apply, Mx.lin_apply, Matrix.mulVec_mulVec, R.mul_one (R.one a)]; rfl

variable (S W) in
structure Feeds (u : Down R M) : Prop where
  big : X.IsBig H
  stiff : Stiff R
  termwise : Termwise (.id _) R W
  degrees : IsConvex O.Z.1 ∧ ample H O.p ∧ ∀ a ∈ T, ample H a
  base : ∀ f ∈ O.base, Lies O.takenᶜ f → Summit.Transport.ground X.self f ∈ S
  smul {a b : Deg H} {s} (g : 𝔖) : s ∈ X.self.all.sec ↑(b - a) → R.act a b (g • s) = spare g • R.act a b s
  stays (g : 𝔖) : (∀ t ∈ O.taken, g t = t) → (∀ f ∈ S, g • f ∈ S) ∧ ∀ a ∈ T, ∀ v ∈ (U a).map (u.app a), spare g • v ∈ (U a).map (u.app a)
  lies {b : Deg H} {V : Submodule Kᵐᵒᵖ (Fin (n b) → K)} : ample H b → V.FG → (∀ g : 𝔖, (∀ t ∈ O.taken, g t = t) → ∀ v ∈ V, spare g • v ∈ V) →
    Compare.LiesOn (.range TestsBoundedBy.odd ∪ TestsBoundedBy.even '' O.taken) ((V.comap (u.app b)).map (ι b))
  ker {a : Deg H} (j) : ample H a → (u.app a).ker ≤ N j a
  le : ∀ a ∈ T, N true a ⊓ N false a ≤ U a
  along : ∀ a ∈ T, ∀ x > (0 : ℝ), ∀ b, a + x • O.Z = b → IsLinear S W ((U a).map (u.app a)) b ∧ HasInjective S W a b ∧
    Rk (⊤ : Submodule Kᵐᵒᵖ (M.obj b)) ⊥ = Rk (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) ⊥ ∧ Carries S W (u.app a).range (u.app b).range ∧ ∀ j, Carries S W ((N j a).map (u.app a)) ((N j b).map (u.app b))

theorem ties_map_iff_comap {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Kᵐᵒᵖ A] [Module Kᵐᵒᵖ B] (f : A →ₗ[Kᵐᵒᵖ] B) {V N η} (ker : ∀ j, f.ker ≤ N j) :
    Compare.IsNearIsoToQuotients f.range V (fun j => (N j).map f) η ↔ Compare.IsNearIsoToQuotients ⊤ (V.comap f) N η := by
  have one (j) : V ⊓ (N j).map f = (V.comap f ⊓ N j).map f := by rw [inf_comm, map_inf_eq_map_inf_comap, inf_comm]
  simp only [Compare.IsNearIsoToQuotients, Prime.gauge_eq, one, inf_comm V f.range, ← map_comap_eq, ← Submodule.map_sup, inf_top_eq]
  simp only [f.range_eq_map, Rk.map_map, sup_assoc, sup_eq_left.2 (ker _)]

variable {ι N U T O} in
theorem Feeds.exists_baseSurjectionDatum {u : Down R M} (h : Feeds S W ι N U T O u) : ∃ V, Compare.BaseSurjectionDatum ι N U T O V := by
  have cv {a b : Deg H} {x : ℝ} (z : 0 ≤ x) (e : a + x • O.Z = b) : IsConvex (b - a).1 := by rw [← e, add_sub_cancel_left]; exact Divisors.smul_mem z h.degrees.1
  have am {a b : Deg H} {x : ℝ} (m : a ∈ T) (z : 0 < x) (e : a + x • O.Z = b) : ample H b := e ▸ (ample H).add (h.degrees.2.2 a m) (Divisors.smul_mem z.le h.degrees.1)
  have ker {a} (m : a ∈ T) := (le_inf (h.ker true (h.degrees.2.2 a m)) (h.ker false (h.degrees.2.2 a m))).trans (h.le a m)
  obtain ⟨V, spec⟩ : ∃ V : Deg H → ∀ b, Submodule Kᵐᵒᵖ (Fin (n b) → K), ∀ {a b} {x : ℝ}, a ∈ T → 0 < x → a + x • O.Z = b → Carries S W ((U a).map (u.app a)) (V a b) :=
    ⟨fun _ _ => Classical.epsilon _, fun m z e => have k := h.along _ m _ z _ e; Classical.epsilon_spec (k.1.exists_carries (cv z.le e) h.big h.stiff h.termwise (am m z e) k.2.1)⟩
  have inside {a b} {x : ℝ} (m : a ∈ T) (z : 0 < x) (e : a + x • O.Z = b) : V a b ≤ (u.app b).range :=
    let ⟨_, has, _, top, _⟩ := h.along _ m _ z _ e; le_of_zero top.fg.2 (((spec m z e).Rk_eq (cv z.le e) has top).trans (Rk.eq_zero LinearMap.map_le_range))
  refine ⟨fun a b => (V a b).comap (u.app b), fun a m x z b e => ?_, fun a m a' m' step s mem x z b b' e e' => ?_, fun a m x z y y0 b b' e e' δ δ0 θ θ0 => ?_⟩ <;>
    obtain ⟨-, has, size, top, sides⟩ := h.along a m x z b e <;> have c := cv z.le e <;> have k := spec m z e
  · have back (g : 𝔖) (fix : ∀ t ∈ O.taken, g t = t) := h.stays g⁻¹ fun t m => Equiv.Perm.inv_eq_iff_eq.2 (fix t m).symm
    refine ⟨h.lies (am m z e) k.fg.2 fun g fix => k.stays c has h.big h.stiff h.termwise (am m z e) (h.smul g) (back g fix).1 ((back g fix).2 a m),
      Submodule.map_le_iff_le_comap.1 ((Submodule.map_inf_le _).trans (le_of_zero k.fg.2 ((((sides true).inf c has (sides false)).Rk_eq c has k).trans (Rk.eq_zero ?_)))),
      congrArg ENNReal.toReal ?_, fun η t => (ties_map_iff_comap _ (h.ker · (am m z e))).1 (top.transported_relation c has k sides ((ties_map_iff_comap _ (h.ker · (h.degrees.2.2 a m))).2 ?_))⟩
    · rw [map_inf_eq_map_inf_comap, comap_map_eq_self (h.ker _ (h.degrees.2.2 a m))]; exact Submodule.map_mono (h.le a m)
    · rw [← Rk.range_add_ker (u.app b), ← Rk.range_add_ker (u.app a), top.size_eq c has, ENNReal.add_right_inj finite] at size
      rw [← Rk.map_add_ker (u.app b), ← Rk.map_add_ker (u.app a) (U a), map_comap_eq_of_le (inside m z e), k.size_eq c has, inf_eq_right.2 (ker m),
        inf_eq_right.2 (LinearMap.ker_le_comap _), size]
    rwa [comap_map_eq_self (ker m)]
  · have k' := spec m' z e'
    have same : b' - a' = b - a := by rw [← e, ← e']; abel
    have leak := k.fractionDefectLeak_transport c has h.termwise k' same same ⟨am m z e, am m' z e', h.degrees.2.2 _ m'⟩ ⟨step, by rw [sub_self]; exact .zero⟩ mem (R.one a')
    rw [map_row h.termwise k'.fg.1 k'.le, map_row h.termwise k'.fg.2 (k'.inside (cv z.le e') (h.along _ m' _ z _ e').2.1 (am m' z e')), ← map_comp (u.app a),
      ← u.comm (h.degrees.2.2 _ m) (h.degrees.2.2 _ m') mem, map_comp] at leak
    rw [← Rk.map_left, ← map_comp, u.comm (am m z e) (am m' z e') (sub_eq_sub_iff_sub_eq_sub.1 same ▸ mem), map_comp, map_comap_eq_of_le (inside m z e)]
    exact leak.trans (Rk.map_le ..)
  have far : a + (x + y) • O.Z = b' := by rw [← e', ← e]; module
  have pos := add_pos_of_pos_of_nonneg z y0
  have := (k.between c has (spec m pos far) (am m z e) (cv y0 e') (k.inside c has (am m z e))).leaks (cv y0 e') h.big h.termwise (am m z e) (am m pos far) u
    (inside m pos far) h.degrees.2.1 δ0 θ0
  rw [sub_eq_of_eq_add' e'.symm] at this
  exact (this.comap _).mono fun f k x y => k (h.base f x y)

end FormsAsCovers.Summit.Robustness.Along
