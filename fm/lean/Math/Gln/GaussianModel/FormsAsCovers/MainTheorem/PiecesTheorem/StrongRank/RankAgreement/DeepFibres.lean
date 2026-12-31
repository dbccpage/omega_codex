import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.SpecialFibre
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Modules

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Generic Filter Topology Robustness.Hodge
open Grand.Limit (Divisors)
open scoped ENNReal NNReal
local notation "Cvx" => Grand.Limit.IsConvex
variable {K₀ P α β : Type} [OpField K₀] [Fintype α] [Fintype β] {𝓡 : Subring K₀} [Divisors P] {d : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {n : Deg H → ℕ} {a b : Deg H}
  {K : ℕ → Type} [∀ m, OpField (K m)]

theorem Rep.rank_ne_top {K : Type} [OpField K] (ρ : Rep K 𝓡) (T : Matrix β α 𝓡) : ρ.rank T ≠ ∞ := Rk.ne_top _ _

structure Fibre (𝓣 : Subring K₀) (S : Acts 𝓡 𝕐 n) (l : Filter ℕ) (V : ∀ m, GrMod (𝕐.all.deg H) (ModuleCat.{0} (K m)ᵐᵒᵖ)) (r : ℝ≥0) where
  ρ (m : ℕ) : Rep (K m) 𝓡
  I (m : ℕ) : Chart S (ρ m).ψ (V m)
  full (m : ℕ) : (I m).IsFull
  tame : S.IsTame 𝓣
  lim {α β : Type} [Fintype α] [Fintype β] (T : Matrix β α 𝓡) : IsTame 𝓣 (T.map 𝓡.subtype) → Tendsto (ρ · |>.rank T) l (𝓝 (r * (Rep.generic 𝓡).rank T))

namespace Fibre
variable {S : Acts 𝓡 𝕐 n} {l : Filter ℕ} {V : ∀ m, GrMod (𝕐.all.deg H) (ModuleCat.{0} (K m)ᵐᵒᵖ)} {r : ℝ≥0} {𝓣 : Subring K₀} (F : Fibre 𝓣 S l V r) (splits : Splits 𝓡)
  {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} K₀ᵐᵒᵖ)} (J : Chart S 𝓡.subtype M) (Y X : Generic.Part M)

def parts (m) : Generic.Part (V m) := J.special splits (F.ρ m) (F.I m) X

local notation "𝐬" => Fibre.parts F splits J

variable (tame : J.IsTame splits 𝓣 Y ∧ J.IsTame splits 𝓣 X)

include tame in
theorem tendsto_rank {a : α → Deg H} {b : β → Deg H} (p : ∀ i, Cvx (a i).1) (q : ∀ j, Cvx (b j).1) {s : α → β → _} (m : ∀ i j, s i j ∈ 𝕐.all.deg H (b j - a i)) :
    Rk (Generic.matrix (Y.mod X) a b s).range ⊥ ≠ ∞ ∧ (∀ m, Rk (Generic.matrix ((𝐬 Y m).mod (𝐬 X m)) a b s).range ⊥ ≠ ∞) ∧
      Tendsto (fun m => Rk (Generic.matrix ((𝐬 Y m).mod (𝐬 X m)) a b s).range ⊥) l (𝓝 (r * Rk (Generic.matrix (Y.mod X) a b s).range ⊥)) := by
  obtain ⟨T, ⟨x, t⟩, y⟩ := J.exists_matrix splits Y X p q m
  replace y (m) := y (F.ρ m) (F.I m) (F.full m)
  rw [x]; exact ⟨Rep.rank_ne_top _ _, fun m => (y m).trans_ne (Rep.rank_ne_top _ _), (F.lim T (t F.tame tame.1 tame.2)).congr (y · |>.symm)⟩

theorem range_one {K : Type} [OpField K] [DecidableEq α] (M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) :
    (Generic.matrix M (fun _ : α => a) (fun _ => a) fun i j => if i = j then 1 else 0).range = ⊤ :=
  LinearMap.range_eq_top.2 fun v => ⟨v, funext fun j => (LinearMap.sum_apply ..).trans ((Fintype.sum_eq_single j fun i n => by simp [n]).trans (by simp))⟩

variable (α) in
include tame in
theorem tendsto_top (p : Cvx a.1) : Tendsto (fun m => Rk (⊤ : Submodule (K m)ᵐᵒᵖ (α → ((𝐬 Y m).mod (𝐬 X m)).obj a)) ⊥) l
    (𝓝 (r * Rk (⊤ : Submodule K₀ᵐᵒᵖ (α → (Y.mod X).obj a)) ⊥)) := by
  classical
  simpa only [range_one] using (F.tendsto_rank splits J Y X tame (fun _ : α => p) (fun _ => p) (s := fun i j => if i = j then 1 else 0) fun _ _ => by
    rw [sub_self]; split; exacts [SetLike.one_mem_graded _, zero_mem _]).2.2

include tame in
theorem tendsto_gap (p : Cvx a.1) : Tendsto (fun m => Rk ((𝐬 Y m).row a) ((𝐬 X m).row a)) l (𝓝 (r * Rk (Y.row a) (X.row a))) := by
  have eq {K : Type} [OpField K] {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (Y X : Generic.Part M) :
      Rk (⊤ : Submodule Kᵐᵒᵖ (Unit → (Y.mod X).obj a)) ⊥ = Rk (Y.row a) (X.row a) :=
    (objectLength_congr (LinearEquiv.funUnique Unit Kᵐᵒᵖ ((Y.mod X).obj a)).toModuleIso).trans ((Generic.Part.elen_mod_obj ..).trans (gauge_eq ..))
  simpa only [eq] using F.tendsto_top Unit splits J Y X tame p

theorem homol_eq {𝔹 : Axes (𝕐.all.deg H) d} {p} {K : Type} [OpField K] (M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (u : Rk (bounds 𝔹 M p b) ⊥ ≠ ∞) (v : Rk (delta 𝔹 M p (p + 1) b (b + 𝔹.h)).range ⊥ ≠ ∞) :
      homol 𝔹 M p b = Rk (⊤ : Submodule Kᵐᵒᵖ (Robustness.Hodge.Idx d p → M.obj b)) ⊥ - (Rk (bounds 𝔹 M p b) ⊥ + Rk (delta 𝔹 M p (p + 1) b (b + 𝔹.h)).range ⊥) :=
    ENNReal.eq_sub_of_add_eq (ENNReal.add_ne_top.2 ⟨u, v⟩) (by
      rw [homol, gauge_eq, ← add_assoc, Rk.add_of_le (by rintro _ ⟨v, rfl⟩; exact delta_delta (sub_add_cancel ..) rfl (sub_add_cancel ..) rfl v) bot_le, add_comm]
      exact Rk.range_add_ker _)

include tame in
theorem tendsto_homol {𝔹 : Axes (𝕐.all.deg H) d} (h : Cvx 𝔹.h.1) (x : Cvx (b - 𝔹.h).1) (p) :
    Tendsto (fun m => homol 𝔹 ((𝐬 Y m).mod (𝐬 X m)) p b) l (𝓝 (r * homol 𝔹 (Y.mod X) p b)) := by
  have y : Cvx b.1 := by simpa using x.add h
  have key {a b : Deg H} (x : Cvx a.1) (y : Cvx b.1) (e : b - a = 𝔹.h) (p q) := F.tendsto_rank splits J Y X tame (fun _ : Robustness.Hodge.Idx d p => x) (fun _ : Robustness.Hodge.Idx d q => y)
    (s := fun T U => (Koszul.coef 𝔹.cen U.1 T.1).1) fun _ _ => e ▸ Robustness.Hodge.coef_mem ..
  obtain ⟨⟨u, u', i⟩, v, v', j⟩ := And.intro (key x y (sub_sub_cancel ..) (p - 1) p) (key (b := b + 𝔹.h) y (y.add h) (add_sub_cancel_left ..) p (p + 1))
  rw [homol_eq _ u v, ENNReal.mul_sub (by simp), mul_add]
  exact (ENNReal.Tendsto.sub (F.tendsto_top _ splits J Y X tame y) (i.add j) (.inr (by finiteness))).congr fun m => (homol_eq _ (u' m) (v' m)).symm

include tame in
theorem tendsto_koszul {𝔹 : Axes (𝕐.all.deg H) d} (h : Cvx 𝔹.h.1) (x : Cvx (a - 𝔹.h).1) :
    Tendsto (fun m => koszul 𝔹 ((𝐬 Y m).mod (𝐬 X m)) a) l (𝓝 (r * koszul 𝔹 (Y.mod X) a)) := by
  simp only [koszul, Finset.mul_sum]
  exact tendsto_finsetSum _ fun p _ => F.tendsto_homol splits J Y X tame h (add_sub_right_comm a .. ▸ x.add ((convex P).Convex.nsmul_mem h p)) _

variable (S) in
def _root_.FormsAsCovers.Summit.Prime.Strong.IsPole (y : Axes.Form (𝕐.all.deg H)) : Prop := Cvx y.g.1 ∧ ∀ ⦃a : Deg H⦄, Cvx a.1 →
  ∃ W : Matrix (Fin (n a)) (Fin (n (a + y.g))) 𝓡, W * S a (a + y.g) (𝕐.all.value y.x) = S a a 1

variable {X} in
theorem steady [NeZero d] {κ h m} (weak : IsWeak (𝕐.all.rich H) κ h (V m)) (pole : ∀ y ∈ κ.unit, IsPole S y) (x : X.IsSteady (𝕐.all.rich H) κ) :
    (𝐬 X m).IsSteady (𝕐.all.rich H) κ := fun y i a (p : Cvx a.1) => by
  have mem : y.x ∈ 𝕐.all.deg H (a + y.g - a) := by rw [add_sub_cancel_left]; exact y.mem
  refine (Submodule.map_le_iff_le_comap.2 ((𝐬 X m).keeps mem)).antisymm fun v k => ?_
  obtain ⟨⟨v, rfl⟩, W, e⟩ := And.intro ((weak.unit p y i rfl).2 v) ((pole y i).2 p)
  exact ⟨v, J.mem_special splits _ _ p (p.add (pole y i).1) mem e (x i p).ge k, rfl⟩

end Fibre
end FormsAsCovers.Summit.Prime.Strong
