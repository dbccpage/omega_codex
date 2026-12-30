import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.Uniformity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.ChangeOfValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.CoveredModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Generic Finset Weak.Cone
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Robustness.Values (Bed IsUniform)

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P : Type} [Limit.Divisors P] {d N K w : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {R : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter}
  {f : 𝕐.C →ₒ B.E} {c : B.Cell tripleUltrafilter} [∀ m, Algebra ℚ (Op (c.Λ m).L)] {D : Scale ℕ (𝕐.all.rich H)} {η l L ε : ℝ}

theorem _root_.FormsAsCovers.Summit.Generic.IsNear.koszulLength_le_of_isNear {l : Robustness.Ranks.Stage d} {M : l.Mod} {Q : l.Cx} (k : IsNear l.κ l.h K M Q η) {n : ℕ} (one : 1 ≤ n) (le : n + d + 1 ≤ K) :
    Robustness.Ranks.koszulHomologyLength₃ l.ample.axes M (n • l.h) ≤ 3 * Robustness.Ranks.weight d * η := by
  obtain ⟨Z, u, v, e⟩ := k.roof
  have mem j (o : j < d + 2) : n + j ∈ Icc 1 K := mem_Icc.2 (by omega)
  linarith [(Robustness.Ranks.defect_le_add_of_isoError_le (𝔸 := l.ample.axes) (c := n • l.h) u fun j o => add_smul n j l.h ▸ (e _ (mem j o)).2.1).2,
    (Robustness.Ranks.defect_le_add_of_isoError_le (𝔸 := l.ample.axes) (c := n • l.h) v fun j o => add_smul n j l.h ▸ (e _ (mem j o)).2.2).1,
    show _ ≤ Robustness.Ranks.weight d * η from Robustness.Ranks.defect_coh_le_of_irreg_le (𝔸 := l.ample.axes) (a := n • l.h) fun j o => add_smul n j l.h ▸ k.irreg _ (mem j o)]

namespace CellChoice
variable (O : CellChoice f c)

variable (M : Generic.Weak N D.𝒰 fun m => D.stage (Op (c.Λ m).L)ᵐᵒᵖ m) (e : M.V = R.module h c)

set_option maxHeartbeats 1200000 in
abbrev weak : Generic.Weak N D.𝒰 fun m => D.stage (O.𝕋 m).base.Cᵐᵒᵖ m where
  V m := ((R.cone h c m).map (O.φ m)).module
  𝔹 := M.𝔹; y := M.y; w := M.w; nef := M.nef; eq := M.eq; pos := M.pos; tiny := M.tiny; small := M.small
  weak m := isWeak_map _ (by have := M.weak m; rwa [e] at this) (D.ample m).nef (M.small m).2
  bounded n := (M.bounded n).imp fun _ k m => le_of_eq_of_le (by
    have p : Cvx (n • (M.𝔹 m).h : Deg H).1 := (convex P).Convex.nsmul_mem (M.nef m) n
    rw [e]; change Model.dim _ _ = Model.dim _ _
    rw [← Model.reach_one, ← Model.reach_one, reach_eq _ p p (𝕐.all.one_mem_sub _), reach_eq _ p p (𝕐.all.one_mem_sub _)]; exact Weak.Action.rk_map ..) (k m)
  socle {n} k one := (M.socle k one).congr fun m => by
    have p n : Cvx ((n : ℕ) • (M.𝔹 m).h : Deg H).1 := (convex P).Convex.nsmul_mem (M.nef m) n
    rw [e, gauge_eq, gauge_eq]
    exact (socle_map (R.cone h c m) (O.φ m) (p n) (up (p k) (p n)) fun j => by rw [add_sub_cancel_left]; exact SetLike.pow_mem_graded k ((M.𝔹 m).mem j)).symm
  deep {n _} one z := ((M.deep one z).and self_mem_nhdsWithin).mono fun θ ⟨k, o⟩ => k.mono fun m k s i mem => (k s i mem).trans_eq' <| by
    have p : Cvx (n • D.h m).1 := (convex P).Convex.nsmul_mem (D.ample m).nef n
    rw [e, gauge_eq, gauge_eq]
    exact (ker_map (x := s) (R.cone h c m) (O.φ m) p (up (o := θ • D.h m) (Limit.Divisors.smul_mem (le_of_lt o) (D.ample m).nef) p) (by rwa [add_sub_cancel_left])).symm

def IsOdd (Y : (O.weak M e).Parts) : Prop := ∀ m (n : ℕ) (p : Cvx (n • D.h m).1), Weak.Invariant (rowOf (Y m) p)

variable (d K) in
def loss : ℝ := (1 + Robustness.Ranks.weight d * ((d + 2) ^ (K + d + 1) + 1) + (d + 2) ^ (K + d + 1)) * (3 * Robustness.Ranks.weight d + 1)

theorem exists_of (S : R.IsFed f) (m) : ∃ ι, (Inner.bed O h S m).R.IsRowMatrixModel ((R.cone h c m).map (O.φ m)).module ι ∧ ∀ a p, ι a = ((R.cone h c m).map (O.φ m)).val p := by
  classical
  let C := (R.cone h c m).map (O.φ m)
  obtain ⟨ι, val⟩ : ∃ ι : ∀ a, C.module.obj a →ₗ[(O.𝕋 m).base.Cᵐᵒᵖ] _, ∀ a p, ι a = C.val p := ⟨fun a => if p : _ then C.val p else 0, fun _ p => dite_eq_left p⟩
  have act {a b} (p : Weak.ample H a) (q : Weak.ample H b) s : (Inner.bed O h S m).R.act a b s = C.act a b s := congrArg (Matrix.map · _) (R.rows_act h c m p q)
  have of : (Inner.bed O h S m).R.IsRowMatrixModel C.module ι := ⟨fun {a} g => have p := Weak.isConvex_of_ample g; by
    rw [act g g, val a p]
    exact { ker := Rk.eq_zero (LinearMap.ker_eq_bot.2 (C.val_injective p)).le, fix := fun v => (C.val_step p p (𝕐.all.one_mem_sub a) v).symm.trans (val_eq ..), dense := Rk.eq_zero (C.range_val p).ge },
    fun {a b s} g g' k v => have p := Weak.isConvex_of_ample g; have q := Weak.isConvex_of_ample g'; by
      rw [act g g', val a p, val b q]; exact ((C.val_act p q (Tests.Filtration.of_mem ..) v).trans (by rw [Tests.Filtration.value_of k])).symm⟩
  exact ⟨ι, of, val⟩

open CategoryTheory in
theorem covered_one {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} (Γ : Bed H 𝕋) {V ι} (of : Γ.R.IsRowMatrixModel V ι) {X Y : Generic.Part V} (M : RamanujanBound.GrMod (𝕐.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ))
    (𝔸 : RamanujanBound.Axes (𝕐.all.deg H) d) (κ E) (pos : 0 ≤ η) (odd : ∀ n : ℕ, 1 ≤ n → Γ.G (n • 𝔸.h) ∧ Weak.Invariant ((Y.row _).map (ι (n • 𝔸.h)))) :
    ∃ (Δ : Bed H 𝕋) (T M' : _) (u : M ⟶ T) (v : M' ⟶ T), Casts (Y.mod X) ((Transport.Frame.rowModuleFunctor _ _).obj M) κ 𝔸.h (K + 2 * d + 2) η ∧
      (∀ n ∈ Set.Icc 1 (K + d + 1), Robustness.Ranks.koszulHomologyLength₃ 𝔸 M (n • 𝔸.h) ≤ 3 * Robustness.Ranks.weight d * η) ∧ Transport.AreSmall 𝕐 E ((K : ℝ)⁻¹ • 𝔸.h) ∧
      (∀ g : Deg H, g.1 ∈ E → ∀ n ∈ Set.Icc 1 K, V.act (n • 𝔸.h) (n • 𝔸.h + g) (𝕐.all.of g 1) = 0) →
      (∀ a, Δ.R.dim a ≤ Γ.R.dim a ∧ ∀ v ω, Robustness.Values.Hall Γ.R a v ω → Robustness.Values.Hall Δ.R a v ω) ∧ Robustness.Values.Covers Δ E 𝔸.h K (loss d K * η) M' ∧
        ∀ n ∈ Set.Icc 1 K, RamanujanBound.isoError (u.app (n • 𝔸.h)) ≤ loss d K * η ∧ RamanujanBound.isoError (v.app (n • 𝔸.h)) ≤ loss d K * η := by
  by_contra no
  obtain ⟨cast, flaw, small⟩ := of_not_imp fun k => no ⟨Γ, M, M, 0, 0, k⟩
  have z : 0 ≤ Robustness.Ranks.weight d := by unfold Robustness.Ranks.weight; positivity
  have sub : window κ 𝔸.h (K + d + 1) ⊆ window κ 𝔸.h (K + 2 * d + 2) := fun _ => .imp fun _ => .imp_left (Icc_subset_Icc_right (by omega) ·)
  obtain ⟨Δ, T, M', u, v, less, cov, err⟩ := Casts.exists_covers (𝔸 := 𝔸) (M := M) (N := K) (K := K + d + 1) (η := (3 * Robustness.Ranks.weight d + 1) * η) (κ := κ) (X := X) (Y := Y) _ of
    ⟨(cast.finite <| sub ·), cast.near.elim fun f k => ⟨f.mono sub, fun n i => (k n (Icc_subset_Icc_right (by omega) i)).trans (le_mul_of_one_le_left (by positivity) (by linarith))⟩⟩ le_rfl
    (odd · ·.1) (fun n i => (flaw n i).trans (by linarith)) small.1 small.2
  have le {x} (k : x ≤ 1 + Robustness.Ranks.weight d * ((d + 2) ^ (K + d + 1) + 1) + (d + 2) ^ (K + d + 1)) : x * ((3 * Robustness.Ranks.weight d + 1) * η) ≤ loss d K * η := by
    rw [loss, mul_assoc (_ + _)]; gcongr
  have top := le (le_add_of_nonneg_right (by positivity))
  refine no ⟨Δ, T, M', u, v, fun _ => ?_⟩
  exact ⟨less, ⟨let ⟨_, _, p, o, k⟩ := cov.onto; ⟨_, _, p, o, fun n i => (k n i).trans (ENNReal.ofReal_le_ofReal top)⟩,
    cov.flaw.imp fun _ => .imp_right fun k n i => (k n i).trans top, cov.small, cov.kills⟩, fun n i => (err n ⟨i.1, by have := i.2; omega⟩).imp (·.trans (le (le_add_of_nonneg_left (by positivity))))
      (·.trans ((one_mul _).ge.trans (le (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)))))⟩

set_option maxHeartbeats 1600000 in
theorem covered (S : R.IsFed f) (uniform : IsUniform D.𝒰 D.h K (Inner.bed O h S)) (ρ : (O.weak M e).FiniteModuleReading (K + 2 * d + 2)) {X Y} (x : (O.weak M e).Steady X) (y : (O.weak M e).Steady Y)
    (odd : O.IsOdd M e Y) (pos : 0 < η) (reg : (O.weak M e).KoszulHomologyLE Y X η) {E : ℕ → Set (P → ℝ)}
    (small : ∀ᶠ m in D.𝒰, Transport.AreSmall 𝕐 (E m) ((K : ℝ)⁻¹ • D.h m) ∧
      ∀ g : Deg H, g.1 ∈ E m → ∀ n ∈ Set.Icc 1 K, ((O.weak M e).V m).act (n • D.h m) (n • D.h m + g) (𝕐.all.of g 1) = 0) :
    ∃ (Γ : ∀ m, Bed H (O.𝕋 m)) (T M' : ∀ m, (D.stage (O.𝕋 m).base.Cᵐᵒᵖ m).Mod) (u : ∀ m, ρ.mod Y X m ⟶ T m) (v : ∀ m, M' m ⟶ T m), IsUniform D.𝒰 D.h K Γ ∧
      ∀ᶠ m in D.𝒰, Robustness.Values.Covers (Γ m) (E m) (D.h m) K (loss d K * (N * η)) (M' m) ∧
        ∀ n ∈ Set.Icc 1 K, RamanujanBound.isoError ((u m).app (n • D.h m)) ≤ loss d K * (N * η) ∧ RamanujanBound.isoError ((v m).app (n • D.h m)) ≤ loss d K * (N * η) := by
  obtain ⟨Q, -, k⟩ := ρ.rounds x y pos reg
  choose ι of val using O.exists_of (h := h) S
  choose Γ T M' u v spec using fun m => covered_one (K := K) (η := N * η) (X := X m) (Y := Y m) (Inner.bed O h S m) (of m) (ρ.mod Y X m) (D.ample m).axes (D.κ m) (E m) (by positivity) fun n i =>
    have g : Weak.ample H (n • D.h m) := Nat.cast_smul_eq_nsmul ℝ n (D.h m) ▸ (D.ample m).smul (Nat.cast_pos.2 i)
    ⟨g, (congrArg (fun f => Weak.Invariant (((Y m).row (n • D.h m)).map f)) (val m _ (Weak.isConvex_of_ample g))).mpr (odd m n _)⟩
  replace spec := (k.and small).mono fun m k => spec m ⟨k.1.1, fun n i => IsNear.koszulLength_le_of_isNear (l := D.stage _ m) k.1.2 i.1 (by have := i.2; omega), k.2⟩
  exact ⟨Γ, T, M', u, v, uniform.imp fun _ k ω p => (k ω p).mono fun _ k => (k.and spec).mono fun _ k x i => (k.1 x i).imp (k.2.1 _).1.trans ((k.2.1 _).2 _ _), spec.mono fun _ => And.right⟩

end CellChoice

end FormsAsCovers.Summit.Prime
