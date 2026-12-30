import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.GermApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.PieceTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.StrongTestOfKernel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Rays.RaysForAllCovers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Yoneda Tests.Filtration
open Fibres.Finer.FibreRefinement (AreLegs Slant)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P F : Type} [Limit.Divisors P] [OpField F] {d s n : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {𝕊 : Exchange Y.C F}
  {T : NearSectionPair H 𝕊} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Term.Windows} {o h g u v : Deg H} {V : Term.Piece N Z ω o h s} {j : Y.C →ₒ B.E}
  {Λ : Term.RegularPieceModule V j}

omit [NeZero d] in
theorem Inner.pole_unit (R : Inner Y H A) (splits) {x y : Subring.center Y.Ring} (up : Cvx g.1) (p : x.1 ∈ Y.all.sec g) (q : y.1 ∈ Y.all.sec ↑(-g)) (e : x.1 * y = 1) :
    (R.allPoles splits).Mem g x := ⟨up, p, fun {a} k => by
  have i : Joins a (a + g) fun _ : ℕ × ℕ × ℕ => x.1 := ⟨k, k.add up, fun _ => by rwa [add_sub_cancel_left]⟩
  have j : Joins (a + g) a fun _ : ℕ × ℕ × ℕ => y.1 := ⟨i.2, k, fun _ => by rwa [sub_add_cancel_left]⟩
  exact ⟨R.act (a + g) a fun _ => y, act_mem j, (R.mul i j).trans (congrArg _ (funext fun _ => (Subring.mem_center_iff.1 x.2 y).trans e)),
    (R.mul j i).trans (congrArg _ (funext fun _ => e))⟩⟩

namespace Term.RegularPieceModule.AdaptedRay
variable (a : Λ.AdaptedRay n)

def changeRoot {y : Subring.center X.self.Ring} (mem : IsUnit y ∧ y.1 ∈ X.self.all.sec ↑(a.Θ.Φ - a.Θ.z)) (pole : (Λ.inner.allPoles N.splits).Mem (a.Θ.Φ - a.Θ.z) (rooted Y y)) : Λ.AdaptedRay n :=
  ⟨{ a.Θ with y, mem }, ⟨a.Ξ.D, a.Ξ.on, a.Ξ.test⟩, a.𝔸, a.axes, a.image, a.divides, a.suit, pole⟩

def Clears : Prop := a.Θ.y.1 ∈ X.self.all.sec ↑(a.Θ.Φ - T.deg 1)

theorem exists_clears (b : Λ.AdaptedRay n) (c : B.Cell tripleUltrafilter) (legs : AreLegs u v T) (pos : 0 ≤ (u + v).1) (same : b.Θ.z = a.Θ.z) (short : b.Θ.Φ + (u + v) = a.Θ.Φ) :
    ∃ y mem pole, (a.changeRoot (y := y) mem pole).Clears := by
  obtain ⟨k, φ, e⟩ := legs 1 1
  rw [Nat.cast_one, one_smul, one_smul, ← Prod.one_eq_mk] at e
  have e' : (X.val k · (-φ)) = (u + v - T.deg 1).1 := funext fun p => by rw [map_neg, congrFun e p]; simp
  have p := Products.Lat.unit_mem X.self e'.le; have q := Products.Lat.unit_mem X.self e.le
  have one : Products.Lat.unit X.self (-φ) * Products.Lat.unit X.self φ = 1 := by rw [← Products.Lat.unit_add, neg_add_cancel, Products.Lat.unit_zero]
  generalize Products.Lat.unit X.self (-φ) = x, Products.Lat.unit X.self φ = x' at p q one
  have mem : (b.Θ.y * x).1 ∈ X.self.all.sec ↑(a.Θ.Φ - a.Θ.z - T.deg 1) := by
    rw [show a.Θ.Φ - a.Θ.z - T.deg 1 = b.Θ.Φ - b.Θ.z + (u + v - T.deg 1) by rw [← short, same]; abel]; exact X.self.all.mul b.Θ.mem.2 p
  refine ⟨b.Θ.y * x, ⟨b.Θ.mem.1.mul (.of_mul_eq_one _ one), X.self.sec_le (sub_le_self _ (T.nonneg zero_le_one)) mem⟩, ?_,
    X.self.sec_le (sub_le_sub_right (sub_le_self _ a.Θ.le.1) _) mem⟩
  have := Inner.Poles.mul _ (Inner.Poles.mul _ ((isOpen_base Λ.R).mem c) (Λ.inner.pole_unit N.splits (g := u + v - T.deg 1) (x := rooted Y x) (y := rooted Y x')
    (e' ▸ Limit.Divisors.unit_mem (X.unit k (-φ))) ((Generic.intoGround Y H).map.mem p) (by rw [neg_sub]; exact (Generic.intoGround Y H).map.mem q)
      (((Diagonal.PartialClassEmbedding.ground Y).map_mul ..).symm.trans ((congrArg (Diagonal.PartialClassEmbedding.ground Y ·.1) one).trans (map_one _))))) b.pole
  convert this using 1
  · rw [← short, same]; abel
  rw [mul_one]; exact Subtype.ext ((Diagonal.PartialClassEmbedding.ground Y).map_mul ..)

theorem Clears.isOwnRay {a : Λ.AdaptedRay n} [NeZero n] (clears : a.Clears) (three : 2 < d) (legs : AreLegs u v T) {e e₀} {t : ℕ} (zero : Slant X 0 u.1 v.1 e₀) (slant : Slant X g.1 u.1 v.1 e)
    (ray : a.Θ.Φ = g + t • (u + v)) (pos : 0 < X.vol ↑(ω.step • h)) : Fibres.Finer.FibreRefinement.IsPencilRay T a.Ξ.ray u v := by
  have step : a.Ξ.ray.𝔹.h = ω.step • h := (congrArg (·.h) a.axes).trans a.𝔸.deg
  have am : Transport.IsAmple (Y.all.rich H) a.Ξ.ray.𝔹.h := a.Θ.ample.1
  have := zero.nonneg
  have nonneg {a : Deg H} (k : Cvx a.1) : 0 ≤ X.vol a := ENNReal.toReal_nonneg.trans_eq ((Summit.Free.dim_module (Y := X.self) (pos := one_pos) k).trans (one_mul _))
  refine ⟨legs, ⟨_, by simpa only [smul_zero] using zero.shrink (t := e₀ + 1) (by positivity), (div_le_iff₀ (by positivity)).2 (by linarith)⟩,
    Fibres.Finer.FibreRefinement.sec_eq_bot (fun w p => le_antisymm ?_ (nonneg (T.isConvex p))) am.nef (step ▸ pos), ?_, fun w => ?_, 
    ⟨(rooted Y <| a.𝔸.x ·), by rw [step]; exact a.divides Y, fun i => ?_⟩, Λ.bed.big⟩
  · obtain ⟨k, x, y⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop w.1).and (eventually_ge_atTop w.2))).exists
    obtain ⟨_, φ, e⟩ := legs k k
    have first := Fibres.Finer.FibreRefinement.IsLeg.nsmul (f := u) k (slant.legs _ (.head _)); have second := Fibres.Finer.FibreRefinement.IsLeg.nsmul (f := v) k (slant.legs _ (.tail _ (.head _)))
    refine (Model.Effective.vol_le (B := (k • u + k • v).1) (.of_convex ?_) (T.isConvex p) (first.isConvex.add second.isConvex)).trans (Ends.vol_legs three first second)
    rw [← Submodule.coe_sub, show k • u + k • v - T.deg w = T.deg (((k : ℝ), (k : ℝ)) - w) + -(T.deg (k, k) - (k • u + k • v)) by rw [map_sub]; abel]
    exact (T.isConvex (sub_nonneg.2 ⟨x, y⟩)).add ((congrArg (Cvx <| -·) e).mp (Limit.Divisors.unit_mem (neg_mem (X.unit _ φ))))
  · obtain ⟨k, one, -, le⟩ := ((eventually_ge_atTop (1 : ℝ)).and (am.eventually (T.deg 1))).exists
    have k0 := one_pos.trans_le one
    have deg : T.deg (k⁻¹, k⁻¹) = k⁻¹ • T.deg 1 := by rw [← map_smul]; simp [Prod.one_eq_mk]
    have p : 0 ≤ (T.deg (k⁻¹, k⁻¹)).1 := T.nonneg ⟨(inv_pos.2 k0).le, (inv_pos.2 k0).le⟩
    have val : Y.all.value ((Y.all.cox H).form (T.deg (k⁻¹, k⁻¹))).x = 1 := (congrArg Y.all.value (ite_eq_left p)).trans (value_of (Y.all.one p))
    obtain ⟨x, mem, e⟩ := a.Ξ.ray.pole.exists_inv 1
    rw [pow_one] at e; rw [one_smul] at mem
    refine ⟨k⁻¹, inv_pos.2 k0, ?_, val ▸ one_mem _, x * a.Ξ.ray.y, (congrArg (x * a.Ξ.ray.y ∈ a.Ξ.ray.pole.away.sec ·.1) (show -a.Θ.Φ + (a.Θ.Φ - T.deg (k⁻¹, k⁻¹)) = -T.deg (k⁻¹, k⁻¹) by abel)).mp
      (a.Ξ.ray.pole.away.mul mem (a.Ξ.ray.pole.le (Y.sec_le (sub_le_sub_left ?_ _) ((Generic.intoGround Y H).map.mem clears)))), by erw [val, one_mul]; exact e⟩
    · rw [deg, show a.Ξ.ray.𝔹.h - k⁻¹ • T.deg 1 = k⁻¹ • (k • a.Ξ.ray.𝔹.h - T.deg 1) by match_scalars <;> field_simp]; exact Limit.IsConvex.const_mul le (inv_pos.2 k0).le
    rw [deg]; exact fun p => mul_le_of_le_one_left (T.nonneg zero_le_one p) (inv_le_one_of_one_le₀ one)
  · rw [show w • a.Ξ.ray.Φ = Fibres.Finer.FibreRefinement.twists g u v (w • ((1, t, t) : ℝ × ℝ × ℝ)) by
      rw [map_nsmul, show a.Ξ.ray.Φ = _ from ray]; simp [Fibres.Finer.FibreRefinement.twists, Nat.cast_smul_eq_nsmul, add_assoc]]
    exact slant.exists_effective legs (nsmul_nonneg (by simp [Prod.le_def]) w)
  rw [step]
  exact (congrArg (Generic.intoGround Y H).map.alg ((congrArg (·.x i) a.axes).trans (congrArg (· i |>.1) a.𝔸.cen))).trans ((Generic.intoGround Y H).map.alg_of (a.𝔸.mem i))

end Term.RegularPieceModule.AdaptedRay
end FormsAsCovers.Summit.Prime
