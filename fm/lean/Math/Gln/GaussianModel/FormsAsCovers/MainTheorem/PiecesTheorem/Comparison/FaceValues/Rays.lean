import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.RayRoot
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.LiftOfRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GroundRingAxes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Yoneda Tests.Filtration
open Fibres.Finer.FibreRefinement (AreLegs Slant)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P F : Type} [Limit.Divisors P] [OpField F] {d s n : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {𝕊 : Exchange Y.C F}
  {T : NearSectionPair H 𝕊} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Term.Windows} {o h g u v : Deg H} {V : Term.Piece N Z ω o h s} {j : Y.C →ₒ B.E}
  {Λ : Term.RegularPieceModule V j}
namespace Term.RegularPieceModule.AdaptedRay
variable (a : Λ.AdaptedRay n)

structure IsAdmissibleRay {m} (Θ : Strong.Ray Y H m) (u v : Deg H) : Prop where
  same : Θ.z = a.Θ.z ∧ Θ.W = a.Θ.W ∧ Θ.Φ = a.Θ.Φ ∧ Θ.y = rooted Y a.Θ.y
  ready : Λ.inner.IsReady N.splits j Θ
  own : Fibres.Finer.FibreRefinement.IsPencilRay T Θ u v
  supportCondition (i : ℕ) : letI W := (Θ.β * (i + 1)) • Θ.W; 0 ≤ W.1 ∧ Transport.Dom (Y.all.rich H) ((Generic.reach d : ℝ)⁻¹ • Θ.D.h i) W

set_option maxHeartbeats 800000 in
theorem Clears.exists_ray {a : Λ.AdaptedRay n} (clears : a.Clears) (own : Fibres.Finer.FibreRefinement.IsPencilRay T a.Ξ.ray u v) (c : B.Cell tripleUltrafilter) {β m} (wide : Generic.reach d ≤ m)
    (suit : Sites.IsSuited a.Θ.z a.Θ.W a.Θ.Φ Λ.R β) (cz : Cvx a.Θ.z.1) (am : Transport.IsAmple (Y.all.rich H) g) (eff : ∃ δ > (0 : ℝ), δ • H.1 ≤ g.1) {t : Generic.Test (Y.all.axes H)}
    (three : 2 < d) (pos : 0 < X.vol g) (unit : ∀ (b : ℕ) k, Cvx (k - g).1 → Lift.IsUnitTest (Y.all.rich H) (Generic.kind Y a.Θ.z (b • a.Θ.W)) k t) :
    ∃ Θ : Strong.Ray Y H m, (Θ.𝔹.h = g ∧ Θ.β = β ∧ Θ.D.t = t) ∧ a.IsAdmissibleRay Θ u v := by
  have nonneg {a : Deg H} (k : Cvx a.1) : 0 ≤ X.vol a := ENNReal.toReal_nonneg.trans_eq ((Summit.Free.dim_module (Y := X.self) (pos := one_pos) k).trans (one_mul _))
  obtain ⟨⟨_, slant, -⟩, legs⟩ := And.intro own.slant own.legs
  obtain ⟨𝔹, divides⟩ := Ends.Scalars.exists_divides (X := X) (h := g) am
  obtain ⟨⟨𝔸, x, rfl, mem, cen⟩, image⟩ := 𝔹.exists_image Y am
  have ample (w : ℕ) : Transport.IsAmple (Y.all.rich H) (𝔸.h + w • a.Θ.Φ) := am.imp fun _ => .imp_right fun k => add_sub_right_comm 𝔸.h .. ▸ add_mem k (nsmul_mem suit.dom.nef w)
  have small (b) := Generic.small_kind (z := a.Θ.z) am.nef suit.dom cz (Generic.reach_pos d) wide b
  replace unit (b w : ℕ) := unit b (𝔸.h + w • a.Θ.Φ) (by rw [add_sub_cancel_left]; exact nsmul_mem suit.dom.nef w)
  let D : Generic.Scale ℕ (Y.all.rich H) := ⟨hyperfilter ℕ, fun i => 𝔸.h + (m * (β * (i + 1))) • a.Θ.Φ, fun i => Generic.kind Y a.Θ.z ((β * (i + 1)) • a.Θ.W), t, Transport.Frame.moves Y H,
    fun _ => ample _, fun _ => small _, fun _ => (unit ..).natural,
    fun _ p => .of_forall fun _ _ _ _ _ _ c has _ => le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ((unit _ _).le has) c.2) p.le⟩
  refine ⟨⟨D, 𝔸, a.Θ.z, a.Θ.W, a.Θ.Φ, β, ⟨rfl, fun _ => rfl, fun _ => rfl⟩, a.Θ.le, a.Θ.cvx, a.Ξ.ray.y, a.Ξ.ray.mem, ⟨am, eff⟩, fun k i => (‹Transport.Same (Y.all.axes H) 𝔸›.1 i).elim fun _ m =>
    Strong.pow_mem_of (𝔹 := 𝔸) ((Y.all.axes H).central i) m fun j => ⟨k, Ideal.subset_span ⟨j, rfl⟩⟩, fun i => ⟨x i, congr(Y.all.value ($cen i).1).trans (Tests.Filtration.value_of (mem i))⟩⟩,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_, ⟨own.legs, own.slant, Fibres.Finer.FibreRefinement.sec_eq_bot (fun w p => le_antisymm ?_ (nonneg (T.isConvex p))) am.nef pos, ?_, own.eff,
      ⟨x, (congrArg (Products.Lat.Divides Y · _ _) image).mpr (divides Y).2,
      fun i => congr(($cen i).1)⟩, own.big⟩, fun i => ⟨nsmul_nonneg suit.nonneg _, (small _).1 _ rfl⟩⟩
  · exact Sites.IsSuited.isReady (by exact suit) c Λ.regular Λ.based a.pole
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
    · dsimp only; rw [deg, show 𝔸.h - k⁻¹ • T.deg 1 = k⁻¹ • (k • 𝔸.h - T.deg 1) by match_scalars <;> field_simp]; exact Limit.IsConvex.const_mul le (inv_pos.2 k0).le
    rw [deg]; exact fun p => mul_le_of_le_one_left (T.nonneg zero_le_one p) (inv_le_one_of_one_le₀ one)

end Term.RegularPieceModule.AdaptedRay
end FormsAsCovers.Summit.Prime
