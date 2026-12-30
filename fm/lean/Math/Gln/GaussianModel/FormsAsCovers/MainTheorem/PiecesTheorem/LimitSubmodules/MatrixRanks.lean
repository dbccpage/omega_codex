import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.LocalMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.TwistInequalities
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.InnerMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along

variable {F Ω P ρ : Type} [OpField F] [OpField Ω] [Divisors P] [Fintype ρ] [DecidableEq ρ] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F]
  {S : Exchange Y.C F} {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {E : Term Y H} {o : Deg H} {l : ρ → ℕ}
  {σ : Scaled (Y := Y) (Products.GradedSubmodules.quot Z) N o (l · • E.h)} {m : ℝ} {φ : F →ₒ Ω}

theorem Term.Twists.sees_below (W : E.Twists σ m) (ne : m ≠ 0) (Γ : Standard S φ T.reserved) (clears : T.Clears) (pencils : T.HasPencils) (big : X.IsBig H) (liftingCondition : IsFed M)
    {c : Deg H} {L : Flat fun _ => σ.Q} {n : Deg H → ℕ} (R : ∀ a : Deg H, Limit.IsConvex a.1 → N.Row L (a + (o - c)) (n a)) (cv : Limit.IsConvex (o - c).1)
    : Interior.Sees (Y := Y) (Products.GradedSubmodules.quot Z) (Sites.inner R) (E.g · - c) (E.μ · / m) := fun α β _ _ a b s p q mem => by
  classical
  have high (v j i) : s j i ∈ Y.all.sec ↑(b j + (o - c) + T.deg v - (a i + (o - c) + T.deg v)) := by simpa only [add_sub_add_right_eq_sub] using mem j i
  let f (v) : T.Rows L (a · + (o - c)) v →ₗ[Y.flat.Cᵐᵒᵖ] T.Rows L (b · + (o - c)) v := nearSectionBlockMap L.wide (fun _ => .id) (a · + (o - c) + T.deg v) (b · + (o - c) + T.deg v) (Y.steady <| s · ·)
  have val (v x j) : f v x j = ∑ i, Free.act L _ _ (Y.steady (s j i)) (x i) := nearSectionBlockMap_apply L.wide ..
  have rank (v) : blockRank σ.Q (a · + (o - c) + T.deg v) (b · + (o - c) + T.deg v) (fun j i => Y.all.of (b j - a i) (s j i)) = mass (f v).range :=
    .trans (by simp only [blockRank, Model.block, sectionBlockMap, Over.mul, add_sub_add_right_eq_sub]; rfl) <| tendsto_nhds_unique tendsto_const_nhds
      (Lim.tendsto_len (A := plainLim L big σ.taut) (p := fun _ => .id) (Q := fun _ => .id) (fun _ _ => rfl) (fun j i _ => high v j i) (steady_mem <| high _ · ·))
  have gen (j) := (R _ (q j)).generates.tendsto_dim (R _ (q j)).1.1
  have k := (pencils.spans (a := (b · + (o - c))) ((liftingCondition.quot Z).multiple σ.multiple σ.taut.1) L fun j => (q j).add cv).grows_of gen (N := (f · |>.range)) (by
      rintro v w z k _ ⟨_, ⟨x, rfl⟩, rfl⟩
      replace k (c : Deg H) : Y.steady z ∈ Y.wideSec ↑(c + T.deg w - (c + T.deg v)) := steady_mem (by rwa [add_sub_add_left_eq_sub, ← map_sub])
      refine ⟨fun i => Free.act L _ _ (Y.steady z) (x i), funext fun j => ?_⟩
      rw [NearSectionPair.on_scalar, val, val, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Free.act_act L (k _) (steady_mem (high ..)), Free.act_act L (steady_mem (high ..)) (k _), ← map_mul, ← map_mul, Subring.mem_center_iff.1 z.2])
    ((Sites.tendsto_blockRank Γ clears big σ.taut R p q fun j i => ⟨p i, q j, fun _ => mem j i⟩).congr fun _ => by rw [rank])
  replace k := (Tendsto.comp k W.large).div (W.unit.div_const m) (div_ne_zero ne ne)
  rw [div_self ne, div_one] at k
  refine k.congr' ((W.eq.and (W.unit.eventually_ne ne)).mono fun i ⟨e, z⟩ => ?_)
  dsimp only [Pi.div_apply, Function.comp]
  rw [← rank, σ.multiple, mul_div_right_comm, mul_div_assoc _ (E.μ i), mul_div_mul_left _ _ (left_ne_zero_of_mul z)]
  simp only [add_assoc, blockRank_shift _ (g' := E.g i - c) (g := o - c + T.deg (whole (W.v i))) (Set.mem_of_eq_of_mem (by abel) e)]

theorem Term.Twists.sees (W : E.Twists σ m) (ne : m ≠ 0) (Γ : Standard S φ T.reserved) (clears : T.Clears) (pencils : T.HasPencils) (big : X.IsBig H) (liftingCondition : IsFed M)
    (cv : Limit.IsConvex o.1) : Interior.Sees (Y := Y) (Products.GradedSubmodules.quot Z) (Sites.inner σ.R) E.g (E.μ · / m) := by
  have k {o'} (e : o - 0 = o') {n : Deg H → ℕ} (R : ∀ a : Deg H, Limit.IsConvex a.1 → N.Row σ.L (a + o') (n a)) :
      Interior.Sees (Y := Y) (Products.GradedSubmodules.quot Z) (Sites.inner R) (E.g · - 0) (E.μ · / m) := by subst e; exact W.sees_below ne Γ clears pencils big liftingCondition R (by rwa [sub_zero])
  simpa only [sub_zero] using k (sub_zero o) σ.R

end FormsAsCovers.Summit.Prime.Ends
