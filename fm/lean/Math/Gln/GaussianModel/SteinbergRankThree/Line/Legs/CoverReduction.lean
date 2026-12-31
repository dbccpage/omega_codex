import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.Theta.LimitInequalities

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology Maass Maass.Legs Maass.Legs.Theta

variable {L L' k : Lin} [World L] [World L'] [Tensor k] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {𝒱 : Ultrafilter ℕ}
  (ψ : PartialFieldEmb N.field L') (hat : Point (FieldUltrapower 𝒱 L') k) {R : Set Site} {X Y : ℕ → L.Sub Unit} {r : ℝ}

def lower {α : Type} [Finite α] (X : ℕ → L.Sub α) : k.Sub α := hat (ulim 𝒱 fun m => ψ (X m))

def leg {emb : PartialFieldEmb N.field k} (low : ∀ ⦃α : Type⦄ [Finite α] ⦃X : L.Sub α⦄, N.field X → (lower ψ hat fun _ => X) = emb X) (w : ℕ → Z) : CoverPoint N k where
  toFun X := lower ψ hat fun m => N.act (w m) X
  le := N.act.constants_le
  rk_eq x := (hat.rk_eq _).trans (rk_ultralimit_eq (by simp [x, N.act.mem]))
  le_comap {_ _ _ _ f X Y} a b l := hat.le_comap <| by
    rw [← ultralimit_comap]
    refine ultralimit_mono₄ (.of_forall fun m => ?_)
    let φ := ψ.comp (N.act (w m)) fun _ _ _ => N.act.mem _
    exact (φ.mono a (N.field.comap b) l).trans (φ.map_comap _ b).le
  map_perm g _ x := by simp only [lower, PartialFieldEmb.map_perm _ g x, ψ.map_perm g (N.act.mem _ x), ultralimit_perm, hat.map_perm]
  map_map f _ n := by
    have x := N.act.constants_le n
    simp only [N.act.const _ n, N.act.const _ (Neutral.map n), low x, low (N.field.map x), emb.map_map f x]

variable {ψ hat} (x : ∀ m, N.field (X m)) (y : ∀ m, N.field (Y m))
include x

theorem on_lower (o : ∀ m, On R (X m)) : On R (lower ψ hat X) := on_red (.of_forall fun m => ψ.on (x m) (o m))

theorem rk_lower_le (h : ∀ᶠ m in 𝒱, rk (X m) ≤ r) : rk (lower ψ hat X) ≤ r :=
  le_of_tendsto (tendsto_rk_red hat _) (by simpa only [ψ.rk_eq (x _)])

include y

theorem excess_lower_le_of_eventually (h : ∀ᶠ m in 𝒱, exc (X m) (Y m) ≤ r) : exc (lower ψ hat X) (lower ψ hat Y) ≤ r :=
  excess_reduction_le_of_tendsto tendsto_const_nhds (h.mono fun m => (ψ.exc_apply_apply (x m) (y m)).trans_le)

theorem dist_lower_le (h : ∀ᶠ m in 𝒱, dist (X m) (Y m) ≤ r) : dist (lower ψ hat X) (lower ψ hat Y) ≤ r :=
  (hat.dist_le ..).trans (le_of_tendsto (tendsto_dist_ultralimit ..) (h.mono fun m => (ψ.dist_eq (x m) (y m)).trans_le))

theorem lower_sup (a : ∀ m, On R (X m)) (b : ∀ m, On Rᶜ (Y m)) : (lower ψ hat fun m => X m ⊔ Y m) = lower ψ hat X ⊔ lower ψ hat Y := by
  simp only [lower, ψ.map_sup (x _) (y _)]
  exact (red_sup (.of_forall fun m => ψ.on (x m) (a m)) (.of_forall fun m => ψ.on (y m) (b m))).symm

end SteinbergRankThree.Line
