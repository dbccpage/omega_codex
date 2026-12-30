import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Thickness
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.ThicknessComparison

namespace FormsAsCovers.Summit.Model.Over
open GaussianFoundations.Laurent Grand.Limit RamanujanBound Filter Topology
open Language.Thick (coh)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {E : Y.Cx H}

local notation "𝐡" => Tests.Space.polar H

theorem IsThickComplex.exists_le (h : IsThickComplex E) (a j) {ε : ℝ} (p : 0 < ε) : ∃ δ > 0, ∀ b c : Deg H, Slight δ (b - a) → Slight δ (c - a) → ∀ s ∈ Y.all.sec ↑(c - b),
    IsUnit s → isoError ((coh j E).act b c (Y.all.of (c - b) s)) ≤ ε := (hasBasis_slight.eventually_iff.1 ((h a j).eventually_le_const p)).imp fun δ ⟨z, k⟩ =>
  ⟨z, fun b c x y s m u => by
    have := @k (b - a, c - a, s) ⟨x, y, by simpa using m, by linarith [isUnit_iff_rank.1 (u.map Y.fn)]⟩
    dsimp only at this
    rwa [sub_add_cancel, sub_add_cancel, sub_sub_sub_cancel_right] at this⟩

theorem IsThickComplex.narrow (h : IsThickComplex E) : (Y.narrow H).IsThickComplex E := fun j a => .of_forall fun t => by
  generalize a + t • (Y.all.axes H).h = a
  refine forall₂_and.1 fun ε p => eventually_and.1 ?_
  obtain ⟨δ, z, k⟩ := h.exists_le a j p
  filter_upwards [Ioo_mem_nhdsGT z] with θ o
  have sl {b : Deg H} (r : ℝ) (l : |r| ≤ δ) (e : b - a = r • (Y.all.axes H).h) : Slight δ (b - a) := e ▸ slight_smul l
  constructor <;> rintro _ ⟨s, ⟨m, u⟩, rfl⟩
  · have := k a (a + θ • (Y.all.axes H).h) (sl 0 (by grind) (by module)) (sl θ (by grind) (by module)) s (by rwa [add_sub_cancel_left]) u
    rw [isoError_eq, add_sub_cancel_left] at this
    change _ ≤ rank ((coh j E).act _ _ (Y.all.of (θ • (Y.all.axes H).h) s)) + _
    linarith [rank_le_tgt ((coh j E).act a (a + θ • (Y.all.axes H).h) (Y.all.of (θ • (Y.all.axes H).h) s))]
  · have := k (a - θ • (Y.all.axes H).h) a (sl (-θ) (by grind) (by module)) (sl 0 (by grind) (by module)) s (by rwa [sub_sub_cancel]) u
    rw [isoError_eq, sub_sub_cancel] at this
    change _ ≤ rank ((coh j E).act _ _ (Y.all.of (θ • (Y.all.axes H).h) s)) + _
    linarith [rank_le_src ((coh j E).act (a - θ • (Y.all.axes H).h) a (Y.all.of (θ • (Y.all.axes H).h) s))]

theorem IsThickComplex.along [NeZero d] (h : IsThickComplex E) {γ : Deg H} (p : 0 ≤ γ.1) : Infinity.Thickness.Thick (fun δ => (Y.all.cox H).form (δ • γ)) E :=
  Language.Thick.thick_along (comm := Language.Thick.commute_tower Y.tower) h.narrow (fun _ => Y.exists_central) p

end FormsAsCovers.Summit.Model.Over
