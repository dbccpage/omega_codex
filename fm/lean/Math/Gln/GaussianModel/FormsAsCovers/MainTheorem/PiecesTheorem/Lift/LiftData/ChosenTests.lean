import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.StepsAndTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.PieceLift

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Main.Choices

open Prime.Lift Transport Filter Generic RamanujanBound
open Grand.Limit (IsConvex majorant)

variable {G : Given} (C : Choices G) [C.HasGrids]

set_option maxHeartbeats 800000 in
theorem opens_wall {s H} {supportCondition : Prime.Strong.ConcaveBand C s} {z W base Φ : Deg H} (opens : supportCondition.Opens C.top (C.place 0) z base) (ez : z.1 = C.fast ∘ C.place 0) (eW : W.1 = (C.bandData.B s ∘ C.place 0)⁺)
    (above : IsConvex (Φ - base).1) : letI u := opens.choose; (IsConvex u.1 ∧ IsConvex (Φ - u).1 ∧ IsConvex (u - W).1) ∧ z ≤ u ∧ IsConvex (Φ - z).1 := by
  obtain ⟨val, less, -⟩ := opens.choose_spec
  generalize opens.choose = u at val less
  obtain ⟨f⟩ := (Summit.Near.Top.lifting C 0).hom
  have band : IsConvex (-(C.bandData.B s ∘ C.place 0)) := f.isPull.convex (Prime.Strong.convex_base (C := C) s).1
  generalize C.bandData.B s ∘ C.place 0 = b at band val eW
  have wall : IsConvex (-b)⁺ := band.max (convex C.Top).Convex.zero_mem
  have cz : IsConvex z.1 := ez ▸ (Summit.Near.Top.plus_legs C).1.1
  have conv {u v : C.Top → ℝ} (k : IsConvex u) (e : u = v) : IsConvex v := e ▸ k
  have big : IsConvex (Φ - u).1 := conv (above.add less) (sub_add_sub_cancel Φ.1 base.1 u.1)
  exact ⟨⟨conv (wall.add cz) val.symm, big, conv (band.add cz) (show -b + z.1 = u.1 - W.1 by rw [val, eW, add_sub_right_comm, ← negPart_neg b, posPart_sub_negPart])⟩,
    val.ge.trans' (le_add_of_nonneg_left (posPart_nonneg _)), conv (big.add wall) (show Φ.1 - u.1 + (-b)⁺ = Φ.1 - z.1 by rw [val]; abel)⟩

set_option maxHeartbeats 3200000 in
theorem exists_turned (s : ℝ) (a : Fin 2 → signs) : ∃ (B : Option (Fin 2) → ℝ) (D : Fin 2 → C.T.P → ℝ), (∀ i, 0 < B i) ∧ (∀ i, IsConvex (D i)) ∧ ∀ᶠ H in Fibres.polars C.Top,
    (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ {Q} {F : C.Frame Q H} {E : Products.Lat.Stage F.frame} {𝒬 : Prime.Term.Query E} {I π D₁ D₂ z₁ z₂ β} {x : 𝒬.Spot}
      (Z : Prime.Interior.Sited I π D₁ D₂ z₁ z₂ β x) {n} {z W : Deg H} {r : Fin 2 → ℝ}, z.1 = C.fast ∘ C.place 0 → W.1 = (C.bandData.B s ∘ C.place 0)⁺ →
      (∀ i, 0 < r i ∧ Z.IsShaped n i (D i) (C.factorParameters a (some i)).lines (r i)) → letI ξ (i : Fin 2) := (Fibres.points (C.factorParameters a (some i)).lines).rename ((F.N n : ℝ) • ·)
      letI c (i) := cost C.dim (r i); letI Φ (i) := C.chosenFactorData s i (a i).1
      ∃ t₁ t₂ τ : Generic.Test (C.top.self.all.axes H), (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Sums C.top.self z (Φ 1).1 (ξ 1) (t₁ (R := R)) ∧
          Sums C.top.self z (Φ 0).1 (ξ 0) (t₂ (R := R)) ∧ Generic.Doubles C.top.self z (Φ 1).1 (ξ 1) (t₂ <| Tests.Cox.IsomorphismClass.out ·) (τ (R := R))) ∧
        (∃ L, Prime.Strong.IsFinite C.top.self L (Φ 1) (ξ 1) z W t₁) ∧
        TestTriple C.top (Φ 1) (Φ 0) z W (Z.stride n 1) (Z.stride n 0) t₁ t₂ τ (B (some 1) * c 1) (B (some 0) * c 0) (B none * cost C.dim (r 1 + r 0)) ∧
        TestTriple C.top (Φ 1) (Φ 0) z W (Z.stride n 1) (Z.stride n 0) (shifted t₁ (Z.turn n 1)) (shifted t₂ (Z.turn n 0)) (shifted (shifted τ (Z.turn n 0)) (Z.turn n 1))
          (B (some 1) * c 1 * c 1) (B (some 0) * c 0 * c 0) (B none * cost C.dim (r 1 + r 0) * c 0 * c 1) := by
  obtain ⟨B, D, pos, cv, tests⟩ := C.exists_sixPartsOrZero s a
  refine ⟨B, D, pos, cv, ?_⟩
  filter_upwards [tests, eventually_finite C.dim (C.chosenFactorData s 1 (a 1).1)] with H tests finite large _ F _ _ _ _ _ _ _ _ _ _ Z n z W r ez eW k
  obtain ⟨t₁, t₂, τ, sums, sixPartsOrZero⟩ := tests large (F.N n) ez eW
  obtain ⟨cz, pz⟩ : IsConvex z.1 ∧ 0 ≤ z.1 := ez ▸ (Summit.Near.Top.plus_legs C).1
  specialize sixPartsOrZero (Z.stride n) r (fun i => ⟨(k i).2.ample, (k i).1, (k i).2.round, (k i).2.lines⟩) (k · |>.2.strict)
  exact ⟨t₁, t₂, τ, fun R _ _ _ => (sums R).1, finite (t := t₁) eW cz pz (sixPartsOrZero.sees cz le_rfl).1 (k 1).2.lines ((k 1).2.ample.smul (k 1).1).nef fun R _ _ _ => (sums R).1.1, sixPartsOrZero,
    sixPartsOrZero.twist cz pz (k 1).2.ample (k 0).2.ample ⟨(k 1).1.le, (k 0).1.le⟩ (fun R _ _ _ => (sums R).2) (k 1).2.twist (k 0).2.twist⟩

end FormsAsCovers.Summit.Main.Choices
