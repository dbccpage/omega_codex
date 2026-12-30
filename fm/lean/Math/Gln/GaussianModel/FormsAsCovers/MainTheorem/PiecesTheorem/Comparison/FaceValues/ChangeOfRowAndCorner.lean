import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.ValueOnRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.ChangeOfRow
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.TwoCorners

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety
open FormsAsCovers.Summit.Fibres.Finer (IsTiedTo)
open FormsAsCovers.Summit.Fibres.Finer.FibreRefinement (DensityRay faceCostConst IsPencilRay AllFit)
open FormsAsCovers.Summit.Prime.Inner.Folding (AdaptedToRay eventually_bracket)
local notation "Cvx" => Grand.Limit.IsConvex

set_option maxHeartbeats 800000 in
theorem eventually_faceValue_change_row (d : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∃ (rows : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ {P ι : Type} [Limit.Divisors P] {X : Summit.Model P d} {H : (convex P).Convex}
    {F : Products.Lat.Frame ι X H} {W : Products.Lat.Stage F} {S : Products.Generic.Site W} {n : ι} {V : View S n} {A' : V.B.Tame tripleUltrafilter} [Algebra ℚ (Op V.A.L)]
    [∀ (c : V.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {o b g u v : Deg H} {U} {J : Face o (M := V.M) U V.Z} {θ a} {ω : DensityRay X (hyperfilter ℕ) g u v θ a} {γ y δ : ℝ} {p q : ℕ}
    (cv : Cvx b.1) {M : (W.Y n).Mod H} {K : Products.GradedSubmodules M} {w h s} {𝓥 : Prime.Term.Piece V.Z K w o h s} {j} {Λ : Prime.Term.RegularPieceModule 𝓥 j} {k} {aim : Λ.AdaptedRay k} {c β l}
    {t : Summit.Generic.Test ((W.Y n).all.axes H)}, aim.IsLent A' c u v g β N t l θ → V.Labels J ω b γ y δ → (∀ i, ∃ x y : ℕ, ω.u i + ω.p i = (q + 1) * 2 ^ x ∧ ω.u i = (p + 1) * 2 ^ y) →
    (∃ f : Λ.E.M ⟶ V.M, ∀ a, Function.Surjective (f.app a)) → (∀ {u y}, (Λ.inner.allPoles V.Z.splits).Mem u y → (J.inner.allPoles V.Z.splits).Mem u y) →
    ∀ {ρ : ℝ}, 0 < ρ → (∀ t ∈ Finset.Icc 1 rows, IsRound J.inner g (t • g + b) (ρ / C)) →
    ∀ {r x e o' z : Deg H} (J' : Face o' (M := V.M) U V.Z) (ce : Cvx e.1), (J.inner.allPoles V.Z.splits).Mem z 1 → z + o = e + o' → Cvx r.1 → Cvx x.1 → r ≤ b ∧ r ≤ x →
    (∀ t ∈ Finset.Icc 1 (Summit.Generic.reach d), Lift.Loses J.inner (t • g + r) (t • g + b) (ρ / 2) ∧ Lift.Loses J.inner (t • g + r) (t • g + x) (ρ / 2)) → ∀ᶠ m : ℕ in hyperfilter ℕ,
      Lift.RoundingTestNear (Summit.Generic.kind (W.Y n) aim.Θ.z ((β * (m + 1)) • aim.Θ.W)) (g + (N * (β * (m + 1))) • aim.Θ.Φ) (((J'.inner.twist ce).module V.Z.splits c m).twist x) (t ·) ρ (l * y)
        (l * (C * (2 + a) * ρ + (3 * faceCostConst X * (a * max ρ γ) + δ) + 2 * (Summit.Generic.Scale.slack d + 1) * ρ)) := by
  filter_upwards [eventually_faceValue_on_ray d, eventually_gt_atTop 0] with N ⟨rows, C, one, main⟩ N0
  refine ⟨rows, C, one, ?_⟩
  intro P ι _ X H F W S n V A' _ _ o b g u v U J θ a ω γ y δ p q cv M K w h s 𝓥 j Λ k aim c β l t lent labels dyadic onto poles ρ ρ0 round r x e o' z J' ce corner eq cr cx le loses
  obtain ⟨Θ, ⟨rfl, rfl, -⟩, lends, -⟩ := lent.ray
  have suits := aim.suit.suits Λ.regular c aim.pole
  have ch : Cvx Θ.𝔹.h.1 := Weak.isConvex_of_ample Θ.ample.1
  filter_upwards [main cv lent labels dyadic onto poles ρ0 round,
    Lift.eventually_moved c (poles suits.pole.1) (poles suits.unit.1) suits.unit.2 ch cr cv cx le ρ0 (half_lt_self ρ0) loses] with m ⟨_, rounding, unit⟩ moved
  have am := Θ.D.ample m; have small := Θ.D.small m
  simp only [Θ.on.kind, Θ.on.degree, lends.same] at am small
  have room : Cvx (Θ.𝔹.h + (N * (Θ.β * (m + 1))) • aim.Θ.Φ - aim.Θ.z).1 := by
    obtain ⟨i, e⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos N0 (Nat.mul_pos lends.ready.suit.choose_spec.pos m.add_one_pos))
    rw [e, succ_nsmul, ← add_assoc, add_sub_assoc]
    exact (ch.add (Products.Rough.convex_nsmul aim.Θ.cvx i)).add (Inner.Poles.isConvex _ suits.rest)
  replace moved := moved am small room lent.pos unit rounding
  refine fun _ _ a b => (Lift.RoundingTestNear.forth (δ := 0) (η := ρ) ((congrArg (Lift.RoundingTestNear _ _ _ _ · _ _) (zero_add ρ)).mpr moved) (J.casts_corner J' Λ.bed.deep corner eq ce c m fun _ i =>
    Limit.IsConvex.add (FormsAsCovers.Summit.Prime.Lift.window_nef (A := (W.Y n).all.rich H) am.nef (fun _ e => by
      rw [Set.mem_singleton_iff.1 e]; exact ⟨Inner.Poles.isConvex _ suits.unit.1, room⟩) i).1 cx) le_rfl a b).trans_eq (by ring)

end FormsAsCovers.Summit.Prime.Interior
