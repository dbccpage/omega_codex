import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.RoundFaceValue
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.Rays

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety
open FormsAsCovers.Summit.Fibres.Finer (IsTiedTo)
open FormsAsCovers.Summit.Fibres.Finer.FibreRefinement (DensityRay faceCostConst IsPencilRay AllFit)
open FormsAsCovers.Summit.Prime.Inner.Folding (AdaptedToRay eventually_bracket)
local notation "Cvx" => Grand.Limit.IsConvex

structure _root_.FormsAsCovers.Summit.Prime.Term.RegularPieceModule.AdaptedRay.IsLent {P F : Type} [Limit.Divisors P] [OpField F] {d s n : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
    [Grand.Variety.Consts Y.C F] [Grand.Variety.Serves Y.C F] {𝕊 : Yoneda.Exchange Y.C F} {T : Yoneda.NearSectionPair H 𝕊} {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {Z : Yoneda.Sites T A} {M : Y.Mod H}
    {K : Products.GradedSubmodules M} {ω o h} {V : Prime.Term.Piece Z K ω o h s} {j} {Λ : Prime.Term.RegularPieceModule V j} (aim : Λ.AdaptedRay n) (A' : B.Tame tripleUltrafilter) (c : B.Cell tripleUltrafilter) (u v g : Deg H) (β N : ℕ)
    (t : Summit.Generic.Test (Y.all.axes H)) (l : ℝ) (θ : ℕ → ℕ → Transport.Test H) : Prop where
  pos : 0 < l
  field : Nonempty (Algebra ℚ (Op A'.L)) ∧ ∃ φ : Op A'.L →ₒ Op A.L, ∀ x, A.ι (φ x) = A'.ι x
  consts (x) : j x ∈ B.consts
  fit : AllFit o T
  ray : ∃ Θ : Strong.Ray Y H N, (Θ.𝔹.h = g ∧ Θ.β = β ∧ ∀ (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] (E : (Y.all.axes H).Mod R), Θ.D.t E = l⁻¹ * t E) ∧ aim.IsAdmissibleRay Θ u v ∧
    (∀ m, Lift.IsUnitTest (Y.all.rich H) (Θ.D.κ m) (Θ.D.h m) Θ.D.t) ∧ IsTiedTo Z A' c Θ.D Θ.𝔹.h u v θ

set_option maxHeartbeats 800000 in
theorem eventually_faceValue_on_ray (d : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∃ (rows : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ {P ι : Type} [Limit.Divisors P] {X : Summit.Model P d} {H : (convex P).Convex}
    {F : Products.Lat.Frame ι X H} {W : Products.Lat.Stage F} {S : Products.Generic.Site W} {n : ι} {V : View S n} {A' : V.B.Tame tripleUltrafilter} [Algebra ℚ (Op V.A.L)]
    [∀ (c : V.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {o b g u v : Deg H} {U} {J : Face o (M := V.M) U V.Z} {θ a} {ω : DensityRay X (hyperfilter ℕ) g u v θ a} {γ y δ : ℝ} {p q : ℕ}
    (cv : Cvx b.1) {M : (W.Y n).Mod H} {K : Products.GradedSubmodules M} {w h s} {𝓥 : Prime.Term.Piece V.Z K w o h s} {j} {Λ : Prime.Term.RegularPieceModule 𝓥 j} {k} {aim : Λ.AdaptedRay k} {c β l}
    {t : Summit.Generic.Test ((W.Y n).all.axes H)}, aim.IsLent A' c u v g β N t l θ → V.Labels J ω b γ y δ → (∀ i, ∃ x y : ℕ, ω.u i + ω.p i = (q + 1) * 2 ^ x ∧ ω.u i = (p + 1) * 2 ^ y) →
    (∃ f : Λ.E.M ⟶ V.M, ∀ a, Function.Surjective (f.app a)) → (∀ {u y}, (Λ.inner.allPoles V.Z.splits).Mem u y → (J.inner.allPoles V.Z.splits).Mem u y) →
    ∀ {ρ : ℝ}, 0 < ρ → (∀ t ∈ Finset.Icc 1 rows, IsRound J.inner g (t • g + b) (ρ / C)) → ∀ᶠ m : ℕ in hyperfilter ℕ,
      letI κ := Summit.Generic.kind (W.Y n) aim.Θ.z ((β * (m + 1)) • aim.Θ.W); letI h := g + (N * (β * (m + 1))) • aim.Θ.Φ
      letI e := l * (C * (2 + a) * ρ + (3 * faceCostConst X * (a * max ρ γ) + δ))
      Lift.RoundingTestNear κ h ((J.inner.twist cv).module V.Z.splits c m) (t ·) ρ (l * y) e ∧ Lift.HasRounding κ h ((J.inner.twist cv).cone V.Z.splits c m) t ρ (l * y) e ∧
        Lift.IsUnitTest ((W.Y n).all.rich H) κ h fun _ _ _ _ E => l⁻¹ * t E := by
  filter_upwards [eventually_roundFaceValue d, eventually_gt_atTop 0] with N ⟨rows, C, one, main⟩ N0
  refine ⟨rows, C, one, ?_⟩
  rintro P ι _ X H F W S n V A' _ _ o b g u v U J θ a ω γ y δ p q cv M K w h s 𝓥 j Λ k aim c β l t ⟨l0, ⟨⟨_⟩, φ, val⟩, consts, fit, Θ, ⟨rfl, rfl, eq⟩, lends, unit, tied⟩ labels dyadic ⟨f, onto⟩
    poles ρ ρ0 round
  have := NeZero.of_pos N0
  refine (main cv labels dyadic Θ.on.filter rfl tied val lends.own fit f Λ.bed (Λ.eq ▸ 𝓥.isBed.2.1) onto lends.ready consts poles ρ0 one_pos (by simpa only [div_one] using unit) round).mono
    fun m k => ?_
  obtain ⟨k, _, _, _, ψ, M, E, cast, near, le⟩ := k
  replace k := k.mul l; replace le := mul_le_mul_of_nonneg_left le (abs_nonneg l); specialize unit m
  rw [← abs_mul, mul_sub] at le
  rw [show @Eq (Summit.Generic.Test ((W.Y n).all.axes H)) Θ.D.t fun _ _ _ _ E => l⁻¹ * t E by funext R _ _ _ E; exact eq R E] at unit
  simp only [Θ.on.kind, Θ.on.degree, lends.same, eq, mul_inv_cancel_left₀ l0.ne', abs_of_pos l0, one_add_one_eq_two] at k cast near le unit
  exact ⟨k, ⟨_, _, _, ψ, M, E, cast, near, le⟩, unit⟩

end FormsAsCovers.Summit.Prime.Interior
