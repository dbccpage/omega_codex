import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CoverSquare

namespace FormsAsCovers.Summit.Near.Volume
open Filter Topology FormsAsCovers.Tests FormsAsCovers.Tests.Global NumberField Fibres
open Grand (HasField Fld frank Arith)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (graph step IsGauss)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open GaussianFoundations (Lin World)
open GaussianFoundations.Ideles (Place)
open Twin (π)

variable {L : Lin} [World L] [Arith L] {n N m : ℕ} [HasField n] [NeZero n] [NeZero N] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {F : Total.Surface L n} (X : Total 𝓖 𝓗 F) {β : Type} {b : X.P → β} (S : Square b m) {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ}
  {r u v : ℝ → ℝ} {η : ℝ} {W : Twin b → ℝ}

open Grand in
theorem hasNumbers : @Graph.Covered.Seen.HasNumbers n _ X.P X.coverPlaces (𝓖.shtukas X.rank).numbers := by
  obtain ⟨c, pos, e⟩ := X.variety.restrict
  refine ⟨c⁻¹, fun j D t => (eq_inv_mul_iff_mul_eq₀ pos.ne').2 ((LinearMap.congr_fun e _).symm.trans ?_)⟩
  refine Eq.trans ?_ ((X.places.computes fun i => ((t i).comp (-.id _)).comp (-(AddMonoidHom.inl (Graph.Joint n) (ℕ →₀ ℝ)).comp (.inl ..))).symm.trans ?_)
  · refine congrArg X.variety.numbers.num ?_
    simp only [AlgHom.toLinearMap_apply, map_prod, Chow.map_of _ (t _), Chow.map_of _ ((t _).comp _)]
  congr! 5 with _ _ p; ext ψ
  exact Eq.trans (by simp [Period.Over.val, Graph.Pair.val]) (Eq.refl ((X.place p).1.chain.val ψ))

theorem exists_true_profile (det : ∀ {p q}, b p = b q → (X.place p).1.det = (X.place q).1.det) {U} (ind : S.Independent U)
    (base : ∀ φ, (fun p => (X.place p).1.det.val φ) ∈ U) (tame : IsTame N φ) {x t} (ne : φ x ≠ 0) (pos : -RamanujanBound.Change.detPos x = t)
    (band : OnBand (fun y : Twin b => (X.place (π 0 y)).1) η W)
    (low : ∃ δ > 0, ∀ᶠ s in 𝓝 t, ∀ y : Twin b, letI q := (X.place (π 0 y)).1; q.chain.z = 0 → q.chain.zp N = 0 → δ * graph q.det s ≤ W y)
    (hr : IsBump r t) (hu : IsBump u t) (hv : IsBump v t) (near : ∀ t, r t ≠ 0 → |t| ≤ 1 / 5) :
    ∃ Ψ : ℝ → ℝ, Continuous Ψ ∧ (0 ≤ Ψ ∧ ∀ s, r * (u <| · - s) = 0 → Ψ s = 0) ∧ 0 < Ψ 0 ∧ ∀ {Q : Type} [Divisors Q] {ρ : Q → Twin b} {d} [NeZero d] {𝔭 : Place (Fld n)},
      letI pr i q := (X.place (π i (ρ q))).1
      Exact.Pulls ρ → (∀ i, IsFamily (pr i)) → ↑N ∉ 𝔭.asIdeal → ∀ (a : ℂ) (s : ℝ), (∀ t, u (t - s) ≠ 0 → |t| ≤ 1 / 4) → (∀ t, v (t - s) ≠ 0 → |t| ≤ 1 / 4) →
        ∀ᶠ T in theories Q d, ∀ ⦃B χ O κ⦄, T.IsTest (fun _ => True) B χ → Counts ρ S χ O κ →
          ∑ i ∈ {1, Complex.I}, ∑ j ∈ {1, Complex.I}, number (pr 0) (pr 1) T 𝔭 (W ∘ ρ) (weight N φ (i * r ·)) (weight N φ fun t => a * i * u (t - s))
            (weight N φ (j * r ·)) (weight N φ fun t => a * j * v (t - s)) χ O = κ * step 𝔭 * a.re ^ 2 * Ψ s :=
  letI := X.coverPlaces
  let ⟨Ψ, a, b, c, h⟩ := exists_profile (n := n) S ⟨X.places.chains, X.places.dets, X.good⟩ X.rank det ind base _ (hasNumbers X) tame ne pos band low hr hu hv near
  ⟨Ψ, a, b, c, fun p f => h ⟨det, p, f⟩⟩

end FormsAsCovers.Summit.Near.Volume
