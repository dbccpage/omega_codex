import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Lemmas
import Gln.Motives.AbelianVarieties.Shtukas.Chart.BetaFlags

set_option linter.unusedSectionVars false

namespace ShtukaTheory.Shtuka
open Filter TensorProduct

variable [StateTheory] [HeightAverageLaws] {I : Index}

theorem lowLattice_β (W : HeightedPlaceSystem) (R : Type) [CommRing R] [Adic R] (s : I → ℝ) : W.LowLattice (fun _ => W.β R) s :=
  ⟨Fibre.isLattice_β R, fun _ _ _ _ => .of_neutral (.of_forall fun _ => W.height_chart _ (Chart.isChart_digits R _ _))⟩

variable {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M] [Module.Finite R M]
  (W : HeightedPlaceSystem) [W.HasShtukas] {V : I → GalRep R O} {tr : O →ₗ[R] R} {s Δ : I → ℝ} {p : I → ℕ} {θ a : ℝ}
  (hV : Small V tr) (hs : ∀ i, 0 < s i)
include hV hs

theorem facts_β : Facts W V tr s fun _ => W.β R := HeightedPlaceSystem.HasShtukas.facts hV hs (lowLattice_β W R s)

theorem Z_trace : (W.generic I).Bdd (Z W V s) (fun _ => W.β R) (fun _ => tr) 0 :=
  have := hV.finite
  covec_Z.2 (facts_β W hV hs).trace

theorem Z_one : (W.generic I).Vec (Z W V s) (fun _ => 1) 0 :=
  have := hV.finite
  vec_Z.2 (facts_β W hV hs).unit

theorem Z_tfae (hp : Good V p) (hΔ : I.HasSize (Δ / s) 0) :
    ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ (z : I → O) (a : ℝ), List.TFAE [
      (W.fibre I ω Δ).Vec (Z W V s) z a,
      (W.fibre I ω Δ).Bdd (Z W V s) (Z W V s) (fun i => .mulLeft R (z i)) a,
      (W.fibre I ω Δ).Bdd (Z W V s) (Z W V s) (fun i => .mulRight R (z i)) a,
      (W.fibre I ω Δ).Bdd (Z W V s) (fun _ => W.β R) (fun i => formAt tr (z i)) a] := by
  have := hV.finite
  refine ((facts_β W hV hs).tfae hp hΔ).mono fun ω h z a => ?_
  rw [vec_Z, bdd_Z_Z, bdd_Z_Z, covec_Z]
  exact h z a

theorem Z_frob (hp : Good V p) (ha : I.SizeLE (fun i => p i) a) (hθ : 0 ≤ θ) (hΔ : I.HasSize (Δ / s) 0)
    (h : ∃ C : ℝ, ∀ᶠ i in I.𝒰, ∀ v : AlgebraicPrime, v.p.Prime → C ≤ v.p → v.p ∉ (V i).S → v.frob ∈ (V i).G →
      ∃ u : ℤ, tr ((V i).ρ v.frob) = u ∧ |(u : ℝ)| ≤ C * (v.p : ℝ) ^ θ) :
    HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).Vec (Z W V s) (fun i => (V i).ρ (W.frob (ω i))) (θ * a) :=
  have := hV.finite
  (((facts_β W hV hs).frob hp ha hθ hΔ.sizeLE h).and (.of_nearly (Z_tfae W hV hs hp hΔ))).mono
    fun _ ⟨x, y⟩ => (y _ _ _ (.head _) _ (by simp)).2 (covec_Z.2 x)

theorem Z_frob_zero (hp : Good V p) (ha : I.Negligible fun i => p i) (hΔ : I.HasSize (Δ / s) 0) :
    HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).Vec (Z W V s) (fun i => (V i).ρ (W.frob (ω i))) 0 :=
  have := hV.finite
  (((facts_β W hV hs).frob_zero hp ha hΔ.sizeLE).and (.of_nearly (Z_tfae W hV hs hp hΔ))).mono
    fun _ ⟨x, y⟩ => (y _ _ _ (.head _) _ (by simp)).2 (covec_Z.2 x)

variable {W} {Y : I → W.Boxes R M}

theorem Z_into {f : I → M →ₗ[R] O} (l : W.LowLattice Y s) (hΔ : I.HasSize (Δ / s) 0)
    (h : AtWindow W V fun ω =>
      (W.fibre I ω Δ).Bdd Y (fun _ => W.β R) (fun i => formAt tr ((V i).ρ (W.frob (ω i))) ∘ₗ f i) a) :
    (W.generic I).Bdd Y (Z W V s) f a := by
  have := hV.finite
  refine bdd_Z_right.2 ((facts_β W hV hs).into l hΔ (h.mono fun ω h => ?_))
  convert h using 2
  ext; simp

theorem Z_out [Module.Free R M] {f : I → O →ₗ[R] M} (l : W.LowLattice Y s) (hΔ : I.HasSize (Δ / s) 0)
    (h : AtWindow W V fun ω => (W.fibre I ω Δ).Vec Y (fun i => f i ((V i).ρ (W.frob (ω i)))) a) :
    (W.generic I).Bdd (Z W V s) Y f a := by
  have := hV.finite
  refine bdd_Z_left.2 ((facts_β W hV hs).out l hΔ (h.mono fun ω h => ?_))
  unfold Fibre.Vec at h
  convert h using 2
  ext; simp

end ShtukaTheory.Shtuka
