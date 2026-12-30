import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.NormBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.TameSheaves

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness
open Transport Fine
open Grand.Limit (Divisors IsConvex)

theorem Factor.IsGood.difference {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H} {F : Robustness.Factor X} {S : Robustness.Scale I H} {h Z : Deg H} {β a Δ ε ρ}
    (k : F.IsGood S h Z β a Δ ε) (m : ρ ∈ β) (pos : 0 ≤ Δ) (c : IsConvex h.1) (c' : IsConvex (ExactTestTheory.relabel ρ h).1) (cZ : IsConvex Z.1) :
    F.IsBounded S (h + ExactTestTheory.relabel ρ h) Z (fun i => S.t i - ExactTestTheory.moved ρ (S.t i)) ε (cost d 1 * Δ + cost d 1 * Δ) := by
  refine ⟨k.steady ρ m, fun W i y z u cu dom ω lim δ δ0 => ?_⟩
  have more := (S.top.eventually_ge_atTop 0).mono fun _ z => cZ.const_mul z
  have wide {v : Deg H} {t} (b : F.IsBounded S v Z t a Δ) (x : IsConvex v.1) (l : IsConvex (h + ExactTestTheory.relabel ρ h - v).1) :=
    deep_more (h' := fun i => h + ExactTestTheory.relabel ρ h + u + S.N i • Z) (c := 1) (b := cost d 1 * Δ) (b.boundary W i y z u cu dom)
      (more.mono fun _ m => ⟨(x.add cu).add m, by rwa [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]⟩) pos one_pos (by rw [one_mul])
  simp only [one_smul] at wide
  simp only [sub_eq_add_neg]
  refine Summit.Fibres.deep_add (t' := fun i => -ExactTestTheory.moved ρ (S.t i)) (wide k.own c (by simpa)) ?_ lim δ δ0
  simpa only [Transport.Deep, HasNormBoundUpToThinness, Transport.Bounded, value, LinearMap.neg_apply, abs_neg] using wide (k.moved ρ m) c' (by simpa)

end FormsAsCovers.Summit.Robustness
