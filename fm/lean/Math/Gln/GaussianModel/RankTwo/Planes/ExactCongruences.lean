import Gln.GaussianModel.RankTwo.Planes.Defs

namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

inductive Exact (V : L.Div) : ℝ → Problem → Problem → Prop
  | near {P Q} : Near 0 P Q → Exact V 0 P Q
  | frobenius {g : G} {s w : Leg} {h : ℝ} {c : Cls} (p : RayPrime) (i j : ℕ) : 0 ≤ h → (i ≠ 0 → V ≤ power W p (h * s)) → (j ≠ 0 → V ≤ power W p (h * w)) →
    Exact V h (.ofPoint g s w c) (.ofPoint g (p.leg ^ i * s) (p.leg ^ j * w) c)
  | directions {B : G} {s w : Leg} {h : ℝ} {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) (α α' : K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (D : HeightOneSpectrum (𝓞 K) → ℝ) : (w : ℝ) ≤ s → 0 ≤ h →
    (∀ 𝔭 ∈ S, 0 ≤ D 𝔭 ∧ ∀ k : ℕ, (k : ℝ) ≤ s / w →
      Spot.abs (some 𝔭) (Ring.choose α k) ≤ 1 ∧ Spot.abs (some 𝔭) (Ring.choose α k - Ring.choose α' k) ≤ Real.exp (-D 𝔭)) →
    V ≤ ∑ 𝔭 ∈ S, (h * w * D 𝔭) • (W.wide e).div (some 𝔭) → Exact V h ⟨B, s, w, e α⟩ ⟨B, s, w, e α'⟩
  | symm {h P Q} : Exact V h P Q → Exact V h Q P
  | trans {h h' P Q R} : Exact V h P Q → Exact V h' Q R → Exact V (h + h') P R

theorem Exact.congruent {W : AllFields τ L} {V h P Q} (c : Exact W V h P Q) : Congruent W V h P Q := by
  induction c with
  | near n => exact .near n
  | frobenius p i j c d e => exact .frobenius p i j c d e
  | directions e α α' S D b c d f => exact .directions e α α' S D b c d f
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

theorem Exact.of_le {W : AllFields τ L} {V V' h P Q} (c : Exact W V h P Q) (l : V' ≤ V) : Exact W V' h P Q := by
  induction c with
  | near n => exact near n
  | frobenius p i j c d e => exact frobenius p i j c (l.trans <| d ·) (l.trans <| e ·)
  | directions e α α' S D b c d f => exact directions e α α' S D b c d (l.trans f)
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

end RankTwoForms.Planes
