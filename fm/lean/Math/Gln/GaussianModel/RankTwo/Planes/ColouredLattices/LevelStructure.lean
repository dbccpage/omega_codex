import Gln.GaussianModel.RankTwo.Planes.Defs
import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.ScaledLattice

noncomputable section
namespace RankTwoForms.Planes.Letters
open GaussianFoundations Maass Lattices Real NumberField IsDedekindDomain Matrix
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

def _root_.RankTwoForms.Planes.Codes.Sums (e : L.Div → ℝ) (M : ℝ) : Prop := ∀ {J : Type} (S : Finset J) (V : J → L.Div), (∀ j ∈ S, Modulus W (V j)) →
  (S : Set J).Pairwise (fun j k => V j ⊓ V k = 0) → ∑ j ∈ S, ddeg (V j) * e (V j) ≤ M

inductive Linked (n : Ideal FldInt) (lip : ℝ) (V : L.Div) : ℝ → Board → Board → Level n → Prop
  | far {P Q u} : Linked n lip V 1 P Q u
  | close {P Q : Board} {v : G} {a b : Leg} {h : ℝ} : ‖a‖ ≤ h → ‖b‖ ≤ h → move v ≤ h → Q.B = v * P.B → Q.s = a * P.s → Q.w = b * P.w → Q.α = P.α →
    Q.area = a * b * P.area → Q.ideal = P.ideal → Linked n lip V (lip * h) P Q 1
  | change {P Q : Board} {u : Level n} (A : Matrix (Fin 2) (Fin 2) FldInt) : u.1 = A.map residue → (∀ t, t ∈ Q.pts ↔ ∃ a ∈ P.pts, A *ᵥ a = t) →
    Q.axes * A.map (toArch ·) = P.axes → P.Weights Q A → Linked n lip V 0 P Q u
  | frobenius {P Q : Board} {u : Level n} {h : ℝ} (p : RayPrime) (e : Fin 2 → ℕ) : u.1 = diagonal (residue p.gen ^ e ·) →
    (∀ j, .span {p.gen} ^ e j * P.ideal j = p.asIdeal ^ e j * Q.ideal j) → Q.axes * diagonal (toArch p.gen ^ e ·) = P.axes →
    P.α = 0 → Q.α = 0 → (Q.s : ℝ) = p.1 ^ e 0 * P.s → (Q.w : ℝ) = p.1 ^ e 1 * P.w →
    0 ≤ h → (e 0 ≠ 0 → V ≤ power W p (h * P.s)) → (e 1 ≠ 0 → V ≤ power W p (h * P.w)) → Linked n lip V h P Q u
  | directions {P : Board} {h : ℝ} {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) (α α' : K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (D : HeightOneSpectrum (𝓞 K) → ℝ) : (P.w : ℝ) ≤ P.s → 0 ≤ h →
    (∀ 𝔭 ∈ S, 0 ≤ D 𝔭 ∧ ∀ k : ℕ, (k : ℝ) ≤ P.s / P.w →
      Spot.abs (some 𝔭) (Ring.choose α k) ≤ 1 ∧ Spot.abs (some 𝔭) (Ring.choose α k - Ring.choose α' k) ≤ Real.exp (-D 𝔭)) →
    V ≤ ∑ 𝔭 ∈ S, (h * P.w * D 𝔭) • (W.wide e).div (some 𝔭) →
    (P.ideal 1 ≤ P.ideal 0 ∨ ∀ 𝔭 ∈ S, ∃ x ∉ 𝔭.asIdeal, IsIntegral ℤ (e x / intEmb auxMu)) → Linked n lip V h { P with α := e α } { P with α := e α' } 1
  | symm {h P Q u} : Linked n lip V h P Q u → Linked n lip V h Q P u⁻¹
  | trans {h h' P Q R u v} : Linked n lip V h P Q u → Linked n lip V h' Q R v → Linked n lip V (h + h') P R (v * u)
  | mono {h h' P Q u} : Linked n lip V h P Q u → h ≤ h' → Linked n lip V h' P Q u

end RankTwoForms.Planes.Letters
