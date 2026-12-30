import Gln.GaussianModel.SteinbergForms.Legs.Points.Defs
import Gln.GaussianModel.SteinbergForms.Legs.Models.Defs

noncomputable section
namespace SteinbergForms.Legs
open NumberField GaussianFoundations GaussianFoundations.Motives Maass Theta Matrix CM
open GaussianFoundations.Ideles (Idele pnorm primeIdele)

def Prime.Integral (P : Prime) (x : Qbar) : Prop := ∃ s : 𝓞 Qbar, s ∉ P.ideal ∧ IsIntegral ℤ (s * x)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {α : Type} [Finite α]

variable [Datum]

structure Neighbour (P : Prime) (B : GL (Fin n) Qbar) (k : (Full D)ˣ) (B' : GL (Fin n) Qbar) : Prop where
  degree : pnorm (P.under baseFieldEmbedding₂) = P.p
  real : realMat k.1 = 1
  away (v h) : v ≠ P.under baseFieldEmbedding₂ → Addr.fin v h k.1 = 1
  integral : k⁻¹.1 - 1 ∈ Adelic.multiples D ∅ 1
  modulus : modulus k = P.p
  transversal : ∃ ξ : Fin n → Qbar, (∀ j, P.Integral (ξ j)) ∧ B.1 0 ⬝ᵥ ξ = 1 ∧ ∀ a ∈ lattice k, ∀ i, P.Integral ((algebraicMatrixRep a *ᵥ ξ) i / P.p)
  near : ∃ c, ∀ j, P.Integral ((c * B'.1 0 j - B.1 0 j) / P.p)

def Prime.Inert (P : Prime) : Prop := ∃ σ, P.IsFrob σ ∧ ∀ x, σ (Abelian.type ∅ column x) = Abelian.type {column} column x

def conf (w : ℝ) (a : α → D × ℝ) (s : Set Abelian.Col) (g : (Full D)ˣ) (B : GL (Fin n) Qbar) (γ : GalQ) (t : ℝ) : Config L α :=
  (family W s g B γ t w).comap a

class Claims : Prop where
  isPoint {α : Type} [Finite α] {w} (a : α → D × ℝ) {s g B} : 0 < w → s = ∅ ∨ s = {column} ∧ B = 1 → g ∈ fits s → IsPoint W (conf W w a s g B)
  neighbour {α : Type} [Finite α] {w} (a : α → D × ℝ) {g} (B) : 0 < w → 1 ≤ modulus g →
    Precedes W (conf W w a ∅ g B) (fun y : _ × _ => conf W w a ∅ (y.1 * g) y.2) fun P y => Neighbour P B y.1 y.2
  mixed {α : Type} [Finite α] {w} (a : α → D × ℝ) {g} : 0 < w → g ∈ fits {column} →
    Precedes W (conf W w a {column} g 1) (fun 𝔭 => conf W w a {column} ((Special.std.idele (primeIdele 𝔭))⁻¹ * g) 1) fun P 𝔭 =>
      P.under (Abelian.type {column} column) = 𝔭 ∧ pnorm 𝔭 = P.p
  exchange {s s'} : s = ∅ ∧ s' = {column} ∨ s = {column} ∧ s' = ∅ → ∃ t : Prime → Idele M, (∀ P, Ideles.inorm (t P) = P.p) ∧
    ∀ {α : Type} [Finite α] {w} (a : α → D × ℝ) {g}, 0 < w → g ∈ fits {column} →
      Precedes W (conf W w a s g 1) (fun u => conf W w a s' (Special.std.idele u * g) 1) fun P u => P.Inert ∧ t P = u
  sharp {α : Type} [Finite α] {w} (a : α → D × ℝ) (x : CM.Special) (g) : 0 < w →
    Reduces W (fun b : {u // 1 ≤ modulus (x.idele u * g)} × GalQ × ℝ => conf W w a ∅ (x.idele b.1 * g) x.frame b.2.1 b.2.2)
      (fun b : Idele x.K × GalQ × ℝ => conf W w a ∅ (x.idele b.1 * g) x.frame b.2.1 b.2.2) (fun b => Real.exp b.2.2 * Ideles.inorm b.1.1)
      fun b b' P s => b' = (b.1.1 / primeIdele ((b.2.1⁻¹ • P).under x.emb), b.2) ∧ s = Real.exp b.2.2 * Ideles.inorm b.1.1 ∧
        pnorm ((b.2.1⁻¹ • P).under x.emb) = P.p

end SteinbergForms.Legs
