import Gln.GaussianModel.RankTwo.Square.Functions
import Gln.GaussianModel.RankTwo.Square.Margins.Defs
import Gln.GaussianModel.RankTwo.Planes.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Metric

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology MeasureTheory Real ValuedField Square Planes
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) {ι : Type} [Finite ι]

def wide (S : Set Site) : Filter Q.Factor := comap Factor.width atTop ⊓ 𝓟 {F | Disjoint F.sites S}

def shortThinStrips : Filter (Posn → ℝ) := map (fun x : ℝ × ℝ => strip 0 x.1 x.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0)

variable [Q.Crossings] (W : AllFields τ L)

structure HugePrime where
  I : Type
  𝒰 : Ultrafilter I
  p : I → RayPrime
  v : I → L.Place
  limit : ValuedLimit 𝒰 (fun _ => L) fun i => testAt (power W (p i) 1) (v i)
  unit : ℝ
  unit_pos : 0 < unit
  huge : Tendsto (fun i => (p i, v i)) 𝒰 Q.huge
  tendsto_unit : Tendsto (fun i => Q.unit (p i, v i) / ord (power W (p i) 1) (v i)) 𝒰 (𝓝 unit)
  principal (i) : (p i).Principal

attribute [instance] HugePrime.principal

namespace HugePrime
variable {Q W} (Φ : HugePrime Q W)

abbrev K : Lin := Φ.limit.K

def far (A : Posn → L.Sub ι) (u : Posn) : Φ.K.Sub ι := Φ.limit.lim fun i => A (u + (Φ.p i).frob)

abbrev old (X : L.Sub ι) : Φ.K.Sub ι := Φ.limit.lim fun _ => X

def depth (ψ : Posn → ℝ) (u : Posn) : ℝ := Φ.unit * exp u.1 * ψ u

variable (F : Q.Factor) (ψ : Posn → ℝ)

def total (R : Posn → Φ.K.Mod ι) : ℝ := ∫ u : Posn, len (R u) (ball (Φ.depth ψ u)) / (Φ.unit * exp u.1)

def outside (α : Posn → ℝ) (Z : L.Sub ι) (R : Φ.K.Mod ι) (u : Posn) : ℝ :=
  F.width / mass α * len (lat (Φ.old Z)) (R ⊔ sub ((Φ.far (fun t => F.K (shift t α)) u).pow ι) ⊔ ball (Φ.depth ψ u)) / (Φ.unit * exp u.1)

structure IsTaylor (ε : ℝ) (R : Posn → Φ.K.Mod ι) (Z : L.Sub ι) : Prop where
  into : ∀ᶠ α in shortThinStrips, ∀ u, Φ.outside F ψ α Z (R u) u ≤ ε
  full : Φ.total ψ R ≤ F.width * exc Z ((F.K ψ).pow ι) + ε

structure Analytic (S : Set Site) (R : Posn → Φ.K.Mod ι) : Prop where
  lies (u) : Lies S (R u)
  le (u) : R u ≤ ball 0
  continuous (θ : ℝ) : Continuous fun u => R u ⊔ ball θ
  taylor {ψ ε} : Square.Profile ψ → Continuous ψ → 0 < ε → ∀ᶠ F in wide Q S, ∃ Z, Φ.IsTaylor F ψ ε R Z

def HasHeight (w ε C : ℝ) (R : Posn → Φ.K.Mod ι) : Prop := ∃ B, Φ.IsTaylor F ψ ε R B ∧ Bdl B ∧ (F.K ψ ⊓ F.T w).pow ι ≤ B ∧
  B ≤ (F.T w).pow ι ∧ F.width * ht B ≤ C

structure BoundedSeq (S : Set Site) (R : ℕ → Posn → Φ.K.Mod ι) : Prop where
  analytic (n) : Φ.Analytic S (R n)
  equicontinuous (θ : ℝ) {ε : ℝ} : 0 < ε → ∃ d > 0, ∀ᶠ n in atTop, ∀ u u' : Posn, |u.1| ≤ 1 → |u'.1| ≤ 1 → ‖u - u'‖ ≤ d →
    len (R n u) (R n u' ⊔ ball θ) ≤ ε
  height {r M ψ} : Gentle r M ψ → ∀ᶠ w in atTop, ∃ C, ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ F in wide Q S, Φ.HasHeight F ψ w ε C (R n)

end HugePrime
end RankTwoForms.Integers
