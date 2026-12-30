import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.BasicLattice
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.LineBundleDegrees
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Flatness

noncomputable section
namespace SteinbergForms.Abelian
open NumberField Filter

variable [Datum]

def quad (s : Set Col) (H : Matrix Ix Ix ℂ) (a : Mats) : ℝ := (herm H (coords s a) (coords s a)).re

def Columns (H : Matrix Ix Ix ℂ) : Prop := ∀ k l, k.1 ≠ l.1 → H k l = 0

structure QPlace.Over (P : QPlace) (c : Col) : Prop where
  p_eq : P.p = ℓ
  v_eq (a : F) : P.v (embeddingQbar c.1 (algebraMap F M a)) = ‖embL 0 a‖₊

structure Special (c : Col) (P : QPlace) where
  rep : D' →+* Alg D Scal
  twist : (Alg D Scal)ˣ
  commute (x : M) : Commute twist.1 (Alg.of _ (ofM x))
  agree_rep (δ : D') : agree (twist * rep δ * twist⁻¹.1) = addr δ
  π : F
  exp : ℕ
  integral : IsIntegral ℤ π
  mul_conj : algebraMap F M π * IsCMField.complexConj M (algebraMap F M π) = P.p ^ exp
  frobenius {Λ : Submodule ℤ D} [Λ.IsLattice ℚ] (X : Model (point {c}) Λ P) :
    Standard P.p Λ → ∃ k, (power {c}).IsFrobenius X (algebraMap F M π ^ k) (exp * k)
  exists_hom {δ : D'} : IntegralAt P.p (baseReducedNorm δ) → ∀ᶠ j : ℕ in atTop, ∀ (Λ Λ' : Submodule ℤ D) [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ],
    Standard P.p Λ → Standard P.p Λ' → Carries Λ Λ' P.p (rep (π ^ j • δ)) →
    ∀ (X : Model (point {c}) Λ P) (Y : Model (point {c}) Λ' P), ∃ φ : X.fibre.Hom Y.fibre, Multiplies (rep (π ^ j • δ)) φ.addr
  positive {Λ : Submodule ℤ D} [Λ.IsLattice ℚ] {X : Model (point {c}) Λ P} {I : Type} [Fintype I] {L : I → Submodule ℤ D} [∀ i, (L i).IsLattice ℚ]
    {Y : ∀ i, Model (point {c}) (L i) P} (φ : ∀ i, X.fibre.Hom (Y i).fibre) (δ : I → D') (H : I → Matrix Ix Ix ℂ) (k : I → ℤ) :
    (∀ i, Multiplies (rep (δ i)) (φ i).addr) → (∀ i, (point {c}).Ample (L i) (H i)) → (∀ i, Columns (H i)) →
    (∀ a, 0 ≤ ∑ i, k i * quad {c} (H i) (a * realMat (rep (δ i)))) → ∀ d : X.fibre.State, 0 ≤ ∑ i, k i * d ((φ i).sys (H i))

def Model.Splits {s Λ P} (X : Model (point s) Λ P) (η : Germ Ix Ix P.ring) : Prop := open Classical in
  IsUnit (jacobian η) ∧ ∀ i d, MvPowerSeries.coeff d (X.log.comp (η.map P.ring.subtype) i) ≠ 0 → ∀ j ∈ d.support, j.1 = i.1

open Classical in
structure Inert (s s' : Set Col) (P : QPlace) where
  twist : (Alg D (Away (∅ : Finset (GaussianFoundations.Ideles.Place F))))ˣ
  commute (x : M) : Commute twist.1 (Alg.of _ (ofM x))
  exists_hom {Λ Λ' : Submodule ℤ D} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] (X : Model (point s) Λ P) (Y : Model (point s') Λ' P) :
    Standard P.p Λ → Standard P.p Λ' → Carries Λ Λ' P.p twist.1 → Carries Λ' Λ P.p twist⁻¹.1 →
    ∃ φ : X.fibre.Hom Y.fibre, Multiplies twist.1 φ.addr ∧ Function.Bijective φ.addr ∧
      φ.germ.IsFinite ∧ φ.germ.length = P.p ^ (n * (symmDiff s s').ncard) ∧
      (∀ H', (point s').Ample Λ' H' → Columns H' → ∃ (H : Matrix Ix Ix ℂ) (k : ℕ), 0 < k ∧ (point s).Ample Λ H ∧ Columns H ∧
        (∀ a, quad s H a = quad s' (k • H') (a * realMat twist.1)) ∧ (point s).vol Λ H = φ.germ.length * (point s').vol Λ' (k • H') ∧
        ∀ d : X.fibre.State, d (φ.sys (k • H')) = d (X.fibre.Θ H)) ∧
      ∃ (η η' : Germ Ix Ix P.ring) (ψ : Germ Ix Ix P.Res), X.Splits η ∧ Y.Splits η' ∧ φ.germ.comp (η.map P.res) = (η'.map P.res).comp ψ ∧
        ∀ i : Ix, Associated (.X i ^ if i.1 ∈ symmDiff s s' then P.p else 1) (ψ i)

end SteinbergForms.Abelian
