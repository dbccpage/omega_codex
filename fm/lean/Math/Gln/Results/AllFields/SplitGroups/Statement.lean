import Gln.GaussianModel.ArthurParameters.Statement.Ramified

set_option autoImplicit false
namespace SectionsAndComplements.Close.SplitReductiveGroups
open ArthurParameters NumberField IsDedekindDomain MeasureTheory Matrix
open scoped AdeleRing

def Groups : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (C : Cartan ι) (D : Datum C κ),
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), Nonempty (Split D n)

def GeneralLinear : Prop := ∀ r : ℕ, ∃ (C : Cartan (Fin r)) (D : Datum C (Fin (r + 1))) (G : Split D (Fin (r + 1))),
  (∀ i, D.root i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧ D.coroot i = D.root i ∧
    G.e i = single i.castSucc i.succ 1 ∧ G.f i = single i.succ i.castSucc 1) ∧ (∀ a, G.wt a = Pi.single a 1) ∧
  ∀ (K : Type) [Field K], G.points K = ⊤

def Measures : Prop := ∀ (ι κ n : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype n] [DecidableEq n] (C : Cartan ι) (D : Datum C κ)
  (G : Split D n) (E : Type) [Field E] [NumberField E],
  ∃ m : Measure (G.Space E), m ≠ 0 ∧ SigmaFinite m ∧ SMulInvariantMeasure (G.points 𝔸[E]) _ m

def Spectrum : Prop := ∀ (ι κ n : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype n] [DecidableEq n] (C : Cartan ι) (D : Datum C κ)
  (G : Split D n) (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) (g : κ → ℂˣ),
  (∀ k, ‖(g k : ℂ)‖ = 1) → G.InSpectrum v g

def Result : Prop := Groups ∧ GeneralLinear ∧ Measures ∧ Spectrum

end SectionsAndComplements.Close.SplitReductiveGroups
