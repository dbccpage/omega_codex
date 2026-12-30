import Gln.Results.AllFields.WeilFormGalois.Statement
import Gln.Results.AllFields.WeilFormLifts.Steps

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped ComplexConjugate

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open CharactersWithLocalConditions (Qb)
open RamanujanSelberg (Pl)
open LocalCorrespondence (lf)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace)
open WeilForm (AtInfinity)

def St_adic : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ), ∃ c : (K →+* ℂ) → IdeleClass K →* ℂˣ,
  (∀ τ (u : Pl K) x, (ℓ : 𝓞 K) ∉ u.asIdeal → c τ (atPlace u x) = 1) ∧
  (∀ (χ : IdeleClass K →ₜ* ℂˣ) (p : (K →+* ℂ) → ℤ), (∀ τ z x, AtInfinity τ z x → (χ x : ℂ) = z ^ p τ * conj z ^ p (ComplexEmbedding.conjugate τ)) →
    Continuous fun x => ι.symm (χ x * ∏ τ, c τ x ^ p τ : ℂˣ)) ∧
  ∀ 𝒲 : Candidate, 𝒲.IsWeil → ∀ (i : K →+* Qb) (σ : K ≃+* K) τ, ∀ w ∈ 𝒲.sub i, c (τ.comp σ.toRingHom) (𝒲.artin (i.comp σ.toRingHom) w) = c τ (𝒲.artin i w)
def St_kernel : Prop := AllW fun _ _ _ 𝒲 _ _ _ J => IsPreconnected {w : Weil 𝒲 J | gal w = 1} ∧ Topology.IsQuotientMap (gal : Weil 𝒲 J → _)
def St_dense : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (Pl F)), S ∈ cofinite →
  Dense {g : Γ F | ∃ v ∈ S, ∃ (c : AlgebraicClosure F →+* (lf v).Kb) (w : (lf v).W), IsOver v c ∧ LocalCorrespondence.LF.deg w = -1 ∧ ∀ z, c (g z) = w.1.1 (c z)}
def St_realise : Prop := AllG fun a _ _ 𝒲 F _ _ J _ E _ _ _ n => ∀ (m ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (r : Form 𝒲 J E n →* GL (Fin m) ℂ), IsRep r → HasTypeA₀ r →
  ∃ R, IsRealisation a ι r R ∧ (∀ b, (R ⟨b, 1⟩).val.map ι = (r ⟨fun i t => GeneralLinearGroup.map ι.toRingHom (b i t), 1⟩).val) ∧
    ∃ (V : Subgroup (Γ F)) (T : GL (Fin m) (PadicAlgCl ℓ)), IsOpen (V : Set (Γ F)) ∧ ∀ g ∈ V, (∀ i (t : Emb F (E i)), act g t = t) ∧ (T⁻¹ * R ⟨1, g⟩ * T).val.IsDiag

end SectionsAndComplements.Close.Gr
