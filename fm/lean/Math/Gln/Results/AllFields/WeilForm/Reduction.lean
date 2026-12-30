import Gln.Results.AllFields.WeilForm.Statement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.PropertiesStatement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open BaseChangeAndInduction (UH)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace modulus)
open MainClauses.ArithmeticGeometry.Lift (U)
open MainClauses.ArithmeticGeometry.Transfer (Grp)

structure Inputs : Prop where
  result : GeneralLinearForms.MainStatements₂.Result
  more : GeneralLinearForms.MainStatements₂.AllFieldsComplements
  two : LanglandsGroupDefinitionsAgree
  global : GlobalCorrespondence
  grand : Grand
  transfers : Transfers
  lifts : Lift.GrandRiemann
  poles : GrandRiemannWithPoles
  complex : FunctorialOperations.ComplexLifts
  other : LGroupGaloisRepresentations.OtherForms

def Same {F : Candidate} {k : Fld} (w w' : Weil F k) : Prop := F.gal w = F.gal w' ∧
  ∀ (K : Fld) [NumberField K], k ≤ K → F.gal w ∈ Gal K → F.artin (inc K) w = F.artin (inc K) w'

open InfinitePlace.Completion in
def components {K : Type} [Field K] [NumberField K] (x : (RamanujanSelberg.Ad K)ˣ) : IdeleGroup₃ K := ((fun v => Units.map ((ringEquivRealOfIsReal v.2).toRingHom.comp (RamanujanSelberg.evI v.1)).toMonoidHom x,
  fun v => Units.map ((ringEquivComplexOfIsComplex v.2).toRingHom.comp (RamanujanSelberg.evI v.1)).toMonoidHom x), Units.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K)).toMonoidHom x)
def Agree {K : Fld} [NumberField K] (ξ : IdeleClass K →ₜ* Circle) (χ : Hecke K) : Prop := UH χ ∧ ∀ x, (ξ (QuotientGroup.mk x) : ℂ) = χ.χ (components x)

def St_norm : Prop := ∀ F : Candidate, F.IsWeil → ∀ (k : Fld) [NumberField k],
  Function.Surjective (toGal F k) ∧ Continuous (logNorm : Weil F k → ℝ) ∧ (∀ w w' : Weil F k, logNorm (w * w') = logNorm w + logNorm w') ∧
  (∀ P : Ideal (𝓞 Qb), P.IsMaximal → ∀ ι : _ →* Weil F k, IsFinMap P ι → ∀ σ (z : ℂ), exp (z * logNorm (ι σ)) = nrm k P z σ) ∧
  ∀ e (ι : _ →* Weil F k), IsInfMap e ι → (∀ u, logNorm (ι u) = 2 * Real.log ‖(u : ℂ)‖) ∧ ∀ j, IsRealMap e ι j → logNorm j = 0
def LocalWeilMapsAgree : Prop := ∀ F : Candidate, F.IsWeil → ∀ (k : Fld) [NumberField k], (∀ w w' : Weil F k, Same w w' → F.gal w = 1 → w = w') ∧
  (∀ (P : Ideal (𝓞 Qb)) (ι ι' : _ →* Weil F k), P.IsMaximal → IsFinMap P ι → IsFinMap P ι' → ∀ σ, Same (ι σ) (ι' σ)) ∧
  ∀ e (ι ι' : _ →* Weil F k), (IsInfMap e ι → IsInfMap e ι' → ι = ι') ∧ ∀ j j', IsRealMap e ι j → IsRealMap e ι' j' → ∀ u, Same (j * ι u) (j' * ι' u)
def St_conj : Prop := ∀ F : Candidate, F.IsWeil → ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (n : Fin s → ℕ) (m : ℕ) (r : Form F k E n →* U m),
  IsContinuous r → ∀ a w w', Same w w' → (r ⟨a, w⟩).val.trace = (r ⟨a, w'⟩).val.trace
def St_pieces : Prop := ∀ F : Candidate, F.IsWeil → ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (n : Fin s → ℕ) (m : ℕ) (R : Form F k E n →* GL (Fin m) ℂ),
  IsContinuous R → (∃ (c : ℕ) (d : Fin c → ℕ) (y : Fin c → ℝ) (T : ∀ j, Form F k E n →* U (d j)), (∀ j, IsContinuous (T j)) ∧ ∑ j, d j = m ∧
      ∀ a, (R a).val.trace = ∑ j, exp (y j * logNorm a.right) * (T j a).val.trace) ∧
    (0 < m → (∀ w : Weil F k, F.gal w = 1 → (∀ w', w * w' = w' * w) → ∃ z : ℂ, (R ⟨1, w⟩).val = z • 1) →
      ∃ (r₀ : Form F k E n →* U m) (y : ℝ), IsContinuous r₀ ∧ ∃ T : GL (Fin m) ℂ, ∀ a, (T⁻¹ * R a * T).val = exp (y * logNorm a.right) • (r₀ a).val)
def St_values : Prop := (∀ (y : Pt) (ξ : IdeleClass y.k →ₜ* Circle) χ, Agree ξ χ → ∀ (σ : y.W) c, (ξ (atPlace y.v (weilReciprocityMap y σ)) : ℂ) = finiteParameterCharacter (isobaricOfHecke χ) y.P σ c) ∧
  ∀ (K : Fld) [NumberField K] (τ : K →+* ℂ), (∀ u : ℂˣ, ∃ c, AtInfinity τ (if ComplexEmbedding.IsReal τ then u * conj (u : ℂ) else u) c ∧ ∀ ξ χ, Agree ξ χ → (ξ c : ℂ) = characterOnComplexUnits (isobaricOfHecke χ) τ u) ∧
    (ComplexEmbedding.IsReal τ → ∃ c, AtInfinity τ (-1) c ∧ ∀ ξ χ, Agree ξ χ → (ξ c : ℂ) = characterOnNontrivialCoset (isobaricOfHecke χ) τ 1)
def St_irreducible : Prop := ∀ (G : Type) [Group G] (m : ℕ) (R : G →* GL (Fin m) ℂ) (ι : Type) [Fintype ι] (d : ι → ℕ) (S : ∀ i, G →* GL (Fin (d i)) ℂ),
  (∀ i, IsIrreducible (S i)) → (∀ g, (R g).val.trace = ∑ i, (S i g).val.trace) → (IsIrreducible R ↔ Fintype.card ι = 1)
def St_core : Prop := ForFamilies fun F k _ _ _ _ f => LocalParameters F k f ∧ Nonempty (Parameters F k f) ∧ (∀ m (R : L F k f → LocalLanglandsTheory.Mat m) Y Y', IsLift R Y → IsLift R Y' → Y = Y') ∧
  ∀ D : Datum, D.IsLanglands → (∀ w, IsTied D w → ∃ Φ : _ →* L F k f, IsGlobal D Φ ∧ ∀ z, (Φ z).right = w z) ∧
    ∀ (Φ : _ →* L F k f) (m : ℕ) (r : L F k f →* U m) (ρ : D.Z → LocalLanglandsTheory.Mat m) Y, IsGlobal D Φ → IsContinuous r → (∀ z : Grp D k, ρ z = (r (Φ z)).val) →
      D.IsRep (inc k) ρ ∧ (Compatible Y D ρ → IsLift (fun a => (r a).val) Y)
def St_twist : Prop := ForFamilies fun F k _ s _ _ f => (∀ x : Fin s → ℝ, (∀ a b : L F k f, twist x (a * b) = twist x a * twist x b) ∧ IsContinuous fun a : L F k f => (twist x a).left) ∧
  ∀ (m c : ℕ) (d : Fin c → ℕ) (y : Fin c → ℝ) (R : L F k f → LocalLanglandsTheory.Mat m) (T : ∀ j, L F k f → LocalLanglandsTheory.Mat (d j)) (Y : Fin c → Isob k), (∀ j, IsLift (T j) (Y j)) →
    (∀ a, (R a).trace = ∑ j, exp (y j * logNorm a.right) * (T j a).trace) → IsLift R (∑ j, (Y j).map (normTwist (y j)))

end SectionsAndComplements.Close.WeilForm
