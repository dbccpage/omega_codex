import Gln.Results.AllFields.Lifts.Reduction
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Main

set_option autoImplicit false

open NumberField Filter Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts.LiftsAlongModels
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob dualI)
open Transfer (IsBaseChange IsInduction)

variable {F : Type} [Field F] [NumberField F] {n m : ℕ}

theorem swap {a b : LocalCorrespondence.Mat n} {X : GL (Fin n) ℂ} (h : a * X.val = X.val * b) : b * (X⁻¹).val = (X⁻¹).val * a := by
  rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, h, Units.inv_mul_cancel_left]

theorem chain {a b c : LocalCorrespondence.Mat n} {X Y : GL (Fin n) ℂ} (h : b * X.val = X.val * a) (h' : c * Y.val = Y.val * b) : c * (Y * X).val = (Y * X).val * a := by
  rw [Units.val_mul, ← mul_assoc, h', mul_assoc, h, mul_assoc]

theorem iso_refl (ψ : Fam F n) : ψ.Iso ψ := ⟨fun _ => ⟨1, by simp, fun _ => by simp⟩, fun _ => ⟨.refl _⟩⟩

theorem iso_symm {ψ χ : Fam F n} (h : ψ.Iso χ) : χ.Iso ψ :=
  ⟨fun v => (h.1 v).elim fun X p => ⟨X⁻¹, swap p.1, fun w => swap (p.2 w)⟩, fun τ => (h.2 τ).elim fun e => ⟨e.symm⟩⟩

theorem iso_trans {φ ψ χ : Fam F n} (h : φ.Iso ψ) (h' : ψ.Iso χ) : φ.Iso χ :=
  ⟨fun v => (h.1 v).elim fun X p => (h'.1 v).elim fun Y q => ⟨Y * X, chain p.1 q.1, fun w => chain (p.2 w) (q.2 w)⟩,
    fun τ => (h.2 τ).elim fun e => (h'.2 τ).elim fun f => ⟨e.trans f⟩⟩

theorem products : FunctorialOperations.Products := exactOperations.2.2.2.1

theorem exists_model (F : Type) [Field F] [NumberField F] : ∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* F) := inputs.models.1 F

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) {k : Fld} [NumberField k] {σ : k ≃+* F} {ψ : Fam F n} {A B Y : Isob k} {u : Set ℝ}

theorem exponents_one (x : ℝ) : Exponents A {x} ↔ AutomorphicTensorProduct.Unit (A.map (normTwist (-x : ℝ))) :=
  ⟨fun h _ p => by
    obtain ⟨π, m, rfl⟩ := Multiset.mem_map.1 p
    obtain ⟨y, rfl, w⟩ := h π m
    exact w, fun h π m => ⟨x, rfl, h _ (Multiset.mem_map_of_mem _ m)⟩⟩

theorem has_unique (h : Has σ ψ A) (h' : Has σ ψ B) : A = B := h.unique inputs h'

include L

theorem forms (σ : k ≃+* F) : Forms rec σ := s_forms inputs a ε rec L k F σ

theorem locals (h : Has σ ψ A) : LocalFactors ε σ ψ A := s_local inputs (s_forms inputs) a ε rec L k F σ n ψ A h

theorem globals (h : Has σ ψ A) : GlobalFactors ε ψ A ∧ (AutomorphicTensorProduct.Unit A → 0 < n → Model.Riemann ε ψ (MainClauses.ArithmeticGeometry.poles A)) :=
  s_global inputs (s_forms inputs) (s_local inputs (s_forms inputs)) a ε rec L k F σ n ψ A h

theorem has_rank (h : Has σ ψ A) : AutomorphicTensorProduct.rank A = n := ((forms L σ).unique n ψ A h).1

theorem has_iff (h : Has σ ψ A) (χ : Fam F n) : Has σ χ A ↔ ψ.Iso χ := ((forms L σ).unique n ψ A h).2.1 χ

variable (σ) in
theorem exists_has (r : AutomorphicTensorProduct.rank Y = m) : ∃ χ : Fam F m, Has σ χ Y := r ▸ (forms L σ).exist Y

variable (σ) in
theorem has_of (i : Isobaric rec ψ u) : ∃ A, Has σ ψ A ∧ Exponents A u := (((forms L σ).isobaric n ψ).1 u).2.1 i

theorem model (i : Isobaric rec ψ u) : ∃ (k : Fld) (_ : NumberField k) (σ : k ≃+* F) (A : Isob k), Has σ ψ A ∧ Exponents A u :=
  let ⟨k, _, ⟨σ⟩⟩ := exists_model F
  ⟨k, _, σ, has_of L σ i⟩

theorem one_of_has {P : Fam F m → Prop} (r : AutomorphicTensorProduct.rank Y = m) (h : ∀ χ, P χ ↔ Has σ χ Y) : One P :=
  (exists_has L σ r).imp fun _ p χ => (h χ).trans (has_iff L p χ)

theorem isobaric_iff (h : Has σ ψ A) (u : Set ℝ) : Isobaric rec ψ u ↔ Exponents A u :=
  ⟨fun i => (has_of L σ i).elim fun _ p => has_unique p.1 h ▸ p.2, fun e => (((forms L σ).isobaric n ψ).1 u).2.2 ⟨A, h, e⟩⟩

theorem isobaric_univ (h : Has σ ψ A) : Isobaric rec ψ .univ := ((forms L σ).isobaric n ψ).2.1.2 ⟨A, h⟩

theorem isobaric_zero (h : Has σ ψ A) : Isobaric rec ψ {0} ↔ AutomorphicTensorProduct.Unit A :=
  ((forms L σ).isobaric n ψ).2.2.trans ⟨fun ⟨_, p, q⟩ => has_unique p h ▸ q, fun q => ⟨A, h, q⟩⟩

theorem isobaric_one (h : Has σ ψ A) (x : ℝ) : Isobaric rec ψ {x} ↔ AutomorphicTensorProduct.Unit (A.map (normTwist (-x : ℝ))) := (isobaric_iff L h _).trans (exponents_one x)

theorem cuspidal_iff (h : Has σ ψ A) : ψ.Cuspidal rec ↔ A.card = 1 ∧ AutomorphicTensorProduct.Unit A := by
  have f := forms L σ
  have key (ρ : AutomorphicRepresentation.Rep F n) (c : ρ.Cuspidal) (p : ρ.Rec rec ψ) : ρ.Unitary ↔ AutomorphicTensorProduct.Unit A := by
    obtain ⟨π, d, -⟩ := (f.bijection n).2 ρ c
    have o := f.cuspidal n c.1 π ρ d
    rw [has_unique h ((o.parameters ψ).1 p), o.unitary]
    exact ⟨fun w _ j => Multiset.mem_singleton.1 j ▸ w, fun w => w _ (Multiset.mem_singleton_self _)⟩
  exact ⟨fun ⟨ρ, c, w, p⟩ => ⟨(f.unique n ψ A h).2.2.2.2 ⟨ρ, c, p⟩, (key ρ c p).1 w⟩,
    fun ⟨o, w⟩ => ((f.unique n ψ A h).2.2.2.1 o).imp fun ρ ⟨c, p⟩ => ⟨c, (key ρ c p).2 w, p⟩⟩

theorem dual_iff (h : Has σ ψ A) (χ : Fam F n) : CompletedLFunctionResults.IsDualParameterFamily ψ χ ↔ Has σ χ (dualI A) := (locals L h).dual χ

theorem tensor_iff_exists_isProduct {ψ' : Fam F m} (h : Has σ ψ A) (h' : Has σ ψ' B) (χ : Fam F (n * m)) : ψ.IsTensorFamily ψ' χ ↔ ∃ Y, Has σ χ Y ∧ FunctorialOperations.IsProduct A B Y := by
  have go {χ Y} (p : Has σ χ Y) (q : FunctorialOperations.IsProduct A B Y) : ψ.IsTensorFamily ψ' χ := ((locals L h).tensor m ψ' B χ Y h' p).2 ⟨q.fin, q.real, q.complex⟩
  refine ⟨fun t => ?_, fun ⟨_, p, q⟩ => go p q⟩
  obtain ⟨⟨Y, q, -⟩, r⟩ := (products k A).1 B
  obtain ⟨χ', p⟩ := exists_has L σ (((r Y).2 q).1.trans (congrArg₂ (· * ·) (has_rank L h) (has_rank L h')))
  exact ⟨Y, (has_iff L p χ).2 ((inputs.relations F).1 n m ψ ψ ψ' ψ' χ' χ (iso_refl _) (iso_refl _) (go p q) t), q⟩

theorem tensor_has {ψ' : Fam F m} (h : Has σ ψ A) (h' : Has σ ψ' B) (q : FunctorialOperations.IsProduct A B Y) (χ : Fam F (n * m)) : ψ.IsTensorFamily ψ' χ ↔ Has σ χ Y :=
  (tensor_iff_exists_isProduct L h h' χ).trans ⟨fun ⟨_, p, q'⟩ => ((products k A).1 B).1.unique q' q ▸ p, fun p => ⟨Y, p, q⟩⟩

variable {K : Type} [Field K] [NumberField K] [Algebra F K] {k' : Fld} [NumberField k'] {le : k ≤ k'} {σ' : k' ≃+* K}
  (c : ∀ y : k, σ' (AutomorphicRepresentationsGL.incl le y) = algebraMap F K (σ y))
include c

theorem res_iff (h : Has σ ψ A) (χ : Fam K n) : ψ.Res χ ↔ ∃ Z, Has σ' χ Z ∧ IsBaseChange le A Z :=
  ⟨fun r => (res_has inputs c (forms L σ) (forms L σ') h).imp fun _ p => ⟨p.2.2.2 χ r, p.1⟩, fun ⟨_, p, q⟩ => res_of inputs c h p q⟩

theorem ind_iff {φ : Fam K n} {Z : Isob k'} (h : Has σ' φ Z) (χ : Fam F (n * Module.finrank F K)) : φ.Ind χ ↔ ∃ Y, Has σ χ Y ∧ IsInduction le Z Y :=
  ⟨fun r => (ind_has inputs c (forms L σ) (forms L σ') h).imp fun _ p => ⟨p.2.2.2 χ r, p.1⟩, fun ⟨_, p, q⟩ => ind_of inputs c p h q⟩

end SectionsAndComplements.Close.FunctorialLifts.LiftsAlongModels
