import Gln.Results.AllFields.WeilFormLifts.Steps
import Gln.Results.AllFields.Lifts.LGroupRepresentations
import Gln.Results.AllFields.WeilForm.Reduction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts
open CharactersWithLocalConditions (Qb)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass)
open FunctorialOperations.Trick (IsHolomorphicInEntries IsHolomorphicAlongEntireCurves incl)
open SemidirectProduct (inl inr)
open WeilForm (IsContinuous)

variable {𝒲 : Candidate} {F : Type} [Field F] [NumberField F] {s m : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}

omit [NumberField F] in
theorem form_ext {J : Qb ≃+* AlgebraicClosure F} {a b : Form 𝒲 J E n} (h : galois a = galois b) (h' : a.right = b.right) : a = b :=
  SemidirectProduct.ext (congrArg (·.left) h) h'

variable (C : Chart F E n)

def κ : WeilForm.Form 𝒲 C.k C.K n →* Form 𝒲 C.J E n := .mk' (fun a => ⟨fun i t => Unitary.toUnits (a.left i ((C.emb i).symm t)), eqv 𝒲 C.lies a.right⟩) fun a b =>
  form_ext ((C.Φ_eq (FunctorialOperations.compact (WeilForm.galois (a * b)))).symm.trans (by
    rw [map_mul, map_mul, map_mul, map_mul, C.Φ_eq, C.Φ_eq]
    rfl)) (map_mul (eqv 𝒲 C.lies) _ _)

theorem exponent (P : WeilForm.St_pieces) (h : 𝒲.IsWeil) (N : ∀ w, logNorm (eqv 𝒲 C.lies w) = WeilForm.logNorm w) {r : Form 𝒲 C.J E n →* GL (Fin m) ℂ} (c : IsContinuous r)
    (irr : IsIrreducible r) : ∃ y, HasExponent r y := by
  have u : Continuous fun (b : LocalLanglandsTheory.Dual C.k C.K n) i t => Unitary.toUnits (b i ((C.emb i).symm t)) :=
    continuous_pi fun i => continuous_pi fun t => FunctorialOperations.Trick.continuous_toUnits.comp ((continuous_apply _).comp (continuous_apply i))
  obtain ⟨r₀, y, -, T, e⟩ := (P 𝒲 h C.k s C.K n m (r.comp (κ C)) (c.comp (u.prodMap (eqv 𝒲 C.lies).continuous))).2 irr.1 fun w g z => FunctorialOperations.schur irr _ fun b => by
    have o : galois (κ C ⟨1, w⟩) = 1 := (C.Φ_eq (FunctorialOperations.compact (WeilForm.galois ⟨1, w⟩))).symm.trans (by
      rw [show WeilForm.galois (⟨1, w⟩ : WeilForm.Form 𝒲 C.k C.K n) = 1 from SemidirectProduct.ext rfl (Subtype.ext g), map_one, map_one])
    obtain ⟨w', q⟩ := (eqv 𝒲 C.lies).surjective b.right
    rw [MonoidHom.comp_apply, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, form_ext (a := κ C ⟨1, w⟩ * b) (b := b * κ C ⟨1, w⟩)
      (by rw [map_mul, map_mul, o, one_mul, mul_one]) (show eqv 𝒲 C.lies w * b.right = b.right * eqv 𝒲 C.lies w by rw [← q, ← map_mul, z, map_mul])]
  refine ⟨y, T, fun b k => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, κ C a = b := ⟨⟨fun i t => ⟨(b.left i (C.emb i t)).val, k i _⟩, (eqv 𝒲 C.lies).symm b.right⟩, SemidirectProduct.ext
    (funext₂ fun i t => Units.ext (congrArg (fun t => (b.left i t).val) ((C.emb i).apply_symm_apply t))) ((eqv 𝒲 C.lies).apply_symm_apply _)⟩
  rw [show (T⁻¹ * r (κ C a) * T).val = _ from e a, show logNorm (κ C a).right = _ from N a.right, smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
  exact (r₀ a).2

end SectionsAndComplements.Close.Gr
