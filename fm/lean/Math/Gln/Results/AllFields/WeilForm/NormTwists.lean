import Gln.Results.AllFields.WeilForm.Reduction
import Gln.Results.Clauses.AutomorphicForms.Functoriality.HolomorphicRepresentations
import Gln.Results.Clauses.AutomorphicForms.Functoriality.BlockDiagonalEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open MainClauses.ArithmeticGeometry.Lift (U)
open SemidirectProduct (rightHom inl inr)

section
variable {F : Candidate} {k : Fld} [NumberField k] {s : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ} (x : Fin s → ℝ)

theorem galoisC_twist (a : Form F k E n) : complexWeilFormToGalois (twist x a) = FunctorialOperations.compact (galois a) * FunctorialOperations.central x (logNorm a.right) :=
  SemidirectProduct.ext rfl (mul_one _).symm

theorem twist_val (a : Form F k E n) (i t) : ((twist x a).left i t).val = exp (logNorm a.right * x i) • (a.left i t).val :=
  FunctorialOperations.mul_central x _ (FunctorialOperations.compact (galois a)) i t

theorem twist_mul (h : ∀ w w' : Weil F k, logNorm (w * w') = logNorm w + logNorm w') (a b : Form F k E n) : twist x (a * b) = twist x a * twist x b := by
  refine SemidirectProduct.ext (funext₂ fun i t => Units.ext ?_) rfl
  show _ = ((twist x a).left i t).val * ((twist x b).left i ((toGal F k a.right)⁻¹ • t)).val
  rw [twist_val, twist_val, twist_val, show logNorm (a * b).right = _ from h a.right b.right, ofReal_add, add_mul, Complex.exp_add, smul_mul_smul_comm]
  rfl

theorem twist_cont (c : Continuous (logNorm : Weil F k → ℝ)) : IsContinuous fun a : Form F k E n => (twist x a).left := by
  have : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul
  refine continuous_pi fun i => continuous_pi fun t => FunctorialOperations.Std.continuous_of_val (continuous_matrix fun p q => ?_)
  have a : Continuous fun a : Dual k E n × Weil F k => exp (logNorm a.2 * x i) := ((continuous_ofReal.comp (c.comp continuous_snd)).mul continuous_const).cexp
  have b : Continuous fun a : Dual k E n × Weil F k => (a.1 i t).val p q :=
    (continuous_subtype_val.comp ((continuous_apply t).comp ((continuous_apply i).comp continuous_fst))).matrix_elem p q
  exact (a.mul b).congr fun a => (congrFun₂ (twist_val x ⟨a.1, a.2⟩ i t) p q).symm
end

section
variable (N : St_norm) {F : Candidate} (hF : F.IsWeil) {k : Fld} [NumberField k] {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {f : ∀ i, Isob (E i)}
include N hF

theorem IsFin.norm {P : Ideal (𝓞 Qb)} {l : _ →* L F k f} (h : IsFin P l) (hP : P.IsMaximal) (g) (z : ℂ) : exp (z * logNorm (l g).right) = nrm k P z g.1 := by
  obtain ⟨ι, a, e⟩ := h.2
  rw [e]
  exact (N F hF k).2.2.2.1 P hP ι a g.1 z

theorem IsInf.norm {e} {l : _ →* L F k f} (h : IsInf e l) (u) : (logNorm (l u).right : ℂ) = 2 * Real.log ‖(u : ℂ)‖ := by
  rw [show logNorm (l u).right = _ from ((N F hF k).2.2.2.2 e _ h.2).1 u, ofReal_mul, ofReal_ofNat]

theorem IsReal.norm {e} {l : _ →* L F k f} {J} (h : IsReal e l J) (u) : (logNorm (J * l u).right : ℂ) = 2 * Real.log ‖(u : ℂ)‖ := by
  rw [show logNorm (J * l u).right = _ from (N F hF k).2.2.1 J.right (l u).right, ((N F hF k).2.2.2.2 e _ h.2.inf).2 _ h.2, zero_add]
  exact IsInf.norm N hF ⟨h.1.1, h.2.inf⟩ u
end

theorem s_twist (N : St_norm) : St_twist := fun F hF k _ s E _ f _ => by
  refine ⟨fun x => ⟨twist_mul x (N F hF k).2.2.1, twist_cont x (N F hF k).2.1⟩, fun m c d y R T Y h e => ⟨fun P l g hP hl => ?_, fun ε l u hl => ?_, fun ε l J u hl => ?_⟩⟩
  · rw [e, FunctorialOperations.characterAt_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [FunctorialOperations.characterAt_twist, hl.norm N hF hP, (h j).fin P l g hP hl]
  · rw [e, FunctorialOperations.trC_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [FunctorialOperations.trC_normTwist, hl.norm N hF, (h j).complex ε l u hl, mul_comm (y j : ℂ), FunctorialOperations.exp_norm]
  · rw [e, FunctorialOperations.trR_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [FunctorialOperations.trR_normTwist, hl.norm N hF, (h j).real ε l J u hl, mul_comm (y j : ℂ), FunctorialOperations.exp_norm]

end SectionsAndComplements.Close.WeilForm
