import Gln.Results.AllFields.WeilForm.Reduction
import Gln.Results.AllFields.WeilForm.CompactModuloCentre
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.WeilGroup.StatementComparison
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CompactForm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise Topology

noncomputable section
namespace SectionsAndComplements.Close.WeilForm
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open BaseChangeAndInduction (UH)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass atPlace modulus)
open MainClauses.ArithmeticGeometry.Lift (U)
open MainClauses.ArithmeticGeometry.Transfer (Grp)
open GeneralLinearForms.WeilForms (Pre)
open GeneralLinearForms.WeilForms.Unb (Line)
open Multiplicative (ofAdd)
open SemidirectProduct (inr)

namespace Pieces

variable {F : Candidate} {k : Fld} [NumberField k]

theorem mem_weil {w : F.W} : w ∈ F.pre.H (inc k) ↔ F.gal w ∈ Gal k :=
  Pre.mem_H.trans ⟨fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => h ⟨x, hx⟩, fun h x => (IntermediateField.mem_fixingSubgroup_iff _ _).1 h x x.2⟩

theorem logNorm_eq (w : Weil F k) : logNorm w = GaussianFoundations.Ideles.pos (F.artin (inc k) w) :=
  (GeneralLinearForms.MainStatements₂.Weil2.pos_mk _).symm.trans (congrArg GaussianFoundations.Ideles.pos (QuotientGroup.out_eq' _))

theorem compact_ker (h : F.pre.IsWeil) : IsCompact {w : Weil F k | logNorm w = 0} := by
  rw [Subtype.isCompact_iff]
  convert (h.1.basic.2 _ (inc k)).isCompact (GaussianFoundations.Ideles.instFacts.5 (isCompact_singleton (x := 0))) using 1
  refine Set.ext fun w => ⟨?_, fun a => ⟨⟨w, mem_weil.1 a.1⟩, (logNorm_eq _).trans a.2, rfl⟩⟩
  rintro ⟨w, e, rfl⟩
  exact ⟨mem_weil.2 w.2, (logNorm_eq w).symm.trans e⟩

theorem central (H : Inputs) (N : St_norm) (h : F.IsWeil) : ∃ z : ℝ → Weil F k, Continuous z ∧ (∀ s t, z (s + t) = z s * z t) ∧
    ∀ t, F.gal (z t) = 1 ∧ logNorm (z t) = t ∧ ∀ w, z t * w = w * z t := by
  obtain ⟨L, S, -⟩ := H.more.group
  obtain ⟨θ, q⟩ := S.weil.quotient F h
  obtain ⟨C, -, ⟨e⟩⟩ := L.split
  obtain ⟨-, c, ad, -⟩ := N F h k
  let ζ : ℝ → F.W := fun t => θ (e.symm (ofAdd t, 1))
  have cζ : Continuous ζ := θ.continuous.comp (e.symm.continuous.comp (continuous_ofAdd.prodMk continuous_const))
  have mul (s t) : ζ (s + t) = ζ s * ζ t := by simp only [ζ, ← map_mul, Prod.mk_mul_mk, mul_one, ofAdd_add]
  have z0 : ζ 0 = 1 := (congrArg θ (map_one e.symm)).trans (map_one θ)
  have g (t) : F.gal (ζ t) = 1 := by
    have := WeilAux.galoisQ
    exact (TotallyDisconnectedSpace.eq_of_continuous _ (F.gal.continuous.comp cζ) t 0).trans ((congrArg F.gal z0).trans (map_one _))
  have cm (t w) : ζ t * w = w * ζ t := by
    obtain ⟨x, rfl⟩ := q.onto w
    obtain ⟨p, rfl⟩ := e.symm.surjective x
    simp only [ζ, ← map_mul]
    exact congrArg (fun p => θ (e.symm p)) (Prod.ext (mul_comm _ _) ((one_mul _).trans (mul_one _).symm))
  let z : ℝ → Weil F k := fun t => ⟨ζ t, show F.gal (ζ t) ∈ Gal k from (g t).symm ▸ one_mem _⟩
  have cz : Continuous z := cζ.subtype_mk _
  have mz (s t) : z (s + t) = z s * z t := Subtype.ext (mul s t)
  let l : ℝ →+ ℝ := .mk' (fun t => logNorm (z t)) fun s t => by rw [mz, ad]
  have lin (t) : logNorm (z t) = t * l 1 := by
    have := map_real_smul l (c.comp cz) t 1
    rwa [smul_eq_mul, mul_one, smul_eq_mul] at this
  have ne : l 1 ≠ 0 := fun o => by
    have K := (q.proper.isCompact_preimage ((compact_ker (k := k) h.pre).image continuous_subtype_val)).image
      (f := fun x => (e x).1.toAdd) (continuous_toAdd.comp (continuous_fst.comp e.continuous))
    refine noncompact_univ ℝ (K.of_isClosed_subset isClosed_univ fun t _ => ⟨e.symm (ofAdd t, 1), ⟨z t, (lin t).trans (by rw [o, mul_zero]), rfl⟩, ?_⟩)
    simp
  exact ⟨fun t => z (t / l 1), cz.comp (continuous_id.div_const _), fun s t => (congrArg z (add_div s t _)).trans (mz _ _), fun t => ⟨g _, (lin _).trans (div_mul_cancel₀ _ ne), fun w => Subtype.ext (cm _ _)⟩⟩

variable {s : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ}

@[reducible] def topology : TopologicalSpace (Form F k E n) := .induced (fun a => (a.left, a.right)) inferInstance
attribute [local instance] topology

omit [NumberField k] in
theorem cont_parts : Continuous fun a : Form F k E n => (a.left, a.right) := continuous_induced_dom
omit [NumberField k] in
theorem cont_mk : Continuous fun a : Dual k E n × Weil F k => (⟨a.1, a.2⟩ : Form F k E n) := continuous_induced_rng.2 continuous_id

theorem line (H : Inputs) (N : St_norm) (h : F.IsWeil) : ∃ L : Line (Form F k E n), (∀ a, (L.π a).toAdd = logNorm a.right) ∧
    ∀ t, ∃ w : Weil F k, L.z t = ⟨1, w⟩ ∧ F.gal w = 1 ∧ ∀ w', w * w' = w' * w := by
  obtain ⟨z, cz, mz, hz⟩ := central (k := k) H N h
  obtain ⟨-, c, ad, -⟩ := N F h k
  refine ⟨⟨⟨.mk' (fun a => ofAdd (logNorm a.right)) fun a b => ad _ _, continuous_ofAdd.comp (c.comp cont_parts.snd)⟩,
    ⟨.mk' (fun t => inr (z t.toAdd)) fun s t => by rw [toAdd_mul, mz, map_mul], cont_mk.comp ((Continuous.prodMk_right 1).comp (cz.comp continuous_toAdd))⟩,
    fun t => (hz _).2.1, fun t a => SemidirectProduct.ext ?_ ((hz _).2.2 _), ?_⟩, fun _ => rfl, fun t => ⟨_, rfl, (hz _).1, (hz _).2.2⟩⟩
  · show 1 * permute k E n (toGal F k (z t.toAdd)) a.left = a.left * 1
    rw [show toGal F k (z t.toAdd) = 1 from Subtype.ext (hz _).1, (permute k E n).map_one, one_mul, mul_one, MulAut.one_apply]
  · have := FunctorialOperations.compact_unitary
    convert ((isCompact_univ (X := Dual k E n)).prod (compact_ker (k := k) h.pre)).image cont_mk using 1
    refine Set.ext fun a => ⟨fun e => ⟨(a.left, a.right), ⟨trivial, e⟩, rfl⟩, ?_⟩
    rintro ⟨b, e, rfl⟩
    exact e.2
end Pieces

attribute [local instance] Pieces.topology in
theorem s_pieces (H : Inputs) (N : St_norm) : St_pieces := fun F h k _ s E _ n m R c => by
  obtain ⟨L, hπ, hz⟩ := Pieces.line (k := k) (E := E) (n := n) H N h
  let r : Form F k E n →ₜ* GL (Fin m) ℂ := ⟨R, c.comp Pieces.cont_parts⟩
  refine ⟨?_, fun p sc => ?_⟩
  · obtain ⟨c, d, y, T, hd, e⟩ := Pieces.pieces L r
    exact ⟨c, d, y, fun j => (T j).toMonoidHom, fun j => (T j).continuous.comp Pieces.cont_mk, hd, fun a => hπ a ▸ e a⟩
  · obtain ⟨x, u, P, e⟩ := Pieces.base L r p.ne' fun t => by
      obtain ⟨w, a, b, d⟩ := hz t
      rw [a]
      exact sc w b d
    refine ⟨u.toMonoidHom, -x, u.continuous.comp Pieces.cont_mk, P⁻¹, fun a => ?_⟩
    show _ = _ • (u a).val
    rw [e, hπ, smul_smul, Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero, one_smul, inv_inv]
    rfl

end SectionsAndComplements.Close.WeilForm
