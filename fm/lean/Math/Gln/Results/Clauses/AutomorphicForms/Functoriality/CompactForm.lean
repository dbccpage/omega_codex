import Gln.Results.Clauses.AutomorphicForms.Functoriality.Statement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.LinearAlgebraSteps
import Gln.Results.Clauses.AutomorphicForms.Transfer.FinitePlaces
import Gln.Reciprocity.LocalLanglands.WeilGroups.FrobeniusElements
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.Star.Unitary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)

theorem schur {G : Type} [Group G] {m : ℕ} {r : G →* GL (Fin m) ℂ} (h : IsIrreducible r) (A : LocalLanglandsTheory.Mat m) (c : ∀ g, A * (r g).val = (r g).val * A) : ∃ z : ℂ, A = z • 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, h.1⟩⟩
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (A.mulVecLin : Module.End ℂ (Fin m → ℂ))
  have mem (v) : v ∈ Module.End.eigenspace A.mulVecLin z ↔ A *ᵥ v = z • v := Module.End.mem_eigenspace_iff
  have top := (h.2 (Module.End.eigenspace A.mulVecLin z) fun g v hv => (mem _).2 (by
    rw [mulVec_mulVec, c, ← mulVec_mulVec, (mem v).1 hv, mulVec_smul])).resolve_left (Module.End.hasEigenvalue_iff.1 hz)
  refine ⟨z, ext_iff_mulVec.2 fun v => ?_⟩
  rw [smul_mulVec, one_mulVec, ← mem, top]
  trivial

theorem compact_unitary (n : ℕ) : CompactSpace (unitaryGroup (Fin n) ℂ) := isCompact_iff_compactSpace.1
  ((isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ h i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary h i j))

variable {k : Fld} {s m : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ} (x : Fin s → ℝ) (z z' : ℂ)

theorem central_val (i t) : ((central x z : ComplexLGroup k E n).left i t).val = exp (z * x i) • 1 := Algebra.algebraMap_eq_smul_one _
theorem mul_central (a : ComplexLGroup k E n) (i t) : ((a * central x z).left i t).val = exp (z * x i) • (a.left i t).val := by
  show (a.left i t).val * ((central x z : ComplexLGroup k E n).left i (a.right⁻¹ • t)).val = _
  rw [central_val, Matrix.mul_smul, Matrix.mul_one]
theorem central_comm (a : ComplexLGroup k E n) : central x z * a = a * central x z := by
  refine SemidirectProduct.ext (funext₂ fun i t => Units.ext ?_) ((one_mul _).trans (mul_one _).symm)
  rw [mul_central]
  show ((central x z : ComplexLGroup k E n).left i t).val * (a.left i ((1 : Gal k)⁻¹ • t)).val = _
  rw [central_val, inv_one, one_smul, Matrix.smul_mul, Matrix.one_mul]
theorem central_add : (central x (z + z') : ComplexLGroup k E n) = central x z * central x z' := by
  refine SemidirectProduct.ext (funext₂ fun i t => Units.ext ?_) (mul_one _).symm
  rw [mul_central, central_val, central_val, smul_smul, ← Complex.exp_add, add_mul, add_comm]
theorem compact_injective : Function.Injective (compact : LGroup k E n → ComplexLGroup k E n) := fun _ _ h =>
  SemidirectProduct.ext (funext₂ fun i t => Unitary.toUnits_injective (congrArg (fun a => a.left i t) h)) (congrArg (fun a => a.right) h)
theorem central_compact (t : ℝ) : ∃ a : LGroup k E n, compact a = central x (t * I) := by
  refine ⟨⟨fun i _ => ⟨exp (t * I * x i) • 1, ?_⟩, 1⟩, SemidirectProduct.ext (funext₂ fun i t => Units.ext (central_val ..).symm) rfl⟩
  rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def, ← exp_conj, ← Complex.exp_add]
  simp

@[reducible] def topology : TopologicalSpace (LGroup k E n) := .induced (fun a => (a.left, a.right)) inferInstance
attribute [local instance] topology

theorem cont_parts : Continuous fun a : LGroup k E n => (a.left, a.right) := continuous_induced_dom
theorem cont_mk : Continuous fun a : Dual k E n × Gal k => (⟨a.1, a.2⟩ : LGroup k E n) := continuous_induced_rng.2 continuous_id

variable [∀ i, NumberField (E i)]

theorem cont_permute : Continuous fun a : Dual k E n × Gal k => permute k E n a.2 a.1 := by
  refine continuous_pi fun i => continuous_pi fun t => ?_
  have : DiscreteTopology (Emb k (E i)) := QuotientGroup.discreteTopology ((E i).fixingSubgroup_isOpen.preimage continuous_subtype_val)
  have ev : Continuous fun a : Dual k E n × Emb k (E i) => a.1 i a.2 := continuous_prod_of_discrete_right.2 fun y => (continuous_apply y).comp (continuous_apply i)
  exact ev.comp (continuous_fst.prodMk (continuous_snd.inv.smul continuous_const))

theorem topologicalGroup : IsTopologicalGroup (LGroup k E n) :=
  have a : Continuous fun a : LGroup k E n => a.left := cont_parts.fst
  have b : Continuous fun a : LGroup k E n => a.right := cont_parts.snd
  { continuous_mul := continuous_induced_rng.2 (((a.comp continuous_fst).mul (cont_permute.comp
      ((a.comp continuous_snd).prodMk (b.comp continuous_fst)))).prodMk ((b.comp continuous_fst).mul (b.comp continuous_snd)))
    continuous_inv := continuous_induced_rng.2 ((cont_permute.comp (a.inv.prodMk b.inv)).prodMk b.inv) }

variable [NumberField k]

omit [∀ i, NumberField (E i)] in
theorem compactSpace : CompactSpace (LGroup k E n) := by
  have := WeilAux.galoisQ
  have : CompactSpace (Gal k) := isCompact_iff_compactSpace.1 k.fixingSubgroup_isClosed.isCompact
  have := compact_unitary
  exact Function.Surjective.compactSpace cont_mk fun a => ⟨(a.left, a.right), rfl⟩

theorem blocks (B : St_blocks) {r : ComplexLGroup k E n →* GL (Fin m) ℂ} (h : IsHolomorphic r) : (∃ r₀, IsUnitaryForm r r₀) ∧
    (∃ (c : ℕ) (d : Fin c → ℕ) (y : Fin c → ℝ) (T : ∀ j, LGroup k E n →* Lift.U (d j)), (∀ j, Continuous fun a : Dual k E n × Gal k => T j ⟨a.1, a.2⟩) ∧ ∑ j, d j = m ∧
      ∀ a z, (r (compact a * central x z)).val.trace = ∑ j, exp (z * y j) * (T j a).val.trace) ∧
    (IsIrreducible r → ∃ y : ℝ, ∀ z, (r (central x z)).val = exp (z * y) • 1) := by
  have := topologicalGroup (k := k) (E := E) (n := n)
  have := compactSpace (k := k) (E := E) (n := n)
  have u (i) : Continuous (Unitary.toUnits : unitaryGroup (Fin (n i)) ℂ → GL (Fin (n i)) ℂ) :=
    Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_subtype_val.comp continuous_inv⟩
  have c : Continuous fun a : LGroup k E n => ((compact a).left, (compact a).right) :=
    (continuous_pi fun i => continuous_pi fun t => (u i).comp ((continuous_apply t).comp ((continuous_apply i).comp cont_parts.fst))).prodMk cont_parts.snd
  obtain ⟨⟨r₀, T, c₀, e₀⟩, b⟩ := B _ m (r.comp compact) (h.1.comp c)
  choose γ hγ using central_compact (k := k) (E := E) (n := n) x
  obtain ⟨⟨c, d, y, S, cS, hd, e⟩, sc⟩ := b γ (fun z => (r (central x z)).val) (fun t a => compact_injective (by rw [map_mul, map_mul, hγ, central_comm]))
    (fun z z' => by rw [central_add, map_mul, Units.val_mul]) (fun p q z => by
      obtain ⟨φ, hφ⟩ := h.2 p q
      let _ := fun i => Fintype.ofFinite (Emb k (E i))
      have d : Differentiable ℂ fun (z : ℂ) i (t : Emb k (E i)) p q => ((central x z : ComplexLGroup k E n).left i t).val p q := by
        simp only [central_val, Matrix.smul_apply, smul_eq_mul]
        fun_prop
      exact ((hφ (central x z).left).1.comp z (d z)).congr_of_eventuallyEq (.of_forall fun z => (hφ (central x z).left).2))
    fun t => by rw [← hγ]; rfl
  refine ⟨⟨r₀, c₀.comp cont_mk, T, e₀⟩, ⟨c, d, y, S, fun j => (cS j).comp cont_mk, hd, fun a z => ?_⟩, fun i => sc fun z => schur i _ fun g => ?_⟩
  · rw [map_mul, Units.val_mul]
    exact e a z
  · rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, central_comm]

end MainClauses.ArithmeticGeometry.FunctorialOperations
