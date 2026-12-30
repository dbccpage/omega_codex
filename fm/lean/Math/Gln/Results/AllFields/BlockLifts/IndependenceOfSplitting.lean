import Gln.Results.AllFields.BlockLifts.Embedding
import Gln.Results.Clauses.GaloisRepresentations.LGroup.SatakeLemmas
import Gln.Results.Clauses.GaloisRepresentations.LGroup.GeometricMatrixCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.BlockLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open SatakeAux

variable {k : Fld} [NumberField k] {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {A : ∀ i, Isob (E i)} {n : Fin s → ℕ} (S S' : Splitting k A n)
  (l : Lift.Parameters k S.f) (l' : Lift.Parameters k S'.f)

theorem isParameter (par : FunctorialOperations.IsParameter S.x l) : IsParameter S l where
  fin v g i u m := by
    rw [S.isBlockEmbedding.trace_block, S.isSplitting.sum (fun _ B => characterAt B _ _ _) (fun _ => characterAt_zero ..) fun _ _ _ => characterAt_add ..]
    exact Finset.sum_congr rfl fun j q => par.fin v g j u ((Finset.mem_filter.1 q).2 ▸ m)
  real w z i u m := by
    rw [S.isBlockEmbedding.trace_block, S.isSplitting.sum (fun i B => characterOnNontrivialCoset B (along (l.e w.1) u (E i)) z) (fun _ => trR_zero ..) fun _ _ _ => trR_add ..]
    exact Finset.sum_congr rfl fun j q => par.real w z j u ((Finset.mem_filter.1 q).2 ▸ m)
  complex w z i u := by
    rw [S.isBlockEmbedding.trace_block, S.isSplitting.sum (fun i B => characterOnComplexUnits B (along (l.e w) u (E i)) z) (fun _ => trC_zero ..) fun _ _ _ => trC_add ..]
    exact Finset.sum_congr rfl fun j _ => par.complex w z j u

def twisted (v : AutomorphicTensorProduct.Pl k) := Std.twist S.x (l.fin v) (fun g => deg k (ptV k v).P g.1 * Real.log (ptV k v).q) fun a b => by
  rw [← add_mul, ← Int.cast_add]
  exact congrArg (fun z : ℤ => (z : ℂ) * _) (weil.mul (ptV k v) _ a.1.2 _ b.1.2)

theorem semisimple (v) (π : _ →* Gal k) (h : ∀ g, (S.β.comp (twisted S l v) g).right = π g) (i) (u : Gal k) : IsSemisimple (entry (S.β.comp (twisted S l v)) π h i u) := by
  refine Coef.semisimple_of_span fun b c => ?_
  obtain z | ⟨j, b', c', rfl, z⟩ := S.isBlockEmbedding.entries i b c
  · exact (congrArg (· ∈ _) (funext fun g => z _ u)).mpr (zero_mem _)
  have h' (g) : (twisted S l v g).right = π g := (S.isBlockEmbedding.right _).symm.trans (h g)
  refine Submodule.subset_span ⟨_, entry (twisted S l v) π h' j u, b', c', semisimple_adjoint fun g => ?_, fun g => z _ u⟩
  obtain ⟨z, U, e⟩ : ∃ (z : ℂ) (U : Lift.U _), (entry (twisted S l v) π h' j u g).val = z • U.val := ⟨_, _, mul_central ..⟩
  refine ⟨star z * z, ?_⟩
  rw [map_inv, ← mul_one (_ᴴ), ← (entry (twisted S l v) π h' j u g).mul_inv, ← mul_assoc, e, conjTranspose_smul, smul_mul_smul_comm,
    show U.valᴴ * U.val = 1 from U.2.1, smul_mul_assoc, one_mul]

theorem conjugate (par : IsParameter S l) (par' : IsParameter S' l') (v) :
    ∃ a : ComplexLGroup k E n, a.right = 1 ∧ ∀ g, S'.β (normTwistFinite S'.x l' v g) = a * S.β (normTwistFinite S.x l v g) * a⁻¹ := by
  let π := SemidirectProduct.rightHom.comp (l.fin v)
  have hπ (g) : (π g : GQ) = g.1 := (l.isFin v g).1
  have h (g) : (S.β.comp (twisted S l v) g).right = π g := (S.isBlockEmbedding.right _).trans (mul_one _)
  have h' (g) : (S'.β.comp (twisted S' l' v) g).right = π g :=
    (S'.isBlockEmbedding.right _).trans ((mul_one _).trans (Subtype.ext ((l'.isFin v g).1.trans (hπ g).symm)))
  refine shapiro _ _ π h h' fun i y => ?_
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
  refine IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ ℂ _ _ _ (semisimple S l v π h i u) (semisimple S' l' v π h' i u) fun g => ?_
  have m : (u : GQ)⁻¹ * g.1.1 * u ∈ Gal (E i) := hπ g ▸ ((eq_comm.trans inv_smul_eq_iff.symm).trans (FunctorialityConsequences.fix_iff (π g) u u)).1 g.2
  exact (par.fin v g i u m).trans (par'.fin v g i u m).symm

theorem lifts (C : ComplexLifts) (al : Algebraic) (sp : Splittings) : Lifts := fun k _ s E _ h A n => by
  replace C (S : Splitting k A n) := C k _ _ S.f fun j => ⟨h _, S.isSplitting.1 j⟩
  have par (S l) := isParameter S l (((C S).2.2.2 S.x).1 l)
  refine ⟨fun S l => ⟨par S l, fun S' l' => conjugate S S' l l' (par S l) (par S' l')⟩, fun m r hol rk => ?_⟩
  have L (S) := ((C S).2.2.2 S.x).2 m (r.comp S.β) ((al k _ _ (fun _ => h _) _ m _).1 (S.isBlockEmbedding.algebraic ((al k s E h n m r).2 hol)))
  obtain ⟨S⟩ := (((sp k s E h).2 A).1 n).2 rk
  obtain ⟨Y, y, -⟩ := (L S).1
  have same (S' : Splitting k A n) (Y') (y' : IsComplexLift S'.f S'.x (r.comp S'.β) Y') : Y' = Y := eq_of_characterAt fun v g q c => by
    obtain ⟨l⟩ := (C S).2.2.1
    obtain ⟨l'⟩ := (C S').2.2.1
    obtain ⟨a, -, e⟩ := conjugate S S' l l' (par S l) (par S' l') v
    refine ((y' l').1 v (⟨g, q⟩, c)).symm.trans (.trans ?_ ((y l).1 v (⟨g, q⟩, c)))
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, e, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, trace_units_conj]
  refine ⟨Y, ((L S).2.2.2 Y y).1, fun S' Y' => ⟨same S' Y', fun e => ?_⟩⟩
  obtain ⟨Z, z, -⟩ := (L S').1
  rwa [e, ← same S' Z z]

end SectionsAndComplements.Close.BlockLifts
