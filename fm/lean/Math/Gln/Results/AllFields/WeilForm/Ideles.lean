import Gln.Results.AllFields.WeilForm.Reduction
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.CuspidalBijection
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.FiniteVectors
import Gln.Results.Clauses.LFunctions.RankinSelberg.RiemannHypothesis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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

section
variable {k : Type} [Field k] [NumberField k]

theorem det_components {n : ℕ} {e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n} (he : RamanujanSelberg.IsAdelicModelComparison e) (g) : adelicDet (e g) = components (GeneralLinearGroup.det g) := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)) (Units.ext ?_)
  · exact (congrArg (fun x => (GeneralLinearGroup.det x).val) ((he g).1 w)).trans (RingHom.map_det _ _).symm
  · exact (congrArg (fun x => (GeneralLinearGroup.det x).val) ((he g).2.1 w)).trans (RingHom.map_det _ _).symm
  · exact (congrArg (fun x => (GeneralLinearGroup.det x).val) (he g).2.2).trans (RingHom.map_det _ _).symm

theorem components_mul (x y : (RamanujanSelberg.Ad k)ˣ) : components (x * y) = components x * components y :=
  Prod.ext (Prod.ext (funext fun _ => map_mul ..) (funext fun _ => map_mul ..)) (map_mul ..)

theorem components_cont : Continuous (components (K := k)) := by
  have ev (w) : Continuous (RamanujanSelberg.evI (K := k) w) := (continuous_apply w).comp continuous_fst
  refine .prodMk (.prodMk (continuous_pi fun w => Continuous.units_map _ ?_) (continuous_pi fun w => Continuous.units_map _ ?_)) (Continuous.units_map _ continuous_snd)
  · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal w.2).continuous.comp (ev _)
  · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex w.2).continuous.comp (ev _)

theorem components_rat (a : kˣ) : components (IdeleGroup.unitEmbedding (𝓞 k) k a) = principalIdele₂ k a := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k 1
  have h := det_components he (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) (GeneralLinearGroup.scalar (Fin 1) a))
  rw [(RamanujanSelberg.isoB k 1 e he).1] at h
  have d {A : Type} [CommRing A] (f : k →+* A) : GeneralLinearGroup.det (GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin 1) a)) = Units.map f.toMonoidHom a :=
    Units.ext ((det_fin_one _).trans (by simp))
  rw [d] at h
  exact h.symm.trans (Prod.ext (Prod.ext (funext fun _ => d _) (funext fun _ => d _)) (d _))

theorem modulus_eq (x : (RamanujanSelberg.Ad k)ˣ) : modulus x = abI (components x) := by
  refine congrArg₂ (· * ·) ((InfinitePlace.prod_eq_prod_mul_prod _).trans (congrArg₂ (· * ·) ?_ ?_)) rfl
  · refine Finset.prod_congr (by ext; simp) fun w _ => ?_
    rw [w.2.mult_eq_one, pow_one]
    exact ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal w.2).norm_map_of_map_zero (map_zero _) _).symm
  · refine Finset.prod_congr (by ext; simp) fun w _ => ?_
    rw [w.2.mult_eq_two]
    exact congrArg (· ^ 2) ((InfinitePlace.Completion.isometry_extensionEmbedding w.1).norm_map_of_map_zero (map_zero _) _).symm

theorem components_place (v : RamanujanSelberg.Pl k) (x : (v.adicCompletion k)ˣ) : components (IdeleGroup.ofAdicCompletion (𝓞 k) k v x) = localIdeleEmbedding₂ v x := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext (map_one (InfinitePlace.Completion.ringEquivRealOfIsReal w.2)))
    (funext fun w => Units.ext (map_one (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2)))) (Units.ext (ext_ev fun w => ?_))
  by_cases h : w = v
  · subst h
    exact (RestrictedProduct.mulSingle_eq_same (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) ..).trans (ev_update_self w 1 x.val).symm
  · exact (RestrictedProduct.mulSingle_eq_of_ne (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) _ h).trans ((ev_update_ne h 1 x.val).trans (map_one _)).symm

theorem modulus_place (v : RamanujanSelberg.Pl k) (x : (v.adicCompletion k)ˣ) : modulus (IdeleGroup.ofAdicCompletion (𝓞 k) k v x) = ‖x.val‖ := by
  rw [modulus_eq, components_place, ideleNorm_localIdeleInclusion]
end

variable {k : Fld} [NumberField k]

theorem exists_class (O : GeneralLinearForms.MainStatements₂.Foundations k) {χ : Hecke k} (u : UH χ) : ∃ (ξ : GeneralLinearForms.MainStatements₂.Weil2.IdeleClass k →ₜ* Circle) (π : GeneralLinearForms.MainStatements₂.CuspidalRep k),
    (∀ x, (ξ (QuotientGroup.mk x) : ℂ) = χ.χ (components x)) ∧ GeneralLinearForms.MainStatements₂.Weil2.IsCharacter ξ π ∧ Dict.Same {π} (isobaricOfHecke χ) := by
  let ψ : (RamanujanSelberg.Ad k)ˣ →* Circle := .mk' (fun x => ⟨χ.χ (components x), mem_sphere_zero_iff_norm.2 (u _)⟩) fun x y => Circle.ext (by
    show ((χ.χ (components (x * y)) : ℂˣ) : ℂ) = χ.χ (components x) * χ.χ (components y)
    rw [components_mul, map_mul, Units.val_mul])
  have c : Continuous ψ := (Units.continuous_val.comp (χ.cont.comp components_cont)).subtype_mk _
  have t : IdeleGroup.principalSubgroup (𝓞 k) k ≤ ψ.ker := by
    rintro _ ⟨a, rfl⟩
    refine Circle.ext ?_
    show ((χ.χ (components _) : ℂˣ) : ℂ) = 1
    rw [components_rat, χ.triv, Units.val_one]
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k 1
  obtain ⟨φ, mem, ne, -⟩ := RamanujanSelberg.upV k 1 χ.cusp
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 mem.1
  have a0 : a ≠ 0 := fun z => ne (by rw [z, zero_smul])
  have mem' : (fun g => (χ.χ (adelicDet g) : ℂ)) ∈ χ.cusp.fin := ⟨Submodule.mem_span_singleton_self _, by
    have : FiniteDimensional ℂ (Submodule.span ..) := mem.2
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun x => SymplecticTransfer.rt x (a • fun g => (χ.χ (adelicDet g) : ℂ))) '' (StandardMaximalCompactAdelic k 1 : Set _))) (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.smul_mem_iff _ a0).1 (Submodule.subset_span ⟨x, hx, rfl⟩)⟩
  obtain ⟨V, p, q, m, s⟩ := Dict.generate O (Dict.s_vector k) one_pos (LocalLanglandsTheory.Chars.unit_isobaricOfHecke u _ (Multiset.mem_singleton_self _)) he mem' (fun z => ne (by rw [z, smul_zero]))
  refine ⟨⟨QuotientGroup.lift _ ψ t, c.quotient_lift _⟩, _, fun _ => rfl, ⟨rfl, ?_⟩, s⟩
  simp only [det_components he] at m
  exact m.1

end SectionsAndComplements.Close.WeilForm
