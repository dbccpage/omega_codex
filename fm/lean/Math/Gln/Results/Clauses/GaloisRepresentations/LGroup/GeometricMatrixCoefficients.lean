import Gln.Results.Clauses.AutomorphicForms.Functoriality.RegularFunctions
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InducedDeRham
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InducedRepresentation
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.AdicRepresentations

set_option autoImplicit false

open NumberField Matrix
open scoped MonoidAlgebra

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations

namespace Coef

section Linear
variable {G E : Type} [Group G] [Field E] {n : ℕ}

theorem exists_le {A ι : Type} [Ring A] [Finite ι] (I : ι → Submodule A A) (h : ∀ i, IsSemisimpleModule A (A ⧸ I i)) :
    ∃ J : Submodule A A, IsSemisimpleModule A (A ⧸ J) ∧ ∀ i, J ≤ I i :=
  ⟨_, .congr (LinearMap.pi fun i => (I i).mkQ).quotKerEquivRange, fun i _ m => (Submodule.Quotient.mk_eq_zero _).1 (congrFun (LinearMap.mem_ker.1 m) i)⟩

theorem of_annihilator {A V : Type} [Ring A] [AddCommGroup V] [Module A V] (J : Submodule A A) [IsSemisimpleModule A (A ⧸ J)]
    (h : ∀ a ∈ J, ∀ v : V, a • v = 0) : IsSemisimpleModule A V :=
  isSemisimpleModule_of_isSemisimpleModule_submodule' (p := fun v : V => LinearMap.range (J.liftQ (LinearMap.toSpanSingleton A V v) fun a m => h a m v))
    (fun _ => IsSemisimpleModule.range _) (top_le_iff.1 fun v _ => Submodule.mem_iSup_of_mem v ⟨J.mkQ 1, one_smul A v⟩)

def rep (τ : G →* GL (Fin n) E) : Representation E G (Fin n → E) := System.Induce.act τ

theorem module_iff (τ : G →* GL (Fin n) E) : IsSemisimple τ ↔ IsSemisimpleModule E[G] (rep τ).asModule := by
  rw [← Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  have c (a b : Subrepresentation (rep τ)) : IsCompl a b ↔ IsCompl a.toSubmodule b.toSubmodule := by
    rw [isCompl_iff, isCompl_iff, disjoint_iff, disjoint_iff, codisjoint_iff, codisjoint_iff,
      ← Subrepresentation.toSubmodule_injective.eq_iff, ← Subrepresentation.toSubmodule_injective.eq_iff]
    rfl
  refine ⟨fun s => ⟨fun a => ?_⟩, fun s W st => ?_⟩
  · obtain ⟨W, st, k⟩ := s a.toSubmodule fun g _ m => a.apply_mem_toSubmodule g m
    exact ⟨⟨W, fun g v m => st g v m⟩, (c _ _).2 k⟩
  · obtain ⟨b, k⟩ := s.exists_isCompl ⟨W, fun g v m => st g v m⟩
    exact ⟨b.toSubmodule, fun g _ m => b.apply_mem_toSubmodule g m, (c _ _).1 k⟩

theorem act_single (τ : G →* GL (Fin n) E) (x : E[G]) (a b : Fin n) :
    (rep τ).asAlgebraHom x (Pi.single b 1) a = (MonoidAlgebra.basis G E).constr E (fun g => (τ g).val a b) x := by
  refine LinearMap.congr_fun ((MonoidAlgebra.basis G E).ext
    (f₁ := (LinearMap.proj a).comp ((LinearMap.applyₗ (Pi.single b 1 : Fin n → E)).comp (rep τ).asAlgebraHom.toLinearMap)) fun g => ?_) x
  rw [Module.Basis.constr_basis, MonoidAlgebra.basis_apply]
  show (rep τ).asAlgebraHom (MonoidAlgebra.single g 1) (Pi.single b 1) a = _
  rw [Representation.asAlgebraHom_single_one]
  show ((τ g).val *ᵥ Pi.single b 1) a = _
  simp

theorem semisimple_of_span {τ : G →* GL (Fin n) E} (h : ∀ a b, (fun g => (τ g).val a b) ∈ Submodule.span E
    {φ : G → E | ∃ (N : ℕ) (R : G →* GL (Fin N) E) (c d : Fin N), IsSemisimple R ∧ ∀ g, φ g = (R g).val c d}) : IsSemisimple τ := by
  have key (a b) : ∃ I : Submodule E[G] E[G], IsSemisimpleModule E[G] (E[G] ⧸ I) ∧
      ∀ x ∈ I, (MonoidAlgebra.basis G E).constr E (fun g => (τ g).val a b) x = 0 := by
    refine Submodule.span_induction (p := fun φ _ => ∃ I : Submodule E[G] E[G], IsSemisimpleModule E[G] (E[G] ⧸ I) ∧
      ∀ x ∈ I, (MonoidAlgebra.basis G E).constr E φ x = 0) ?_ ?_ ?_ ?_ (h a b)
    · rintro φ ⟨N, R, c, d, s, e⟩
      obtain rfl := funext e
      have := (module_iff R).1 s
      refine ⟨_, .congr (LinearMap.toSpanSingleton E[G] (rep R).asModule ((rep R).asModuleEquiv.symm (Pi.single d 1))).quotKerEquivRange, fun x m => ?_⟩
      rw [← act_single]
      have z₀ := LinearMap.mem_ker.1 m
      have z := congrArg (rep R).asModuleEquiv z₀
      rw [LinearMap.toSpanSingleton_apply, Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply] at z
      exact congrFun z c
    · obtain ⟨J, s, -⟩ := exists_le (A := E[G]) (ι := Empty) Empty.elim fun i => i.elim
      exact ⟨J, s, fun x _ => by rw [map_zero, LinearMap.zero_apply]⟩
    · rintro φ φ' - - ⟨I, s, e⟩ ⟨I', s', e'⟩
      obtain ⟨J, t, le⟩ := exists_le ![I, I'] (Fin.forall_fin_two.2 ⟨s, s'⟩)
      exact ⟨J, t, fun x m => by rw [map_add, LinearMap.add_apply, e x (le 0 m), e' x (le 1 m), add_zero]⟩
    · rintro c φ - ⟨I, s, e⟩
      exact ⟨I, s, fun x m => by rw [map_smul, LinearMap.smul_apply, e x m, smul_zero]⟩
  choose I s e using key
  obtain ⟨J, t, le⟩ := exists_le (fun p : Fin n × Fin n => I p.1 p.2) fun p => s p.1 p.2
  refine (module_iff τ).2 (of_annihilator J fun x m v => ?_)
  have z : (rep τ).asAlgebraHom x = 0 := (Pi.basisFun E (Fin n)).ext fun b => funext fun a => by
    rw [Pi.basisFun_apply, act_single]
    exact e a b x (le (a, b) m)
  exact LinearMap.congr_fun z ((rep τ).asModuleEquiv v)

theorem semisimple_one : IsSemisimple (1 : G →* GL (Fin n) E) := fun W _ => W.exists_isCompl.imp fun _ c => ⟨fun g v m => by
  rwa [MonoidHom.one_apply, Units.val_one, one_mulVec], c⟩

end Linear

variable {F K : CharactersWithLocalConditions.Fld} [NumberField F] [NumberField K] {ℓ n m : ℕ} [Fact ℓ.Prime]

variable (F ℓ) in
def coefficients : Subalgebra (PadicAlgCl ℓ) (Gal(AlgebraicClosure F/F) → PadicAlgCl ℓ) :=
  (Submodule.span (PadicAlgCl ℓ) {φ | ∃ (N : ℕ) (R : Gal(AlgebraicClosure F/F) →* GL (Fin N) (PadicAlgCl ℓ)) (c d : Fin N),
    (IsGeometric R ∧ IsSemisimple R) ∧ ∀ g, φ g = (R g).val c d}).toSubalgebra
  (Submodule.subset_span ⟨1, 1, 0, 0, ⟨FunctorialOperations.Galois.geometric_one, semisimple_one⟩, fun _ => rfl⟩) fun _ _ a b => by
    refine FunctorialOperations.Galois.span_mul ?_ a b
    rintro φ ⟨N, R, a, b, g, e⟩ φ' ⟨N', R', a', b', g', e'⟩
    obtain ⟨T, t⟩ := System.exists_isTensor R R'
    refine ⟨_, T, finProdFinEquiv (a, a'), finProdFinEquiv (b, b'),
      ⟨System.isGeometric_tensor t g.1 g'.1, System.isSemisimple_tensor t g.2 g'.2⟩, fun x => ?_⟩
    rw [t x, Pi.mul_apply, e, e']
    simp

variable {τ τ' : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)}

theorem entry_mem (g : IsGeometric τ) (s : IsSemisimple τ) (a b : Fin n) : (fun x => (τ x).val a b) ∈ coefficients F ℓ :=
  Submodule.subset_span ⟨n, τ, a, b, ⟨g, s⟩, fun _ => rfl⟩

theorem const_mem (c : PadicAlgCl ℓ) : (fun _ => c) ∈ coefficients F ℓ := (coefficients F ℓ).algebraMap_mem c

theorem of_coefficients (h : ∀ a b, (fun x => (τ x).val a b) ∈ coefficients F ℓ) : IsGeometric τ ∧ IsSemisimple τ := by
  refine ⟨FunctorialOperations.Galois.geometric_of_coefficient fun a b => ?_, semisimple_of_span fun a b =>
    Submodule.span_mono (by rintro _ ⟨N, R, c, d, k, e⟩; exact ⟨N, R, c, d, k.2, e⟩) (h a b)⟩
  refine Submodule.span_induction (p := fun φ _ => FunctorialOperations.Galois.IsCoefficient φ) ?_ ⟨0, 1, 0, FunctorialOperations.Galois.geometric_one, fun _ => rfl⟩
    (fun φ φ' _ _ a b => ?_) ?_ (h a b)
  · rintro φ ⟨N, R, a, b, g, e⟩
    exact ⟨N, R, entryLinearMap _ _ a b, g.1, e⟩
  · obtain ⟨N, R, L, g, e⟩ := FunctorialOperations.Galois.common ![φ, φ'] (Fin.forall_fin_two.2 ⟨a, b⟩)
    exact ⟨N, R, L 0 + L 1, g, fun x => congrArg₂ (· + ·) (e 0 x) (e 1 x)⟩
  · rintro c φ - ⟨N, R, L, g, e⟩
    exact ⟨N, R, c • L, g, fun x => congrArg (c • ·) (e x)⟩

theorem sum_mem' {ι : Type} [Fintype ι] {φ : ι → Gal(AlgebraicClosure F/F) → PadicAlgCl ℓ} (h : ∀ i, φ i ∈ coefficients F ℓ) :
    (fun x => ∑ i, φ i x) ∈ coefficients F ℓ := by
  rw [← Finset.sum_fn]
  exact sum_mem fun i _ => h i

theorem mul_entry {p q r : Type} [Fintype q] {A : Gal(AlgebraicClosure F/F) → Matrix p q (PadicAlgCl ℓ)} {B : Gal(AlgebraicClosure F/F) → Matrix q r (PadicAlgCl ℓ)}
    (a : ∀ i j, (fun x => A x i j) ∈ coefficients F ℓ) (b : ∀ i j, (fun x => B x i j) ∈ coefficients F ℓ) (i j) :
    (fun x => (A x * B x) i j) ∈ coefficients F ℓ :=
  sum_mem' (φ := fun l x => A x i l * B x l j) fun l => mul_mem (a i l) (b l j)

theorem equivariant_mem {h : F ≤ K} {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure F/F)} (t : IsRestriction h res)
    {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) (PadicAlgCl ℓ)} (g : IsGeometric ρ) (s : IsSemisimple ρ)
    (Φ : Gal(AlgebraicClosure F/F) → Matrix (Fin n) (Fin m) (PadicAlgCl ℓ)) (eq : ∀ y x, Φ (res y * x) = (ρ y).val * Φ x)
    (u : Gal(AlgebraicClosure F/F)) (a b) : (fun x => Φ (u * x) a b) ∈ coefficients F ℓ := by
  obtain ⟨N, T, ind⟩ := System.exists_induced t ρ
  have gT : IsGeometric T := ⟨System.continuous_induced t g ind, System.ramified_induced t g ind, System.isDeRham_induced t g.deRham ind⟩
  have sT := System.isSemisimple_induced t s ind
  obtain ⟨_, _, hr⟩ := t
  have := System.Clifford.finiteIndex hr
  have inj := System.Induce.injective hr
  have := Fintype.ofFinite (Gal(AlgebraicClosure F/F) ⧸ res.range)
  obtain ⟨e, he⟩ := ind
  have sum (x) : Φ x = ∑ y : Gal(AlgebraicClosure F/F) ⧸ res.range, System.Induce.ext res ρ (x * y.out) * Φ y.out⁻¹ := by
    rw [Finset.sum_eq_single ((x⁻¹ : Gal(AlgebraicClosure F/F)) : Gal(AlgebraicClosure F/F) ⧸ res.range)]
    · obtain ⟨z, hz⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((x⁻¹ : Gal(AlgebraicClosure F/F)) : Gal(AlgebraicClosure F/F) ⧸ res.range)).symm
      rw [inv_inv] at hz
      rw [← hz, System.Induce.ext_res inj, ← eq, hz, mul_inv_cancel_right]
    · intro y _ k
      rw [System.Induce.ext_of_notMem fun mem => k ((QuotientGroup.eq.2 (by rwa [inv_inv])).trans (QuotientGroup.out_eq' y)).symm, Matrix.zero_mul]
    · simp
  simp only [sum (u * _), Matrix.sum_apply]
  refine sum_mem' fun y => mul_entry (A := fun x => System.Induce.ext res ρ (u * x * y.out)) (B := fun _ => Φ y.out⁻¹) (fun c d => ?_) (fun _ _ => const_mem _) a b
  have val (x) : System.Induce.ext res ρ (u * x * y.out) c d = ((T (y.out * u)).val * (T x).val) (e (y, c)) (e (y, d)) := by
    rw [← Units.val_mul, ← map_mul, he, show y.out⁻¹ * (y.out * u * x) * y.out = u * x * y.out by group]
    rfl
  simp only [val]
  exact mul_entry (A := fun _ => (T (y.out * u)).val) (fun _ _ => const_mem _) (entry_mem gT sT) _ _

end Coef

open Coef in
theorem of_isomorphic {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ n : ℕ} [Fact ℓ.Prime] {τ τ' : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)} :
    ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic τ τ' → IsGeometric τ → IsSemisimple τ → IsGeometric τ' ∧ IsSemisimple τ' := by
  rintro ⟨T, e⟩ g s
  refine of_coefficients fun a b => ?_
  simp only [e, Units.val_mul]
  exact mul_entry (B := fun _ => T⁻¹.val) (mul_entry (A := fun _ => T.val) (fun _ _ => const_mem _) (entry_mem g s)) (fun _ _ => const_mem _) a b

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
