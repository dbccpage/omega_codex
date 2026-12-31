import Gln.Results.Clauses.AutomorphicForms.Functoriality.LinearAlgebraSteps
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.ZariskiClosure
import Gln.Results.Clauses.LFunctions.RankinSelberg.ArchimedeanParameters
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Subquotients
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.TensorProduct
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.GeometricDual
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.GeometricDirectSum
import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Examples

set_option autoImplicit false

open NumberField Matrix FontaineMazurTheory.Checks.DeRhamExamples

namespace MainClauses.ArithmeticGeometry.FunctorialOperations.Galois

theorem span_mul {X E : Type} [Field E] {S : Set (X → E)} (h : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {a b : X → E}
    (ha : a ∈ Submodule.span E S) (hb : b ∈ Submodule.span E S) : a * b ∈ Submodule.span E S := by
  have := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at this
  exact Submodule.span_mono (Set.mul_subset_iff.2 h) this

theorem exists_enum {ι α β : Type} [Nonempty α] (f : α → β) (a : ι → β) (s : Finset ι) :
    ∀ M : Multiset α, M.map f = s.val.map a → ∃ p : ι → α, M = s.val.map p ∧ ∀ b ∈ s, f (p b) = a b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun M h => ⟨fun _ => Classical.arbitrary α, by simpa using h, by simp⟩
  | insert b s no ih =>
    intro M h
    rw [Finset.insert_val_of_notMem no, Multiset.map_cons] at h
    obtain ⟨x, mem, hx, rest⟩ := (Multiset.map_eq_cons f M _ _).2 h
    obtain ⟨p, e, hp⟩ := ih _ rest
    have same (c) (m : c ∈ s) : Function.update p b x c = p c := Function.update_of_ne (ne_of_mem_of_not_mem m no) _ _
    refine ⟨Function.update p b x, ?_, Finset.forall_mem_insert _ _ _ |>.2 ⟨by rw [Function.update_self, hx], fun c m => by rw [same c m, hp c m]⟩⟩
    rw [Finset.insert_val_of_notMem no, Multiset.map_cons, Function.update_self, Multiset.map_congr rfl same, ← e, Multiset.cons_erase mem]

theorem semisimple_map {G E E' : Type} [Group G] [Field E] [Field E'] (s : E ≃+* E') {n : ℕ} {τ : G →* GL (Fin n) E} {τ' : G →* GL (Fin n) E'}
    (h : ∀ g, (τ' g).val = (τ g).val.map s) (ss : IsSemisimple τ) : IsSemisimple τ' := by
  have := RingHomInvPair.of_ringEquiv s
  have := RingHomInvPair.of_ringEquiv_symm s
  let φ : (Fin n → E) ≃ₛₗ[(s : E →+* E')] (Fin n → E') :=
    { toFun := fun v i => s (v i)
      invFun := fun v i => s.symm (v i)
      map_add' := fun _ _ => funext fun _ => map_add s _ _
      map_smul' := fun _ _ => funext fun _ => map_mul s _ _
      left_inv := fun _ => funext fun _ => s.symm_apply_apply _
      right_inv := fun _ => funext fun _ => s.apply_symm_apply _ }
  have comm (g v) : φ ((τ g).val *ᵥ v) = (τ' g).val *ᵥ φ v := funext fun i => by
    rw [h]
    exact RingHom.map_mulVec (s : E →+* E') _ _ i
  intro W st
  obtain ⟨U, rfl⟩ := (Submodule.orderIsoMapComap φ).surjective W
  obtain ⟨U', st', c⟩ := ss U fun g v m => by
    obtain ⟨y, my, e⟩ := st g (φ v) ⟨v, m, rfl⟩
    exact φ.injective (e.trans (comm g v).symm) ▸ my
  refine ⟨_, ?_, (Submodule.orderIsoMapComap φ).isCompl c⟩
  rintro g _ ⟨v, m, rfl⟩
  exact ⟨_, st' g v m, comm g v⟩

theorem semisimple_iff {G : Type} [Group G] {n : ℕ} (τ : G →* GL (Fin n) ℂ) : IsSemisimple τ ↔ SatoTateMaximalCompact.IsSemisimple (Set.range fun g => (τ g).val) := by
  simp only [IsSemisimple, SatoTateMaximalCompact.IsSemisimple, SatoTateMaximalCompact.Stable, Set.forall_mem_range, and_comm]

theorem torus {n : ℕ} {f : GL (Fin n) ℂ → ℂ} (reg : f ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin n)) (p : Fin n → ℤ × ℂ) (N : Multiset (ℤ × ℂ)) (ψ : ℤ × ℂ → ℂ)
    (zero : ψ 0 = 1) (add : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (h : ∀ l : ℂˣ →* GL (Fin n) ℂ, (∀ u, (l u).val = diagonal fun b => Arch.ch (p b) u) → ∀ u, f (l u) = (N.map fun a => Arch.ch a u).sum)
    (g : GL (Fin n) ℂ) (hg : g.val = diagonal fun b => ψ (p b)) : f g = (N.map ψ).sum := by
  let χ (a : ℤ × ℂ) (x : Option ℂˣ) : ℂ := x.elim (ψ a) (Arch.ch a)
  have χ0 : χ 0 = 1 := funext fun x => by
    rcases x with _ | u
    · exact zero
    · show AutomorphicRepresentationsGL.chC 0 0 u = 1
      simp [AutomorphicRepresentationsGL.chC]
  have χa (a b) : χ (a + b) = χ a * χ b := funext fun x => by
    rcases x with _ | u
    · exact add a b
    · exact Arch.chC_add _ _ _ _ u
  have inv (a b) (e : a + b = 0) (x) : χ a x * χ b x = 1 := (congrFun (χa a b) x).symm.trans (by rw [e, χ0]; rfl)
  let D (x : Option ℂˣ) : GL (Fin n) ℂ := ⟨diagonal fun b => χ (p b) x, diagonal fun b => χ (-p b) x,
    by simp only [diagonal_mul_diagonal, inv _ _ (add_neg_cancel _), diagonal_one], by simp only [diagonal_mul_diagonal, inv _ _ (neg_add_cancel _), diagonal_one]⟩
  have dg (q : Fin n → ℤ × ℂ) (i j) : (fun x => diagonal (fun b => χ (q b) x) i j) ∈ Submodule.span ℂ (Set.range χ) := by
    by_cases e : i = j
    · simp only [e, diagonal_apply_eq]
      exact Submodule.subset_span ⟨_, rfl⟩
    · simp only [diagonal_apply_ne _ e]
      exact Submodule.zero_mem _
  have mem : (fun x => f (D x)) ∈ Submodule.span ℂ (Set.range χ) :=
    SatoTateMaximalCompact.ZariskiClosure.ind (P := fun f => (fun x => f (D x)) ∈ Submodule.span ℂ (Set.range χ)) (dg p) (dg fun b => -p b)
      (fun c => by simpa [Pi.smul_def] using Submodule.smul_mem _ c (Submodule.subset_span (R := ℂ) (s := Set.range χ) ⟨0, χ0⟩))
      (fun _ _ a b => add_mem a b) (fun _ _ a b => span_mul (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨_, χa a b⟩) a b) f reg
  have mem' : (N.map χ).sum ∈ Submodule.span ℂ (Set.range χ) := multiset_sum_mem _ fun a m => by
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 m
    exact Submodule.subset_span ⟨b, rfl⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (sub_mem mem mem')
  have val (x) : (c.sum fun a t => t * χ a x) = f (D x) - (N.map fun a => χ a x).sum := by
    have := congrFun hc x
    rwa [Finsupp.sum, Finset.sum_apply, Pi.sub_apply, Pi.multiset_sum_apply, Multiset.map_map] at this
  let l : ℂˣ →* GL (Fin n) ℂ := .mk' (fun u => D (some u)) fun u v => Units.ext (by
    show diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun b => map_mul (Arch.ch (p b)) u v))
  have c0 : c = 0 := linearIndependent_iff.1 ((linearIndependent_monoidHom ℂˣ ℂ).comp Arch.ch Arch.ch_injective₂) c (funext fun u => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
    exact (val (some u)).trans (sub_eq_zero.2 (h l (fun _ => rfl) u)))
  have := val none
  rw [c0, Finsupp.sum_zero_index, eq_comm, sub_eq_zero] at this
  obtain rfl : g = D none := Units.ext hg
  exact this

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ n m : ℕ} [Fact ℓ.Prime]

theorem geometric_image {τ : Gal(AlgebraicClosure F/F) →* GL (Fin m) (PadicAlgCl ℓ)} {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)}
    (h : PureGeometricRepresentations.IsImage τ ρ) (geo : IsGeometric ρ) : IsGeometric τ :=
  ⟨h.continuous geo.1, geo.2.subset fun _ ⟨𝔓, a, b, g, c, ne⟩ => ⟨𝔓, a, b, g, c, mt h.eq_one ne⟩, h.isDeRham ((geometric_iff _).2 ⟨geo.1, geo.2, geo.3⟩)⟩

theorem geometric_one : IsGeometric (1 : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)) := by
  obtain ⟨a, b, c⟩ := (geometric_iff _).1 (geometric_artin (ℓ := ℓ) (r := n) (⊥ : IntermediateField F (AlgebraicClosure F)) 1)
  exact ⟨a, b, c⟩

def IsCoefficient (φ : Gal(AlgebraicClosure F/F) → PadicAlgCl ℓ) : Prop :=
  ∃ (N : ℕ) (R : Gal(AlgebraicClosure F/F) →* GL (Fin N) (PadicAlgCl ℓ)) (L : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ),
    IsGeometric R ∧ ∀ g, φ g = L (R g).val

theorem common {k : ℕ} (φ : Fin k → Gal(AlgebraicClosure F/F) → PadicAlgCl ℓ) (h : ∀ j, IsCoefficient (φ j)) :
    ∃ (N : ℕ) (R : Gal(AlgebraicClosure F/F) →* GL (Fin N) (PadicAlgCl ℓ)) (L : Fin k → Matrix (Fin N) (Fin N) (PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ),
      IsGeometric R ∧ ∀ j g, φ j g = L j (R g).val := by
  choose N R L geo e using h
  obtain ⟨D, T, rep⟩ := IsobaricReciprocityDirectSums.st_assemble _ _ _ k N R rfl
  refine ⟨_, T, fun j => (L j) ∘ₗ ⟨⟨fun M => D.p j * M * D.s j, fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by
      simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]⟩,
    (IsobaricReciprocityDirectSums.st_geometric F ℓ _ k N D T R rep).2 geo, fun j g => (e j g).trans (congrArg (L j) ?_)⟩
  show _ = D.p j * (T g).val * D.s j
  rw [(rep g j).1, Matrix.mul_assoc, D.one, Matrix.mul_one]

theorem coefficient_reg (σ : PadicAlgCl ℓ ≃+* ℂ) {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)} (geo : IsGeometric ρ)
    {f : GL (Fin n) ℂ → ℂ} (reg : f ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin n)) : IsCoefficient fun g => σ.symm (f (GeneralLinearGroup.map σ.toRingHom (ρ g))) := by
  let S : Set (Gal(AlgebraicClosure F/F) → PadicAlgCl ℓ) :=
    {φ | ∃ (N : ℕ) (R : Gal(AlgebraicClosure F/F) →* GL (Fin N) (PadicAlgCl ℓ)) (a b : Fin N), IsGeometric R ∧ ∀ g, φ g = (R g).val a b}
  have mem : (fun g => σ.symm (f (GeneralLinearGroup.map σ.toRingHom (ρ g)))) ∈ Submodule.span (PadicAlgCl ℓ) S := by
    refine SatoTateMaximalCompact.ZariskiClosure.ind (P := fun f => (fun g => σ.symm (f (GeneralLinearGroup.map σ.toRingHom (ρ g)))) ∈ Submodule.span (PadicAlgCl ℓ) S)
      (fun a b => Submodule.subset_span ⟨n, ρ, a, b, geo, fun g => σ.symm_apply_apply _⟩)
      (fun a b => Submodule.subset_span ⟨n, dual ρ, b, a, DualFunctionalEquation.st_geometric F ℓ n ρ geo, fun g => σ.symm_apply_apply _⟩) (fun c => ?_)
      (fun _ _ a b => ?_) (fun _ _ a b => ?_) f reg
    · have one : (1 : Gal(AlgebraicClosure F/F) → PadicAlgCl ℓ) ∈ S := ⟨1, 1, 0, 0, geometric_one, fun _ => rfl⟩
      simpa [Pi.smul_def] using Submodule.smul_mem _ (σ.symm c) (Submodule.subset_span (R := PadicAlgCl ℓ) one)
    · simp only [map_add]
      exact add_mem a b
    · simp only [map_mul]
      refine span_mul ?_ a b
      rintro φ ⟨N, R, a, b, g, e⟩ φ' ⟨N', R', a', b', g', e'⟩
      obtain ⟨T, t⟩ := System.exists_isTensor R R'
      refine ⟨_, T, finProdFinEquiv (a, a'), finProdFinEquiv (b, b'), System.isGeometric_tensor t g g', fun x => ?_⟩
      rw [t x, Pi.mul_apply, e, e']
      simp
  refine Submodule.span_induction (p := fun φ _ => IsCoefficient φ) ?_ ⟨n, ρ, 0, geo, fun _ => rfl⟩ (fun φ φ' _ _ a b => ?_) ?_ mem
  · rintro φ ⟨N, R, a, b, g, e⟩
    exact ⟨N, R, entryLinearMap _ _ a b, g, e⟩
  · obtain ⟨N, R, L, g, e⟩ := common ![φ, φ'] (Fin.forall_fin_two.2 ⟨a, b⟩)
    exact ⟨N, R, L 0 + L 1, g, fun x => congrArg₂ (· + ·) (e 0 x) (e 1 x)⟩
  · rintro c φ - ⟨N, R, L, g, e⟩
    exact ⟨N, R, c • L, g, fun x => congrArg (c • ·) (e x)⟩

theorem geometric_of_coefficient {τ : Gal(AlgebraicClosure F/F) →* GL (Fin m) (PadicAlgCl ℓ)} (h : ∀ a b, IsCoefficient fun g => (τ g).val a b) :
    IsGeometric τ := by
  obtain ⟨N, R, L, g, e⟩ := common (fun j g => (τ g).val (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) fun _ => h _ _
  refine geometric_image (ρ := R) ⟨⟨⟨fun M => Matrix.of fun a b => L (finProdFinEquiv (a, b)) M, fun _ _ => ?_⟩, fun _ _ => ?_⟩, fun x => ?_⟩ g
  · ext; simp
  · ext; simp
  · ext a b
    have := e (finProdFinEquiv (a, b)) x
    rw [Equiv.symm_apply_apply] at this
    exact this

end MainClauses.ArithmeticGeometry.FunctorialOperations.Galois
