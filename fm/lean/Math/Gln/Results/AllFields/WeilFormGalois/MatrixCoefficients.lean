import Gln.Results.Clauses.GaloisRepresentations.LGroup.GeometricMatrixCoefficients
import Gln.Results.Clauses.GaloisRepresentations.LGroup.ParameterExtension
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.FromSemisimplification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gr.Join
open MainClauses.ArithmeticGeometry

section
variable {X Y K K' : Type} [Field K] [Field K'] {S : Subalgebra K (X → K)} {n : ℕ}

theorem sum_mem' {ι : Type} [Fintype ι] {φ : ι → X → K} (h : ∀ i, φ i ∈ S) : (fun x => ∑ i, φ i x) ∈ S := by
  rw [← Finset.sum_fn]
  exact sum_mem fun i _ => h i

theorem mul_entry {A B : X → Matrix (Fin n) (Fin n) K} (a : ∀ i j, (fun x => A x i j) ∈ S) (b : ∀ i j, (fun x => B x i j) ∈ S) (i j) : (fun x => (A x * B x) i j) ∈ S :=
  sum_mem' (φ := fun l x => A x i l * B x l j) fun l => mul_mem (a i l) (b l j)

theorem adjoin_mem (ι : K' ≃+* K) (l : X → Y) {T : Set (Y → K')} (h : ∀ f ∈ T, (fun x => ι (f (l x))) ∈ S) {f} (m : f ∈ Algebra.adjoin K' T) : (fun x => ι (f (l x))) ∈ S := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact h g m
  | algebraMap c => exact S.algebraMap_mem (ι c)
  | add _ _ _ _ a b => simp only [Pi.add_apply, map_add]; exact add_mem a b
  | mul _ _ _ _ a b => simp only [Pi.mul_apply, map_mul]; exact mul_mem a b

theorem trace_of_map (ι : K ≃+* K') {M M' : Matrix (Fin n) (Fin n) K} (h : (M.map ι).charpoly = (M'.map ι).charpoly) : M.trace = M'.trace :=
  ι.injective ((map_sum ι _ _).trans ((PureGeometricRepresentations.trace_eq h).trans (map_sum ι _ _).symm))

theorem charpoly_conj (ι : K ≃+* K') (T M : GL (Fin n) K) : ((T * M * T⁻¹).val.map ι).charpoly = (M.val.map ι).charpoly := by
  refine (charpoly_map _ ι.toRingHom).trans (.trans ?_ (charpoly_map _ ι.toRingHom).symm)
  rw [Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj]

variable {G G' : Type} [Group G] [Group G'] {τ : G →* GL (Fin n) K}

theorem semisimple_comp {κ : G' →* G} (s : Function.Surjective κ) : IsSemisimple (τ.comp κ) ↔ IsSemisimple τ := by
  simp only [IsSemisimple, s.forall, MonoidHom.comp_apply]

theorem semisimple_diag (h : ∀ g, (τ g).val.IsDiag) : IsSemisimple τ := LGroupGaloisRepresentations.Coef.semisimple_of_span fun a b => by
  obtain rfl | ne := eq_or_ne a b
  · let χ : G →* GL (Fin n) K := MonoidHom.toHomUnits ⟨⟨fun g => (τ g).val a a • 1, by simp⟩, fun g g' => by
      show (τ (g * g')).val a a • _ = _
      rw [smul_mul_smul_comm, mul_one, map_mul, Units.val_mul, mul_apply, Finset.sum_eq_single a (fun c _ k => by rw [h g k.symm, zero_mul]) fun k => (k (Finset.mem_univ a)).elim]⟩
    have val (g) : (χ g).val = (τ g).val a a • 1 := rfl
    refine Submodule.subset_span ⟨n, χ, a, a, fun W _ => W.exists_isCompl.imp fun W' c => ⟨fun g v m => ?_, c⟩, fun g => by simp [val]⟩
    rw [val, smul_mulVec, one_mulVec]
    exact W'.smul_mem _ m
  · rw [show (fun g => (τ g).val a b) = 0 from funext fun g => h g ne]
    exact zero_mem _

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace K]

theorem continuous_of_val (h : ∀ a b, Continuous fun g => (τ g).val a b) : Continuous τ := Units.continuous_iff.2 ⟨continuous_matrix h, by
  simp only [← map_inv]
  exact (continuous_matrix h).comp continuous_inv⟩
end

variable {G : Type} [Group G] {ℓ n : ℕ} [Fact ℓ.Prime] {τ τ' : G →* GL (Fin n) (PadicAlgCl ℓ)}

variable (G ℓ) in
def coef : Subalgebra (PadicAlgCl ℓ) (G → PadicAlgCl ℓ) :=
  (Submodule.span (PadicAlgCl ℓ) {φ | ∃ (N : ℕ) (R : G →* GL (Fin N) (PadicAlgCl ℓ)) (c d : Fin N), IsSemisimple R ∧ ∀ g, φ g = (R g).val c d}).toSubalgebra
  (Submodule.subset_span ⟨1, 1, 0, 0, LGroupGaloisRepresentations.Coef.semisimple_one, fun _ => rfl⟩) fun _ _ a b => by
    refine FunctorialOperations.Galois.span_mul ?_ a b
    rintro φ ⟨N, R, a, b, g, e⟩ φ' ⟨N', R', a', b', g', e'⟩
    obtain ⟨T, t⟩ := System.exists_isTensor R R'
    refine ⟨_, T, finProdFinEquiv (a, a'), finProdFinEquiv (b, b'), System.isSemisimple_tensor t g g', fun x => ?_⟩
    rw [t x, Pi.mul_apply, e, e']
    simp

theorem semisimple_iff : IsSemisimple τ ↔ ∀ a b, (fun g => (τ g).val a b) ∈ coef G ℓ :=
  ⟨fun s a b => Submodule.subset_span ⟨n, τ, a, b, s, fun _ => rfl⟩, LGroupGaloisRepresentations.Coef.semisimple_of_span⟩

theorem semisimple_conj {T} (e : ∀ g, τ' g = T * τ g * T⁻¹) (s : IsSemisimple τ) : IsSemisimple τ' := semisimple_iff.2 fun a b => by
  simp only [e, Units.val_mul]
  exact mul_entry (B := fun _ => T⁻¹.val) (mul_entry (A := fun _ => T.val) (fun _ _ => Subalgebra.algebraMap_mem _ _) (semisimple_iff.1 s)) (fun _ _ => Subalgebra.algebraMap_mem _ _) a b

theorem semisimple_of_diag (V : Subgroup G) [V.FiniteIndex] (T) (h : ∀ g ∈ V, (T⁻¹ * τ g * T).val.IsDiag) : IsSemisimple τ := by
  have : V.subtype.range.FiniteIndex := V.range_subtype.symm ▸ ‹_›
  exact LGroupGaloisRepresentations.Extend.isSemisimple (res := V.subtype) (semisimple_conj (τ := (MulAut.conj T⁻¹).toMonoidHom.comp (τ.comp V.subtype)) (T := T)
    (fun g => by simp [mul_assoc]) (semisimple_diag fun g => h g g.2))

end SectionsAndComplements.Close.Gr.Join
