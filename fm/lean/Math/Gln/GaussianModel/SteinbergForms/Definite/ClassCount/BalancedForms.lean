import Gln.GaussianModel.SteinbergForms.Definite.ClassCount.ColumnModule
import Gln.GaussianModel.SteinbergForms.Definite.ClassCount.Cohomology
import Gln.GaussianModel.SteinbergForms.Minors.Currents.UnitMultiples

noncomputable section
namespace SteinbergForms.Definite.Count
open Minors SteinbergForms.Unitary Finset Function Module TensorProduct Filter
open Building (step next)
open ExteriorAlgebra (algebraMapInv)

variable [Datum] {ι : Type} [DecidableEq ι] (A : Coeffs ι) {S : Set ((ι × Fin 2) × Fin (m + 1))} {M : Mesh (ι × Fin 2) (Fin (m + 1))}

def realize : A.N ⊗[ℝ] Minors.Forms m (ι × Fin 2) →ₗ[ℝ] (ι → LeafGroup) → Minors.Forms m (ι × Fin 2) :=
  .pi fun g => lift (LinearMap.lsmul ℝ _ ∘ₗ .proj g ∘ₗ A.val)

@[simp] theorem realize_tmul (f y g) : realize A (f ⊗ₜ y) g = A.val f g • y := rfl

theorem map_realize (μ : Dual ℝ _) (x g) : μ (realize A x g) = A.val (slice μ x) g := by induction x using TensorProduct.inductionOn <;> simp [mul_comm, *]

theorem realize_lTensor (L : End ℝ _) (x g) : realize A (L.lTensor _ x) g = L (realize A x g) := by induction x using TensorProduct.inductionOn <;> simp [*]

theorem unitForms_level {J : Type} {ω} (h : ω ∈ unitForms m J) {x} (f : x ∈ faceStabiliser .univ) (y) : ω (x * y) = ω y := by
  refine unitForms_induction h rfl (by simp +contextual) (by simp +contextual) fun u k _ _ e => congrArg₂ (ExteriorAlgebra.ι ℝ · * ·) ?_ e
  obtain rfl | ⟨j, α, β, rfl⟩ := k
  · rfl
  ext q
  have := size_congr (spread_of_faceStabiliser (p := q) (faceStabiliser_anti (Set.subset_univ _) (inv_mem f)) j)
  simp [mul_smul, size_smul α, size_smul β, size_smul (y j)⁻¹, ← this]

theorem scalar_mem {v x} (sub : hull [v] ⊆ S) (h : x ∈ balanced ℓ A.e S) : (fun g => algebraMap ℝ _ (algebraMapInv (realize A x g))) ∈ invariants S :=
  mem_invariants.2 fun g _ => ⟨_, algebraMap_mem _ (algebraMapInv (realize A x g)), fun δ _ s => congrArg (algebraMap ℝ (Minors.Forms m _)) <| by
    simp only [← AlgHom.toLinearMap_apply, map_realize]
    refine A.invariant sub (fun s o => ?_) δ s g
    rw [← slice_rTensor, mem_balanced'.1 h s o, slice_lTensor]; exact congrArg (slice · x) (LinearMap.ext (scalar_map · _))⟩

def vector {J : Type} : Minors.Forms m J →ₗ[ℝ] affine J (Fin (m + 1)) :=
  .codRestrict _ (.pi fun p => algebraMapInv.toLinearMap ∘ₗ contract p) fun y => (exists_vector y).elim fun f e => by
    convert f.2 using 1; exact funext fun p => e (evalAt p)

theorem vector_val {J : Type} (y : Minors.Forms m J) (p) : (vector y).1 p = algebraMapInv (contract p y) := rfl

theorem vector_mem {v x} (sub : hull [v] ⊆ S) (h : x ∈ balanced ℓ A.e S) : (fun g => ExteriorAlgebra.ι ℝ (vector (realize A x g))) ∈ invariants S := by
  refine mem_invariants.2 fun g _ => ?_
  obtain ⟨u, mem, e⟩ := A.mem_units (u := fun p => slice (evalAt p ∘ₗ vector) x) sub (fun φ => by
    clear h
    induction x using TensorProduct.inductionOn with
    | add _ _ a b => simp only [comp_def, map_add]; exact add_mem a b
    | tmul F y => convert Submodule.smul_mem _ (φ F) (vector y).2 using 1; ext; simp [mul_comm]) (fun s o p => by
    rw [← slice_rTensor, mem_balanced'.1 h s o, slice_lTensor]
    exact congrArg (slice · x) (LinearMap.ext fun y => (congrArg algebraMapInv (contract_map (evalAt p) y _)).trans (scalar_map ..))) g
  refine ⟨fun δ => ExteriorAlgebra.ι ℝ (u δ), ?_, fun δ _ s => congrArg (ExteriorAlgebra.ι ℝ)
    (Subtype.ext ((funext fun p => map_realize A (evalAt p ∘ₗ vector) x _).trans (e δ s)))⟩
  exact (Submodule.span_le (p := (unitForms m _).toSubmodule.comap ((ExteriorAlgebra.ι ℝ).compLeft _))).2 (fun _ => ι_mem_unitForms) mem

variable [Fintype ι]

theorem vertical_mem {k : ℕ} {f} {w : _ → Spot ι → _} (a : f ∈ M.sections (balanced ℓ A.e) (k + 2 : ℕ) ∅)
    (b : ∀ v, w v ∈ M.sections (balanced ℓ A.e) ((k + 2 : ℕ) - 1) (hull [v])) :
    (fun g v p => algebraMapInv (realize A (f p + con (evalAt p) (w v p)) g)) ∈ negligible M (k + 2) := by
  obtain ⟨L, e⟩ : ∃ L : _ →ₗ[ℝ] _, ∀ x, L x = fun g => algebraMap ℝ (Minors.Forms m (ι × Fin 2)) (algebraMapInv (realize A x g)) :=
    ⟨(Algebra.linearMap ℝ _ ∘ₗ algebraMapInv.toLinearMap).compLeft _ ∘ₗ realize A, fun _ => rfl⟩
  obtain ⟨T, t⟩ : ∃ L : _ →ₗ[ℝ] _, ∀ x, L x = fun g => ExteriorAlgebra.ι ℝ (vector (realize A x g)) :=
    ⟨(ExteriorAlgebra.ι ℝ ∘ₗ vector).compLeft _ ∘ₗ realize A, fun _ => rfl⟩
  have one := mem_negligible (M := M) (k := k + 1) (f := fun p => L (f p)) ⟨M.poly_mono (M.map_mem L a.1), fun p z => by
    simp only [e]
    refine scalar_mem A (v := fun j => (p j).exists_ne_zero.choose) ?_ (a.2 p z)
    rintro s ⟨_, _ | ⟨_, ⟨⟩⟩, e⟩; exact .inl ((congrArg _ e).symm.trans_ne (p s.1).exists_ne_zero.choose_spec)⟩ fun x => by
      rw [← map_ryserPolarForm]; simp only [e, ExteriorAlgebra.algebraMap_leftInverse _ _]; simp only [← AlgHom.toLinearMap_apply, map_realize]; exact A.tame _
  have two := contract_mem_families (M := M) (k := k) (w := fun v p => T (w v p)) fun v => ⟨M.poly_mono (M.map_mem T (b v).1), fun p z => by
    simp only [t]; exact vector_mem A Set.subset_union_right ((b v).2 p z)⟩
  convert add_mem one (show (fun g v p => algebraMapInv (contract p (T (w v p) g))) ∈ negligible M (k + 2) from
    ⟨fun _ => _, fun _ => ⟨two, zero_mem _⟩, fun v p => tendsto_const_nhds.congr fun q => (sub_self _).symm⟩) using 1
  ext g v p
  simp [e, t, vector_val, show realize A (con (evalAt p) (w v p)) g = _ from realize_lTensor A (contract p) ..]

variable {A}
namespace IsFaithful
variable (h : IsFaithful A)
include h

theorem realize_injective : Injective (realize A) := (injective_iff_map_eq_zero _).2 fun x z => eq_zero_of_slices fun μ =>
  h.injective (funext fun g => by simp [← map_realize, z])

theorem mem_balanced {x} (inv : realize A x ∈ invariants S) : x ∈ balanced ℓ A.e S := by
  classical
  refine mem_balanced'.2 fun s out => h.realize_injective (funext fun g => ?_)
  obtain ⟨s, rfl⟩ : ∃ r, next r = s := ⟨(s.1, s.2 - 1), by simp [next]⟩
  choose δ mem using fun t => Building.exists_mats (step s t)
  obtain ⟨ω, unit, e⟩ := mem_invariants.1 inv g (insert 1 (univ.image δ))
  have k (t) : realize A x (δ t • g) = ω (step s t)⁻¹ := by
    rw [← unitForms_level unit (mem t), mul_inv_cancel_right]
    exact e _ (by simp) ((mul_mem_cancel_right (Building.step_mem out t)).1 (faceStabiliser_anti S.subset_univ (mem t)))
  have o : realize A x g = ω 1 := by simpa using e 1 (by simp) (by simp)
  rw [realize_lTensor, o]
  refine .trans ?_ (Building.mean_glued (fun _ => ⟨ω, unit, fun _ _ _ => rfl⟩) out)
  simp only [id, ← k]; clear * - h mem
  induction x using TensorProduct.inductionOn with
  | add _ _ a b => simp only [map_add, Pi.add_apply, a, b, sum_add_distrib, smul_add]
  | tmul F y => simp only [LinearMap.rTensor_tmul, realize_tmul, h.mean F g mem, smul_assoc, sum_smul]

theorem exists_mem_negligible_of_sum_smul_eq_zero [FiniteDimensional ℝ A.N] {μ d : ℕ} (big : 2 ≤ d) (harm : ∀ P : Submodule ℝ A.N, (∀ x ∈ P, ∀ j k, A.e j k x = 0) → finrank ℝ P ≤ μ)
    {X : Type} [Fintype X] {z : X → (ι → LeafGroup) → _} (cl : ∀ π g, IsClass M mats d fun δ => z π (δ • g)) (mem : ∀ π p l, (z π · p l) ∈ (realize A).range) :
    ∃ (Y : Type) (_ : Fintype Y) (x : X → Y → ℝ), Fintype.card Y ≤ n ^ (Fintype.card ι * 2) * (2 * μ) ∧
      ∀ c : X → ℝ, ∑ π, c π • x π = 0 → (fun g v p => ∑ π, c π * algebraMapInv (z π g p [v])) ∈ negligible M d := by
  have : NeZero m := ⟨by have := two_le_m; omega⟩
  obtain ⟨P, iff⟩ : ∃ P : Submodule ℝ A.N, ∀ x, x ∈ P ↔ ∀ j k, A.e j k x = 0 := ⟨⨅ (j) (k), (A.e j k).ker, by simp⟩
  obtain ⟨Φ, le, vert⟩ := (classBound_balanced P A.hecke A.comm iff).exists_vertical (Unitary.isContraction M) d
  obtain ⟨L, inv⟩ := (realize A).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.realize_injective)
  obtain ⟨y, poly, e⟩ : ∃ y : X → List _ → Spot ι → _, (∀ π l, y π l ∈ M.poly _ (d + 1 - l.length)) ∧ ∀ π l p, realize A (y π l p) = (z π · p l) :=
    ⟨fun π l p => L (z π · p l), fun π l => M.map_mem L (M.poly_pi fun g => by simpa using (cl π g).poly 1 l), fun π l p => by
      obtain ⟨x, e⟩ := mem π p l
      simp only [← e]; exact congr(realize A ($inv x))⟩
  have k (π) : IsCocycle M (balanced ℓ A.e) (con <| evalAt ·) d (y π) :=
    ⟨fun l => ⟨poly π l, fun p _ => h.mem_balanced (e π l p ▸ mem_invariants.2 fun g => (cl π g).glued p l)⟩, fun l p => h.realize_injective <| funext fun g =>
      (realize_lTensor A (contract p) ..).trans (by rw [delta_apply, map_delta]; simpa [e, delta_apply] using (((cl π g).closed 1 p).2 l).1)⟩
  refine ⟨Φ, inferInstance, fun π φ => φ.1 (y π), by grw [Fintype.card_coe, le, harm P (iff · |>.1)]; simp, fun c zero => ?_⟩
  obtain ⟨f, a, b⟩ := vert (∑ π, c π • y π) ⟨fun l => by rw [Finset.sum_apply]; exact sum_mem fun π _ => Submodule.smul_mem _ _ ((k π).mem l), fun l p => by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, (k _).eq]⟩ fun φ o => by simpa using congrFun zero ⟨φ, o⟩
  choose w b eq using b
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' big
  simpa only [← eq, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, e, smul_eq_mul] using vertical_mem A a b

end IsFaithful
end SteinbergForms.Definite.Count
