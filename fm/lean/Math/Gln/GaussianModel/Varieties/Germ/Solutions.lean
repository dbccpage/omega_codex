import Gln.GaussianModel.Varieties.Germ.BoundedSections
import Gln.GaussianModel.Cohomology.Rank.RealDimension

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Module TensorProduct

variable {S : Blocks} {R α κ : Type} [Ring R] [Fintype α]

def piEquiv {M : Type} [AddCommGroup M] [Module R M] (V : κ → Submodule R M) : Submodule.pi .univ V ≃ₗ[R] ∀ k, V k where
  toFun x k := ⟨x.1 k, x.2 k trivial⟩
  invFun x := ⟨(x ·), fun k _ => (x k).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section
variable [Norm R] [Neumann R] {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

instance finDim_piSub [Finite κ] (V : κ → Submodule R M) [∀ k, FinDim R (V k)] : FinDim R (Submodule.pi .univ V) :=
  .of_injective _ (piEquiv V).injective

theorem rdim_pi_univ_eq_sum [Fintype κ] (V : κ → Submodule R M) [∀ k, FinDim R (V k)] : rdim R (Submodule.pi .univ V) = ∑ k, rdim R (V k) :=
  (realModuleDim_congr (piEquiv V)).trans (realModuleDim_pi _)

theorem abs_homology_sub_le {A B : Submodule R M} [FinDim R A] [FinDim R B] (l : A ≤ B) (d : M →ₗ[R] N) :
    |rdim R B - 2 * rdim R (B.map d) - (rdim R A - 2 * rdim R (A.map d))| ≤ rdim R B - rdim R A := by
  have : FinDim R ↥(B ⊓ d.ker) := .of_injective _ (Submodule.inclusion_injective inf_le_left)
  rw [abs_le]; constructor <;> linarith [realModuleDim_inf_ker_add_map d A, realModuleDim_inf_ker_add_map d B, realModuleDim_mono (inf_le_inf_right d.ker l),
    realModuleDim_mono (Submodule.map_mono (f := d) l)]

variable {k B : Type} [Field k] [Algebra k R] [CommRing B] [Algebra k B] (V : Submodule k B) [Module.Finite k V]

instance instFiniteSubtypeTensorProductMemSubmoduleBaseChange_gaussianModel : Module.Finite R (V.baseChange R) := Module.Finite.range _

theorem rdim_baseChange_eq_finrank : rdim R (V.baseChange R) = finrank k V :=
  (realModuleDim_congr ((LinearEquiv.ofInjective (V.subtype.baseChange R) (Flat.lTensor_preserves_injective_linearMap _ V.injective_subtype)).symm.trans
    ((finBasis k V).baseChange R).equivFun)).trans (by simp)

theorem rdim_map_mulRight_le (c : R) : rdim R ((V.baseChange R).map (.mulRight R (c ⊗ₜ[k] (1 : B)))) ≤ finrank k V * ‖c‖ := by
  let b := finBasis k V
  let f : (Fin (finrank k V) → R ∙ c) →ₗ[R] R ⊗[k] B := ∑ j, ((R ∙ c).subtype ∘ₗ .proj j).smulRight ((1 : R) ⊗ₜ[k] (b j : B))
  refine (realModuleDim_mono (B := f.range) ?_).trans ((linearMapRealRank_le_src f).trans (by simp))
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  obtain ⟨y, rfl⟩ := (b.baseChange R).equivFun.symm.surjective x
  exact ⟨fun j => ⟨y j * c, Submodule.mem_span_singleton.2 ⟨_, rfl⟩⟩, by simp [f, smul_tmul', Finset.sum_mul]⟩

end

namespace Problem
variable [Algebra Qbar R] {W W' : Problem S R α} {u : S.ι → ℕ} {g : S.ι → ℤ}

theorem mem_sol {x} : x ∈ W.sol u g ↔ (∀ a, x a ∈ (S.sections g).baseChange R) ∧
    ∀ c ∈ W, ∑ a, x a * c.2 a ⊗ₜ 1 ∈ (((c.1.ideal u).map S.reduce).restrictScalars Qbar).baseChange R := by
  simp [sol]

theorem sol_anti (h : W ⊆ W') : W'.sol u g ≤ W.sol u g := inf_le_inf_left _ (biInf_mono h)

theorem sol_union : sol (W ∪ W') u g = W.sol u g ⊓ W'.sol u g := by
  simp only [sol, iInf_union]; exact inf_inf_distrib_left ..

theorem sol_empty : sol (∅ : Problem S R α) u g = .pi .univ fun _ => (S.sections g).baseChange R := by simp [sol]

variable [Norm R] [Neumann R]

instance : FinDim R (W.sol u g) := .of_injective _ (Submodule.inclusion_injective ((sol_anti W.empty_subset).trans sol_empty.le))

instance : FinDim R (W.chains u g) := finDim_piSub _

theorem rdim_sol_empty_eq_card_mul : rdim R (sol (∅ : Problem S R α) u g) = Fintype.card α * finrank Qbar (S.sections g) := by
  rw [sol_empty, rdim_pi_univ_eq_sum, rdim_baseChange_eq_finrank]; simp

theorem rdim_sol_le_card_mul : rdim R (W.sol u g) ≤ Fintype.card α * finrank Qbar (S.sections g) :=
  (realModuleDim_mono (sol_anti W.empty_subset)).trans rdim_sol_empty_eq_card_mul.le

theorem rdim_sol_le_union_add_norm [Fintype κ] (m : κ → S.Mark) (f f' : κ → α → R) : rdim R (sol (.range fun k => (m k, f k)) u g) ≤
    rdim R (sol (.range (fun k => (m k, f k)) ∪ .range fun k => (m k, f' k)) u g) +
      finrank Qbar (S.sections g) * ∑ p : κ × α, ‖f' p.1 p.2 - f p.1 p.2‖ := by
  let d (p : κ × α) : Module.End R (R ⊗[Qbar] S.Ring) := .mulRight R ((f' p.1 p.2 - f p.1 p.2) ⊗ₜ 1)
  rw [← realModuleDim_inf_ker_add_map (.pi fun p => d p ∘ₗ .proj p.2), Finset.mul_sum]
  refine add_le_add (realModuleDim_mono fun x ⟨s, z⟩ => sol_union.ge ⟨s, mem_sol.2 ⟨(mem_sol.1 s).1, ?_⟩⟩) ?_
  · rintro _ ⟨k, rfl⟩
    convert (mem_sol.1 s).2 _ ⟨k, rfl⟩ using 2 with a
    simpa [d, sub_tmul, mul_sub, sub_eq_zero] using congrFun z (k, a)
  · refine (realModuleDim_mono (B := .pi .univ fun p => ((S.sections g).baseChange R).map (d p)) ?_).trans
      ((rdim_pi_univ_eq_sum _).trans_le (Finset.sum_le_sum fun _ _ => rdim_map_mulRight_le ..))
    rintro _ ⟨x, s, rfl⟩ p -
    exact ⟨_, (mem_sol.1 s).1 p.2, rfl⟩

theorem realDim_chains : rdim R (W.chains u g) = ∑ T : Finset (Fin (S.width + 1)), rdim R (W.sol u fun i => g i + T.card * u i) := rdim_pi_univ_eq_sum _

theorem abs_homology_sub (h : W ⊆ W') : |W.homology u g - W'.homology u g| ≤ rdim R (W.chains u g) - rdim R (W'.chains u g) :=
  abs_homology_sub_le (A := W'.chains u g) (B := W.chains u g) (Submodule.pi_mono fun _ _ => sol_anti h) _

theorem homology_le : W.homology u g ≤ rdim R (W.chains u g) := sub_le_self _ (mul_nonneg two_pos.le realModuleDim_nonneg)

omit [Norm R] [Neumann R] [Fintype α] in
theorem koszul_apply (x U a) : koszul S R α u x U a = ∑ T, x T a * (1 : R) ⊗ₜ S.reduce (RamanujanBound.Koszul.coef (S.axes Qbar u) U T) := by simp [koszul]

omit [Norm R] [Neumann R] [Fintype α] in
theorem koszul_koszul (x) : koszul S R α u (koszul S R α u x) = 0 := by
  ext U a
  have (V : Finset _) : ∑ T, RamanujanBound.Koszul.coef (S.axes Qbar u) T V * RamanujanBound.Koszul.coef (S.axes Qbar u) U T = 0 := by
    simpa [-RamanujanBound.Koszul.d_d, RamanujanBound.Koszul.d_eq_sum, Pi.single_apply, mul_comm] using congrFun (RamanujanBound.Koszul.d_d (S.axes Qbar u) (Pi.single V (1 : S.Poly Qbar))) U
  simp only [koszul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [mul_assoc, ← Finset.mul_sum, ← tmul_sum, ← map_mul, ← map_sum, this]

omit [Norm R] [Neumann R] in
theorem map_chains_le : (W.chains u g).map (koszul S R α u) ≤ W.chains u g := by
  have mul {A B : Submodule Qbar S.Ring} {x : R ⊗[Qbar] S.Ring} {s} (m : x ∈ A.baseChange R) (h : ∀ a ∈ A, a * s ∈ B) : x * 1 ⊗ₜ s ∈ B.baseChange R := by
    obtain ⟨x, rfl⟩ := m
    induction x with
    | tmul r a => simpa using Submodule.tmul_mem_baseChange_of_mem r (h a a.2)
    | add _ _ h k => simpa [add_mul] using add_mem h k
  rintro _ ⟨x, h, rfl⟩ U -
  have : koszul S R α u x U = ∑ j ∈ U, RamanujanBound.Koszul.sign j U • fun a => x (U.erase j) a * (1 : R) ⊗ₜ S.reduce (S.axes Qbar u j) := by
    ext a
    simp only [koszul_apply, RamanujanBound.Koszul.coef, map_sum, tmul_sum, Finset.mul_sum, Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Fintype.sum_eq_single (U.erase j) fun _ n => by simp [n.symm]).trans
      (by rw [ite_eq_left rfl, map_zsmul, tmul_smul, mul_smul_comm]; rfl)
  refine this ▸ sum_mem fun j m => zsmul_mem (mem_sol.2 ?_) _
  obtain ⟨deg, cond⟩ := mem_sol.1 (h (U.erase j) trivial)
  refine ⟨fun a => mul (deg a) ?_, fun c m => ?_⟩
  · rintro _ ⟨f, h, rfl⟩
    refine ⟨f * S.axes Qbar u j, fun d z => (h.mul (S.axes_mem Qbar u j) z).trans (funext fun i => ?_), map_mul S.reduce ..⟩
    simp only [Pi.add_apply, ← Finset.card_erase_add_one m]; push_cast; ring
  · simpa [Finset.sum_mul, mul_assoc] using mul (B := ((c.1.ideal u).map S.reduce).restrictScalars Qbar) (s := S.reduce (S.axes Qbar u j))
      (cond c m) fun _ => Ideal.mul_mem_right _ _

theorem homology_nonneg : 0 ≤ W.homology u g := by
  have : FinDim R ↥(W.chains u g ⊓ (koszul S R α u).ker) := .of_injective _ (Submodule.inclusion_injective inf_le_left)
  have := realModuleDim_mono (le_inf (map_chains_le (W := W) (u := u) (g := g)) (show _ ≤ (koszul S R α u).ker by rintro _ ⟨x, -, rfl⟩; exact koszul_koszul x))
  unfold homology; linarith [realModuleDim_inf_ker_add_map (koszul S R α u) (W.chains u g)]

end Problem
end GaussianVarieties
