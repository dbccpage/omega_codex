import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicRepresentations
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.ZariskiClosure

set_option autoImplicit false

open Matrix MvPolynomial

namespace MainClauses.ArithmeticGeometry.FunctorialOperations

namespace Ex

variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]

inductive IsRegularVectorFunction : (GL (Fin n) ℂ → A) → Prop
  | smul (f : GL (Fin n) ℂ → ℂ) (a : A) : f ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin n) → IsRegularVectorFunction fun g => f g • a
  | add {u v : GL (Fin n) ℂ → A} : IsRegularVectorFunction u → IsRegularVectorFunction v → IsRegularVectorFunction fun g => u g + v g

theorem IsRegularVectorFunction.const (a : A) : IsRegularVectorFunction fun _ : GL (Fin n) ℂ => a := by
  simpa using IsRegularVectorFunction.smul (n := n) (fun _ => 1) a (SatoTateMaximalCompact.ZariskiClosure.const_mem 1)

theorem IsRegularVectorFunction.mul {u v : GL (Fin n) ℂ → A} (hu : IsRegularVectorFunction u) (hv : IsRegularVectorFunction v) : IsRegularVectorFunction fun g => u g * v g := by
  induction hu with
  | add _ _ h h' => simpa only [add_mul] using h.add h'
  | smul f a hf =>
    induction hv with
    | add _ _ h h' => simpa only [mul_add] using h.add h'
    | smul f' a' hf' => simpa only [smul_mul_smul_comm] using IsRegularVectorFunction.smul _ (a * a') (SatoTateMaximalCompact.ZariskiClosure.mul_mem' hf hf')

theorem IsRegularVectorFunction.sum {ι : Type} (s : Finset ι) {u : ι → GL (Fin n) ℂ → A} (h : ∀ i, IsRegularVectorFunction (u i)) : IsRegularVectorFunction fun g => ∑ i ∈ s, u i g := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using IsRegularVectorFunction.const 0
  | cons a s ha ih => simpa only [Finset.sum_cons] using (h a).add ih

theorem IsRegularVectorFunction.comp {u : GL (Fin n) ℂ → A} (hu : IsRegularVectorFunction u) (φ : A →ₗ[ℂ] ℂ) : (fun g => φ (u g)) ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin n) := by
  induction hu with
  | add _ _ h h' => simpa only [map_add] using SatoTateMaximalCompact.ZariskiClosure.add_mem' h h'
  | smul f a hf => simpa only [map_smul, smul_eq_mul] using SatoTateMaximalCompact.ZariskiClosure.mul_mem' hf (SatoTateMaximalCompact.ZariskiClosure.const_mem (φ a))

theorem IsRegularVectorFunction.matrix {u : GL (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, (fun g => u g i j) ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin n)) : IsRegularVectorFunction u := by
  have e : u = fun g => ∑ i, ∑ j, u g i j • single i j 1 := funext fun g => by
    simpa only [smul_single, smul_eq_mul, mul_one] using matrix_eq_sum_single (u g)
  rw [e]
  exact IsRegularVectorFunction.sum _ fun i => IsRegularVectorFunction.sum _ fun j => IsRegularVectorFunction.smul _ _ (h i j)

structure Good (F : GL (Fin n) ℂ → A → A) (W : Submodule ℂ A) (d : ℤ) (x : A) : Prop where
  mem (g) : F g x ∈ W
  one : F 1 x = x
  mul (g h) : F (g * h) x = F g (F h x)
  reg : IsRegularVectorFunction fun g => F g x
  deg (z : ℂ) (g) : z ≠ 0 → g.val = z • 1 → F g x = z ^ d • x

theorem named (F : GL (Fin n) ℂ → A →ₗ[ℂ] A) (W : Submodule ℂ A) [Module.Finite ℂ W] {d : ℤ} {m₀ : ℕ} (hm : Module.finrank ℂ W = m₀)
    (H : ∀ x ∈ W, Good (fun g => F g) W d x) :
    Named n m₀ d fun {m} r => ∃ e : (Fin m → ℂ) ≃ₗ[ℂ] W, ∀ g x, (e ((r g).val *ᵥ x)).val = F g (e x).val := by
  have ext {m : ℕ} (e : (Fin m → ℂ) ≃ₗ[ℂ] W) {M M' : Matrix (Fin m) (Fin m) ℂ} (h : ∀ x, (e (M *ᵥ x)).val = (e (M' *ᵥ x)).val) : M = M' :=
    ext_iff_mulVec.2 fun x => e.injective (Subtype.ext (h x))
  constructor
  · let e := (Module.finBasisOfFinrankEq ℂ W hm).equivFun.symm
    let M (g : GL (Fin n) ℂ) : Matrix (Fin m₀) (Fin m₀) ℂ :=
      LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ (F g).restrict (fun x hx => (H x hx).mem g) ∘ₗ e.toLinearMap)
    have hM (g x) : (e (M g *ᵥ x)).val = F g (e x).val := by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    let R : GL (Fin n) ℂ →* Matrix (Fin m₀) (Fin m₀) ℂ :=
      { toFun := M
        map_one' := ext e fun x => by rw [hM, one_mulVec]; exact (H _ (e x).2).one
        map_mul' := fun g h => ext e fun x => by rw [← mulVec_mulVec, hM, hM, hM]; exact (H _ (e x).2).mul g h }
    exact ⟨R.toHomUnits, e, hM⟩
  · rintro m r ⟨e, he⟩
    refine ⟨by simpa [hm] using e.finrank_eq, fun i j => ?_, fun z g hz hg => ext e fun x => ?_⟩
    · obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (LinearMap.proj i ∘ₗ e.symm.toLinearMap)
      have E : (fun g => φ (F g (e (Pi.single j 1)).val)) = fun g => (r g).val i j := funext fun g => by
        rw [← he]
        simpa using LinearMap.congr_fun hφ (e ((r g).val *ᵥ Pi.single j 1))
      rw [← E]
      exact (H _ (e (Pi.single j 1)).2).reg.comp φ
    · rw [he, smul_mulVec, one_mulVec, map_smul]
      exact (H _ (e x).2).deg z g hz hg

variable {F : GL (Fin n) ℂ → A →ₐ[ℂ] A}

theorem Good.add {W : Submodule ℂ A} {d : ℤ} {x y : A} (hx : Good (fun g => F g) W d x) (hy : Good (fun g => F g) W d y) :
    Good (fun g => F g) W d (x + y) where
  mem g := by simpa only [map_add] using add_mem (hx.mem g) (hy.mem g)
  one := by simpa only [map_add] using congrArg₂ (· + ·) hx.one hy.one
  mul g h := by simpa only [map_add] using congrArg₂ (· + ·) (hx.mul g h) (hy.mul g h)
  reg := by simpa only [map_add] using hx.reg.add hy.reg
  deg z g hz hg := by simpa only [map_add, smul_add] using congrArg₂ (· + ·) (hx.deg z g hz hg) (hy.deg z g hz hg)

theorem Good.prod {W W' : Submodule ℂ A} {d d' : ℤ} {x y : A} (hx : Good (fun g => F g) W d x) (hy : Good (fun g => F g) W' d' y) :
    Good (fun g => F g) (W * W') (d + d') (x * y) where
  mem g := by simpa only [map_mul] using Submodule.mul_mem_mul (hx.mem g) (hy.mem g)
  one := by simpa only [map_mul] using congrArg₂ (· * ·) hx.one hy.one
  mul g h := by simpa only [map_mul] using congrArg₂ (· * ·) (hx.mul g h) (hy.mul g h)
  reg := by simpa only [map_mul] using hx.reg.mul hy.reg
  deg z g hz hg := by simpa only [map_mul, smul_mul_smul_comm, zpow_add₀ hz] using congrArg₂ (· * ·) (hx.deg z g hz hg) (hy.deg z g hz hg)

theorem Good.const (c : ℂ) : Good (fun g => F g) 1 0 (algebraMap ℂ A c) where
  mem g := by simpa only [AlgHom.commutes] using Submodule.algebraMap_mem c
  one := by simp only [AlgHom.commutes]
  mul g h := by simp only [AlgHom.commutes]
  reg := by simpa only [AlgHom.commutes] using IsRegularVectorFunction.const _
  deg z g _ _ := by simp only [AlgHom.commutes, zpow_zero, one_smul]

theorem power (v : Fin n → A) (hv : ∀ g j, F g (v j) = ∑ i, g.val i j • v i) {M : Submodule ℂ A} (hM : M = .span ℂ (.range v)) (k : ℕ) :
    ∀ x ∈ M ^ k, Good (fun g => F g) (M ^ k) k x := by
  have h1 : ∀ x ∈ Submodule.span ℂ (.range v), Good (fun g => F g) M 1 x := fun x hx => by
    induction hx using Submodule.span_induction with
    | zero => exact ⟨by simp, by simp, by simp, by simpa only [map_zero] using IsRegularVectorFunction.const 0, by simp⟩
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx => simpa only [one_mul, zero_add, ← Algebra.smul_def] using (Good.const c).prod hx
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      refine ⟨fun g => ?_, ?_, fun g h => ?_, ?_, fun z g _ hg => ?_⟩
      · simp only [hv, hM]
        exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · simp [hv, Matrix.one_apply]
      · simp only [hv, map_sum, map_smul, Units.val_mul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
      · simp only [hv]
        exact IsRegularVectorFunction.sum _ fun i => IsRegularVectorFunction.smul _ _ (SatoTateMaximalCompact.ZariskiClosure.entry_mem i j)
      · simp [hv, hg, Matrix.one_apply]
  intro x hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap c => simpa only [pow_zero, Nat.cast_zero] using Good.const c
  | add x y i _ _ hx hy => exact hx.add hy
  | mem_mul y hy i x _ hx => simpa only [pow_succ', Nat.cast_succ, add_comm] using (h1 y (hM ▸ hy)).prod hx

theorem finrank_homogeneous (n k : ℕ) : Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ k) = n.multichoose k := by
  rw [homogeneousSubmodule_eq_finsupp_supported]
  refine (Module.finrank_eq_nat_card_basis (basisRestrictSupport ℂ _)).trans ((Nat.card_congr (Sym.equivNatSum (Fin n) k)).symm.trans ?_)
  rw [Sym.natCard_sym_eq_multichoose, Nat.card_fin]

theorem symmetric (n k : ℕ) : Named n (n.multichoose k) k (IsSymmetricPower k) := by
  have : Module.Finite ℂ (homogeneousSubmodule (Fin n) ℂ k) := Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ k)
  refine named (fun g => (aeval fun j => ∑ i, g.val i j • X i).toLinearMap) _ (finrank_homogeneous n k) ?_
  rw [← homogeneousSubmodule_one_pow]
  exact power (F := fun g => aeval fun j => ∑ i, g.val i j • X i) X (fun g j => aeval_X _ _) homogeneousSubmodule_one_eq_span_X k

theorem exterior (n k : ℕ) : Named n (n.choose k) k (IsExteriorPower k) := by
  have := named (fun g : GL (Fin n) ℂ => (ExteriorAlgebra.map g.val.mulVecLin).toLinearMap) (⋀[ℂ]^k (Fin n → ℂ)) (m₀ := n.choose k) (by simp)
    (power (F := fun g => ExteriorAlgebra.map g.val.mulVecLin) (fun j => ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (Fin n) j)) (fun g j => by
      simp only [ExteriorAlgebra.map_apply_ι, ← map_smul, ← map_sum]
      congr 1
      ext i
      simp [Pi.single_apply]) (by
      rw [LinearMap.range_eq_map, ← (Pi.basisFun ℂ (Fin n)).span_eq, Submodule.map_span, ← Set.range_comp]
      rfl) k)
  simpa only [Named, IsExteriorPower, Subtype.ext_iff, exteriorPower.coe_map, AlgHom.toLinearMap_apply] using this

theorem finrank_ker (n : ℕ) : Module.finrank ℂ (LinearMap.ker (traceLinearMap (Fin n) ℂ ℂ)) = n * n - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (traceLinearMap (Fin n) ℂ ℂ)
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h
  cases n with
  | zero => omega
  | succ n =>
    rw [LinearMap.range_eq_top.2 trace_surjective, finrank_top, Module.finrank_self] at h
    omega

theorem adjoint (n : ℕ) : Named n (n * n - 1) 0 IsAdjoint := by
  refine named (fun g => LinearMap.mulLeftRight ℂ (g.val, g⁻¹.val)) _ (finrank_ker n) fun x hx => ?_
  show Good (fun g x => g.val * x * g⁻¹.val) _ 0 x
  refine ⟨fun g => ?_, by simp, fun g h => by simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc],
    ((IsRegularVectorFunction.matrix SatoTateMaximalCompact.ZariskiClosure.entry_mem).mul (IsRegularVectorFunction.const x)).mul (IsRegularVectorFunction.matrix SatoTateMaximalCompact.ZariskiClosure.entry_inv_mem), fun z g _ hg => ?_⟩
  · show (g.val * x * g⁻¹.val).trace = 0
    rw [trace_mul_cycle, Units.inv_mul, one_mul]
    exact hx
  · have : g.val * x = x * g.val := by rw [hg, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    show g.val * x * g⁻¹.val = _
    rw [this, Units.mul_inv_cancel_right, zpow_zero, one_smul]

end Ex

theorem examples : Examples := fun n k => ⟨Ex.symmetric n k, Ex.exterior n k, Ex.adjoint n⟩

end MainClauses.ArithmeticGeometry.FunctorialOperations
