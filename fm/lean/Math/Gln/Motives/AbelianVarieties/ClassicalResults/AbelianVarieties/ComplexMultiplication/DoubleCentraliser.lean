import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Semisimple
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)

theorem exists_aeval_of_commute {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (f t : Module.End k V) (hf : f.IsSemisimple) (h : ∀ y : Module.End k V, y * f = f * y → t * y = y * t) :
    ∃ p : k[X], aeval f p = t := by
  classical
  have : IsSemisimpleModule k[X] (Module.AEval' f) := hf
  let o : V ≃ₗ[k] Module.AEval' f := Module.AEval'.of f
  let T : Module.End (Module.End k[X] (Module.AEval' f)) (Module.AEval' f) :=
    { toFun := fun m => o (t (o.symm m))
      map_add' := fun a b => by rw [map_add, map_add, map_add]
      map_smul' := fun φ m => by
        have e := h (o.symm.toLinearMap ∘ₗ LinearMap.restrictScalars k φ ∘ₗ o.toLinearMap) (LinearMap.ext fun v => by
          change o.symm (φ (o (f v))) = f (o.symm (φ (o v)))
          rw [← Module.AEval'.X_smul_of, map_smul, Module.AEval'.of_symm_X_smul])
        have e' : t (o.symm (φ (o (o.symm m)))) = o.symm (φ (o (t (o.symm m)))) := LinearMap.congr_fun e (o.symm m)
        rw [o.apply_symm_apply] at e'
        change o (t (o.symm (φ m))) = φ (o (t (o.symm m)))
        rw [e', o.apply_symm_apply] }
  let b := Module.finBasis k V
  obtain ⟨p, hp⟩ := jacobson_density T (Finset.univ.image fun i => o (b i))
  refine ⟨p, b.ext fun i => o.injective ?_⟩
  have e : o (t (o.symm (o (b i)))) = p • o (b i) := hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [o.symm_apply_apply] at e
  rw [e]
  exact Module.AEval.of_aeval_smul f p (b i)

section
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem map_intMat_mul {k k' : Type} [Ring k] [Ring k'] (φ : k →+ k') (c : Matrix n n ℤ) (y : Matrix n n k) :
    (intMat k c * y).map φ = intMat k' c * y.map φ := by
  ext i j
  simp only [map_apply, mul_apply, map_sum, ← zsmul_eq_mul, map_zsmul]

omit [DecidableEq n] in
theorem map_mul_intMat {k k' : Type} [Ring k] [Ring k'] (φ : k →+ k') (c : Matrix n n ℤ) (y : Matrix n n k) :
    (y * intMat k c).map φ = y.map φ * intMat k' c := by
  ext i j
  simp only [map_apply, mul_apply, map_sum, ← zsmul_eq_mul', map_zsmul]

theorem aeval_intMat (k : Type) [CommRing k] (F : Matrix n n ℤ) (P : ℤ[X]) :
    aeval (intMat k F) (P.map (Int.castRingHom k)) = intMat k (aeval F P) :=
  (map_aeval_eq_aeval_map (ψ := (Int.castRingHom k).mapMatrix) (RingHom.ext_int _ _) P F).symm

theorem Sep.squarefree_map {P : ℤ[X]} (h : Sep P) (k : Type) [Field k] [CharZero k] : Squarefree (P.map (Int.castRingHom k)) := by
  have e := (Separable.map h (f := algebraMap ℚ k)).squarefree
  rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ k).comp _) (Int.castRingHom k)] at e

omit [DecidableEq n] in
theorem mem_of_components {k : Type} [Field k] [CharZero k] (W : Submodule k (Matrix n n k)) (y : Matrix n n k)
    (h : ∀ φ : k →ₗ[ℚ] ℚ, (y.map φ).map ((↑) : ℚ → k) ∈ W) : y ∈ W := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ k
  let s := Finset.univ.biUnion fun q : n × n => (b.repr (y q.1 q.2)).support
  have e : y = ∑ a ∈ s, b a • (y.map (b.coord a)).map ((↑) : ℚ → k) := by
    ext i j
    rw [Matrix.sum_apply]
    conv_lhs => rw [← b.linearCombination_repr (y i j), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset (b.repr (y i j)) (s := s)
      (Finset.subset_biUnion_of_mem (fun q : n × n => (b.repr (y q.1 q.2)).support) (Finset.mem_univ (i, j))) (fun i a => a • b i)
      (fun _ _ => zero_smul _ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Rat.smul_def, mul_comm]
    rfl
  rw [e]
  exact W.sum_mem fun a _ => W.smul_mem _ (h _)

end

theorem aCentre : ACentre := by
  intro g F P hP hF
  let T : Mx g ℤ →ₗ[ℤ] Mx g ℤ := LinearMap.mulRight ℤ F - LinearMap.mulLeft ℤ F
  have hT : ∀ w, w ∈ LinearMap.ker T ↔ w * F = F * w := fun w => sub_eq_zero
  obtain ⟨r, c, hc⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (LinearMap.ker T))
  refine ⟨r, c, fun i => (hT _).1 (hc ▸ Submodule.subset_span ⟨i, rfl⟩), fun k _ _ t ht => ?_⟩
  let W : Submodule k (Mx g k) := LinearMap.ker (LinearMap.mulLeft k t - LinearMap.mulRight k t)
  have hW : ∀ w, w ∈ W ↔ t * w = w * t := fun w => sub_eq_zero
  have h₁ : ∀ w : Mx g ℤ, w * F = F * w → intMat k w ∈ W := fun w hw => by
    rw [← hT, ← hc] at hw
    let ι : Mx g ℤ →+* Mx g k := (Int.castRingHom k).mapMatrix
    change ι w ∈ W
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact (hW _).2 (ht i)
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul a x _ hx => rw [map_zsmul]; exact zsmul_mem hx a
  have h₂ : ∀ y : Mx g k, y * intMat k F = intMat k F * y → y ∈ W := fun y hy => by
    refine mem_of_components W y fun φ => ?_
    have e : y.map φ * intMat ℚ F = intMat ℚ F * y.map φ :=
      (map_mul_intMat φ.toAddMonoidHom F y).symm.trans (hy ▸ map_intMat_mul φ.toAddMonoidHom F y)
    generalize y.map φ = z at e
    have d : ((z.den : ℚ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 z.den_ne_zero)
    have e₁ : z.num * F = F * z.num := by
      apply Matrix.map_injective (Int.cast_injective (α := ℚ))
      change (z.num * F).map _ = (F * z.num).map _
      rw [map_mul_intCast, map_mul_intCast]
      apply smul_right_injective _ d
      change _ • _ = _ • _
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, inv_denom_smul_num]
      exact e
    have e₂ : z.map ((↑) : ℚ → k) = ((z.den : k))⁻¹ • intMat k z.num := by
      ext i j
      rw [map_apply, ← z.num_div_den i j, Matrix.smul_apply, smul_eq_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
        div_eq_inv_mul]
      rfl
    rw [e₂]
    exact W.smul_mem _ (h₁ _ e₁)
  let A : Mx g k ≃ₐ[k] Module.End k (HomologyBasisIndex g → k) := toLinAlgEquiv'
  have hs : (A (intMat k F)).IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero (hP.squarefree_map k) (by
    rw [aeval_algHom_apply, aeval_intMat, hF, intMat, Matrix.map_zero _ Int.cast_zero, map_zero])
  obtain ⟨p, hp⟩ := exists_aeval_of_commute _ (A t) hs fun y hy => by
    obtain ⟨y, rfl⟩ := A.surjective y
    rw [← map_mul, ← map_mul] at hy ⊢
    rw [(hW _).1 (h₂ y (A.injective hy))]
  rw [aeval_algHom_apply] at hp
  rw [← A.injective hp]
  exact aeval_mem_adjoin_singleton _ _

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
