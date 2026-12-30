import Gln.Motives.AbelianVarieties.Weights.Representation.TensorConstructions

noncomputable section
namespace Weights.Rep
open Weights.Statement Finset Equiv TensorProduct

theorem exists_cycles (I : Type) [Fintype I] : ∀ [DecidableEq I] (π : Perm I) (a : I → ℕ), ∃ s : Multiset ℕ,
    ∀ (k : Type) [Field k] (d : ℕ) (M : Matrix (Fin d) (Fin d) k),
      ∑ x : I → Fin d, ∏ i, (M ^ a i) (x i) (x (π i)) = (s.map fun j => (M ^ j).trace).prod := by
  refine Fintype.induction_empty_option (P := fun I _ => ∀ [DecidableEq I] (π : Perm I) (a : I → ℕ), ∃ s : Multiset ℕ,
    ∀ (k : Type) [Field k] (d : ℕ) (M : Matrix (Fin d) (Fin d) k),
      ∑ x : I → Fin d, ∏ i, (M ^ a i) (x i) (x (π i)) = (s.map fun j => (M ^ j).trace).prod) ?_ ?_ ?_ I
  · intro I J _ e ih _ π a
    let _ := Fintype.ofEquiv J e.symm
    have := Classical.decEq I
    refine (ih (e.symm.permCongr π) (a ∘ e)).imp fun s h k _ d M => .trans ?_ (h k d M)
    exact Fintype.sum_equiv (e.symm.arrowCongr (.refl _)) _ _ fun x => Fintype.prod_equiv e.symm _ _ (by simp)
  · exact fun _ _ => ⟨0, by simp⟩
  intro I _ ih _ π a
  have := Classical.decEq I
  have split (k : Type) [Field k] (d : ℕ) (f : (Option I → Fin d) → k) :
      ∑ x, f x = ∑ x : I → Fin d, ∑ y, f fun i => i.elim y x := by
    rw [← Fintype.sum_prod_type_right']
    exact Fintype.sum_equiv piOptionEquivProd _ _ fun x => congrArg f (funext fun i => by cases i <;> rfl)
  have step (i) (h : π (some i) ≠ none) : π (some i) = some (removeNone π i) :=
    (removeNone_some π (Option.ne_none_iff_exists'.1 h)).symm
  obtain ⟨_ | c, hc⟩ := π.surjective none
  · obtain ⟨s, h⟩ := ih (removeNone π) (a ∘ some)
    refine ⟨a none ::ₘ s, fun k _ d M => ?_⟩
    rw [split, Multiset.map_cons, Multiset.prod_cons, ← h, mul_sum]
    simp [hc, fun i => step i fun e => by simpa using π.injective (e.trans hc.symm), Matrix.trace, sum_mul]
  obtain ⟨s, h⟩ := ih (removeNone π) (Function.update (a ∘ some) c (a c + a none))
  refine ⟨s, fun k _ d M => ?_⟩
  rw [split, ← h]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ c), Function.update_self, pow_add, Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_option, ← mul_prod_erase _ _ (mem_univ c), hc, ← removeNone_none π hc, mul_left_comm, ← mul_assoc]
  refine congrArg _ (prod_congr rfl fun i hi => ?_)
  have ne := ne_of_mem_erase hi
  rw [step i fun e => ne (by simpa using π.injective (e.trans hc.symm)), Function.update_of_ne ne]
  rfl

section
variable {k G U : Type} [Field k] [Group G] [AddCommGroup U] [Module k U] {n : ℕ}

variable (k U n) in
def permute : Representation k (Perm (Fin n)) (⨂[k] _ : Fin n, U) where
  toFun π := (PiTensorProduct.reindex k (fun _ => U) π).toLinearMap
  map_one' := by ext; simp [Perm.one_def]
  map_mul' π π' := by ext; simp [Perm.mul_def]; rfl

variable (k U) in
def schurOp [CharZero k] (c : Perm (Fin n) → ℚ) : Module.End k (⨂[k] _ : Fin n, U) := ∑ π, (c π : k) • permute k U n π

def tensorPow (τ : Representation k G U) (n : ℕ) : Representation k G (⨂[k] _ : Fin n, U) :=
  PiTensorProduct.mapMonoidHom.comp (MonoidHom.pi fun _ => τ)

theorem tensorPow_tprod (τ : Representation k G U) (g : G) (x : Fin n → U) :
    tensorPow τ n g (⨂ₜ[k] i, x i) = ⨂ₜ[k] i, τ g (x i) := PiTensorProduct.map_tprod _ _

theorem permute_tprod (π : Perm (Fin n)) (x : Fin n → U) :
    permute k U n π (⨂ₜ[k] i, x i) = ⨂ₜ[k] i, x (π.symm i) := PiTensorProduct.reindex_tprod _ _

def schur [CharZero k] (τ : Representation k G U) (c : Perm (Fin n) → ℚ) : Subrepresentation (tensorPow τ n) :=
  ⟨LinearMap.range (schurOp k U c), by
    rintro g _ ⟨x, rfl⟩
    have : Commute (schurOp k U c) (tensorPow τ n g) := .sum_left _ _ _ fun π _ => .smul_left (by
      refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
      change permute k U n π (tensorPow τ n g (⨂ₜ[k] i, x i)) = tensorPow τ n g (permute k U n π (⨂ₜ[k] i, x i))
      rw [tensorPow_tprod, permute_tprod, permute_tprod, tensorPow_tprod]) _
    exact ⟨_, LinearMap.congr_fun this x⟩⟩

def symmetriser (n : ℕ) : Perm (Fin n) → ℚ := fun _ => (n.factorial : ℚ)⁻¹

theorem isIdempotentElem_symmetriser [CharZero k] : IsIdempotentElem (schurOp k U (symmetriser n)) := by
  have e (π) : permute k U n π * ∑ π', permute k U n π' = ∑ π', permute k U n π' := by
    rw [mul_sum]
    exact Fintype.sum_equiv (.mulLeft π) _ _ fun _ => (map_mul ..).symm
  simp only [IsIdempotentElem, schurOp, symmetriser, ← smul_sum, smul_mul_smul_comm, sum_mul, e]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  simp [n.factorial_ne_zero]
end

theorem exists_schurPoly (P : MvPolynomial ℤ ℚ) {n : ℕ} (c : Perm (Fin n) → ℚ) : ∃ P' : MvPolynomial ℤ ℚ,
    ∀ (k G V U : Type) [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
      [FiniteDimensional k U] (ρ : Representation k G V) (τ : Representation k G U),
      IsIdempotentElem (schurOp k U c) → IsConstruction P ρ τ → IsConstruction P' ρ (schur τ c).toRepresentation := by
  choose s hs using fun π : Perm (Fin n) => exists_cycles (Fin n) π.symm 1
  refine ⟨∑ π, .C (c π) * ((s π).map fun j : ℕ => adams j P).prod, fun k G V U _ _ _ _ _ _ _ _ ρ τ idem h σ => ?_⟩
  let b := Module.finBasis k U
  let B := Basis.piTensorProduct fun _ : Fin n => b
  have := Module.Finite.of_basis B
  set E := schurOp k U c
  have e : (schur τ c).toRepresentation σ =
      ((schur τ c).toRepresentation σ ∘ₗ E.rangeRestrict) ∘ₗ (LinearMap.range E).subtype := by
    refine LinearMap.ext fun ⟨_, x, rfl⟩ => congrArg _ (Subtype.ext (LinearMap.congr_fun idem x).symm)
  refine (congrArg _ e).trans ((LinearMap.trace_comp_comm' _ _).trans ?_)
  change LinearMap.trace k _ (tensorPow τ n σ * ∑ π, (c π : k) • permute k U n π) = _
  rw [mul_sum, map_sum, map_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [mul_smul_comm, map_smul, map_mul (MvPolynomial.aeval _), MvPolynomial.aeval_C, eq_ratCast, smul_eq_mul, map_multiset_prod, Multiset.map_map]
  congr 1
  convert hs π k _ (LinearMap.toMatrix b b (τ σ)) using 1
  · rw [LinearMap.trace_eq_matrix_trace k B]
    refine sum_congr (by congr!) fun x _ => ?_
    rw [Matrix.diag, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, Module.End.mul_apply, permute_tprod,
      tensorPow_tprod, Basis.piTensorProduct_repr_tprod_apply]
    simp [LinearMap.toMatrix_apply]
  · refine congrArg _ (Multiset.map_congr rfl fun j _ => (aeval_adams h j σ).trans ?_)
    rw [zpow_natCast, Representation.character, map_pow, LinearMap.trace_eq_matrix_trace k b, LinearMap.toMatrix_pow]

theorem exists_symPoly (P : MvPolynomial ℤ ℚ) (n : ℕ) : ∃ P' : MvPolynomial ℤ ℚ,
    ∀ (k G V U : Type) [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
      [FiniteDimensional k U] (ρ : Representation k G V) (τ : Representation k G U),
      IsConstruction P ρ τ → IsConstruction P' ρ (schur τ (symmetriser n)).toRepresentation :=
  (exists_schurPoly P _).imp fun _ h k G V U _ _ _ _ _ _ _ _ ρ τ => h k G V U ρ τ isIdempotentElem_symmetriser

end Weights.Rep
