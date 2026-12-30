import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open Matrix Module
open scoped Classical

namespace TraceFormEigenspaces
variable {E k : Type} [Field E] [NumberField E] [Field k] [CharZero k]

lemma trace_eq [IsAlgClosed k] (x : E) : ((Algebra.trace ℚ E x : ℚ) : k) = ∑ ψ : E →+* k, ψ x := by
  have h := trace_eq_sum_embeddings k (K := ℚ) (L := E) (x := x)
  rw [eq_ratCast] at h
  rw [h]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom E k) _ _ fun _ => rfl).symm

variable {ι : Type} [Fintype ι] (b : Basis ι ℚ E)

lemma expand_dual (x : E) : ∑ i, Algebra.trace ℚ E (x * b i) • b.traceDual i = x := by
  simpa using b.traceDual.sum_repr x

lemma expand (x : E) : ∑ i, Algebra.trace ℚ E (x * b.traceDual i) • b i = x := by
  simpa using expand_dual b.traceDual x

lemma orth [IsAlgClosed k] (ψ φ : E →+* k) : ∑ i, ψ (b.traceDual i) * φ (b i) = if ψ = φ then 1 else 0 := by
  have hc : Fintype.card ι = Fintype.card (E →+* k) := by
    rw [NumberField.Embeddings.card, finrank_eq_card_basis b]
  let A : Matrix ι (E →+* k) k := Matrix.of fun i χ => χ (b i)
  let B : Matrix (E →+* k) ι k := Matrix.of fun χ i => χ (b.traceDual i)
  have h : A * B = 1 := by
    ext i j
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply, ← map_mul, ← trace_eq, Basis.trace_mul_traceDual, Matrix.one_apply]
    split_ifs <;> simp
  have h' := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc)).mp h
  have := congrFun (congrFun h' ψ) φ
  simpa [Matrix.mul_apply, A, B, Matrix.one_apply] using this

variable {N : ℕ} (z : E →ₐ[ℚ] Matrix (Fin N) (Fin N) ℚ)

variable (k) in
def Z : E →+* Matrix (Fin N) (Fin N) k := (Rat.castHom k).mapMatrix.comp z.toRingHom

lemma Z_apply (a : E) : Z k z a = (z a).map (Rat.castHom k) := rfl

lemma Z_smul (q : ℚ) (a : E) : Z k z (q • a) = (q : k) • Z k z a := by
  ext i j
  simp [Z_apply]

def proj (ψ : E →+* k) : Matrix (Fin N) (Fin N) k := ∑ i, ψ (b.traceDual i) • Z k z (b i)

lemma Z_mul_proj (ψ : E →+* k) (a : E) : Z k z a * proj b z ψ = ψ a • proj b z ψ := by
  have h1 : ∀ i, Z k z (a * b i) = ∑ j, ((Algebra.trace ℚ E (a * b.traceDual j * b i) : ℚ) : k) • Z k z (b j) := by
    intro i
    conv_lhs => rw [← expand b (a * b i)]
    simp only [map_sum, Z_smul, mul_right_comm a (b i)]
  have h2 : ∀ j, ψ a * ψ (b.traceDual j) = ∑ i, ψ (b.traceDual i) * ((Algebra.trace ℚ E (a * b.traceDual j * b i) : ℚ) : k) := by
    intro j
    rw [← map_mul]
    conv_lhs => rw [← expand_dual b (a * b.traceDual j)]
    simp only [map_sum, Rat.smul_def, map_mul, map_ratCast, mul_comm]
  simp only [proj, Finset.mul_sum, Finset.smul_sum, Matrix.mul_smul, ← map_mul, h1, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, map_mul, h2]

lemma proj_mul [IsAlgClosed k] (ψ φ : E →+* k) : proj b z ψ * proj b z φ = if ψ = φ then proj b z ψ else 0 := by
  conv_lhs => rw [proj]
  simp only [Finset.sum_mul, Matrix.smul_mul, Z_mul_proj, smul_smul, ← Finset.sum_smul, orth]
  split_ifs with h <;> simp [h]

lemma sum_proj [IsAlgClosed k] : ∑ ψ : E →+* k, proj b z ψ = 1 := by
  simp only [proj]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← trace_eq, ← Z_smul, ← map_sum]
  have := expand b 1
  simp only [one_mul] at this
  rw [this, map_one]

lemma mem_part (ψ : E →+* k) (y : Fin N → k) : y ∈ part z ψ ↔ ∀ a, Z k z a *ᵥ y = ψ a • y := by
  simp [part, Submodule.mem_iInf, Z_apply]

lemma mem_part_iff [IsAlgClosed k] (ψ : E →+* k) (y : Fin N → k) : y ∈ part z ψ ↔ proj b z ψ *ᵥ y = y := by
  rw [mem_part]
  constructor
  · intro h
    simp only [proj, Matrix.sum_mulVec, Matrix.smul_mulVec, h, smul_smul, ← Finset.sum_smul, orth, ite_true, one_smul]
  · intro h a
    rw [← h, Matrix.mulVec_mulVec, Z_mul_proj, Matrix.smul_mulVec]

lemma finrank_part [IsAlgClosed k] (ψ : E →+* k) : (finrank k (part z ψ) : k) = (proj b z ψ).trace := by
  have h : LinearMap.IsProj (part z ψ) (Matrix.toLin' (proj b z ψ)) :=
    { map_mem := fun x => by
        rw [mem_part_iff b, Matrix.toLin'_apply, Matrix.mulVec_mulVec, proj_mul, ite_eq_left rfl]
      map_id := fun x hx => (mem_part_iff b z ψ x).mp hx }
  rw [← h.trace, Matrix.trace_toLin'_eq]

lemma trace_proj (ψ : E →+* k) : (proj b z ψ).trace = ψ (∑ i, (z (b i)).trace • b.traceDual i) := by
  simp only [proj, Matrix.trace_sum, Matrix.trace_smul, map_sum, Rat.smul_def, map_mul, map_ratCast, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Z_apply]
  simp [Matrix.trace]

include b in
lemma finrank_eq [IsAlgClosed k] (ψ φ : E →+* k) : finrank k (part z φ) = finrank k (part z ψ) := by
  have h := (finrank_part b z ψ).trans (trace_proj b z ψ)
  rw [← map_natCast ψ] at h
  have h' := (finrank_part b z φ).trans (trace_proj b z φ)
  rw [← ψ.injective h, map_natCast] at h'
  exact_mod_cast h'

include b in
lemma finrank_mul [IsAlgClosed k] (ψ : E →+* k) : finrank k (part z ψ) * finrank ℚ E = N := by
  have h := congrArg Matrix.trace (sum_proj (k := k) b z)
  simp only [Matrix.trace_sum, ← finrank_part, finrank_eq b z ψ, Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card,
    Matrix.trace_one, Fintype.card_fin, nsmul_eq_mul] at h
  rw [mul_comm]
  exact_mod_cast h

end TraceFormEigenspaces

open TraceFormEigenspaces in
theorem eigenspaces : St_eigenspaces := by
  intro E k _ _ _ _ _ N z
  let b := Module.finBasis ℚ E
  refine ⟨finrank_mul b z, proj b z, sum_proj b z, proj_mul b z, fun a => ?_, fun ψ => ⟨?_, mem_part_iff b z ψ⟩⟩
  · rw [← Z_apply, ← mul_one (Z k z a), ← sum_proj b z, Finset.mul_sum]
    simp only [Z_mul_proj]
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b i, rfl⟩)

end MainClauses.AbelianCuspForms
