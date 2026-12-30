import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.AssociatedGroups
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.FloorMultiplication
import Gln.Reciprocity.FontaineMazur.Boxes.Digits.Levels

noncomputable section

open Function Real NumberField FontaineMazurTheory.Boxes FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine

open Scale

variable {I : Type*} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} (E : Elements S β) {B : Base} (k : I → ℕ)

variable (B) in
theorem sum_log_radix : ∑ w, 2 * log ‖B.radix w‖ = B.unit := by
  have := InfinitePlace.prod_eq_abs_norm (B.ϖ : B.E)
  simp only [← B.norm_emb_apply, B.emb_ϖ, IsTotallyComplex.mult_eq, ← Algebra.coe_norm_int] at this
  rw [Base.unit, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton]
  simpa [log_prod] using congrArg log this

namespace Elements

def mul (c : I → B.Space) : (E.El fun i => B.Digits (k i)) →+ E.El fun i => B.Digits (k i) :=
  E.inducedElementHom fun i => B.mul (c i) (k i) (k i)

variable [S.Moderate fun i => B.Digits (k i)] (c c' : I → B.Space) (z : E.El fun i => B.Digits (k i))

instance : E.IsDefHom (E.mul k c) := by unfold mul; infer_instance

variable [∀ i, (β i).IsLocal]

theorem group_graphOf_mul : (E.group fun i => (P i).graphOf (B.mul (c i) (k i) (k i))) = E.graph (E.mul k c) :=
  E.group_graphOf (isAlmostHom_mul c k k)

@[simp] theorem mul_one_apply : E.mul k (fun _ => 1) z = z := by
  simp [mul, funext B.one_mul_digits]

@[simp] theorem mul_zero_eq : E.mul k (fun _ => (0 : B.Space)) = 0 := E.almostHomMap_eq_zero_of_fewValues (fewValues_of_eq_zero (by simp))

theorem mul_add_apply : E.mul k (fun i => c i + c' i) z = E.mul k c z + E.mul k c' z := by
  rw [mul, E.almostHomMap_congr_of_close (isAlmostHom_mul _ k k) (close_add_mul (fun _ z => z) c c' k)]
  exact E.almostHomMap_add (isAlmostHom_mul ..) (isAlmostHom_mul ..) z

theorem mul_sub_apply : E.mul k (fun i => c i - c' i) z = E.mul k c z - E.mul k c' z := by
  simp [eq_sub_iff_add_eq, ← mul_add_apply]

theorem mul_emb (a : I → 𝓞 B.E) :
    (E.mul k fun i => B.emb (a i)) = E.map fun i => DistribSMul.toAddMonoidHom _ (algebraMap _ B.Adic (a i)) := by
  rw [← almostHomMap_hom_eq_map, mul]
  exact congrArg _ (funext₂ fun _ => B.mul_emb_self _)

variable {c c'}

theorem mul_mul (h : S.Mild c) (h' : S.Mild c') (z) : E.mul k c (E.mul k c' z) = E.mul k (fun i => c i * c' i) z := by
  rw [mul, mul, E.inducedElementHom_comp (isAlmostHom_mul ..) (isAlmostHom_mul ..),
    E.almostHomMap_congr_of_close ((isAlmostHom_mul c k k).comp (isAlmostHom_mul c' k k)) (h.close_mul_mul (fun _ z => z) h')]
  rfl

theorem mul_congr (h : S.Mild fun i => (c i - c' i) * B.radix ^ k i) : E.mul k c = E.mul k c' :=
  E.almostHomMap_congr_of_close (isAlmostHom_mul ..) (h.close_mul (fun _ z => z) k)

variable (B) in
def scalar : B.Space →+* AddMonoid.End (E.El fun i => B.Digits (k i)) where
  toFun c := E.mul k fun _ => c
  map_one' := AddMonoidHom.ext fun z => E.mul_one_apply k z
  map_mul' c c' := AddMonoidHom.ext fun z => (E.mul_mul k (mild_const c) (mild_const c') z).symm
  map_zero' := E.mul_zero_eq k
  map_add' c c' := AddMonoidHom.ext fun z => E.mul_add_apply k (fun _ => c) (fun _ => c') z

@[simp] theorem scalar_apply (c : B.Space) : E.scalar B k c z = E.mul k (fun _ => c) z := rfl

theorem rank_mul_le (h : S.Mild c) (s : Finset (InfinitePlace B.E)) (zero : ∀ i, ∀ w ∉ s, c i w = 0) :
    E.rank (E.mul k c) ≤ E.value fun i => k i * ∑ w ∈ s, 2 * log ‖B.radix w‖ :=
  ((isAlmostHom_mul c k k).rank_almostHomMap E).trans_le (E.value_le (h.logRange_mul_le s zero k k))

theorem le_rank_mul (h : S.Mild c) (h' : S.Mild c') {ι : InfinitePlace B.E} (inv : ∀ i, c i ι * c' i ι = 1) :
    (E.value fun i => k i * (2 * log ‖B.radix ι‖)) ≤ E.rank (E.mul k c) := by
  have rest := E.rank_mul_le k ((mild_const 1).sub (h.mul h')) (Finset.univ.erase ι) (by simp [inv])
  have sum := E.rank_add_le ((E.mul k c).comp (E.mul k c')) (E.mul k fun i => 1 - c i * c' i)
  rw [rank, AddMonoidHom.range_eq_top_of_surjective _ fun z => ⟨z, by simp [E.mul_mul k h h', mul_sub_apply]⟩, dim_top] at sum
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ ι), sum_log_radix, mul_sub, Ruler.value_sub] at rest
  simp only [entropy, B.log_card_digits] at sum
  linarith [E.rank_comp_le_left (E.mul k c') (E.mul k c)]

theorem rank_mul_single (ι : InfinitePlace B.E) {b : I → ℂ} {ε C : ℝ} (pos : 0 < ε) (ge : ∀ i, ε ≤ ‖b i‖)
    (le : ∀ i, ‖b i‖ ≤ C) :
    E.rank (E.mul k fun i => Pi.single ι (b i)) = E.value fun i => k i * (2 * log ‖B.radix ι‖) := by
  have h : S.Mild fun i => Pi.single ι (b i) := mild_of_le C (by simpa [Pi.norm_single])
  refine le_antisymm (by simpa only [Finset.sum_singleton] using E.rank_mul_le k h {ι} (by simp +contextual))
    (E.le_rank_mul k h (c' := fun i => Pi.single ι (b i)⁻¹) (mild_of_le ε⁻¹ fun i => ?_) fun i => ?_)
  · simpa [Pi.norm_single] using inv_anti₀ pos (ge i)
  · simp [norm_pos_iff.1 (pos.trans_le (ge i))]

end Elements

end FontaineMazurTheory.Fine
