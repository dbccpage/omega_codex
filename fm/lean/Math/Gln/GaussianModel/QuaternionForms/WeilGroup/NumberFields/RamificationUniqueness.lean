import Gln.GaussianModel.QuaternionForms.Ramification.Herbrand

namespace QuaternionForms.Weil.Numbers
open Local Set MeasureTheory Subgroup
open scoped ENNReal
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D] {R R' : ℝ → Subgroup D} {U : Subgroup D}
  [∀ s, (R s).Normal] [∀ s, (R' s).Normal] (f : IsFiltration R) (f' : IsFiltration R')
include f f'

theorem ae_index_eq {N : Subgroup D} [U.Normal] [N.Normal] (o : IsOpen (U : Set D)) (le : U ≤ N) (min : ∀ M : Subgroup D, M.Normal → U < M → M ≤ N → N ≤ M)
    (same : ∀ s, R s ⊔ N = R' s ⊔ N) (e : ∫⁻ r in Ioi 0, 1 - (U.relIndex (R r) : ℝ≥0∞)⁻¹ = ∫⁻ r in Ioi 0, 1 - (U.relIndex (R' r) : ℝ≥0∞)⁻¹) :
    ∀ᵐ r ∂volume.restrict (Ioi 0), U.relIndex (R r) = U.relIndex (R' r) := by
  wlog sub : ∀ r, N ≤ R r ⊔ U → N ≤ R' r ⊔ U generalizing R R'
  · have low {R : ℝ → Subgroup D} (f : IsFiltration R) : IsLowerSet {r | N ≤ R r ⊔ U} := fun _ _ l m => m.out.trans (sup_le_sup_right (f.anti l) _)
    exact (this f' f (fun s => (same s).symm) e.symm (((low f).total (low f')).resolve_left sub)).mono fun _ => .symm
  obtain ⟨b, small⟩ := f.exists_subset (o.mem_nhds U.one_mem)
  have := Antitone.measurable (f := fun r => U.relIndex (R' r)) fun _ _ l => relIndex_le_of_le_right (f'.anti l) (f'.index_ne o _)
  refine (ae_eq_of_ae_le_of_lintegral_le (.of_forall fun r => ?_) (ne_top_of_le_ne_top (by simp [Iic_inter_Ioi])
    (lintegral_le_meas (s := Iic b) (by simp) fun r l => ?_)) (Measurable.aemeasurable (by fun_prop)) e.ge).mono fun r e => ?_
  · gcongr 1 - (Nat.cast ?_)⁻¹
    by_cases l : N ≤ R r ⊔ U
    · simpa using relIndex_le_of_le_right (H := U) ((le_sup_left.trans (same r).le).trans (sup_le le_sup_left (sub r l))) (by simpa using f'.index_ne o r)
    have : U = (R r ⊔ U) ⊓ N := (le_inf le_sup_right le).eq_of_not_lt fun k => l ((min _ inferInstance k inf_le_right).trans inf_le_left)
    refine le_trans (le_of_eq ?_) (relIndex_le_of_le_left le (f'.index_ne o r))
    rw [← relIndex_sup_right (R' r), ← same, relIndex_sup_right, ← inf_relIndex_left, this, ← inf_assoc, inf_sup_self, inf_relIndex_left]
  · simp [relIndex_eq_one.2 (le_trans (f.anti (notMem_Iic.1 l).le) small)]
  have one {R : ℝ → Subgroup D} (f : IsFiltration R) : (U.relIndex (R r) : ℝ≥0∞)⁻¹ ≤ 1 := by simpa [Nat.one_le_iff_ne_zero] using f.index_ne o r
  simpa using (ENNReal.sub_right_inj ENNReal.one_ne_top (one f) (one f')).1 e

theorem sup_eq_sup (zero : R 0 = R' 0) (e : ∀ U : Subgroup D, U.Normal → IsOpen (U : Set D) →
      ∫⁻ r in Ioi 0, 1 - (U.relIndex (R r) : ℝ≥0∞)⁻¹ = ∫⁻ r in Ioi 0, 1 - (U.relIndex (R' r) : ℝ≥0∞)⁻¹)
    (normal : U.Normal) (o : IsOpen (U : Set D)) (le : U ≤ R 0) : ∀ s, R s ⊔ U = R' s ⊔ U := by
  induction n : U.relIndex (R 0) using Nat.strong_induction_on generalizing U with | _ _ ih
  subst n
  replace ih (N : Subgroup D) [N.Normal] (l : U < N) (r : N ≤ R 0) := ih _ (by
    rw [← relIndex_mul_relIndex U N _ l.le r]
    exact lt_mul_left (f.index_ne (isOpen_mono l.le o) 0).bot_lt (Nat.one_lt_iff_ne_zero_and_ne_one.2
      ⟨mt (relIndex_eq_zero_of_le_right r) (f.index_ne o 0), mt relIndex_eq_one.1 l.not_ge⟩)) ‹_› (isOpen_mono l.le o) r rfl
  obtain rfl | lt := le.eq_or_lt
  · exact fun s => (sup_eq_right.2 (f.le s)).trans (sup_eq_right.2 (zero ▸ f'.le s)).symm
  obtain ⟨N, ⟨_, l, r⟩, min⟩ := exists_minimalFor_of_wellFoundedLT (fun N : Subgroup D => N.Normal ∧ U < N ∧ N ≤ R 0) U.relIndex ⟨R 0, inferInstance, lt, le_rfl⟩
  have ae := ae_index_eq f f' o l.le (fun M n a b => relIndex_eq_one.1 (by
    have ne := mt (relIndex_eq_zero_of_le_right r) (f.index_ne o 0)
    have k := relIndex_le_of_le_right b ne
    simpa [k.antisymm (min ⟨n, a, b.trans r⟩ k), ne] using relIndex_mul_relIndex U M N a.le b)) (ih N l r) (e U normal o)
  clear e min r
  suffices ∀ {R R' : ℝ → Subgroup D} [∀ s, (R' s).Normal], IsFiltration R → IsFiltration R' → R 0 = R' 0 → U ≤ R' 0 →
      (∀ (N : Subgroup D) [N.Normal], U < N → N ≤ R' 0 → ∀ s, R s ⊔ N = R' s ⊔ N) → (∀ᵐ r ∂volume.restrict (Ioi 0), U.relIndex (R r) = U.relIndex (R' r)) →
      ∀ s, R s ⊔ U ≤ R' s ⊔ U from fun s => (this f f' zero (zero ▸ le) (zero ▸ ih) ae s).antisymm
    (this f' f zero.symm le (fun N _ a b s => (ih N a b s).symm) (ae.mono fun _ => .symm) s)
  refine fun {R R'} _ f f' zero le ih ae s => sup_le (fun g m => f'.left_sup (U.isClosed_of_isOpen o) le fun t l => ?_) le_sup_right
  obtain k | k := le_total t 1
  · exact mem_sup_left (f'.start k ▸ zero ▸ f.le s m)
  obtain ⟨r, ⟨a, b⟩, e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Ioo t s) (by simpa)
    (ae_restrict_of_ae_restrict_of_subset (fun r m => one_pos.trans (k.trans_lt m.1)) ae)
  suffices R r ≤ R' r ⊔ U from sup_le_sup_right (f'.anti a.le) U (this (f.anti b.le m))
  by_cases k : R' r ≤ U
  · exact le_sup_of_le_right (relIndex_eq_one.1 (e.trans (relIndex_eq_one.2 k)))
  simpa using le_sup_left.trans (ih (R' r ⊔ U) (right_lt_sup.2 k) (sup_le (f'.le r) le) r).le

end QuaternionForms.Weil.Numbers
