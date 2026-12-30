import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.BlockTriangularMatrices
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs

noncomputable section

open Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Extension

open Polynomial Module Module.End ReciprocityAllWeights.WeightMonodromy₂

variable {k n : Type} [Field k] [Fintype n] [DecidableEq n] {μ : n → ℕ} {A B : Matrix n n k} {S T : Set k} {v : n → k}

def part (A : Matrix n n k) (S : Set k) : Submodule k (n → k) := ⨆ α ∈ S, maxGenEigenspace A.mulVecLin α

theorem mul_kills_right {q : k[X]} (p : k[X]) (h : aeval A q *ᵥ v = 0) : aeval A (p * q) *ᵥ v = 0 := by
  rw [map_mul, ← mulVec_mulVec, h, mulVec_zero]

theorem mul_kills_left {p : k[X]} (q : k[X]) (h : aeval A p *ᵥ v = 0) : aeval A (p * q) *ᵥ v = 0 := by
  rw [mul_comm]; exact mul_kills_right q h

theorem roots_mul_mem {p q : k[X]} (hp : ∀ α, p.IsRoot α → α ∈ S) (hq : ∀ α, q.IsRoot α → α ∈ S) : ∀ α, (p * q).IsRoot α → α ∈ S :=
  fun α h => (root_or_root_of_root_mul h).elim (hp α) (hq α)

theorem exists_poly (h : v ∈ part A S) : ∃ p : k[X], (∀ α, p.IsRoot α → α ∈ S) ∧ aeval A p *ᵥ v = 0 := by
  let W : Submodule k (n → k) :=
    { carrier := {v | ∃ p : k[X], (∀ α, p.IsRoot α → α ∈ S) ∧ aeval A p *ᵥ v = 0}
      add_mem' := by
        rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
        exact ⟨p * q, roots_mul_mem hp hq, by rw [mulVec_add, mul_kills_left q ha, mul_kills_right p hb, add_zero]⟩
      zero_mem' := ⟨1, fun α h => by simp at h, mulVec_zero _⟩
      smul_mem' := by
        rintro c a ⟨p, hp, ha⟩
        exact ⟨p, hp, by rw [mulVec_smul, ha, smul_zero]⟩ }
  refine (show part A S ≤ W from iSup₂_le fun α hα u hu => ?_) h
  obtain ⟨j, hj⟩ := mem_iff.1 hu
  refine ⟨(X - C α) ^ j, fun β hβ => ?_, ?_⟩
  · rw [IsRoot.def, eval_pow, eval_sub, eval_X, eval_C] at hβ
    rw [sub_eq_zero.1 (eq_zero_of_pow_eq_zero hβ)]
    exact hα
  · rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    exact hj

theorem part_union : part A (S ∪ T) = part A S ⊔ part A T := iSup_union

theorem part_iUnion {ι : Type} (s : ι → Set k) : part A (⋃ i, s i) = ⨆ i, part A (s i) := iSup_iUnion _ _

theorem finrank_max (α : k) : finrank k (maxGenEigenspace A.mulVecLin α) = A.charpoly.rootMultiplicity α := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_mulVecLin]

theorem part_inter_roots : part A S = part A (S ∩ {α | A.charpoly.IsRoot α}) := by
  refine le_antisymm (iSup₂_le fun α hα => ?_) (biSup_mono fun α hα => hα.1)
  by_cases h : A.charpoly.IsRoot α
  · exact le_iSup₂_of_le (f := fun α (_ : α ∈ S ∩ {α | A.charpoly.IsRoot α}) => maxGenEigenspace A.mulVecLin α) α ⟨hα, h⟩ le_rfl
  · rw [Submodule.finrank_eq_zero.1 ((finrank_max α).trans (rootMultiplicity_eq_zero h))]
    exact bot_le

omit [DecidableEq n] in
theorem grade_mulVec_top {L : ℕ} (h : IsTri μ μ A) (above : ∀ b, L < μ b → v b = 0) (zero : A *ᵥ v = 0) :
    grade μ μ A *ᵥ (fun b => if μ b = L then v b else 0) = 0 := by
  ext a
  by_cases ha : μ a = L
  · rw [← zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [grade_apply]
    rcases lt_trichotomy (μ b) L with hb | hb | hb
    · simp [h a b (ha ▸ hb)]
    · simp [ha, hb]
    · simp [above b hb]
  · refine Finset.sum_eq_zero fun b _ => ?_
    simp only [grade_apply]
    by_cases hb : μ b = L
    · simp [hb, ha]
    · simp [hb]

theorem grade_aeval (h : IsTri μ μ A) (p : k[X]) : IsTri μ μ (aeval A p) ∧ grade μ μ (aeval A p) = aeval (grade μ μ A) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨fun a b hab => ?_, ?_⟩
    · rw [map_add, Matrix.add_apply, hp.1 a b hab, hq.1 a b hab, add_zero]
    · rw [map_add, map_add, hp.2, hq.2, map_add]
  | monomial j c =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def]
    refine ⟨fun a b hab => ?_, ?_⟩
    · rw [Matrix.smul_apply, h.pow j a b hab, smul_zero]
    · rw [map_smul, h.grade_pow]

variable [IsAlgClosed k]

theorem eq_zero_of_kills {p q : k[X]} (d : Disjoint S T) (hp : ∀ α, p.IsRoot α → α ∈ S) (hq : ∀ α, q.IsRoot α → α ∈ T)
    (a : aeval A p *ᵥ v = 0) (b : aeval A q *ᵥ v = 0) : v = 0 := by
  obtain ⟨x, y, e⟩ : IsCoprime p q := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k p q).2 fun α => by
    by_contra! h
    exact Set.disjoint_left.1 d (hp α (by simpa using h.1)) (hq α (by simpa using h.2))
  have : aeval A (x * p + y * q) *ᵥ v = 0 := by rw [map_add, add_mulVec, mul_kills_right x a, mul_kills_right y b, add_zero]
  rwa [e, map_one, one_mulVec] at this

theorem part_inf (d : Disjoint S T) : part A S ⊓ part A T = ⊥ := by
  refine bot_unique fun v hv => ?_
  obtain ⟨p, hp, a⟩ := exists_poly hv.1
  obtain ⟨q, hq, b⟩ := exists_poly hv.2
  exact eq_zero_of_kills d hp hq a b

theorem mem_part {p : k[X]} (hp : ∀ α, p.IsRoot α → α ∈ S) (h : aeval A p *ᵥ v = 0) : v ∈ part A S := by
  have top : part A S ⊔ part A Sᶜ = ⊤ := by
    rw [← part_union, Set.union_compl_self, part, iSup_univ]
    exact iSup_maxGenEigenspace_eq_top _
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (show v ∈ part A S ⊔ part A Sᶜ from top ▸ Submodule.mem_top)
  obtain ⟨r, hr, ra⟩ := exists_poly ha
  obtain ⟨q, hq, qb⟩ := exists_poly hb
  have := mul_kills_left r h
  rw [mulVec_add, mul_kills_right p ra, zero_add] at this
  rw [eq_zero_of_kills disjoint_compl_right (roots_mul_mem hp hr) hq this qb, add_zero]
  exact ha

theorem finrank_part_insert {α : k} (h : α ∉ S) :
    finrank k (part A (insert α S)) = A.charpoly.rootMultiplicity α + finrank k (part A S) := by
  have one : part A {α} = maxGenEigenspace A.mulVecLin α := iSup_singleton
  rw [← finrank_max, ← one, ← Submodule.finrank_sup_add_finrank_inf_eq, part_inf (Set.disjoint_singleton_left.2 h), finrank_bot, add_zero,
    ← part_union, Set.singleton_union]

theorem finrank_part (h : A.charpoly = B.charpoly) (S : Set k) : finrank k (part A S) = finrank k (part B S) := by
  have fin (S : Set k) (hS : S.Finite) : finrank k (part A S) = finrank k (part B S) := by
    induction S, hS using Set.Finite.induction_on with
    | empty => rw [show part A ∅ = ⊥ from iSup_emptyset, show part B ∅ = ⊥ from iSup_emptyset]
    | insert hα _ ih => rw [finrank_part_insert hα, finrank_part_insert hα, ih, h]
  rw [part_inter_roots (A := A), part_inter_roots (A := B), h]
  exact fin _ ((finite_setOfPred_isRoot B.charpoly_monic.ne_zero).inter_of_right _)

theorem eq_zero_of_grade (hA : IsTri μ μ A) (hB : IsTri μ μ B) (inj : Set.InjOn (grade μ μ B).mulVec (part (grade μ μ A) S))
    (hv : v ∈ part A S) (zero : B *ᵥ v = 0) : v = 0 := by
  classical
  by_contra ne
  obtain ⟨c, hc⟩ := Function.ne_iff.1 ne
  obtain ⟨a, ha, max⟩ := (Finset.univ.filter fun b => v b ≠ 0).exists_max_image μ ⟨c, by simpa using hc⟩
  have above (b) (hb : μ a < μ b) : v b = 0 := by
    by_contra h
    exact (max b (by simpa using h)).not_gt hb
  obtain ⟨p, hp, kill⟩ := exists_poly hv
  have mem := grade_mulVec_top (grade_aeval hA p).1 above kill
  rw [(grade_aeval hA p).2] at mem
  have := congrFun (inj (mem_part hp mem) (zero_mem _) ((grade_mulVec_top hB above zero).trans (mulVec_zero _).symm)) a
  simp only [if_true] at this
  exact (Finset.mem_filter.1 ha).2 this

omit [IsAlgClosed k] in
theorem smul_mul_pow {q : k} (hq : q ≠ 0) (rel : A * B = q⁻¹ • (B * A)) (i : ℕ) : (q ^ i • A) * B ^ i = B ^ i * A := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' q, mul_smul, pow_succ B, smul_mul_assoc, ← mul_assoc, ih, mul_assoc, rel, mul_smul_comm, smul_smul, mul_inv_cancel₀ hq,
      one_smul, mul_assoc]

end Extension

theorem isPure_of_grade {k n : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype n] [DecidableEq n] {μ : n → ℕ} {Φ N : Matrix n n k}
    {Q : ℕ} {w : ℤ} (hΦ : IsTri μ μ Φ) (hN : IsTri μ μ N) (ne : Q ≠ 0) (rel : Φ * N = (Q : k)⁻¹ • (N * Φ))
    (pure : ReciprocityAllWeights.WeightMonodromy₂.IsPure (grade μ μ Φ) (grade μ μ N) Q w) : ReciprocityAllWeights.WeightMonodromy₂.IsPure Φ N Q w := by
  have dim (S : Set k) := Extension.finrank_part hΦ.charpoly_grade S
  have dim' (m : ℤ) : Module.finrank k (ReciprocityAllWeights.WeightMonodromy₂.weightPart (grade μ μ Φ) Q m) = Module.finrank k (ReciprocityAllWeights.WeightMonodromy₂.weightPart Φ Q m) := dim _
  refine ⟨Submodule.eq_top_of_finrank_eq ?_, fun i => ?_⟩
  · have := dim (⋃ i : ℤ, {α : k | ∀ e : k →+* ℂ, ‖e α‖ ^ 2 = (Q : ℝ) ^ (w + i)})
    rw [Extension.part_iUnion, Extension.part_iUnion] at this
    refine this.symm.trans ?_
    rw [← finrank_top k (n → k), ← pure.1]
    rfl
  · have maps : ∀ v ∈ ReciprocityAllWeights.WeightMonodromy₂.weightPart Φ Q (w + i), (N ^ i).mulVecLin v ∈ ReciprocityAllWeights.WeightMonodromy₂.weightPart Φ Q (w - i) := fun v hv => by
      rw [← ReciprocityAllWeights.WeightMonodromy₂.weightPart_smul Φ ne i, show w - i + 2 * i = w + i by ring]
      exact ReciprocityAllWeights.WeightMonodromy₂.mulVec_mem (Extension.smul_mul_pow (Nat.cast_ne_zero.2 ne) rel i) hv
    have gr := pure.2 i
    have inj : Set.InjOn (N ^ i).mulVec (ReciprocityAllWeights.WeightMonodromy₂.weightPart Φ Q (w + i)) := fun u hu v hv e =>
      sub_eq_zero.1 (Extension.eq_zero_of_grade hΦ (hN.pow i) (by rw [hN.grade_pow]; exact gr.injOn) (sub_mem hu hv)
        (by rw [mulVec_sub, e, sub_self]))
    have eq : Module.finrank k (ReciprocityAllWeights.WeightMonodromy₂.weightPart Φ Q (w + i)) = Module.finrank k (ReciprocityAllWeights.WeightMonodromy₂.weightPart Φ Q (w - i)) := by
      rw [← dim', ← dim']
      exact (LinearEquiv.ofBijective ((grade μ μ N ^ i).mulVecLin.restrict fun v hv => gr.mapsTo hv) gr.bijective).finrank_eq
    refine ⟨maps, inj, fun v hv => ?_⟩
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq (f := (N ^ i).mulVecLin.restrict maps)).1
      (fun x y e => Subtype.ext (inj x.2 y.2 (congrArg Subtype.val e))) ⟨v, hv⟩
    exact ⟨u, u.2, congrArg Subtype.val hu⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
