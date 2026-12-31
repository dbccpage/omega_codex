import Gln.Reciprocity.FontaineMazur.Character.Trace.Operations
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Eigenvalues

noncomputable section

open Module Polynomial

namespace FontaineMazurTheory.Character

open Linear

variable {k G : Type} [Field k] [Group G] {H : Subgroup G} {τ τ' : G → k} {g : G}

namespace Linear

theorem eq_of_powerSums [CharZero k] {Z Z' : Multiset k} (h : ∀ i : ℕ, (Z.map (· ^ i)).sum = (Z'.map (· ^ i)).sum) :
    Z = Z' := by
  classical
  have sums (P : k[X]) : (Z.map P.eval).sum = (Z'.map P.eval).sum := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [eval_add, Multiset.sum_map_add, hP, hQ]
    | monomial i a => simp only [eval_monomial, Multiset.sum_map_mul_left, h]
  ext α
  let P := ∏ β ∈ (Z + Z').toFinset.erase α, (X - C β)
  have zero (β) : P.eval β = 0 ↔ β ≠ α ∧ (β ∈ Z ∨ β ∈ Z') := by simp [P, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have := sums P
  rw [Multiset.sum_map_eq_nsmul_single α fun β ne mem => (zero β).2 ⟨ne, .inl mem⟩,
    Multiset.sum_map_eq_nsmul_single α fun β ne mem => (zero β).2 ⟨ne, .inr mem⟩] at this
  simpa [zero] using this

variable [IsAlgClosed k] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem trace_pow (A : Matrix n n k) (i : ℕ) : (A ^ i).trace = (A.charpoly.roots.map (· ^ i)).sum := by
  obtain ⟨α, h⟩ := Traces.Eigenvalues.exists_charpoly_eq_prod A
  have : A.charpoly.roots = Finset.univ.val.map α := by
    rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map α), h, Multiset.map_map]; rfl
  rw [Traces.Eigenvalues.trace_pow h, this, Multiset.map_map]; rfl

theorem trace_aeval (A : Matrix n n k) (P : k[X]) : (aeval A P).trace = (A.charpoly.roots.map P.eval).sum := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, Matrix.trace_add, eval_add, Multiset.sum_map_add, hP, hQ]
  | monomial i a =>
    simp only [aeval_monomial, ← Algebra.smul_def, Matrix.trace_smul, eval_monomial, Multiset.sum_map_mul_left, trace_pow,
      smul_eq_mul]

theorem zero_notMem_roots {A B : Matrix n n k} (h : A * B = 1) : 0 ∉ A.charpoly.roots := fun mem =>
  Matrix.det_ne_zero_of_right_inverse h (A.det_eq_prod_roots_charpoly.trans (Multiset.prod_eq_zero mem))

theorem trace_inv_pow {A B : Matrix n n k} (h : A * B = 1) (i : ℕ) :
    (B ^ i).trace = (A.charpoly.roots.map (·⁻¹ ^ i)).sum := by
  obtain ⟨P, Q, e⟩ : IsCoprime X A.charpoly := irreducible_X.coprime_iff_not_dvd.2 fun dvd =>
    zero_notMem_roots h ((mem_roots A.charpoly_monic.ne_zero).2 (dvd_iff_isRoot.1 (by simpa)))
  have : aeval A P = B := left_inv_eq_right_inv (by simpa [Matrix.aeval_self_charpoly] using congrArg (aeval A) e) h
  rw [← this, ← map_pow, trace_aeval]
  refine congrArg _ (Multiset.map_congr rfl fun α mem => ?_)
  rw [eval_pow, eq_inv_of_mul_eq_one_left (a := P.eval α) (b := α)]
  simpa [(isRoot_of_mem_roots mem).eq_zero] using congrArg (eval α) e

theorem trace_eq_zero [CharZero k] {A : Matrix n n k} {B : Matrix n' n' k}
    (h : ∀ i : ℕ, (A ^ (i + 1)).trace + (B ^ (i + 1)).trace = 0) : A.trace = 0 := by
  have : A.charpoly.roots + B.charpoly.roots = .replicate (A.charpoly.roots + B.charpoly.roots).card 0 :=
    eq_of_powerSums fun
      | 0 => by simp
      | i + 1 => by simpa [trace_pow] using h i
  rw [A.trace_eq_sum_roots_charpoly]
  exact Multiset.sum_eq_zero fun α mem => Multiset.eq_replicate_card.1 this α (Multiset.mem_add.2 (.inl mem))

end Linear

variable [CharZero k]

theorem eigenvalues_eq {Z : Multiset k} (h : ∀ i : ℕ, τ (g ^ i) = (Z.map (· ^ i)).sum) : eigenvalues τ g = Z :=
  eq_of_powerSums fun i =>
    (Classical.epsilon_spec (p := fun Z : Multiset k => ∀ i : ℕ, τ (g ^ i) = (Z.map (· ^ i)).sum) ⟨Z, h⟩ i).symm.trans (h i)

theorem IsIrreducibleTrace.one_ne_zero (h : IsIrreducibleTrace H τ) : τ 1 ≠ 0 := by
  obtain ⟨n, pos, ρ, -, eq⟩ := h.exists_rep
  exact (eq 1).trans_ne (by simpa using pos.ne')

variable [IsAlgClosed k]

theorem eigenvalues_eq_roots {n : Type} [Fintype n] [DecidableEq n] (ρ : H →* Matrix n n k)
    (eq : ∀ h : H, τ h = (ρ h).trace) (h : H) : eigenvalues τ h = (ρ h).charpoly.roots :=
  eigenvalues_eq fun i => by rw [← trace_pow, ← map_pow, ← eq]; rfl

theorem IsTrace.apply_zpow (h : IsTrace H τ) (hg : g ∈ H) (i : ℤ) :
    τ (g ^ i) = ((eigenvalues τ g).map (· ^ i)).sum := by
  obtain ⟨n, ρ, eq⟩ := h.exists_rep
  lift g to H using hg
  rw [eigenvalues_eq_roots ρ eq, ← Subgroup.coe_zpow, eq]
  obtain ⟨i, rfl | rfl⟩ := i.eq_nat_or_neg <;> simp only [zpow_neg, zpow_natCast, ← inv_pow, map_pow]
  exacts [trace_pow _ i, trace_inv_pow (map_mul_eq_one ρ (mul_inv_cancel g)) i]

theorem IsTrace.apply_pow (h : IsTrace H τ) (hg : g ∈ H) (i : ℕ) :
    τ (g ^ i) = ((eigenvalues τ g).map (· ^ i)).sum := by simpa using h.apply_zpow hg i

theorem IsTrace.zero_notMem (h : IsTrace H τ) (hg : g ∈ H) : 0 ∉ eigenvalues τ g := by
  obtain ⟨n, ρ, eq⟩ := h.exists_rep
  rw [eigenvalues_eq_roots ρ eq ⟨g, hg⟩]
  exact zero_notMem_roots (map_mul_eq_one ρ (mul_inv_cancel _))

theorem IsSummand.eigenvalues_le (h : IsSummand H τ' τ) (hg : g ∈ H) : eigenvalues τ' g ≤ eigenvalues τ g :=
  Multiset.le_iff_exists_add.2 ⟨eigenvalues (τ - τ') g, eigenvalues_eq fun i => by
    simp [← h.left.apply_pow hg, ← h.right.apply_pow hg]⟩

theorem IsTrace.cayleyHamilton [H.FiniteIndex] (h : IsTrace H τ) (g a b : G) :
    (((eigenvalues (ind H τ) g).map (Polynomial.X - Polynomial.C ·)).prod.sum fun i c => c * τ (a * g ^ i * b)) = 0 := by
  obtain ⟨m, x, hx⟩ := exists_isTransversal (T := H) le_top
  obtain ⟨n, ρ, e⟩ := exists_extend h
  lift g to (⊤ : Subgroup G) using trivial
  rw [eigenvalues_eq_roots (inducedMatrix ρ hx) fun g => by rw [hx.ind_eq h.conj, trace_inducedMatrix, e],
    ← (IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _)]
  let L : Matrix (Fin m × Fin n) (Fin m × Fin n) k →ₗ[k] k := ∑ j, ∑ i, Matrix.traceLinearMap _ k k ∘ₗ
    LinearMap.mulLeftRight k (extend ρ (a * x i), extend ρ ((x j)⁻¹ * b)) ∘ₗ
      ⟨⟨fun B => B.submatrix (i, ·) (j, ·), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have value (g : (⊤ : Subgroup G)) : L (inducedMatrix ρ hx g) = τ (a * g * b) := by
    simp only [e, L, LinearMap.sum_apply]
    rw [← sum_extend_mul ρ hx _ (Subgroup.mem_top b), Matrix.trace_sum]
    refine Fintype.sum_congr _ _ fun j => ?_
    rw [mul_assoc, ← sum_extend_mul ρ hx a (Subgroup.mem_top _), Finset.sum_mul, Matrix.trace_sum]
    simp only [← mul_assoc]; rfl
  have := congrArg L (inducedMatrix ρ hx g).aeval_self_charpoly
  simpa only [aeval_def, eval₂_eq_sum, sum_def, map_sum, ← Algebra.smul_def, map_smul, ← map_pow, value, map_zero,
    smul_eq_mul, Subgroup.coe_pow] using this

theorem IsSummand.mem_translates (h : IsSummand H τ' τ) : τ' ∈ translates τ := by
  obtain ⟨zero, n, ρ₁, eq₁⟩ := h.left
  obtain ⟨n', ρ₂, eq₂⟩ := h.right.exists_rep
  let A := Algebra.adjoin k (Set.range (ρ₁.prod ρ₂))
  let ρ : H →* A := (ρ₁.prod ρ₂).codRestrict A fun g => Algebra.subset_adjoin ⟨g, rfl⟩
  let t₁ : Dual k A := Matrix.traceLinearMap _ k k ∘ₗ .fst k _ _ ∘ₗ A.val.toLinearMap
  let t := (Matrix.traceLinearMap (Fin n) k k).coprod (Matrix.traceLinearMap (Fin n') k k)
  let L (g : H) : Dual k A := t ∘ₗ A.val.toLinearMap ∘ₗ .mulLeft k (ρ g)
  have mem : t₁ ∈ Submodule.span k (Set.range L) := FiniteDimensional.mem_span_of_iInf_ker_le_ker fun a ha => by
    have : Submodule.span k (Set.range (ρ₁.prod ρ₂)) ≤ LinearMap.ker (t ∘ₗ .mulRight k a.1) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun g => (Submodule.mem_iInf _).1 ha g)
    refine trace_eq_zero (A := a.1.1) (B := a.1.2) fun i => ?_
    rw [pow_succ, pow_succ]
    exact this ((mem_adjoin_range _).1 (pow_mem a.2 i))
  let read : Dual k A →ₗ[k] G → k := LinearMap.pi fun g => LinearMap.applyₗ (extend ρ g)
  have read_eq (l : Dual k A) (f : G → k) (zero : ∀ g ∉ H, f g = 0) (eq : ∀ g : H, f g = l (ρ g)) : f = read l := by
    ext g
    change _ = l (extend ρ g)
    by_cases hg : g ∈ H
    · rw [extend_of_mem ρ hg, ← eq]
    · rw [extend_of_notMem ρ hg, zero g hg, map_zero]
  rw [read_eq t₁ τ' zero eq₁]
  refine (Submodule.span_le (p := (translates τ).comap read)).2 (Set.range_subset_iff.2 fun a => ?_) mem
  refine Submodule.subset_span ⟨a, read_eq _ _ (fun g hg => h.isTrace.zero _ (mt (H.mul_mem_cancel_left a.2).1 hg)) fun g => ?_⟩
  change _ = (ρ₁ a * ρ₁ g).trace + (ρ₂ a * ρ₂ g).trace
  rw [← map_mul, ← map_mul, ← eq₁, ← eq₂]; simp

theorem IsSummand.continuous [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace k] [IsTopologicalRing k]
    (h : IsSummand H τ' τ) (hτ : Continuous τ) : Continuous τ' :=
  (Submodule.span_le (p := continuousSubmodule G k k)).2
    (Set.range_subset_iff.2 fun _ => hτ.comp (continuous_const.mul continuous_id)) h.mem_translates

theorem finite_summands [H.FiniteIndex] (τ : G → k) : {τ' | IsSummand H τ' τ}.Finite := by
  obtain e | ⟨_, h⟩ := {τ' | IsSummand H τ' τ}.eq_empty_or_nonempty
  · simp [e]
  have := (IsSummand.isTrace h).finiteDimensional
  obtain ⟨s, hs⟩ := exists_finset_determines (translates τ)
  refine .of_injOn (f := fun f (g : s) => f g) (fun f (hf : IsSummand H f τ) => ?_)
    (fun f (hf : IsSummand H f τ) f' (hf' : IsSummand H f' τ) e => ?_)
    (Set.Finite.pi' fun g : s => (eigenvalues τ g).powerset.finite_toSet.image Multiset.sum)
  · intro g
    by_cases hg : g.1 ∈ H
    · exact ⟨_, Multiset.mem_powerset.2 (hf.eigenvalues_le hg), by simpa using (hf.left.apply_pow hg 1).symm⟩
    · exact ⟨0, by simp, by simp [hf.left.zero _ hg]⟩
  · exact sub_eq_zero.1 (hs _ (sub_mem hf.mem_translates hf'.mem_translates) fun g hg => sub_eq_zero.2 (congrFun e ⟨g, hg⟩))

namespace Linear

variable {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k H V)

omit [CharZero k]

theorem isIrreducibleTrace [Nontrivial V] (simple : IsSimple ρ) (zero : ∀ g ∉ H, τ g = 0)
    (eq : ∀ h : H, τ h = ρ.character h) : IsIrreducibleTrace H τ :=
  ⟨zero, _, finrank_pos, (LinearMap.toMatrixAlgEquiv (finBasis k V)).toMonoidHom.comp ρ,
    span_range_comp simple.span_eq_top (LinearMap.toMatrixAlgEquiv (finBasis k V)),
    fun h => (eq h).trans (LinearMap.trace_eq_matrix_trace k (finBasis k V) _)⟩

section

omit [IsAlgClosed k]

theorem exists_isSimple (h : IsIrreducibleTrace H τ) :
    ∃ (n : ℕ) (ρ : Representation k H (Fin (n + 1) → k)), IsSimple ρ ∧ ∀ g : H, τ g = ρ.character g := by
  obtain ⟨_ | n, pos, ρ, span, eq⟩ := h.exists_rep
  · omega
  exact ⟨n, onColumns ρ, isSimple_of_span (span_range_comp span Matrix.toLinAlgEquiv'), by simpa using eq⟩

open Classical in
def traceOf (g : G) : k := if h : g ∈ H then ρ.character ⟨g, h⟩ else 0

theorem isTrace_traceOf : IsTrace H (traceOf ρ) := isTrace_of_representation ρ (fun _ h => dif_neg h) fun h => dif_pos h.2

omit [FiniteDimensional k V] in
theorem eq_traceOf (zero : ∀ g ∉ H, τ g = 0) (eq : ∀ h : H, τ h = ρ.character h) : τ = traceOf ρ := by
  ext g; unfold traceOf; split_ifs with h
  exacts [eq ⟨g, h⟩, zero g h]

theorem traceOf_eq_add (W : Submodule k V) (h : ∀ g, W ≤ W.comap (ρ g)) :
    traceOf ρ = traceOf (ρ.subrepresentation W h) + traceOf (ρ.quotient W h) := by
  ext g; simp only [traceOf, Pi.add_apply]; split_ifs
  exacts [character_eq_add ρ W h _, (add_zero 0).symm]

end

theorem traceOf_mem_closure : traceOf ρ ∈ AddSubmonoid.closure {χ | IsIrreducibleTrace H χ} := by
  induction e : finrank k V using Nat.strong_induction_on generalizing V with | _ n ih
  subst e
  obtain _ | _ := subsingleton_or_nontrivial V
  · rw [← eq_traceOf (τ := 0) ρ (fun _ _ => rfl) fun g => by simp [Representation.character, Subsingleton.elim (ρ g) 0]]
    exact zero_mem _
  by_cases simple : IsSimple ρ
  · exact AddSubmonoid.subset_closure (isIrreducibleTrace ρ simple (fun _ h => dif_neg h) fun h => dif_pos h.2)
  simp only [IsSimple, not_forall, not_or] at simple
  obtain ⟨W, stable, bot, top⟩ := simple
  rw [traceOf_eq_add ρ W stable]
  refine add_mem (ih _ (Submodule.finrank_lt top) _ rfl) (ih _ ?_ _ rfl)
  have := W.finrank_quotient_add_finrank
  have := mt Submodule.finrank_eq_zero.1 bot
  omega

end Linear

omit [CharZero k] in
theorem IsTrace.exists_eq_sum (h : IsTrace H τ) : ∃ (n : ℕ) (χ : Fin n → G → k),
    (∀ i, IsIrreducibleTrace H (χ i) ∧ IsSummand H (χ i) τ) ∧ τ = ∑ i, χ i := by
  obtain ⟨zero, n, ρ, eq⟩ := h
  obtain ⟨l, irr, sum⟩ := AddSubmonoid.exists_list_of_mem_closure (traceOf_mem_closure (onColumns ρ))
  have e : τ = ∑ i, l.get i := by simp [eq_traceOf (onColumns ρ) zero (by simpa using eq), ← sum]
  have irr (i) : IsIrreducibleTrace H (l.get i) := irr _ (l.get_mem i)
  refine ⟨_, l.get, fun i => ⟨irr i, (irr i).isTrace, ?_⟩, e⟩
  rw [e, ← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  exact Finset.sum_induction _ _ (fun _ _ => IsTrace.add) isTrace_zero fun i _ => (irr i).isTrace

omit [CharZero k] in
theorem isIrreducibleTrace_of_irreducible {n : ℕ} (pos : 0 < n) (ρ : H →* Matrix (Fin n) (Fin n) k)
    (irr : ∀ W : Submodule k (Fin n → k), (∀ h, ∀ v ∈ W, (ρ h).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (zero : ∀ g ∉ H, τ g = 0) (eq : ∀ h : H, τ h = (ρ h).trace) : IsIrreducibleTrace H τ :=
  have : NeZero n := ⟨pos.ne'⟩
  isIrreducibleTrace (onColumns ρ) irr zero (by simpa using eq)

end FontaineMazurTheory.Character
