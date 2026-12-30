import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix Filter Topology

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace GeneralisedEigenspaceScalar

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {ψ ψ' : ℂ → ℂ} {M s s' x : Matrix n n ℂ}

abbrev E (M : Matrix n n ℂ) (α : ℂ) : Submodule ℂ (n → ℂ) := Module.End.maxGenEigenspace (toLin' M) α

theorem mem_E {α : ℂ} {v : n → ℂ} : v ∈ E M α ↔ ∃ k : ℕ, (M - α • 1) ^ k *ᵥ v = 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  refine exists_congr fun k => ?_
  rw [← toLin'_apply, toLin'_pow, map_sub, map_smul, toLin'_one]
  rfl

theorem internal (M : Matrix n n ℂ) : DirectSum.IsInternal (E M) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (Module.End.independent_maxGenEigenspace _)
    (Module.End.iSup_maxGenEigenspace_eq_top _)

theorem ext (M : Matrix n n ℂ) {A B : Matrix n n ℂ} (h : ∀ (α : ℂ) (k : ℕ) (v : n → ℂ), (M - α • 1) ^ k *ᵥ v = 0 → A *ᵥ v = B *ᵥ v) :
    A = B := by
  have : ⊤ ≤ LinearMap.eqLocus (toLin' A) (toLin' B) := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top (toLin' M)]
    refine iSup_le fun α v hv => ?_
    obtain ⟨k, hk⟩ := mem_E.1 hv
    exact h α k v hk
  exact toLin'.injective (LinearMap.ext fun v => this Submodule.mem_top)

theorem unique (h : IsPart ψ M s) (h' : IsPart ψ M s') : s = s' :=
  ext M fun α k v hv => (h α k v hv).trans (h' α k v hv).symm

theorem exists_part (ψ : ℂ → ℂ) (M : Matrix n n ℂ) : ∃ s, IsPart ψ M s := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (E M)) (internal M)
  refine ⟨LinearMap.toMatrix' (DirectSum.toModule ℂ ℂ (n → ℂ) (fun α => ψ α • (E M α).subtype) ∘ₗ e.symm.toLinearMap), fun α k v hv => ?_⟩
  have hv' : v ∈ E M α := mem_E.2 ⟨k, hv⟩
  have : e.symm v = DirectSum.lof ℂ ℂ (fun α => E M α) α ⟨v, hv'⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of (E M) α ⟨v, hv'⟩).symm
  rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, LinearEquiv.coe_coe, this, DirectSum.toModule_lof]
  rfl

theorem mul (h : IsPart ψ M s) (h' : IsPart ψ' M s') : IsPart (ψ * ψ') M (s * s') := fun α k v hv => by
  rw [← mulVec_mulVec, h' α k v hv, mulVec_smul, h α k v hv, smul_smul, Pi.mul_apply, mul_comm]

theorem mem_roots {α : ℂ} {k : ℕ} {v : n → ℂ} (hv : (M - α • 1) ^ k *ᵥ v = 0) (h0 : v ≠ 0) : α ∈ M.charpoly.roots := by
  have h1 : ((M - α • 1) ^ k).det = 0 := exists_mulVec_eq_zero_iff.1 ⟨v, h0, hv⟩
  rw [det_pow] at h1
  have h2 := eq_zero_of_pow_eq_zero h1
  rw [Polynomial.mem_roots M.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly]
  have : scalar n α - M = -(M - α • 1) := by
    rw [neg_sub, scalar_apply, smul_one_eq_diagonal]
  rw [this, det_neg, h2, mul_zero]

theorem congr (e : ∀ α ∈ M.charpoly.roots, ψ α = ψ' α) (h : IsPart ψ M s) : IsPart ψ' M s := fun α k v hv => by
  by_cases h0 : v = 0
  · simp [h0]
  · rw [h α k v hv, e α (mem_roots hv h0)]

theorem conj (g : GL n ℂ) (h : IsPart ψ M s) : IsPart ψ (g.val * M * g⁻¹.val) (g.val * s * g⁻¹.val) := fun α k v hv => by
  have e : g.val * M * g⁻¹.val - α • 1 = g.val * (M - α • 1) * g⁻¹.val := by
    rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, Units.mul_inv]
  rw [e, Units.conj_pow] at hv
  have h1 : (M - α • 1) ^ k *ᵥ (g⁻¹.val *ᵥ v) = 0 := by
    have := congrArg (g⁻¹.val *ᵥ ·) hv
    simp only [mulVec_mulVec, mulVec_zero] at this
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul] at this
    rwa [mulVec_mulVec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, h α k _ h1, mulVec_smul, mulVec_mulVec, Units.mul_inv, one_mulVec]

theorem comm (h : IsPart ψ M s) (hx : Commute x M) : Commute x s := by
  refine ext M (A := x * s) (B := s * x) fun α k v hv => ?_
  have c : Commute x ((M - α • 1) ^ k) := (hx.sub_right ((Commute.one_right x).smul_right α)).pow_right k
  have h1 : (M - α • 1) ^ k *ᵥ (x *ᵥ v) = 0 := by rw [mulVec_mulVec, ← c.eq, ← mulVec_mulVec, hv, mulVec_zero]
  rw [← mulVec_mulVec, ← mulVec_mulVec, h α k v hv, h α k _ h1, mulVec_smul]

theorem finrank_E (α : ℂ) : Module.finrank ℂ (E M α) = M.charpoly.roots.count α := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, charpoly_toLin', Polynomial.count_roots]

theorem trace_eq (h : IsPart ψ M s) : s.trace = (M.charpoly.roots.map ψ).sum := by
  classical
  have hs : ∀ α, ∀ v ∈ E M α, toLin' s v = ψ α • v := fun α v hv => by
    obtain ⟨k, hk⟩ := mem_E.1 hv
    exact h α k v hk
  have hm : ∀ α, Set.MapsTo (toLin' s) (E M α) (E M α) := fun α v hv => by
    rw [hs α v hv]; exact Submodule.smul_mem _ _ hv
  have hb : {α | E M α ≠ ⊥} = (M.charpoly.roots.toFinset : Set ℂ) := by
    ext α
    rw [Set.mem_ofPred_eq, Ne, ← Submodule.finrank_eq_zero, finrank_E, Multiset.count_eq_zero, not_not, Finset.mem_coe, Multiset.mem_toFinset]
  have hf : {α | E M α ≠ ⊥}.Finite := hb ▸ Finset.finite_toSet _
  have ht : hf.toFinset = M.charpoly.roots.toFinset := Finset.coe_injective (by rw [Set.Finite.coe_toFinset, hb])
  rw [← trace_toLin'_eq, LinearMap.trace_eq_sum_trace_restrict' (internal M) hf hm, ht, Finset.sum_multiset_map_count]
  refine Finset.sum_congr rfl fun α _ => ?_
  have : (toLin' s).restrict (hm α) = ψ α • LinearMap.id := LinearMap.ext fun v => Subtype.ext (hs α v v.2)
  rw [this, map_smul, LinearMap.trace_id, finrank_E, smul_eq_mul, nsmul_eq_mul, mul_comm]

theorem one (M : Matrix n n ℂ) : IsPart 1 M 1 := fun α k v _ => by simp

theorem root_ne (g : GL n ℂ) {α : ℂ} (h : α ∈ g.val.charpoly.roots) : α ≠ 0 := by
  rintro rfl
  rw [Polynomial.mem_roots g.val.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, map_zero, zero_sub, det_neg] at h
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero h

theorem mul_eq_one (g : GL n ℂ) (e : ∀ α ≠ 0, ψ α * ψ' α = 1) (h : IsPart ψ g.val s) (h' : IsPart ψ' g.val s') : s * s' = 1 :=
  unique (congr (fun α hα => e α (root_ne g hα)) (mul h h')) (one _)

theorem unit (g : GL n ℂ) (e : ∀ α ≠ 0, ψ α ≠ 0) : ∃ s : GL n ℂ, IsPart ψ g.val s.val := by
  obtain ⟨s, h⟩ := exists_part ψ g.val
  obtain ⟨s', h'⟩ := exists_part (fun α => (ψ α)⁻¹) g.val
  exact ⟨⟨s, s', mul_eq_one g (fun α hα => mul_inv_cancel₀ (e α hα)) h h', mul_eq_one g (fun α hα => inv_mul_cancel₀ (e α hα)) h' h⟩, h⟩

theorem inv (g t : GL n ℂ) (e : ∀ α ≠ 0, ψ α ≠ 0) (h : IsPart ψ g.val t.val) : IsPart (fun α => (ψ α)⁻¹) g.val t⁻¹.val := by
  obtain ⟨s', h'⟩ := exists_part (fun α => (ψ α)⁻¹) g.val
  rw [Units.inv_eq_of_mul_eq_one_right (mul_eq_one g (fun α hα => mul_inv_cancel₀ (e α hα)) h h')]
  exact h'

theorem bounded (g : GL n ℂ) : ∃ K : Set (Matrix n n ℂ), IsCompact K ∧
    ∀ (ψ : ℂ → ℂ) (s : Matrix n n ℂ), (∀ α ≠ 0, ‖ψ α‖ = 1) → IsPart ψ g.val s → s ∈ K := by
  classical
  choose π hπ using fun β : ℂ => exists_part (fun α => if β = α then 1 else 0) g.val
  let R := g.val.charpoly.roots.toFinset
  refine ⟨(fun c : ℂ → ℂ => ∑ β ∈ R, c β • π β) '' Set.pi Set.univ fun _ => Metric.sphere 0 1,
    (isCompact_univ_pi fun _ => isCompact_sphere 0 1).image (by fun_prop), fun ψ s e h => ?_⟩
  refine ⟨fun α => if α = 0 then 1 else ψ α, fun α _ => ?_, ext g.val fun α k v hv => ?_⟩
  · by_cases h0 : α = 0
    · simp [h0]
    · simp [h0, e α h0]
  · by_cases h0 : v = 0
    · simp [h0]
    have hr := mem_roots hv h0
    rw [h α k v hv, sum_mulVec, Finset.sum_eq_single α]
    · rw [smul_mulVec, hπ α α k v hv]; simp [root_ne g hr]
    · intro β _ hβ
      rw [smul_mulVec, hπ β α k v hv]; simp [hβ]
    · intro hα
      exact absurd (Multiset.mem_toFinset.2 hr) hα

def unitary (g : GL n ℂ) : Subgroup (GL n ℂ) where
  carrier := {t | ∃ ψ : ℂ → ℂ, (∀ α ≠ 0, ‖ψ α‖ = 1) ∧ IsPart ψ g.val t.val}
  one_mem' := ⟨1, fun _ _ => norm_one, one _⟩
  mul_mem' := by
    rintro a b ⟨ψ, e, h⟩ ⟨ψ', e', h'⟩
    exact ⟨ψ * ψ', fun α hα => by rw [Pi.mul_apply, norm_mul, e α hα, e' α hα, mul_one], mul h h'⟩
  inv_mem' := by
    rintro a ⟨ψ, e, h⟩
    exact ⟨_, fun α hα => by rw [norm_inv, e α hα, inv_one],
      inv g a (fun α hα => norm_ne_zero_iff.1 (by rw [e α hα]; exact one_ne_zero)) h⟩

theorem compact (g t : GL n ℂ) (e : ∀ α ≠ 0, ‖ψ α‖ = 1) (h : IsPart ψ g.val t.val) :
    IsCompact ((Subgroup.zpowers t).topologicalClosure : Set (GL n ℂ)) := by
  obtain ⟨K, hK, hs⟩ := bounded g
  have hc := (Units.isClosedEmbedding_embedProduct (α := Matrix n n ℂ)).isCompact_preimage (hK.prod (hK.image MulOpposite.continuous_op))
  have hle : Subgroup.zpowers t ≤ unitary g := Subgroup.zpowers_le_of_mem ⟨ψ, e, h⟩
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal (fun a ha => ?_) hc.isClosed)
  obtain ⟨φ, e1, h1⟩ := hle ha
  obtain ⟨φ', e2, h2⟩ := (unitary g).inv_mem (hle ha)
  exact ⟨hs _ _ e1 h1, _, hs _ _ e2 h2, rfl⟩

theorem diag (ψ : ℂ → ℂ) (d : n → ℂ) : IsPart ψ (diagonal d) (diagonal (ψ ∘ d)) := fun α k v hv => by
  funext i
  have := congrFun hv i
  rw [smul_one_eq_diagonal, diagonal_sub, diagonal_pow, mulVec_diagonal] at this
  rw [mulVec_diagonal]
  rcases mul_eq_zero.1 this with h | h
  · have : d i = α := sub_eq_zero.1 (eq_zero_of_pow_eq_zero h)
    simp [this]
  · simp [h]

theorem blocks {N t : Matrix m m ℂ} (h : IsPart ψ M s) (h' : IsPart ψ N t) : IsPart ψ (fromBlocks M 0 0 N) (fromBlocks s 0 0 t) := fun α k v hv => by
  have e : fromBlocks M 0 0 N - α • 1 = fromBlocks (M - α • 1) 0 0 (N - α • 1) := by
    ext (i | i) (j | j) <;> simp [one_apply]
  rw [e, fromBlocks_diagonal_pow, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add] at hv
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    h α k _ (funext fun i => congrFun hv (Sum.inl i)), h' α k _ (funext fun i => congrFun hv (Sum.inr i))]
  funext i
  cases i <;> rfl

end GeneralisedEigenspaceScalar

theorem st_part : St_Part where
  existsUnique ψ M := (GeneralisedEigenspaceScalar.exists_part ψ M).elim fun s h => ⟨s, h, fun _ h' => GeneralisedEigenspaceScalar.unique h' h⟩
  mul := GeneralisedEigenspaceScalar.mul
  congr := GeneralisedEigenspaceScalar.congr
  conj := GeneralisedEigenspaceScalar.conj
  comm := GeneralisedEigenspaceScalar.comm
  trace := GeneralisedEigenspaceScalar.trace_eq
  unit := GeneralisedEigenspaceScalar.unit
  compact := GeneralisedEigenspaceScalar.compact
  diagonal := GeneralisedEigenspaceScalar.diag
  blocks := GeneralisedEigenspaceScalar.blocks

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
