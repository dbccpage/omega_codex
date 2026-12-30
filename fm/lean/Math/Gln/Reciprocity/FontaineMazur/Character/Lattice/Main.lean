import Gln.Reciprocity.FontaineMazur.Character.Lattice.Defs
import Gln.Reciprocity.FontaineMazur.Character.Lattice.Trace

open NumberField FontaineMazurTheory.Boxes FontaineMazurTheory.Fine

noncomputable def FontaineMazurTheory.Boxes.Trace.toMember {Γ : Type} [Group Γ] {W : FrobeniusSetting Γ} {B : Base} (T : Boxes.Trace W B) : Member B W where
  toAdicRep := T.rep
  reader := T.reader T.marked
  form_mul _ _ _ := by simp
  exists_basis := ⟨_, T.isBasis_auxLattice_of_isBasis T.isBasis_marked, T.isBasis_marked.eval_mem_span⟩
  vec := T.vec
  span_vec := T.span_vec
  w := T.w
  χ := T.χ
  χ_frob := T.χ_frob
  χ_coarse _ hk := by simpa using T.dvd_χ_sub_one (n := 1) hk
  bound := max 1 T.bound
  one_le_bound := le_max_left ..
  pure {p _} hφ i := ⟨_, (T.value_pow_spec hφ i).1, (T.value_pow_spec hφ i).2.trans <| by
    rw [pow_mul]
    gcongr
    · exact le_max_right ..
    · exact Real.le_sqrt_of_sq_le (by rw [pow_right_comm, Real.sq_sqrt p.cast_nonneg])⟩
  pure_inv hφ := ⟨_, T.algebraMap_dualValue hφ, (T.norm_dualValue_le hφ).trans (by grw [← le_max_right])⟩

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ}
  {H : Subgroup Gal(Ω/ℚ)} {w : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}

omit [IsAlgClosed Ω] in
theorem AdicBase.IsTraceOf.isLatticeOf {B : AdicBase ℓ} {c : B.E} {W : FrobeniusSetting Gal(Ω/ℚ)} {T : Boxes.Trace W B.toBase}
    (h : B.IsTraceOf bad H w τ c T) {σ : PadicAlgCl ℓ →+* ℂ} {ι} (emb : B.embedding ι = σ.comp B.j) :
    T.toMember.IsLatticeOf bad H w τ σ ι (σ (B.j c)) where
  ne_zero := by simpa using h.ne_zero
  w_eq := h.w_eq
  rank_eq := h.rank_eq
  emb_trace := h.emb_value_pow emb
  coarse_le := h.level_one_le
  trace_conj _ hk g := congrArg (Function.invFun _) (h.conj hk g)
  exists_level n := ⟨T.level (n + 1), inferInstance, h.isOpen_level _, h.inertia_le_level _, fun m le =>
    have le := T.level_anti (le.trans n.le_succ)
    ⟨(le_inf (T.level_anti n.succ_pos) fun _ hk => (le hk).1.1).trans (T.rep.kernel_eq_inf_congruence m).ge,
      fun _ hk => T.dvd_χ_sub_one (le hk)⟩⟩
  exists_weil := ⟨T.degree, h.degree_eq, fun p => ⟨T.poly p, fun φ hφ =>
    ⟨isWeil_of_map_eq h.isArithmetic.induce.toIsPureTrace h.degree_eq (h.good hφ) (h.map_poly (h.good hφ)),
      LinearMap.congr_fun (T.aeval_poly hφ) T.vec, by
        rw [emb, rootsAt_comp (h.map_poly (h.good hφ)), ← map_multiset_sum,
          h.isArithmetic.induce.isTrace.sum_eigenvalues trivial]⟩⟩⟩

theorem IsArithmetic.exists_member (h : IsArithmetic bad H w τ) (ne : τ ≠ 0) (σ : PadicAlgCl ℓ →+* ℂ) {c : ℝ} (hc : c < 1)
    (W : FrobeniusSetting Gal(Ω/ℚ)) (good : ∀ {p φ}, W.IsFrob p φ → IsGoodFrobenius bad p φ) :
    ∃ (B : Base) (ι : InfinitePlace B.E) (T : Member B W) (κ : ℂ),
      c * B.unit < 2 * Real.log ‖B.radix ι‖ ∧ T.IsLatticeOf bad H w τ σ ι κ := by
  obtain ⟨B, ι, _, T, hT, emb, -, large⟩ := h.exists_isTraceOf ne σ ⊥ hc W good
  exact ⟨B.toBase, ι, T.toMember, _, large, hT.isLatticeOf emb⟩

end FontaineMazurTheory.Character
