import Gln.Reciprocity.FontaineMazur.Character.Realisation
import Gln.Reciprocity.FontaineMazur.Character.Means
import Gln.Reciprocity.FontaineMazur.Character.Constituents
import Gln.Reciprocity.FontaineMazur.Character.Compact.Main
import Gln.Reciprocity.FontaineMazur.Character.Trace.Clifford

open MeasureTheory Filter Topology

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {Q K : Type} [Group Q]
  [Finite Q] [Group K] [SheetGroup K] {bad : Finset ℕ} {q : Gal(Ω/ℚ) →* Q} {R : Realisation K bad q}
  {σ : PadicAlgCl ℓ →+* ℂ} {w : ℕ} {τ τ₀ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {f : K → ℂ} {S S₀ : Subgroup Q}

theorem finiteIndex_comap_finite {G : Type} [Group G] (q : G →* Q) (S : Subgroup Q) : (S.comap q).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Subgroup.ker_le_comap q S)

namespace Realisation

theorem Realises.isBlock (h : R.Realises σ w τ f) (ar : IsArithmetic bad (S.comap q) w τ)
    (irr : IsIrreducibleTrace (S.comap q) τ) (finite : FiniteDimensional ℂ (translates f))
    (le : Module.finrank ℂ (translates f) ≤ Module.finrank (PadicAlgCl ℓ) (translates τ)) :
    ∃ r, IsBlock volume (S.comap R.π) r f := by
  have := finiteIndex_comap_finite q S
  have cont := h.continuous
  obtain ⟨r, one, -, rank⟩ := ar.isTrace.exists_rank
  refine ⟨r, R.isOpen S, Nat.pos_of_ne_zero fun e => irr.one_ne_zero (by simp [one, e]), cont, fun k hk => ?_,
    fun κ hκ => ?_, by simp [h.one, one], finite, R.index_eq S ▸ le.trans rank, ?_⟩
  · rw [← (h.restrict S).unique h fun g => Set.indicator_apply_eq_self.2 (ar.isTrace.zero g), res_of_notMem hk]
  · obtain ⟨γ, e⟩ := R.onto' (R.π κ)
    exact congrFun ((h.conj e.symm).unique h (ar.isTrace.conj γ (by simpa [e] using hκ)))
  obtain ⟨n, x, hx⟩ := Character.exists_isTransversal (le_top (a := S.comap q))
  obtain ⟨κ, e, -⟩ := R.exists_isTransversal (S := ⊤) hx
  obtain ⟨a, mean, ha⟩ := ar.hasMean_norm_sq irr σ
  have key := integral_eq_of_hasMean R.law (F := fun k => ∑ i, (‖f ((κ i)⁻¹ * k * κ i)‖ ^ 2 : ℂ)) (by fun_prop)
    (fun p => (R.ae_over p).mono fun k ⟨φ, ov⟩ => by
      rw [ha p φ (R.good ov), hx.ind_eq fun γ hγ g => by rw [ar.isTrace.conj γ hγ], Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(h.conj (e i)).apply ov, norm_div, norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_pow,
        div_pow, pow_right_comm, Real.sq_sqrt p.cast_nonneg]
      push_cast; rfl) mean
  rw [integral_finsetSum _ fun i _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)] at key
  simp only [integral_conjugate (μ := volume) fun k => (‖f k‖ ^ 2 : ℂ)] at key
  apply Complex.ofReal_injective
  rw [R.index_eq, ← hx.card, Complex.ofReal_mul, ← integral_complex_ofReal]
  simpa using key

omit [IsGalois ℚ Ω] [IsAlgClosed Ω] [Finite Q] in
theorem Realises.isTrace_of_neat {r : ℕ} (h : R.Realises σ w τ f) (block : IsBlock volume (S.comap R.π) r f)
    (tr : IsTrace (S.comap q) τ) (neat : ∀ g ∈ S.comap q, IsNeat (eigenvalues τ g)) : IsTrace (S.comap R.π) f := by
  refine block.isTrace_of_neat ((R.dense.open_subset_closure_inter (R.isOpen S)).trans (closure_mono ?_))
  rintro k ⟨hk, p, φ, ov⟩
  have hφ : φ ∈ S.comap q := by simpa [R.map_eq ov] using hk
  have ne : ((√p : ℝ) : ℂ) ≠ 0 := by simpa using (R.good ov).prime.ne_zero
  refine ⟨hk, (eigenvalues τ φ).map fun α => σ α / (√p : ℝ) ^ w, ?_, fun i => ?_⟩
  · simp only [IsNeat, Multiset.forall_mem_map_iff]
    intro α hα β hβ m pos e
    rw [div_pow, div_pow, div_left_inj' (pow_ne_zero _ (pow_ne_zero _ ne)), ← map_pow, ← map_pow] at e
    rw [neat φ hφ α hα β hβ m pos (σ.injective e)]
  · simp [h.eq ov, tr.apply_pow hφ, map_multiset_sum, div_pow, Multiset.sum_map_div, pow_mul']

omit [IsGalois ℚ Ω] [IsAlgClosed Ω] in
theorem exists_isTrace (tr : IsTrace (S₀.comap q) τ₀) (neat : ∀ g ∈ q.ker, IsNeat (eigenvalues τ₀ g))
    (block : ∀ S ≤ S₀, ∀ τ, IsSummand (S.comap q) τ (res (S.comap q) τ₀) → IsIrreducibleTrace (S.comap q) τ →
      ∃ f, R.Realises σ w τ f ∧ ∃ r, IsBlock volume (S.comap R.π) r f)
    (le : S ≤ S₀) (sum : IsSummand (S.comap q) τ (res (S.comap q) τ₀)) :
    ∃ f, R.Realises σ w τ f ∧ IsTrace (S.comap R.π) f := by
  induction S using WellFoundedLT.induction generalizing τ with | _ S ih
  suffices ∀ τ, IsSummand (S.comap q) τ (res (S.comap q) τ₀) → IsIrreducibleTrace (S.comap q) τ →
      ∃ f, R.Realises σ w τ f ∧ IsTrace (S.comap R.π) f by
    obtain ⟨n, χ, hχ, e⟩ := sum.left.exists_eq_sum
    choose f hf tr using fun i => this _ ((hχ i).2.trans sum) (hχ i).1
    refine ⟨∑ i, f i, ?_, Finset.sum_induction _ _ (fun _ _ => IsTrace.add) isTrace_zero fun i _ => tr i⟩
    rw [e, Finset.sum_fn, Finset.sum_fn]
    exact .sum hf
  clear! τ
  intro τ sum irr
  obtain ⟨f, hf, r, bl⟩ := block S le τ sum irr
  have below {T} (lt : T < S) : IsSummand (T.comap q) (res (T.comap q) τ) (res (T.comap q) τ₀) := by
    have le := Subgroup.comap_mono (f := q) lt.le
    convert sum.restrict le using 1
    simp only [res, Set.indicator_indicator, Set.inter_eq_left.2 (SetLike.coe_subset_coe.2 le)]
  have proper (T) (lt : T < S) : IsTrace (T.comap R.π) (res (T.comap R.π) f) := by
    obtain ⟨f', hf', tr⟩ := ih T lt (lt.le.trans le) (below lt)
    rwa [(hf.restrict T).unique hf' fun _ => rfl]
  refine ⟨f, hf, ?_⟩
  rcases eq_or_ne S ⊥ with rfl | ne
  · refine hf.isTrace_of_neat bl sum.left fun g hg α hα β hβ => ?_
    have sub := sum.eigenvalues_le hg
    rw [eigenvalues_eq fun i => (res_of_mem (pow_mem hg i)).trans (tr.apply_pow (Subgroup.comap_mono le hg) i)] at sub
    exact neat g hg α (Multiset.mem_of_le sub hα) β (Multiset.mem_of_le sub hβ)
  rcases (Subgroup.commutator_le_self S).eq_or_lt with perfect | lt
  · exact bl.isTrace_of_perfect R.onto R.isOpen_ker ne perfect proper
  rcases irr.restrict_or_induced R.onto' with irr' | ⟨T, lt, τ', sum', n, x, hx, e⟩
  · obtain ⟨f', hf', r', bl'⟩ := block _ (lt.le.trans le) _ (below lt) irr'
    obtain rfl := (hf.restrict _).unique hf' fun _ => rfl
    obtain rfl : r = r' := Nat.cast_injective (R := ℂ) (by rw [← bl.one, ← bl'.one, res_of_mem (one_mem _)])
    exact bl.isTrace_of_restrict (Subgroup.comap_mono lt.le) bl' (proper _ lt)
  · obtain ⟨f', hf', tr'⟩ := ih T lt (lt.le.trans le) (sum'.trans (below lt))
    obtain ⟨κ, eq, hκ⟩ := R.exists_isTransversal hx
    rw [hf.unique (.sum fun i => hf'.conj (eq i)) e]
    exact tr'.sum_conj hκ

end Realisation

theorem IsArithmetic.exists_character {H : Subgroup Gal(Ω/ℚ)} (h : IsArithmetic bad H w τ) (σ : PadicAlgCl ℓ →+* ℂ) :
    ∃ (Q K : Type) (_ : Group Q) (_ : Finite Q) (_ : Group K) (_ : SheetGroup K) (q : Gal(Ω/ℚ) →* Q) (S : Subgroup Q)
      (bad' : Finset ℕ) (R : Realisation K bad' q) (f : K → ℂ), bad ⊆ bad' ∧ H = S.comap q ∧ R.Realises σ w τ f ∧
        IsTrace (S.comap R.π) f ∧ (IsIrreducibleTrace H τ → ∃ r, IsBlock volume (S.comap R.π) r f) := by
  obtain ⟨Q, _, _, q, onto, isOpen, small⟩ : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : Gal(Ω/ℚ) →* Q),
      Function.Surjective q ∧ IsOpen (q.ker : Set Gal(Ω/ℚ)) ∧ ∀ g ∈ q.ker, IsNeat (eigenvalues τ g) ∧ g ∈ H := by
    obtain ⟨U, hU, isOpen, one⟩ := eventually_nhds_iff.1 (h.eventually_isNeat_eigenvalues.and (h.isOpen.eventually_mem H.one_mem))
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
    refine ⟨_, _, inferInstance, _, QuotientGroup.mk'_surjective N.toSubgroup, ?_⟩
    rw [QuotientGroup.ker_mk']
    exact ⟨N.isOpen, fun g hg => hU g (hN hg)⟩
  obtain ⟨S₀, rfl⟩ : ∃ S : Subgroup Q, S.comap q = H := ⟨_, Subgroup.comap_map_eq_self fun g hg => (small g hg).2⟩
  obtain ⟨bad', inertia, sub⟩ := ((eventually_inertiaOutside_le isOpen).and (eventually_ge_atTop bad)).exists
  have ar {S τ'} (le : S ≤ S₀) (sum : IsSummand (S.comap q) τ' (res (S.comap q) τ)) : IsArithmetic bad' (S.comap q) w τ' :=
    ((h.mono sub).restrict (Subgroup.comap_mono le) (Subgroup.isOpen_mono (Subgroup.ker_le_comap ..) isOpen)
      (inertia.trans (Subgroup.ker_le_comap ..))).of_isSummand sum
  have := finiteIndex_comap_finite q
  obtain ⟨K, _, _, R, hR⟩ := exists_realisation σ (sub h.ell_mem) onto isOpen inertia (w := w)
    (s := {τ' | ∃ S ≤ S₀, IsSummand (S.comap q) τ' (res (S.comap q) τ) ∧ IsIrreducibleTrace (S.comap q) τ'})
    ((Set.finite_iUnion fun S : Subgroup Q => finite_summands (H := S.comap q) (res (S.comap q) τ)).subset
      fun _ ⟨S, _, sum, _⟩ => Set.mem_iUnion.2 ⟨S, sum⟩)
    fun _ ⟨S, le, sum, irr⟩ => ⟨_, Subgroup.ker_le_comap .., ar le sum, irr⟩
  have block (S le τ' sum irr) := (hR τ' ⟨S, le, sum, irr⟩).imp fun f hf =>
    And.intro hf.1 (hf.1.isBlock (ar le sum) irr hf.2.1 hf.2.2)
  have self : IsSummand (S₀.comap q) τ (res (S₀.comap q) τ) := by
    convert h.isTrace.isSummand
    exact funext fun g => Set.indicator_apply_eq_self.2 (h.isTrace.zero g)
  obtain ⟨f, hf, tr⟩ := Realisation.exists_isTrace h.isTrace (fun g hg => (small g hg).1) block le_rfl self
  refine ⟨Q, K, _, ‹_›, _, _, q, S₀, bad', R, f, sub, rfl, hf, tr, fun irr => ?_⟩
  obtain ⟨f', hf', bl⟩ := block _ le_rfl _ self irr
  rwa [hf.unique hf' fun _ => rfl]

end FontaineMazurTheory.Character
