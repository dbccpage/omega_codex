import Gln.GaussianModel.QuaternionForms.ModularCurves.Kummer.Characters

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries MulAction CongruenceSubgroup Finset
open scoped MatrixGroups

open Polynomial in
theorem Fn.exists_equation (w : Fn) : ∃ Q : Fn[X], Q.Monic ∧ Q.eval w = 0 ∧ ∀ γ : SL(2, ℤ), γ • Q = Q := by
  refine ⟨∏ g ∈ w.translates, (X - Polynomial.C g), monic_prod_X_sub_C (fun g : Fn => g) w.translates, ?_, fun γ => ?_⟩
  · rw [eval_prod]; exact prod_eq_zero (Fn.mem_translates.2 ⟨1, rfl⟩) (by simp)
  · simp only [smul_prod', smul_sub, smul_X, smul_C]; exact w.prod_translates (fun g => X - Polynomial.C g) γ

theorem Fn.exists_pole_bound (w : Fn) : ∃ n : ℕ, ∀ (σ : ℂ →+* ℂ) (w' : Fn), ex w' = mapCoeff σ (ex w) → ∀ γ, Lead (exAt γ w') (-n) 0 := by
  obtain ⟨Q, m, r, i⟩ := w.exists_equation
  obtain ⟨n, hn⟩ := ((range Q.natDegree).eventually_all.2 fun i _ =>
    (tendsto_natCast_atTop_atTop (R := ℚ)).eventually_gt_atTop (-(ex (Q.coeff i)).order)).exists
  refine ⟨n, fun σ w' e γ => ?_⟩
  have this (k : ℕ) : ∃ c : Fn, ∀ γ, exAt γ c = mapCoeff σ (ex (Q.coeff k)) := by
    obtain ⟨R, e⟩ := Fn.exists_polynomial (f := Q.coeff k) fun γ => by rw [← Polynomial.coeff_smul, i]
    refine ⟨(R.map σ).aeval jFn, fun γ => ?_⟩
    rw [e, exAt_aeval, ex_aeval, exAt_j, Polynomial.eval₂_map, Polynomial.hom_eval₂, ← jSer, map_j]
    congr 1; exact RingHom.ext fun _ => (mapCoeff_C σ).symm
  choose c hc using this
  rw [Polynomial.eval_eq_sum_range, sum_range_succ, m.coeff_natDegree, one_mul] at r
  have : ∑ k ∈ range Q.natDegree, c k * w' ^ k + w' ^ Q.natDegree = 0 := (exAt_eq_zero (γ := 1)).1 <| by
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero, hc, exAt_one w', e] using congrArg (mapCoeff σ <| ex ·) r
  replace this := congrArg (exAt γ) this
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, hc] at this
  generalize exAt γ w' = F at this
  obtain l | l := lt_or_ge (-n : ℚ) F.order
  · exact (lead_order F).mono l
  replace this := congrArg (·.coeff (Q.natDegree • F.order)) this
  rw [coeff_add, ((lead_order F).pow _).eq, coeff_sum, sum_eq_zero fun k m => ?_, zero_add] at this
  · rw [leadingCoeff_eq_zero.1 (eq_zero_of_pow_eq_zero this)]; exact ⟨by simp, rfl⟩
  have : (k : ℚ) + 1 ≤ Q.natDegree := mod_cast mem_range.1 m
  exact (Lead.mul (α := (ex (Q.coeff k)).order) ⟨fun β l => by simp [coeff_eq_zero_of_lt_order l], rfl⟩ ((lead_order F).pow k)).lt _
    (by simp only [nsmul_eq_mul]; nlinarith [hn k m, n.cast_nonneg (α := ℚ)])

theorem Fn.order_le {w : Fn} (ne : w ≠ 0) {n : ℕ} (h : ∀ γ, Lead (exAt γ w) (-n) 0) : (ex w).order ≤ (stabilizer SL(2, ℤ) w).index * n := by
  classical
  obtain ⟨Q, e⟩ := Fn.exists_polynomial (f := ∏ g ∈ w.translates, g) fun γ => by rw [smul_prod']; exact w.prod_translates id γ
  have l (s : Finset Fn) : Lead (ex (∏ g ∈ s, g)) (∑ g ∈ s, (ex g).order) (∏ g ∈ s, (ex g).leadingCoeff) := by
    induction s using Finset.induction with
    | empty => simpa using lead_single (0 : ℚ) (1 : ℂ)
    | insert g s m ih => simpa [m] using (lead_order (ex g)).mul ih
  have nz (g) (m : g ∈ w.translates) : ex g ≠ 0 ∧ 0 ≤ (ex g).order + n := by
    obtain ⟨γ, rfl⟩ := Fn.mem_translates.1 m
    have := mt (exAt_eq_zero (γ := γ)).1 ne
    exact ⟨this, neg_le_iff_add_nonneg.1 ((h γ).le (mt coeff_order_eq_zero.1 this))⟩
  specialize l w.translates
  rw [e, ex_aeval] at l
  have p := prod_ne_zero_iff.2 fun g m => leadingCoeff_ne_zero.2 (nz g m).1
  have := single_le_sum (fun g m => (nz g m).2) (Fn.mem_translates.2 ⟨1, one_smul _ _⟩)
  rw [sum_add_distrib, (l.unique (lead_eval Q) p fun z => l.ne_zero p (by simp [Polynomial.leadingCoeff_eq_zero.1 z])).1, sum_const, nsmul_eq_mul] at this
  rw [index_stabilizer, Set.ncard_eq_toFinset_card _ w.finite_orbit, ← Fn.translates]
  linarith [n.cast_nonneg (α := ℚ), Q.natDegree.cast_nonneg (α := ℚ)]

variable {N : ℕ} [NeZero N] {χ : Gamma0 N → ℂ} {w : Fn}

instance Gamma0_fg : Group.FG (Gamma0 N) :=
  have : Group.FG SL(2, ℤ) := Group.fg_iff.2 ⟨_, SpecialLinearGroup.SL2Z_generators, Set.toFinite _⟩
  inferInstance

theorem Has.finite_conj (h : Has χ w) : {χ' | ∃ σ, Conj σ χ χ'}.Finite := by
  obtain ⟨m, nm, e⟩ := h.exists_order
  obtain ⟨s, g, f⟩ := Group.fg_iff.1 (Gamma0_fg (N := N))
  have := f.to_subtype
  have fin := Set.Finite.pi' fun _ : s => (Polynomial.nthRootsFinset m (1 : ℂ)).finite_toSet
  refine fin.of_injOn (f := fun χ (γ : s) => χ γ) ?_ ?_
  · exact fun χ' ⟨σ, k⟩ γ => (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero nm) _).2 (congrFun ((k.pow m).eq_one e) γ)
  · rintro _ ⟨_, _, _, _, a, _⟩ _ ⟨_, _, _, _, b, _⟩ e
    exact congrArg DFunLike.coe (MonoidHom.eq_of_eqOn_dense (f := a.hom) (g := b.hom) g fun γ m => congrFun e ⟨γ, m⟩)

theorem Has.exists_finite (h : Has χ w) : ∃ f, Has χ f ∧ (Set.range fun σ : ℂ ≃+* ℂ => mapCoeff (σ : ℂ →+* ℂ) (ex f)).Finite := by
  obtain ⟨m, nm, e⟩ := h.exists_order
  obtain ⟨n, hn⟩ := w.exists_pole_bound
  let V := Submodule.span ℂ {w' : Fn | ∃ σ : ℂ →+* ℂ, ex w' = mapCoeff σ (ex w)}
  have pole {f} (m : f ∈ V) (γ) : Lead (exAt γ f) (-n : ℚ) 0 := by
    induction m using Submodule.span_induction with
    | mem f m => exact hn _ f m.choose_spec γ
    | zero => exact ⟨by simp, by simp⟩
    | add _ _ _ _ a b => simpa using a.add b
    | smul c _ _ a => simpa [exAt_smul] using (lead_C c).mul a
  have stable {f} (m : f ∈ V) (σ : ℂ →+* ℂ) : ∃ g ∈ V, ex g = mapCoeff σ (ex f) := by
    induction m using Submodule.span_induction with
    | mem f m =>
      obtain ⟨τ, a⟩ := m
      obtain ⟨_, g, -, b⟩ := h.exists_conj (σ.comp τ)
      exact ⟨g, Submodule.subset_span ⟨_, b⟩, by rw [a, b]; rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b => obtain ⟨f, m, a⟩ := a; obtain ⟨g, n, b⟩ := b; exact ⟨_, add_mem m n, by simp [a, b]⟩
    | smul c _ _ a => obtain ⟨f, m, a⟩ := a; exact ⟨_, V.smul_mem (σ c) m, by rw [ex_smul, ex_smul, map_mul, mapCoeff_C, a]⟩
  let S (χ : Gamma0 N → ℂ) (α : ℚ) (f : Fn) := f ∈ V ∧ Has χ f ∧ Lead (ex f) α 1
  have move {σ χ χ' α f} (c : Conj σ χ χ') (s : S χ α f) : ∃ g, S χ' α g ∧ ex g = mapCoeff σ (ex f) := by
    obtain ⟨g, a, b⟩ := c.exists_has s.2.1
    obtain ⟨g', m, e⟩ := stable s.1 σ
    exact ⟨g, ⟨ex_injective (e.trans b.symm) ▸ m, a, fun β l => by simp [b, s.2.2.lt β l], by simp [b, s.2.2.eq]⟩, b⟩
  have monic {χ f} (m : f ∈ V) (k : Has χ f) : ∃ g, S χ (ex f).order g :=
    have n : (ex f).leadingCoeff ≠ 0 := by simpa using k.ne
    ⟨_, V.smul_mem _ m, k.smul (inv_ne_zero n), by simpa [ex_smul, k.ne] using (lead_C (ex f).leadingCoeff⁻¹).mul (lead_order (ex f))⟩
  let H := Gamma0 N ⊓ stabilizer SL(2, ℤ) w
  have le {f} (k : Has χ f) : H ≤ stabilizer SL(2, ℤ) f := fun γ m => inv_mem_iff.1 <| by
    rw [mem_stabilizer_iff, k.eq ⟨γ, m.1⟩, (h.eq_iff (γ := ⟨γ, m.1⟩) (c := 1)).1 (by rw [one_smul]; exact (inv_mem m).2), one_smul]
  obtain ⟨p, pp, -, hp⟩ := H.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero ModularGroup.T
  obtain ⟨α, ⟨f, hf⟩, top⟩ := Set.exists_max_image {α | ∃ f, S χ α f} id (((Set.finite_Icc ⌈(-n * p : ℚ)⌉ ⌊(H.index * n * p : ℚ)⌋).image
    fun i : ℤ => (i / p : ℚ)).subset fun α ⟨f, m, k, l⟩ => by
      have nz := l.eq.trans_ne one_ne_zero
      obtain ⟨i, e⟩ := mem_grid.1 (ex_mem_grid.2 (le k hp)) α nz
      have a := (exAt_one f ▸ pole m 1).le nz
      have b := (l.le (mt coeff_order_eq_zero.1 (l.ne_zero one_ne_zero))).trans (Fn.order_le k.ne (pole m))
      exact ⟨i, ⟨Int.ceil_le.2 (by rw [← e]; gcongr), Int.le_floor.2 (by grw [← e, b, Subgroup.index_antitone (le k)])⟩, by simp [← e, pp.ne']⟩)
    ⟨_, monic (Submodule.subset_span ⟨.id _, rfl⟩) h⟩
  refine ⟨f, hf.2.1, ((h.finite_conj.subset (t := {χ' | ∃ σ : ℂ ≃+* ℂ, Conj σ χ χ'}) fun _ ⟨_, c⟩ => ⟨_, c⟩).biUnion
    (t := fun χ' => ex '' {g | S χ' α g}) fun χ' ⟨σ, x, y, a, b, c⟩ => .image _ (Set.Subsingleton.finite fun g s g' s' => ?_)).subset
    (Set.range_subset_iff.2 fun σ => ?_)⟩
  · by_contra ne
    obtain ⟨_, t⟩ := monic (χ := χ') (sub_mem s.1 s'.1) ⟨sub_ne_zero.2 ne, fun γ => by rw [smul_sub, smul_sub, s.2.1.eq, s'.2.1.eq]⟩
    obtain ⟨_, t, -⟩ := move (σ := σ.symm) ⟨y, x, b, a, by ext; simp [c]⟩ t
    have l := s.2.2.sub s'.2.2
    rw [← map_sub, sub_self] at l
    exact sub_ne_zero.2 ne (ex_eq_zero.1 (coeff_order_eq_zero.1 ((top _ ⟨_, t⟩).lt_or_eq.elim (l.lt _) fun e => (congrArg _ e).trans l.eq)))
  · obtain ⟨χ', w', a, b⟩ := h.exists_conj σ
    exact Set.mem_biUnion ⟨σ, _, _, h, a, b⟩ (move ⟨_, _, h, a, b⟩ hf)

end QuaternionForms.Modular
