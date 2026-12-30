import Gln.Reciprocity.FontaineMazur.Character.Means.Constituents

open FontaineMazurTheory.Character

namespace FontaineMazurTheory.SatoTate

variable {k k' G I : Type} [Field k] [Field k'] [Group G] {τ τ' θ : G → k}

structure IsConstituent (τ θ : G → k) : Prop where
  irreducible : IsIrreducibleTrace ⊤ θ
  isSummand : ∃ a b : ℕ, IsSummand ⊤ θ fun g => τ g ^ a * τ g⁻¹ ^ b

theorem isTrace_trace {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* GL n k) : IsTrace ⊤ fun g => (ρ g).val.trace :=
  Linear.isTrace (((Units.coeHom _).comp ρ).comp (⊤ : Subgroup G).subtype) (by simp) fun _ => rfl

theorem isTrace_tensor (h : IsTrace ⊤ τ) (a b : ℕ) : IsTrace ⊤ fun g => τ g ^ a * τ g⁻¹ ^ b :=
  let traces : Submonoid (G → k) := ⟨⟨{τ | IsTrace ⊤ τ}, IsTrace.mul⟩, isTrace_monoidHom 1⟩
  traces.mul_mem (traces.pow_mem h a) (traces.pow_mem h.dual b)

theorem isIrreducibleTrace_twist (h : IsIrreducibleTrace ⊤ θ) (χ : G →* k) : IsIrreducibleTrace ⊤ (⇑χ * θ) := by
  obtain ⟨n, pos, ρ, span, eq⟩ := h.exists_rep
  refine ⟨by simp, n, pos, ⟨⟨fun g => χ g • ρ g, by simp⟩, fun a b => by simp [smul_smul, mul_comm]⟩, ?_,
    fun g => by simp [eq]⟩
  rw [eq_top_iff, ← span, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact (Submodule.smul_mem_iff _ ((Group.isUnit g.1).map χ).ne_zero).1 (Submodule.subset_span ⟨g, rfl⟩)

theorem isIrreducibleTrace_ringHom_comp (h : IsIrreducibleTrace ⊤ θ) (ι : k →+* k') : IsIrreducibleTrace ⊤ (ι ∘ θ) := by
  obtain ⟨n, pos, ρ, span, eq⟩ := h.exists_rep
  refine ⟨by simp, n, pos, ι.mapMatrix.toMonoidHom.comp ρ, ?_, fun g => by simp [eq, Matrix.trace]⟩
  have mem (M : Matrix (Fin n) (Fin n) k) :
      ι.mapMatrix M ∈ Submodule.span k' (Set.range (ι.mapMatrix.toMonoidHom.comp ρ)) := by
    have hM : M ∈ Submodule.span k (Set.range ρ) := span ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem _ hx => obtain ⟨g, rfl⟩ := hx; exact Submodule.subset_span ⟨g, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [show ι.mapMatrix (c • x) = ι c • ι.mapMatrix x by ext; simp]
      exact Submodule.smul_mem _ _ hx
  rw [eq_top_iff, ← (Matrix.stdBasis k' (Fin n) (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  simpa [Matrix.stdBasis_eq_single] using mem (Matrix.single i j 1)

variable [CharZero k] [IsAlgClosed k] [CharZero k'] [IsAlgClosed k']

theorem exists_eq_of_isSummand [Fintype I] {χ : I → G → k} (hχ : ∀ i, IsIrreducibleTrace ⊤ (χ i))
    (irr : IsIrreducibleTrace ⊤ θ) (h : IsSummand ⊤ θ (∑ i, χ i)) : ∃ i, θ = χ i := by
  classical
  obtain ⟨l, ne, ker⟩ := Submodule.exists_le_ker_of_notMem (linearIndepOn_irreducible.notMem_span (i := θ) irr)
  have value {θ' : G → k} (h' : IsIrreducibleTrace ⊤ θ') : l θ' = if θ = θ' then l θ else 0 := by
    split_ifs with eq
    exacts [congrArg l eq.symm, ker (Submodule.subset_span ⟨θ', ⟨h', Ne.symm eq⟩, rfl⟩)]
  obtain ⟨n, χ', hχ', eq⟩ := h.right.exists_eq_sum
  by_contra! other
  replace eq := congrArg l eq
  simp only [map_sub, map_sum, value (hχ _), value (hχ' _).1, other, if_false, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul] at eq
  exact mul_ne_zero (Nat.cast_add_one_ne_zero (Finset.card {i | θ = χ' i})) ne (by rw [id]; linear_combination -eq)

theorem not_isSummand_zero (irr : IsIrreducibleTrace ⊤ θ) : ¬IsSummand ⊤ θ 0 := fun h =>
  (exists_eq_of_isSummand (χ := Empty.elim) (·.elim) irr (by simpa using h)).elim (·.elim)

theorem isSummand_or_isSummand (irr : IsIrreducibleTrace ⊤ θ) (h : IsTrace ⊤ τ) (h' : IsTrace ⊤ τ')
    (sum : IsSummand ⊤ θ (τ + τ')) : IsSummand ⊤ θ τ ∨ IsSummand ⊤ θ τ' := by
  obtain ⟨n, χ, hχ, eq⟩ := h.exists_eq_sum
  obtain ⟨n', χ', hχ', eq'⟩ := h'.exists_eq_sum
  obtain ⟨i | i, rfl⟩ := exists_eq_of_isSummand (χ := Sum.elim χ χ') (Sum.forall.2 ⟨(hχ · |>.1), (hχ' · |>.1)⟩) irr
    (by simpa [← eq, ← eq'] using sum)
  exacts [.inl (hχ i).2, .inr (hχ' i).2]

theorem eigenvalues_comp (h : IsTrace ⊤ τ) (ι : k →+* k') (g : G) : eigenvalues (ι ∘ τ) g = (eigenvalues τ g).map ι :=
  eigenvalues_eq fun i => by simp [h.apply_pow (Subgroup.mem_top g), map_multiset_sum]

theorem IsConstituent.exists_eq_comp {ι : k →+* k'} {θ' : G → k'} (h : IsConstituent (ι ∘ τ) θ') (tr : IsTrace ⊤ τ) :
    ∃ θ, IsConstituent τ θ ∧ θ' = ι ∘ θ := by
  obtain ⟨a, b, sum⟩ := h.isSummand
  obtain ⟨n, χ, hχ, eq⟩ := (isTrace_tensor tr a b).exists_eq_sum
  have : (fun g => (ι ∘ τ) g ^ a * (ι ∘ τ) g⁻¹ ^ b) = ∑ i, ι ∘ χ i :=
    funext fun g => by simpa using congrArg ι (congrFun eq g)
  obtain ⟨i, hi⟩ := exists_eq_of_isSummand (fun i => isIrreducibleTrace_ringHom_comp (hχ i).1 ι) h.irreducible (this ▸ sum)
  exact ⟨χ i, ⟨(hχ i).1, a, b, (hχ i).2⟩, hi⟩

end FontaineMazurTheory.SatoTate
