import Gln.Reciprocity.FontaineMazur.Character.TraceIsCharacter

open MeasureTheory Filter Topology

namespace FontaineMazurTheory.Automorphy.Completion

open Character

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ}

theorem weight_unique {H H' : Subgroup Gal(Ω/ℚ)} {w w' : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (h : IsPureTrace bad H w τ)
    (h' : IsPureTrace bad H' w' τ) (ne : τ 1 ≠ 0) : w = w' := by
  obtain ⟨p, hp, good⟩ := Nat.infinite_setOf_prime.exists_notMem_finset bad
  obtain ⟨φ, hφ⟩ := Primes.exists_isFrobenius Ω hp
  have := h.finiteIndex; have := h'.finiteIndex
  obtain ⟨i, pos, -, mem⟩ := (H ⊓ H').exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero φ
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero (s := eigenvalues τ (φ ^ i)) fun e => ne (by simpa [e] using h.isTrace.apply_pow mem.1 0)
  obtain ⟨σ⟩ := nonempty_complexEmbedding (ℓ := ℓ)
  exact Nat.eq_of_mul_eq_mul_left pos (Nat.pow_right_injective hp.two_le (Nat.cast_injective
    (((h.pure ⟨hp, good, hφ⟩ i mem.1 α hα).2 σ).symm.trans ((h'.pure ⟨hp, good, hφ⟩ i mem.2 α hα).2 σ))))

private theorem exists_realisation' {Q : Type} [Group Q] [Finite Q] {q : Gal(Ω/ℚ) →* Q} (σ : PadicAlgCl ℓ →+* ℂ) (ell : ℓ ∈ bad)
    (onto : Function.Surjective q) (isOpen : IsOpen (q.ker : Set Gal(Ω/ℚ))) (inertia : inertiaOutside Ω bad ≤ q.ker)
    {s : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)} (finite : s.Finite)
    (member : ∀ τ ∈ s, ∃ H w, q.ker ≤ H ∧ IsArithmetic bad H w τ ∧ IsIrreducibleTrace H τ) :
    ∃ (K : Type) (_ : Group K) (_ : SheetGroup K) (R : Realisation K bad q), ∀ τ ∈ s, ∀ H w, IsArithmetic bad H w τ → ∃ f, R.Realises σ w τ f ∧
      FiniteDimensional ℂ (translates f) ∧ Module.finrank ℂ (translates f) ≤ Module.finrank (PadicAlgCl ℓ) (translates τ) := by
  let list := {τ' | ∃ τ ∈ s, ∃ γ, τ' = fun g => τ (γ⁻¹ * g * γ)}
  have all : ∀ τ ∈ list, ∃ w H, q.ker ≤ H ∧ IsArithmetic bad H w τ ∧ IsIrreducibleTrace H τ := by
    rintro _ ⟨τ, hτ, γ, rfl⟩
    obtain ⟨H, w, le, ar, irr⟩ := member τ hτ
    refine ⟨w, _, ?_, ar.conjugate γ, by simpa only [inv_inv] using irr.conjugate γ⁻¹⟩
    exact fun g hg => Subgroup.mem_comap.2 (le (by simp [MonoidHom.mem_ker.1 hg]))
  choose! W hW using all
  have weight {τ H w} (hτ : τ ∈ list) (ar : IsArithmetic bad H w τ) : W τ = w :=
    let ⟨_, _, ar', irr⟩ := hW τ hτ
    weight_unique ar'.1 ar.1 irr.one_ne_zero
  have closed : ∀ τ ∈ list, ∀ γ, (fun g => τ (γ⁻¹ * g * γ)) ∈ list := by
    rintro _ ⟨τ, hτ, γ, rfl⟩ γ'
    exact ⟨τ, hτ, γ' * γ, by simp [mul_assoc]⟩
  have hl : IsList bad q W list := by
    refine ⟨ell, onto, isOpen, inertia, ?_, hW, closed, fun τ hτ γ => weight (closed τ hτ γ) ((hW τ hτ).choose_spec.2.1.conjugate γ)⟩
    choose x hx using onto
    refine (finite.image2 (fun τ c g => τ ((x c)⁻¹ * g * x c)) Set.finite_univ).subset ?_
    rintro _ ⟨τ, hτ, γ, rfl⟩
    obtain ⟨H, w, le, ar, -⟩ := member τ hτ
    refine ⟨τ, hτ, q γ, trivial, funext fun g => ?_⟩
    rw [← ar.isTrace.conj (γ⁻¹ * x (q γ)) (le (by simp [hx])) (γ⁻¹ * g * γ)]
    simp [mul_assoc]
  obtain ⟨K, _, _, law, π, f, h⟩ := hl.exists_isCover σ
  refine ⟨K, ‹_›, ‹_›, ⟨π, law, _, onto, h.onto, h.isOpen, h.hasCurve, ?_, ?_, ?_, h.frobenius⟩, fun τ hτ H w ar => ?_⟩
  · exact fun ov => ov.1
  · exact fun ov => ov.2.1
  · rintro p k φ κ γ ⟨good, map, eq⟩ e
    refine ⟨⟨good.1, good.2, by simpa using good.3.conj γ⁻¹⟩, by simp [map, e], fun τ hτ i => ?_⟩
    have h₁ := conj_pow (i := i) (a := κ⁻¹) (b := k)
    have h₂ := conj_pow (i := i) (a := γ⁻¹) (b := φ)
    rw [inv_inv] at h₁ h₂
    rw [h₁, h₂, ← h.conj τ hτ κ γ e, eq _ (hl.conj_mem τ hτ γ), hl.weight_conj τ hτ]
  · have mem : τ ∈ list := ⟨τ, hτ, 1, by simp⟩
    obtain rfl := weight mem ar
    exact ⟨f τ, ⟨h.continuous τ mem, fun ov => ov.2.2 τ mem⟩, h.finite τ mem, h.finrank_le τ mem⟩

theorem exists_characters {ι : Type} [Finite ι] {H : ι → Subgroup Gal(Ω/ℚ)} {w : ι → ℕ} {τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ}
    (h : ∀ i, ∃ bad, IsArithmetic bad (H i) (w i) (τ i)) (σ : PadicAlgCl ℓ →+* ℂ) :
    ∃ (Q K : Type) (_ : Group Q) (_ : Finite Q) (_ : Group K) (_ : SheetGroup K) (q : Gal(Ω/ℚ) →* Q) (bad : Finset ℕ)
      (R : Realisation K bad q), ∀ i, q.ker ≤ H i ∧ IsArithmetic bad (H i) (w i) (τ i) ∧
        ∀ S : Subgroup Q, S.comap q = H i → ∃ f, R.Realises σ (w i) (τ i) f ∧
        IsTrace (S.comap R.π) f ∧ (IsIrreducibleTrace (H i) (τ i) → ∃ r, IsBlock volume (S.comap R.π) r f) := by
  choose bad h using h
  obtain ⟨Q, _, _, q, onto, isOpen, small⟩ : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : Gal(Ω/ℚ) →* Q),
      Function.Surjective q ∧ IsOpen (q.ker : Set Gal(Ω/ℚ)) ∧ ∀ g ∈ q.ker, ∀ i, IsNeat (eigenvalues (τ i) g) ∧ g ∈ H i := by
    obtain ⟨U, hU, isOpen, one⟩ := eventually_nhds_iff.1
      (eventually_all.2 fun i => (h i).eventually_isNeat_eigenvalues.and ((h i).isOpen.eventually_mem (H i).one_mem))
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
    refine ⟨_, _, inferInstance, _, QuotientGroup.mk'_surjective N.toSubgroup, ?_⟩
    rw [QuotientGroup.ker_mk']
    exact ⟨N.isOpen, fun g hg => hU g (hN hg)⟩
  obtain ⟨bad', inertia, ell, sub⟩ := ((eventually_inertiaOutside_le isOpen).and
    ((eventually_ge_atTop {ℓ}).and (eventually_all.2 fun i => eventually_ge_atTop (bad i)))).exists
  have ar {i S τ'} (le : Subgroup.comap q S ≤ H i) (sum : IsSummand (S.comap q) τ' (res (S.comap q) (τ i))) :
      IsArithmetic bad' (S.comap q) (w i) τ' :=
    (((h i).mono (sub i)).restrict le (Subgroup.isOpen_mono (Subgroup.ker_le_comap ..) isOpen)
      (inertia.trans (Subgroup.ker_le_comap ..))).of_isSummand sum
  have := finiteIndex_comap_finite q
  obtain ⟨K, _, _, R, hR⟩ := exists_realisation' σ (ell (by simp)) onto isOpen inertia
    (s := {τ' | ∃ i, ∃ S : Subgroup Q, S.comap q ≤ H i ∧ IsSummand (S.comap q) τ' (res (S.comap q) (τ i)) ∧ IsIrreducibleTrace (S.comap q) τ'})
    ((Set.finite_iUnion fun x : ι × Subgroup Q => finite_summands (H := x.2.comap q) (res (x.2.comap q) (τ x.1))).subset
      fun _ ⟨i, S, _, sum, _⟩ => Set.mem_iUnion.2 ⟨(i, S), sum⟩)
    fun _ ⟨_, S, le, sum, irr⟩ => ⟨_, _, Subgroup.ker_le_comap .., ar le sum, irr⟩
  refine ⟨Q, K, _, ‹_›, _, _, q, bad', R, fun i => ⟨fun g hg => (small g hg i).2, (h i).mono (sub i), fun S₀ e => ?_⟩⟩
  have block (S) (le : S ≤ S₀) (τ' sum irr) :=
    have le := (Subgroup.comap_mono le).trans e.le
    (hR τ' ⟨i, S, le, sum, irr⟩ _ _ (ar le sum)).imp fun f hf => And.intro hf.1 (hf.1.isBlock (ar le sum) irr hf.2.1 hf.2.2)
  have trace := (h i).isTrace
  rw [← e] at trace ⊢
  have self : IsSummand (S₀.comap q) (τ i) (res (S₀.comap q) (τ i)) := by
    convert trace.isSummand
    exact funext fun g => Set.indicator_apply_eq_self.2 (trace.zero g)
  obtain ⟨f, hf, tr⟩ := Realisation.exists_isTrace trace (fun g hg => (small g hg i).1) block le_rfl self
  refine ⟨f, hf, tr, fun irr => ?_⟩
  obtain ⟨f', hf', bl⟩ := block _ le_rfl _ self irr
  rwa [hf.unique hf' fun _ => rfl]

end FontaineMazurTheory.Automorphy.Completion
