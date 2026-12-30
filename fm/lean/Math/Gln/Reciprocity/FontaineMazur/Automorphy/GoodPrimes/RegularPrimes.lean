import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Rational

open MeasureTheory Filter Topology FontaineMazurTheory.Monodromy

namespace FontaineMazurTheory.Automorphy.Completion

open Character

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ}

private theorem exists_exact_cover {Q : Type} [Group Q] [Finite Q] {q : Gal(Ω/ℚ) →* Q} {w list} (h : IsList bad q w list)
    (σ : PadicAlgCl ℓ →+* ℂ) (ne : list.Nonempty) : ∃ (H : Type) (_ : Group H) (_ : SheetGroup H) (law : Cover.FrobeniusLaw H)
    (π : H →* Q) (f : _), law.bad = bad ∧ IsCover σ bad q w list law π f := by
  obtain ⟨_, _, _, _, _, _, _, π, _, R⟩ := h.exists_readsList σ
  obtain ⟨e, he⟩ : ∃ e : _ ⧸ h.level.toSubgroup ≃* Q, ∀ γ : Gal(Ω/ℚ), e γ = q γ :=
    ⟨QuotientGroup.quotientKerEquivOfSurjective q h.onto, fun _ => rfl⟩
  obtain ⟨H, _, _, r, π', f', cont, onto, isOpen, hπ, hf⟩ :=
    exists_sheetGroup (R.isOpen h.level h.inertia_le) h.finite R.continuous fun _ => R.finite
  obtain ⟨law, curve, eq, map⟩ := R.exists_hasCurve h cont onto
  have rank (τ hτ) := (hf τ hτ).2.2.trans (R.rank_le τ hτ)
  have iff (k γ) : e.toMonoidHom.comp π' (r k) = q γ ↔ π h.level k = γ := by simp [← he, hπ]
  refine ⟨H, _, _, law, e.toMonoidHom.comp π', f', eq, h.onto.forall.2 fun γ => ?_,
    Subgroup.isOpen_mono (fun k hk => by simpa using hk) isOpen, curve, fun τ hτ => (hf τ hτ).1,
    fun τ hτ => Module.rank_lt_aleph0_iff.1 ((rank τ hτ).trans_lt Cardinal.natCast_lt_aleph0),
    fun τ hτ => Module.finrank_le_of_rank_le (rank τ hτ),
    fun τ hτ => onto.forall.2 fun κ γ image => onto.forall.2 fun k => ?_, fun p => ?_⟩
  · obtain ⟨k, hk⟩ := R.onto h.level h.inertia_le γ
    exact ⟨r k, (iff k γ).2 hk⟩
  · rw [← map_inv, ← map_mul, ← map_mul, (hf τ hτ).2.1, (hf _ (h.conj_mem τ hτ γ)).2.1, R.conj h hτ ((iff κ γ).1 image)]
  by_cases good : law.Good p
  swap; · simp [law.measure_eq_zero good]
  rw [map p (eq ▸ good.2)]
  refine ae_map_of_continuous cont ((R.ae_frobenius h ne good.1 (eq ▸ good.2)).mono fun k ⟨φ, hφ, image, value⟩ =>
    ⟨φ, hφ, (iff k φ).2 image, fun τ hτ i => ?_⟩)
  rw [← map_pow, (hf τ hτ).2.1, value τ hτ]

private theorem exists_exact_realisation {Q : Type} [Group Q] [Finite Q] {q : Gal(Ω/ℚ) →* Q} (σ : PadicAlgCl ℓ →+* ℂ) (ell : ℓ ∈ bad)
    (onto : Function.Surjective q) (isOpen : IsOpen (q.ker : Set Gal(Ω/ℚ))) (inertia : inertiaOutside Ω bad ≤ q.ker)
    {s : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)} (finite : s.Finite) (ne : s.Nonempty)
    (member : ∀ τ ∈ s, ∃ H w, q.ker ≤ H ∧ IsArithmetic bad H w τ ∧ IsIrreducibleTrace H τ) :
    ∃ (K : Type) (_ : Group K) (_ : SheetGroup K) (R : Realisation K bad q), R.law.bad = bad ∧
      ∀ τ ∈ s, ∀ H w, IsArithmetic bad H w τ → ∃ f, R.Realises σ w τ f ∧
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
  obtain ⟨K, _, _, law, π, f, same, h⟩ := exists_exact_cover hl σ ⟨_, _, ne.some_mem, 1, rfl⟩
  refine ⟨K, ‹_›, ‹_›, ⟨π, law, _, onto, h.onto, h.isOpen, h.hasCurve, ?_, ?_, ?_, h.frobenius⟩, same, fun τ hτ H w ar => ?_⟩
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

variable {w : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}

theorem exists_exact_character (h : IsArithmetic bad ⊤ w τ) (irr : IsIrreducibleTrace ⊤ τ) (σ : PadicAlgCl ℓ →+* ℂ) :
    ∃ (K : Type) (_ : Group K) (_ : SheetGroup K) (law : Cover.FrobeniusLaw K) (χ : K → ℂ), law.bad = bad ∧ HasCurve law ∧ IsCharacter χ ∧
      ∀ p, ∀ᵐ k ∂law.measure p, ∃ φ, IsGoodFrobenius bad p φ ∧ ∀ i : ℕ, χ (k ^ i) = σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * w) := by
  obtain ⟨Q, _, _, q, onto, isOpen, inertia, small⟩ : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (q : Gal(Ω/ℚ) →* Q), Function.Surjective q ∧
      IsOpen (q.ker : Set Gal(Ω/ℚ)) ∧ inertiaOutside Ω bad ≤ q.ker ∧ ∀ g ∈ q.ker, IsNeat (eigenvalues τ g) := by
    obtain ⟨U, hU, isOpen, one⟩ := eventually_nhds_iff.1 h.eventually_isNeat_eigenvalues
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
    have isOpen := Subgroup.isOpen_mono (le_sup_left (a := N.toSubgroup) (b := inertiaOutside Ω bad)) N.isOpen
    refine ⟨_, _, Subgroup.quotient_finite_of_isOpen _ isOpen, _, QuotientGroup.mk'_surjective (N.toSubgroup ⊔ inertiaOutside Ω bad), ?_⟩
    rw [QuotientGroup.ker_mk']
    refine ⟨isOpen, le_sup_right, fun g hg => ?_⟩
    obtain ⟨g, mem, s, hs, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
    have same (i : ℕ) : τ ((g * s) ^ i) = τ (g ^ i) := by
      rw [← h.unramified ((g ^ i)⁻¹ * (g * s) ^ i) (QuotientGroup.eq.1 (by simp only [QuotientGroup.mk_pow,
        QuotientGroup.mk_mul_of_mem g hs])) (g ^ i), mul_inv_cancel_left]
    simpa only [eigenvalues, same] using hU g (hN mem)
  have ar {S : Subgroup Q} {τ'} (sum : IsSummand (S.comap q) τ' (res (S.comap q) τ)) : IsArithmetic bad (S.comap q) w τ' :=
    (h.restrict le_top (Subgroup.isOpen_mono (Subgroup.ker_le_comap ..) isOpen) (inertia.trans (Subgroup.ker_le_comap ..))).of_isSummand sum
  have := finiteIndex_comap_finite q
  have self : IsSummand (.comap q ⊤) τ (res (.comap q ⊤) τ) := by simpa [res] using h.isTrace.isSummand
  obtain ⟨K, _, _, R, same, hR⟩ := exists_exact_realisation σ h.ell_mem onto isOpen inertia
    (s := {τ' | ∃ S : Subgroup Q, IsSummand (S.comap q) τ' (res (S.comap q) τ) ∧ IsIrreducibleTrace (S.comap q) τ'})
    ((Set.finite_iUnion fun S : Subgroup Q => finite_summands (H := S.comap q) (res (S.comap q) τ)).subset
      fun _ ⟨S, sum, _⟩ => Set.mem_iUnion.2 ⟨S, sum⟩) ⟨τ, ⊤, self, irr⟩
    fun _ ⟨S, sum, irr⟩ => ⟨_, _, Subgroup.ker_le_comap .., ar sum, irr⟩
  have block (S : Subgroup Q) (_ : S ≤ ⊤) (τ' sum irr) :=
    (hR τ' ⟨S, sum, irr⟩ _ _ (ar sum)).imp fun f hf => And.intro hf.1 (hf.1.isBlock (ar sum) irr hf.2.1 hf.2.2)
  obtain ⟨f, hf, tr⟩ := Realisation.exists_isTrace (show IsTrace (.comap q ⊤) τ from h.isTrace) small block le_rfl self
  exact ⟨K, _, _, R.law, f, same, R.hasCurve, ⟨hf.1, tr⟩, fun p => (R.ae_over p).mono fun k ⟨φ, ov⟩ => ⟨φ, R.good ov, hf.2 ov⟩⟩

def IsExact (σ : PadicAlgCl ℓ →+* ℂ) (bad : Finset ℕ) (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (α : ℕ → Multiset ℂ) : Prop :=
  ∀ {p φ}, IsGoodFrobenius bad p φ → ∀ i : ℕ, σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * w) = sums α p i

theorem IsExact.isRegular {σ : PadicAlgCl ℓ →+* ℂ} {α} (eq : IsExact σ bad w τ α) (h : IsArithmetic bad ⊤ w τ) (irr : IsIrreducibleTrace ⊤ τ)
    {p : ℕ} (hp : p.Prime) (good : p ∉ bad) : IsRegular (sums α) p := by
  obtain ⟨K, _, _, law, χ, rfl, curve, char, ae⟩ := exists_exact_character h irr σ
  obtain ⟨X⟩ := nonempty_explicitFormula curve
  replace ae (p) : ∀ᵐ k ∂law.measure p, ∀ j, χ (k ^ j) = sums α p j := (ae p).mono fun k ⟨φ, hφ, e⟩ j => (e j).trans (eq hφ j)
  have shows : Shows law χ (sums α) := ⟨char, .of_forall ae⟩
  have : IsProbabilityMeasure (law.measure p) := ⟨by simp [law.measure_univ, hp, good]⟩
  have key {χ b} (shows : Shows law χ b) (j) (e : ∀ᵐ k ∂law.measure p, χ (k ^ (j + 1)) = b p (j + 1)) : terms b (point p j) = b p (j + 1) :=
    (point_of_ae (shows.terms_eq X) hp j).trans ((X.good ⟨hp, good⟩ (X.smooth shows.1) j).trans (integral_eq_const e))
  exact fun j => ⟨key shows j ((ae p).mono fun k e => e _), key (shows.mul shows.star) j ((ae p).mono fun k e => by simp [e])⟩

end FontaineMazurTheory.Automorphy.Completion
