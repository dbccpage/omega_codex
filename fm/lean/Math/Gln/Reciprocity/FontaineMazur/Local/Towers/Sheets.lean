import Gln.Reciprocity.FontaineMazur.Local.Towers.LimitsAndExtensions
import Gln.Reciprocity.FontaineMazur.Character.Cover.Existence

open MeasureTheory Filter CatZeroCone FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Monodromy

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  {Q : Type} [Group Q] [Finite Q] {bad : Finset ℕ} {q : Gal(Ω/ℚ) →* Q} {w : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ}
  {list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)} {Λ : DepthSpace}

theorem IsList.exists_reaches_isSteadyCoverFamily (h : IsList bad q w list) (σ : PadicAlgCl ℓ →+* ℂ) {G : Ground Λ} [Registers G]
    [G.SplitPlaces] {V : Places Λ} (curves : G.HasGaloisCurves Ω V) :
    ∃ (Λ' : DepthSpace) (φ : DepthHom Λ Λ') (G' : Ground Λ') (_ : Registers G') (K : Type) (_ : Group K) (_ : CompactGroup K)
      (F : Frobenius (V.map φ).primes K) (proj : _) (Cov : Set (K → ℝ → RealFiltration G'.Sub)), Local.Reaches G G' φ ∧
      G'.HasBaseCurve (V.map φ).primes ∧ F.IsExactCover G' (nearOne σ bad w list) ∧ IsSteadyCoverFamily bad Cov F proj ∧
      (∀ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → Function.Surjective (proj U) ∧
        ∀ U', U ≤ U' → ∀ k (γ : Gal(Ω/ℚ)), proj U k = γ → proj U' k = γ) ∧
      (∀ p, p.Prime → p ∉ bad →
        F.Separates G' p {k | ∃ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup ∧ proj U k ≠ 1}) ∧
      ∀ τ ∈ list, ∃ (W : FrobeniusSetting Gal(Ω/ℚ)) (B : Base) (ι : _) (T : Member B W) (H : _) (κ : ℂ),
        W.IsFrob = IsGoodFrobenius bad ∧ T.rank * B.unit < (T.rank + 1) * (2 * Real.log ‖B.radix ι‖) ∧
        T.IsLatticeOf bad H (w τ) τ σ ι κ ∧ T.HasSheets bad (V.map φ) ι Cov := by
  obtain ⟨C, fibres⟩ := curves.exists_hasGaloisFibres
  have members (τ : list) : ∃ (B : Base) (ι : _) (T : Member B (galoisSystem Ω bad C)) (H : _) (κ : ℂ),
      T.rank * B.unit < (T.rank + 1) * (2 * Real.log ‖B.radix ι‖) ∧ T.IsLatticeOf bad H (w τ) τ σ ι κ := by
    obtain ⟨H, -, arithmetic, -, n, pos, ρ, -, eq⟩ := h.member τ τ.2
    obtain ⟨B, ι, T, κ, lt, lattice⟩ := arithmetic.exists_member (fun zero => by simpa [zero, pos.ne', eq_comm] using eq 1) σ
      ((div_lt_one (by positivity)).2 (lt_add_one (Module.finrank (PadicAlgCl ℓ) (translates τ.1) : ℝ))) (galoisSystem Ω bad C) id
    rw [← lattice.rank_eq, div_mul_eq_mul_div, div_lt_iff₀' (by positivity)] at lt
    exact ⟨B, ι, T, H, κ, lt, lattice⟩
  choose B ι T H κ big lattice using members
  choose n le far fine using fun τ => (lattice τ).exists_isFineSeq h τ.2 fibres
  choose _ tame using fun τ t => (lattice τ).exists_isTameCentre_mark G V t
  have := h.isThick σ
  have := h.finite.to_subtype
  have : Countable {U : Subgroup Gal(Ω/ℚ) // IsLevel bad U} :=
    (Subtype.impEmbedding _ (fun U : Subgroup Gal(Ω/ℚ) => U.Normal ∧ IsOpen (U : Set Gal(Ω/ℚ)))
      fun _ (l : IsLevel bad _) => ⟨l.normal, l.isOpen⟩).countable
  obtain ⟨Λ', G', φ, x', follows, base, K, _, _, F, cover, galois, sheets⟩ := Monodromy.exists_cover (𝓠 := nearOne σ bad w list) curves.base
    (fun U : {U // IsLevel bad U} => (V.galoisIn Ω (fieldOf U.1)).toPlaces) (fun _ => hasMarks_of_univ (curves.marks _) _)
    (fun U => eventually_galoisLaw_eq_zero σ w list U.2) (Subtype.val (p := IsFamily (G := G))) Subtype.prop
    (fun (s : list × ℕ) k => ⟨_, (lattice s.1).isLevel_kernel (n s.1 s.2 k)⟩)
    (fun s k γ => ⟨(T s.1).movedMark G V (ι s.1) s.2 (n s.1 s.2 k) γ, ((tame _ _ _ (le _ _ k)).relabel _).isFamily⟩)
    fun s => fine s.1 s.2
  obtain ⟨R, _, l, s, L, _, infinite, lim⟩ := follows.exists_passage
  obtain ⟨proj, sheeted, onto, separates⟩ := exists_isSteadyCoverFamily_of_isOver (Ω := Ω) (bad := bad) (V := V.map φ) (F := F) base cover
    fun U level => by rw [Places.galoisIn, V.toPlaces_field_map]; exact galois ⟨U, level⟩
  refine ⟨Λ', φ, G', R, K, _, _, F, proj, _, .of_follows follows, base, cover, sheeted, onto, separates, Subtype.forall'.2 fun τ =>
    ⟨_, B τ, ι τ, T τ, H τ, κ τ, rfl, big τ, lattice τ, fun δ pos => ?_⟩⟩
  refine ((T τ).frequently_readsAtStages (ι τ) pos).mono fun t reads => ?_
  obtain ⟨k, reads, γ, y, hy, near⟩ := (((far τ t).eventually reads).and (sheets (τ, t) (1 / 5) (by norm_num))).exists
  choose m hm using fun u => L.exists_pointLim (lim ⟨_, (tame τ t _ (le τ t k)).isFamily⟩ u)
  choose f hf using fun u => L.exists_pointLim (lim ⟨_, (lattice τ).isFamily_form G V t⟩ u)
  refine ⟨_, le τ t k, fun u => m u ∔ G'.points.neg _, f,
    ((lattice τ).reads fibres (le τ t k) reads).carry infinite (fun u => (hm u).coneAdd (.block _)) hf, ?_⟩
  refine exists_cover_near (V := V.map φ) (F := F) cover.toGenerates hy (markAct (T τ).toAdicRep t _ (liftFrob Ω 0 γ))⁻¹
    fun u => le_trans (le_of_eq ?_) (near u)
  congr 2
  exact L.eq ((hm u).relabel _) (lim _ u) fun _ => rfl

theorem IsList.exists_reaches_readsList (h : IsList bad q w list) (σ : PadicAlgCl ℓ →+* ℂ) {G₀ : Ground Λ} [Registers G₀]
    [G₀.SplitPlaces] {V : Places Λ} (curves : G₀.HasGaloisCurves Ω V) :
    ∃ (Λ' : DepthSpace) (ψ : DepthHom Λ Λ') (G : Ground Λ') (K : Type) (_ : Group K) (_ : CompactGroup K)
      (F : Frobenius (V.map ψ).primes K) (π : _) (f : _), Local.Reaches G₀ G ψ ∧ ReadsList σ bad w list G F π f ∧
      ∀ p, p.Prime → p ∉ bad → ∀ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → ∀ ε > 0,
        Usually bad F (pure p) ε fun _ k (φ : Gal(Ω/ℚ)) => π U k = φ := by
  obtain ⟨_, ψ, G, _, K, _, _, F, proj, Cov, reach, base, cover, S, maps, galois, members⟩ := h.exists_reaches_isSteadyCoverFamily σ curves
  have (τ) (mem : τ ∈ list) : ∃ f : K → ℂ, Continuous f ∧
      Module.rank ℂ (translates f) ≤ Module.finrank (PadicAlgCl ℓ) (translates τ) ∧ f 1 = σ (τ 1) ∧
      (∀ ε > 0, ∀ η > 0, Usually bad F atTop η fun p k φ => ‖f k - σ (τ φ) / (√p : ℝ) ^ w τ‖ ≤ ε) ∧
      ∀ p, p.Prime → p ∉ bad → F.Separates G p
        {k | (∀ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → proj U k = 1) ∧ f k⁻¹ ≠ f 1} ∧
        (F.Separates G p {1}ᶜ → ∀ (i : ℕ) (U : OpenNormalSubgroup _), inertiaOutside Ω bad ≤ U.toSubgroup → ∀ᵐ k ∂F.law p,
          ∃ φ, IsGoodFrobenius bad p φ ∧ proj U k = φ ∧ f (k ^ i) = σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * w τ)) := by
    obtain ⟨W, B, ι, T, H, κ, frob, big, L, sheets⟩ := members τ mem
    have R (j) := (sheets.nonempty_sheetsAndForm S (fun t => (L.exists_level t).imp fun _ ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, (d t le_rfl).1⟩)
      (precision_pos j) (pow_le_one₀ (by norm_num) (by norm_num))).some
    obtain ⟨f, cont, rank, one, reads, large⟩ := TraceFunctionExistence.exists_function R S frob big base cover.isCover
    have value {p φ} (hφ : IsGoodFrobenius bad p φ) (i) :
        κ⁻¹ * T.normalised ι p i φ = σ (τ (φ ^ i)) / (√p : ℝ) ^ (i * w τ) := by
      rw [Member.normalised, L.emb_trace (p := p) (frob ▸ hφ), L.w_eq, mul_div_assoc, inv_mul_cancel_left₀ L.ne_zero]
    refine ⟨fun k => κ⁻¹ * f k, by fun_prop, ?_, ?_, fun ε pos η hη => ?_, fun p hp good => ⟨?_, fun sep i U hU => ?_⟩⟩
    · refine (Submodule.rank_mono (Submodule.span_le.2 ?_)).trans (L.rank_eq ▸ rank)
      rintro _ ⟨g, rfl⟩
      exact (translates f).smul_mem κ⁻¹ (translate_mem f g)
    · obtain ⟨p, hp, good⟩ := (frequently_good bad).exists
      simpa [Member.normalised, one] using value ⟨hp, good, Primes.isFrobenius_frob Ω hp⟩ 0
    · have κ0 := norm_pos_iff.2 L.ne_zero
      refine (large _ (mul_pos κ0 pos) η hη).mono le_rfl fun p k φ hφ le => ?_
      have := value hφ 1
      rw [pow_one, one_mul] at this
      rwa [← this, ← mul_sub, norm_mul, norm_inv, inv_mul_le_iff₀ κ0]
    · exact (TraceFunctionExistence.separates R S reads hp good).mono fun k hk => ⟨hk.1, fun e => hk.2 (by simp only [e, one])⟩
    · exact (TraceFunctionExistence.ae_eq R S frob reads hp good sep i U hU).mono fun k ⟨φ, hφ, a, e⟩ =>
        ⟨φ, hφ, a, by rw [← value hφ, ← e]⟩
  choose! f cont rank one large fixed using this
  have := h.finite.fintype
  suffices R : ReadsList σ bad w list G F proj f from
    ⟨_, ψ, G, K, _, _, F, proj, f, reach, R, fun p hp good => (S.fixed hp good (R.separates_all h hp good)).above⟩
  refine ⟨base, cover, fun U hU => (maps U hU).1, S.isOpen, fun U U' hU => (maps U hU).2 U',
    cont, rank, one, fun U hU ε pos => ?_, galois, fun p hp good => ?_, fun p hp good sep τ mem => (fixed τ mem p hp good).2 sep⟩
  · have share : 0 < ε / (Fintype.card list + 1) := by positivity
    have := ((S.large.above U hU _ share).and (Usually.all .univ fun (τ : list) _ => large τ τ.2 ε pos _ share)).mono (ε' := ε)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; apply le_of_eq; field_simp; ring) fun _ _ _ _ => id
    filter_upwards [this.law_le, eventually_notMem bad] with p le good
    by_cases hp : p.Prime
    · simpa only [Finset.mem_univ, forall_const, Subtype.forall] using le hp good
    · simp [F.law_eq_zero hp, pos.le]
  · exact (Monodromy.Frobenius.Separates.iUnion hp fun τ : list => (fixed τ τ.2 p hp good).1).mono
      fun k ⟨a, τ, mem, ne⟩ => Set.mem_iUnion.2 ⟨⟨τ, mem⟩, a, ne⟩

theorem ReadsList.exists_quotient_isCover {P : PrimeDepths Λ} {G : Ground Λ} {K : Type} [Group K] [CompactGroup K]
    {V : Frobenius P K} {σ π f} (R : ReadsList σ bad w list G V π f) (h : IsList bad q w list) (ne : list.Nonempty) :
    ∃ (H : Type) (_ : Group H) (_ : SheetGroup H) (law : Cover.FrobeniusLaw H) (π' : H →* Q) (f' : _ → H → ℂ) (r : K →* H),
      Continuous r ∧ (∀ k (γ : Gal(Ω/ℚ)), π' (r k) = q γ ↔ π h.level k = γ) ∧ (∀ τ ∈ list, ∀ k, f' τ (r k) = f τ k) ∧
      IsCover σ bad q w list law π' f' := by
  obtain ⟨e, he⟩ : ∃ e : _ ⧸ h.level.toSubgroup ≃* Q, ∀ γ : Gal(Ω/ℚ), e γ = q γ :=
    ⟨QuotientGroup.quotientKerEquivOfSurjective q h.onto, fun _ => rfl⟩
  obtain ⟨H, _, _, r, π', f', cont, onto, isOpen, hπ, hf⟩ :=
    exists_sheetGroup (R.isOpen h.level h.inertia_le) h.finite R.continuous fun _ => R.finite
  obtain ⟨law, curve, eq, map⟩ := R.exists_hasCurve h cont onto
  have rank (τ hτ) := (hf τ hτ).2.2.trans (R.rank_le τ hτ)
  have iff (k γ) : e.toMonoidHom.comp π' (r k) = q γ ↔ π h.level k = γ := by simp [← he, hπ]
  refine ⟨H, _, _, law, e.toMonoidHom.comp π', f', r, cont, iff, fun τ hτ => (hf τ hτ).2.1, h.onto.forall.2 fun γ => ?_,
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

end FontaineMazurTheory.Character
