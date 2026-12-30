import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.ReadingTheorem
import Gln.Reciprocity.FontaineMazur.Character.Cover.PositiveDensity
import Gln.Reciprocity.FontaineMazur.Character.Lattice.Main
import Gln.Reciprocity.FontaineMazur.FineMarks.Limit.CompactGroup
import Gln.Reciprocity.FontaineMazur.FineMarks.Limit.FineSequence
import Gln.Reciprocity.FontaineMazur.FineMarks.Limit.ReadingAtInfinity
import Gln.Reciprocity.FontaineMazur.FineMarks.Limit.Reading
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Main
import Gln.Reciprocity.FontaineMazur.Boxes.Ground.Main
import Gln.Reciprocity.FontaineMazur.Extension.Scalars
import Gln.Reciprocity.FontaineMazur.Extension.BaseChange.Curve

open Filter CatZeroCone FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Monodromy

namespace FontaineMazurTheory.Character

theorem exists_splitPlaces_hasGaloisCurves (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] :
    ∃ (Λ : DepthSpace) (G : Ground Λ) (_ : Registers G) (V : Places Λ), G.SplitPlaces ∧ G.HasGaloisCurves Ω V := by
  obtain ⟨Λ, G, _, V, h⟩ := exists_hasGaloisCurves Ω
  obtain ⟨Λ', G', φ, e, split, -⟩ := G.exists_extension_splitPlaces
  obtain ⟨R, -⟩ := e.exists_keepsRegisters
  refine ⟨Λ', G', R, V.map φ, split, h.base.extension e, fun σ => ?_, fun U a b => (h.curve U a b).imp fun _ curve => ?_⟩
  · rw [V.toPlaces_field_map]; exact (h.marks σ).extension e
  · rw [Places.galoisIn, V.toPlaces_field_map]; exact curve.extension e

theorem hasMarks_of_univ {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : Cover.FrobeniusLaw K}
    {G : Ground Λ} {V : Cover.Places P law} (h : G.HasMarks V Set.univ) (s : Set ℝ) : G.HasMarks V s := by
  intro r pos
  peel h r pos with N ε _ n a M m
  exact ⟨m.one_le, fun u _ => m.val_le u trivial, fun u _ => m.span u trivial, fun u _ => m.degGE u trivial,
    fun u _ v _ => m.dist_le u trivial v trivial, fun p g le u _ => m.frobenius p g le u trivial,
    fun p g le u _ => m.separated p g le u trivial⟩

theorem eventually_galoisLaw_eq_zero {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ}
    (σ : PadicAlgCl ℓ →+* ℂ) (w list) {U : Subgroup Gal(Ω/ℚ)} (level : IsLevel bad U) :
    ∀ᶠ p in nearOne (Ω := Ω) σ bad w list, (Cover.galoisLaw (fieldOf U)).measure p {1}ᶜ = 0 := by
  filter_upwards [nearPrimes_mem σ bad w list level.normal level.isOpen level.inertia_le one_pos] with p ⟨hp, good, near⟩
  have out := level.notMem_ramified good
  rw [Cover.galoisLaw_measure, Cover.galoisMeasure, if_neg out, MeasureTheory.Measure.finset_sum_apply]
  refine Finset.sum_eq_zero fun g _ => ?_
  obtain le | pos := le_or_gt (Primes.law (fieldOf U) p g) 0
  · simp [Real.toNNReal_of_nonpos le]
  obtain rfl : g = 1 := by simpa using level.ker.ge (near _ ⟨hp, good, isFrobenius_liftFrob out pos⟩).1
  simp

theorem IsList.exists_isSteadyCoverFamily {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    {Q : Type} [Group Q] [Finite Q] {bad : Finset ℕ} {q : Gal(Ω/ℚ) →* Q} {w : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → ℕ}
    {list : Set (Gal(Ω/ℚ) → PadicAlgCl ℓ)} (h : IsList bad q w list) (σ : PadicAlgCl ℓ →+* ℂ) :
    ∃ (Λ : DepthSpace) (V : Places Λ) (G : Ground Λ) (_ : Registers G) (K : Type) (_ : Group K) (_ : CompactGroup K)
      (F : Frobenius V.primes K) (proj : _) (Cov : Set (K → ℝ → RealFiltration G.Sub)),
      G.HasBaseCurve V.primes ∧ F.IsExactCover G (nearOne σ bad w list) ∧ IsSteadyCoverFamily bad Cov F proj ∧
      (∀ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → Function.Surjective (proj U) ∧
        ∀ U', U ≤ U' → ∀ k (γ : Gal(Ω/ℚ)), proj U k = γ → proj U' k = γ) ∧
      (∀ p, p.Prime → p ∉ bad →
        F.Separates G p {k | ∃ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup ∧ proj U k ≠ 1}) ∧
      ∀ τ ∈ list, ∃ (W : FrobeniusSetting Gal(Ω/ℚ)) (B : Base) (ι : _) (T : Member B W) (H : _) (κ : ℂ),
        W.IsFrob = IsGoodFrobenius bad ∧ T.rank * B.unit < (T.rank + 1) * (2 * Real.log ‖B.radix ι‖) ∧
        T.IsLatticeOf bad H (w τ) τ σ ι κ ∧ T.HasSheets bad V ι Cov := by
  obtain ⟨Λ, G, _, V, _, curves⟩ := exists_splitPlaces_hasGaloisCurves Ω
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
  refine ⟨Λ', V.map φ, G', R, K, _, _, F, proj, _, base, cover, sheeted, onto, separates, Subtype.forall'.2 fun τ =>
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

end FontaineMazurTheory.Character
