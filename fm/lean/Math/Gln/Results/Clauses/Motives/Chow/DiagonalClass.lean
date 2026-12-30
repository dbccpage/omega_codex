import Gln.Results.Clauses.Motives.CorrespondenceRing.CompositionSteps
import Gln.Results.Clauses.Motives.ChowCohomology.ProjectiveBundleRelation

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Formula

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type} [Field κ] {T T' X : Scheme.{0}}

theorem pull_diag (hc : St_cup ℓ) {d : ℕ} {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) (g : T' ⟶ T) (a b : T ⟶ X) :
    pull g _ (D.diag a b) = D.diag (g ≫ a) (g ≫ b) := by
  simp only [Dual.diag, map_sum, map_smul, hc.pull_cup, pull_pull]

theorem secant_ne {n : ℕ} {f g : T ⟶ Space κ n} {k : T ⟶ Space κ (sq n)} (hk : IsSecant f g k) {L : Type} [Field L] (s : Sp L ⟶ T) :
    s ≫ f ≠ s ≫ g := by
  intro e
  obtain ⟨a, ha⟩ := exists_coords_field (s ≫ f)
  have h := hk.2.2 L s a a ha (e ▸ ha)
  rw [show wedge a a = 0 from funext fun l => sub_self _] at h
  exact not_coords_zero h

theorem secant_eq {n : ℕ} {f g : T ⟶ Space κ n} {k : T ⟶ Space κ (sq n)} {f' g' : T' ⟶ Space κ n} {k' : T' ⟶ Space κ (sq n)}
    (hk : IsSecant f g k) (hk' : IsSecant f' g' k') {L : Type} [Field L] (s : Sp L ⟶ T) (s' : Sp L ⟶ T') (hf : s ≫ f = s' ≫ f') (hg : s ≫ g = s' ≫ g') :
    s ≫ k = s' ≫ k' := by
  obtain ⟨a, ha⟩ := exists_coords_field (s ≫ f)
  obtain ⟨b, hb⟩ := exists_coords_field (s ≫ g)
  refine (hk.2.2 L s a b ha hb).ext (hk'.2.2 L s' a b (hf ▸ ha) (hg ▸ hb)) ?_
  rw [Category.assoc, Category.assoc, hk.1, hk'.1, reassoc_of% hf]

end Formula

open Formula in
theorem st_formula' (cup : Cup) (maps : St_maps) (graph : St_graph) (secant : St_secant) (strata : St_strata) (key : St_key) : St_formula' := by
  intro κ _ _ d d' n X e _ smooth S b prime split
  obtain ⟨A, hA⟩ := strata κ S _ d _ _ split
  refine ⟨A, fun ℓ _ hℓ h t D => ?_⟩
  have variety : IsVariety d (e ≫ Space.π κ n) := ⟨smooth, n, e, inferInstance, rfl⟩
  have := variety.isProper
  have := prime.1
  have : IsProper (b ≫ e ≫ Space.π κ n) := by
    obtain ⟨m, i, _, hi⟩ := prime.2.1
    have := Space.isProper κ m
    rw [← hi]
    infer_instance
  have : IsProper b := IsProper.of_comp b (e ≫ Space.π κ n)
  obtain ⟨Y, p₁, p₂, square⟩ : ∃ (Y : Scheme.{0}) (p₁ : Y ⟶ X) (p₂ : Y ⟶ S), IsPullback p₁ p₂ (e ≫ Space.π κ n) (b ≫ e ≫ Space.π κ n) :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  have : IsProper p₁ := MorphismProperty.of_isPullback (P := @IsProper) square.flip inferInstance
  have w := square.w
  obtain ⟨γ, γ₁, γ₂⟩ := square.exists_lift b (𝟙 S) (Category.id_comp _).symm
  obtain ⟨U, σ, sec, hU⟩ := ((maps κ).2.2.1 Y n (p₂ ≫ b ≫ e) (p₁ ≫ e) (by simpa only [Category.assoc] using w)).1
  have range : Set.range U.ι = (Set.range γ)ᶜ := by
    rw [Scheme.Opens.range_ι]
    ext y
    constructor
    · rintro hy ⟨z, rfl⟩
      obtain ⟨L, _, s, hs⟩ := exists_point z
      refine (hU L (s ≫ γ)).1 (by rw [range_comp, hs, Set.image_singleton]; exact Set.singleton_subset_iff.2 hy) ?_
      simp only [Category.assoc, reassoc_of% γ₁, reassoc_of% γ₂]
    · intro hy
      obtain ⟨L, _, s, hs⟩ := exists_point y
      refine Set.singleton_subset_iff.1 (hs ▸ (hU L s).2 fun eq => hy ?_)
      have eq' : (s ≫ p₂) ≫ γ = s := square.hom_ext
        (by rw [← cancel_mono e]; simpa only [Category.assoc, reassoc_of% γ₁] using eq) (by simp only [Category.assoc, γ₂, Category.comp_id])
      rw [← eq', range_comp] at hs
      exact Set.image_subset_range _ _ (hs.ge rfl)
  obtain ⟨B, c, s, _, _, dense, open_, hσ, lift⟩ := (graph κ).1 Y (p₁ ≫ e ≫ Space.π κ n) U _ σ inferInstance
    (by rw [sec.1, w]; simp only [Category.assoc])
  obtain ⟨β, hβ⟩ : ∃ β, β = c ≫ pullback.fst _ _ := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = c ≫ pullback.snd _ _ := ⟨_, rfl⟩
  have sβ : s ≫ β = U.ι := by rw [hβ, open_.w, Category.id_comp]
  have sk : s ≫ k₀ = σ := hk₀ ▸ hσ
  have base : k₀ ≫ Space.π κ _ = β ≫ p₂ ≫ b ≫ e ≫ Space.π κ n := by
    rw [hβ, hk₀, ← w, Category.assoc, Category.assoc, pullback.condition]
  have K : ∀ (M : H ℓ Y (2 * d)) (R : H ℓ B (2 * d)), pull (pullback.fst β γ) _ R = 0 → pull s _ R = pull U.ι _ M →
      ∃ a : ℚ_[ℓ], pull β _ (M - a • D.diag p₁ (p₂ ≫ b)) = R ∧ pull γ _ (M - a • D.diag p₁ (p₂ ≫ b)) = 0 := by
    subst hβ
    exact key κ ℓ hℓ d X S Y B U _ variety b p₁ p₂ square γ γ₁ γ₂ U.ι range _ c s open_ t D
  obtain ⟨r, top, bottom⟩ := K
    (prod d fun i => pull (p₂ ≫ b ≫ e) 2 (h.h n) + pull (p₁ ≫ e) 2 (h.h n) - pull p₂ 2 (h.cl (A i)))
    (prod d fun i => pull k₀ 2 (h.h _) - pull (β ≫ p₂) 2 (h.cl (A i)))
    (by
      rw [(cup ℓ).pull_prod]
      simp only [map_sub, pull_pull]
      refine hA ℓ h _ _ _ (by simp only [Category.assoc, base]) fun L _ u => ?_
      have := (secant κ n X e).2 B U s (β ≫ p₁) (β ≫ p₂ ≫ b) k₀ dense (by simp only [Category.assoc, w])
        (by simpa only [Category.assoc, reassoc_of% sβ, sk] using sec) L (u ≫ pullback.fst β γ)
        (by simp only [Category.assoc, pullback.condition_assoc, γ₁, reassoc_of% γ₂])
      simpa only [Category.assoc] using this)
    (by
      rw [(cup ℓ).pull_prod, (cup ℓ).pull_prod]
      simp only [map_sub, map_add, pull_pull, reassoc_of% sβ, sk, secant_class maps h sec])
  refine ⟨r, fun T _ π a ha => ?_⟩
  obtain ⟨g, g₁, g₂⟩ := square.exists_lift a π ha
  intro M
  have back : pull g _ ((prod d fun i => pull (p₂ ≫ b ≫ e) 2 (h.h n) + pull (p₁ ≫ e) 2 (h.h n) - pull p₂ 2 (h.cl (A i))) - r • D.diag p₁ (p₂ ≫ b)) =
      M - r • D.diag a (π ≫ b) := by
    rw [map_sub, map_smul, pull_diag (cup ℓ), (cup ℓ).pull_prod]
    simp only [M, map_sub, map_add, pull_pull, g₁, g₂, reassoc_of% g₁, reassoc_of% g₂]
  refine ⟨fun eq => ?_, fun k O hk ne sec' => ?_⟩
  · have : g = π ≫ γ := square.hom_ext (by rw [g₁, Category.assoc, γ₁, eq]) (by rw [g₂, Category.assoc, γ₂, Category.comp_id])
    rw [this, ← pull_pull π γ, bottom, map_zero] at back
    exact (sub_eq_zero.1 back.symm).symm
  · obtain ⟨g', hg'⟩ := lift T (pullback.lift g k (by rw [hk, reassoc_of% g₁])) O ne fun L _ x => by
      have mem : Set.range (x ≫ O.ι ≫ g) ⊆ Set.range U.ι := by
        rw [Scheme.Opens.range_ι]
        exact (hU L _).2 (by simpa only [Category.assoc, reassoc_of% g₁, reassoc_of% g₂] using secant_ne sec' x)
      have hu := IsOpenImmersion.lift_fac U.ι _ mem
      refine ⟨IsOpenImmersion.lift U.ι _ mem, pullback.hom_ext ?_ ?_⟩
      · simp only [Category.assoc, ← hβ, sβ, hu, pullback.lift_fst]
      · simp only [Category.assoc, hσ, pullback.lift_snd]
        exact secant_eq sec sec' _ _ (by simp only [reassoc_of% hu, reassoc_of% g₂]) (by simp only [reassoc_of% hu, reassoc_of% g₁])
    have e₁ : g' ≫ β = g := by rw [hβ, reassoc_of% hg', pullback.lift_fst]
    have e₂ : g' ≫ k₀ = k := by rw [hk₀, reassoc_of% hg', pullback.lift_snd]
    rw [← e₁, ← pull_pull g' β, top, (cup ℓ).pull_prod] at back
    simp only [map_sub, pull_pull, e₂, reassoc_of% e₁, g₂] at back
    rw [back, sub_sub_cancel]

theorem st_formula (cup : Cup) (maps : St_maps) (graph : St_graph) (secant : St_secant) (strata : St_strata) (key : St_key) : St_formula :=
  fun κ _ _ d => st_formula' cup maps graph secant strata key κ d d

end MainClauses.ArithmeticGeometry.Chow
