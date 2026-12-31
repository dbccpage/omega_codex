import Gln.Results.Clauses.Motives.Chow.DiagonalIntersectionLemmas
import Gln.Results.Clauses.Motives.CorrespondenceRing.CompositionSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace DiagonalIntersection

variable {κ : Type} [Field κ] {S X : Scheme.{0}} {d n : ℕ}

def Key (e : X ⟶ Space κ n) (b : S ⟶ X) (A : Fin d → Div (b ≫ e ≫ Space.π κ n)) {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ κ)
    {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) (c : ℚ_[ℓ]) : Prop :=
  ∀ (T : Scheme.{0}) [IsIntegral T] (π : T ⟶ S) (a : T ⟶ X), a ≫ e ≫ Space.π κ n = π ≫ b ≫ e ≫ Space.π κ n →
    (a = π ≫ b → c • D.diag a (π ≫ b) = prod d fun i => pull (π ≫ b ≫ e) 2 (h.h n) + pull (a ≫ e) 2 (h.h n) - pull π 2 (h.cl (A i))) ∧
    ∀ (k : T ⟶ Space κ (sq n)) (O : T.Opens), k ≫ Space.π κ _ = a ≫ e ≫ Space.π κ n → Nonempty O → IsSecant (O.ι ≫ π ≫ b ≫ e) (O.ι ≫ a ≫ e) (O.ι ≫ k) →
      c • D.diag a (π ≫ b) = (prod d fun i => pull (π ≫ b ≫ e) 2 (h.h n) + pull (a ≫ e) 2 (h.h n) - pull π 2 (h.cl (A i))) -
        prod d fun i => pull k 2 (h.h _) - pull π 2 (h.cl (A i))

section

variable {S' S'' : Scheme.{0}}

theorem isIso_le (f : S' ⟶ S) {U V : S.Opens} (h : U ≤ V) [IsIso (f ∣_ V)] : IsIso (f ∣_ U) := by
  have sq : IsPullback (S'.homOfLE (f.preimage_mono h)) (f ∣_ U) (f ∣_ V) (S.homOfLE h) :=
    IsPullback.of_right (h₁₂ := (f ⁻¹ᵁ V).ι) (h₂₂ := V.ι) (v₁₃ := f) (by simpa using (isPullback_morphismRestrict f U).flip) (morphismRestrict_homOfLE f U V h).symm
      (isPullback_morphismRestrict f V).flip
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _) sq ‹_›

theorem birational_comp [IrreducibleSpace S'] {f : S'' ⟶ S'} {g : S' ⟶ S} (hf : IsBirational f) (hg : IsBirational g) : IsBirational (f ≫ g) := by
  obtain ⟨V, ⟨v⟩, hV⟩ := hf
  obtain ⟨U, ⟨u⟩, hU⟩ := hg
  let i := g ∣_ U ≫ U.ι
  have hi (z : (g ⁻¹ᵁ U).toScheme) : i z = g z.1 := by
    rw [show i = (g ⁻¹ᵁ U).ι ≫ g from morphismRestrict_ι g U]
    rfl
  obtain ⟨z, hz, hz'⟩ := nonempty_preirreducible_inter (g ⁻¹ᵁ U).isOpen V.isOpen ⟨_, (inv (g ∣_ U) u).2⟩ ⟨_, v.2⟩
  have le : i ''ᵁ ((g ⁻¹ᵁ U).ι ⁻¹ᵁ V) ≤ U := by
    rintro _ ⟨y, -, rfl⟩
    exact show i y ∈ U from hi y ▸ y.2
  have le' : g ⁻¹ᵁ (i ''ᵁ ((g ⁻¹ᵁ U).ι ⁻¹ᵁ V)) ≤ V := by
    intro y hy
    have mem := le hy
    obtain ⟨y', h', e⟩ := hy
    obtain rfl : y' = ⟨y, mem⟩ := i.isOpenEmbedding.injective (e.trans (hi ⟨y, mem⟩).symm)
    exact h'
  refine ⟨i ''ᵁ ((g ⁻¹ᵁ U).ι ⁻¹ᵁ V), ⟨⟨_, ⟨z, hz⟩, hz', rfl⟩⟩, ?_⟩
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' (isIso_le f le') (isIso_le g le)

end

theorem poly (maps : St_maps) (graph : St_graph) (e : X ⟶ Space κ n) [IsClosedImmersion e] (b : S ⟶ X) (A : Fin d → Div (b ≫ e ≫ Space.π κ n))
    {T : Scheme.{0}} {d' : ℕ} (z : T ⟶ Sp κ) (hz : IsPrime d' z) (π : T ⟶ S) (a : T ⟶ X) (ha : a ≫ e ≫ Space.π κ n = z) (hπ : π ≫ b ≫ e ≫ Space.π κ n = z) :
    ∃ (T' : Scheme.{0}) (ρ : T' ⟶ T) (B B' : Fin d → Div (ρ ≫ z)) (ε : ℚ), IsPrime d' (ρ ≫ z) ∧ IsBirational ρ ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ κ) (t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d t) (c : ℚ_[ℓ]), Key e b A h D c →
        c • D.diag (ρ ≫ a) (ρ ≫ π ≫ b) = prod d (fun i => h.cl (B i)) - (ε : ℚ_[ℓ]) • prod d fun i => h.cl (B' i) := by
  have := hz.1
  have hπ' : ∀ {T' : Scheme.{0}} (ρ : T' ⟶ T), (ρ ≫ π) ≫ b ≫ e ≫ Space.π κ n = ρ ≫ z := fun ρ => by rw [Category.assoc, hπ]
  have ha' : ∀ {T' : Scheme.{0}} (ρ : T' ⟶ T), (ρ ≫ a) ≫ e ≫ Space.π κ n = ρ ≫ z := fun ρ => by rw [Category.assoc, ha]
  have hB : ∀ {T' : Scheme.{0}} (ρ : T' ⟶ T), ∃ B : Fin d → Div (ρ ≫ z), ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ κ) i,
      h.cl (B i) = pull ((ρ ≫ π) ≫ b ≫ e) 2 (h.h n) + pull ((ρ ≫ a) ≫ e) 2 (h.h n) - pull (ρ ≫ π) 2 (h.cl (A i)) := by
    intro T' ρ
    have e₁ : ((ρ ≫ π) ≫ b ≫ e) ≫ Space.π κ n = ρ ≫ z := by rw [← hπ' ρ, Category.assoc _ (b ≫ e), Category.assoc b]
    have e₂ : ((ρ ≫ a) ≫ e) ≫ Space.π κ n = ρ ≫ z := by rw [← ha' ρ, Category.assoc _ e]
    let u : Div (ρ ≫ z) := FreeAbelianGroup.of ⟨n, (ρ ≫ π) ≫ b ≫ e, e₁⟩
    let v : Div (ρ ≫ z) := FreeAbelianGroup.of ⟨n, (ρ ≫ a) ≫ e, e₂⟩
    refine ⟨fun i => u + v - back (ρ ≫ π) (hπ' ρ) (A i), fun ℓ _ h i => ?_⟩
    have hu : h.cl u = _ := cl_of h n _ e₁
    have hv : h.cl v = _ := cl_of h n _ e₂
    rw [map_sub, map_add, hu, hv, cl_back]
  by_cases eq : a = π ≫ b
  · obtain ⟨B, hB⟩ := hB (𝟙 T)
    refine ⟨T, 𝟙 T, B, B, 0, by rwa [Category.id_comp], ⟨⊤, ⟨⟨Classical.arbitrary T, trivial⟩⟩, inferInstance⟩, fun ℓ _ h t D c key => ?_⟩
    rw [← Category.assoc _ π b, (key T (𝟙 T ≫ π) (𝟙 T ≫ a) ((ha' _).trans (hπ' _).symm)).1 (by rw [eq, Category.assoc]), Rat.cast_zero, zero_smul, sub_zero,
      funext (hB ℓ h)]
  · obtain ⟨U, σ, hU, hσ⟩ := exists_secant maps (π ≫ b ≫ e) (a ≫ e) (by simpa only [Category.assoc] using ha.trans hπ.symm)
      fun h => eq (by rw [← cancel_mono e, Category.assoc, h])
    obtain ⟨T', ρ, k, hk, hT', iso, hkσ, -⟩ := (graph κ).2.1 d' T z U _ σ hz hU (by rw [hσ.1, ← hπ]; simp only [Category.assoc])
    have := hT'.1
    obtain ⟨B, hB⟩ := hB ρ
    refine ⟨T', ρ, B, fun i => FreeAbelianGroup.of ⟨_, k, hk.symm⟩ - back (ρ ≫ π) (hπ' ρ) (A i), 1, hT', ⟨U, hU, iso⟩, fun ℓ _ h t D c key => ?_⟩
    have ne : Nonempty (ρ ⁻¹ᵁ U) := hU.elim fun u => ⟨inv (ρ ∣_ U) u⟩
    have sec : IsSecant ((ρ ⁻¹ᵁ U).ι ≫ (ρ ≫ π) ≫ b ≫ e) ((ρ ⁻¹ᵁ U).ι ≫ (ρ ≫ a) ≫ e) ((ρ ⁻¹ᵁ U).ι ≫ k) := by
      have := secant_comp hσ (ρ ∣_ U)
      rw [morphismRestrict_ι_assoc, morphismRestrict_ι_assoc, ← hkσ] at this
      simpa only [Category.assoc] using this
    rw [← Category.assoc _ π b, (key T' (ρ ≫ π) (ρ ≫ a) ((ha' _).trans (hπ' _).symm)).2 k _ (hk.symm.trans (ha' _).symm) ne sec, Rat.cast_one, one_smul,
      funext (hB ℓ h)]
    simp only [map_sub, cl_of, cl_back]

variable [IsAlgClosed κ]

theorem number (prime : St_prime) (degree : St_degree) {T T' : Scheme.{0}} {z : T ⟶ Sp κ} (hz : IsPrime d z) {ρ : T' ⟶ T} (hρ : IsPrime d (ρ ≫ z))
    (bir : IsBirational ρ) (B B' : Fin d → Div (ρ ≫ z)) (ε : ℚ) : ∃ r : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (h : Hyper ℓ κ) (c : ℚ_[ℓ]) (y : H ℓ T (2 * d)),
      c • pull ρ _ y = prod d (fun i => h.cl (B i)) - (ε : ℚ_[ℓ]) • prod d (fun i => h.cl (B' i)) →
      c • primeTrace ℓ d z y = (r : ℚ_[ℓ]) • prod d fun _ => h.h d := by
  obtain ⟨r, hr⟩ := degree κ d T' _ hρ B
  obtain ⟨r', hr'⟩ := degree κ d T' _ hρ B'
  refine ⟨r - ε * r', fun ℓ _ hl h c y hy => ?_⟩
  rw [← ((prime κ ℓ hl d T).1 z hz).2.2.2 T' ρ hρ bir, LinearMap.comp_apply, ← map_smul, hy, map_sub, map_smul, hr ℓ hl h, hr' ℓ hl h,
    Rat.cast_sub, Rat.cast_mul, sub_smul, mul_smul]

theorem ne_zero (nonzero : St_nonzero) (e : X ⟶ Space κ n) [IsClosedImmersion e] (sm : SmoothOfRelativeDimension d (e ≫ Space.π κ n))
    (b : S ⟶ X) (A : Fin d → Div (b ≫ e ≫ Space.π κ n)) (s : Sp κ ⟶ S) (hs : s ≫ b ≫ e ≫ Space.π κ n = 𝟙 _)
    {ℓ : ℕ} [Fact ℓ.Prime] (K : St_cup ℓ) (hl : (ℓ : κ) ≠ 0) (h : Hyper ℓ κ) {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) : ¬ Key e b A h D 0 := by
  intro key
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have := (key (Sp κ) s (s ≫ b) (by rw [Category.assoc])).1 rfl
    rw [zero_smul] at this
    exact (K.point κ).1 this.symm
  · obtain ⟨T, a, k, O, _, hO, hk, sec, ne⟩ := nonzero κ d n X e hd sm (s ≫ b) (by rw [Category.assoc, hs])
    have := (key T ((a ≫ e ≫ Space.π κ n) ≫ s) a (by rw [Category.assoc _ s, hs, Category.comp_id])).2 k O hk hO
      (by simpa only [Category.assoc] using sec)
    have h₀ : ∀ y : H ℓ S 2, pull ((a ≫ e ≫ Space.π κ n) ≫ s) 2 y = 0 := fun y => by rw [pull_comp _ s, pull_point K s two_pos, map_zero]
    rw [zero_smul, pull_comp _ (b ≫ e), pull_comp b e] at this
    simp only [h₀, zero_add, sub_zero] at this
    exact ne ℓ hl h (sub_eq_zero.1 this.symm)

theorem split (K : Cup) (maps : St_maps) (graph : St_graph) (flag : St_flag') (prime : St_prime) (degree : St_degree)
    (formula : St_formula') (nonzero : St_nonzero) (e : X ⟶ Space κ n) [IsClosedImmersion e] (sm : SmoothOfRelativeDimension d (e ≫ Space.π κ n))
    (C : Cycle d (e ≫ Space.π κ n)) {Z : Scheme.{0}} {d' : ℕ} (z : Z ⟶ Sp κ) (hz : IsPrime d' z) (a b : Z ⟶ X) (ha : a ≫ e ≫ Space.π κ n = z) (hb : b ≫ e ≫ Space.π κ n = z) :
    ∃ (T : Scheme.{0}) (ρ : T ⟶ Z) (B B' : Fin d → Div (ρ ≫ z)) (ε r : ℚ), IsPrime d' (ρ ≫ z) ∧ IsBirational ρ ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (h : Hyper ℓ κ) (ω : H ℓ (Space κ d) (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d (ω ∘ₗ C.trace ℓ)),
        (r : ℚ_[ℓ]) * ω (prod d fun _ => h.h d) ≠ 0 ∧ ((r : ℚ_[ℓ]) * ω (prod d fun _ => h.h d)) • D.diag (ρ ≫ a) (ρ ≫ b) =
          prod d (fun i => h.cl (B i)) - (ε : ℚ_[ℓ]) • prod d fun i => h.cl (B' i) := by
  subst hb
  let _ := C.fin
  obtain ⟨S, ρ, hS, bir, spl⟩ := flag κ d d' n X e sm Z b hz
  have hS' : IsPrime d' ((ρ ≫ b) ≫ e ≫ Space.π κ n) := by rwa [Category.assoc]
  have := hS.1
  obtain ⟨A, hA⟩ := formula κ d d' n X e sm S (ρ ≫ b) hS' (by rwa [Category.assoc])
  obtain ⟨s, hs⟩ := exists_point hS'
  obtain ⟨T, ρ', B, B', ε, hT, bir', hr⟩ := poly maps graph e (ρ ≫ b) A _ hS (𝟙 S) (ρ ≫ a) (by rw [Category.assoc, ha]) (by rw [Category.id_comp, Category.assoc])
  have : ∀ i : C.I, ∃ q : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (h : Hyper ℓ κ) (t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d t) (c : ℚ_[ℓ]),
      Key e (ρ ≫ b) A h D c → c • primeTrace ℓ d (C.ι i ≫ e ≫ Space.π κ n) (pull (C.ι i) _ (D.diag (𝟙 X) ((e ≫ Space.π κ n) ≫ s ≫ ρ ≫ b))) =
        (q : ℚ_[ℓ]) • prod d fun _ => h.h d := fun i => by
    obtain ⟨T₁, ρ₁, B₁, B₁', ε₁, hT₁, bir₁, h₁⟩ := poly maps graph e (ρ ≫ b) A _ (C.prime i) ((C.ι i ≫ e ≫ Space.π κ n) ≫ s) (C.ι i) rfl
      (by rw [Category.assoc _ s, hs, Category.comp_id])
    obtain ⟨q, hq⟩ := number prime degree (C.prime i) hT₁ bir₁ B₁ B₁' ε₁
    refine ⟨q, fun ℓ _ hl h t D c key => hq ℓ hl h c _ ?_⟩
    rw [← h₁ ℓ h t D c key, pull_diag (K ℓ), pull_diag (K ℓ), Category.comp_id, Category.assoc _ s, Category.assoc (C.ι i)]
  choose q hq using this
  have as : 𝟙 T ≫ ρ' ≫ ρ ≫ b ≫ e ≫ Space.π κ n = (ρ' ≫ ρ) ≫ b ≫ e ≫ Space.π κ n := by rw [Category.id_comp, Category.assoc]
  refine ⟨T, ρ' ≫ ρ, fun i => back (𝟙 T) as (B i), fun i => back (𝟙 T) as (B' i), ε, ∑ i, q i, by rwa [Category.assoc], birational_comp bir' bir,
    fun ℓ _ hl h ω D => ?_⟩
  obtain ⟨c, key⟩ := hA ℓ hl h _ D
  replace key : Key e (ρ ≫ b) A h D c := key
  have h₂ : ((∑ i, q i : ℚ) : ℚ_[ℓ]) * ω (prod d fun _ => h.h d) = c := by
    have h₃ := diag_point (K ℓ) D (e ≫ Space.π κ n) (s ≫ ρ ≫ b)
    have h₄ := fun i => hq i ℓ hl h _ D c key
    generalize D.diag (𝟙 X) ((e ≫ Space.π κ n) ≫ s ≫ ρ ≫ b) = y at h₃ h₄
    have h₅ : C.trace ℓ y = ∑ i, primeTrace ℓ d (C.ι i ≫ e ≫ Space.π κ n) (pull (C.ι i) _ y) := LinearMap.sum_apply _ _ _
    rw [LinearMap.comp_apply, h₅] at h₃
    rw [Rat.cast_sum, ← smul_eq_mul, ← map_smul, Finset.sum_smul, ← Finset.sum_congr rfl fun i _ => h₄ i, ← Finset.smul_sum, map_smul, h₃,
      smul_eq_mul, mul_one]
  rw [h₂]
  refine ⟨fun h0 => ne_zero nonzero e sm _ A s hs (K ℓ) hl h D (h0 ▸ key), ?_⟩
  simp only [cl_back, pull_id]
  rw [← hr ℓ h _ D c key, Category.id_comp, Category.assoc, Category.assoc]

end DiagonalIntersection

theorem st_split (cup : Cup) (maps : St_maps) (graph : St_graph) (flag : St_flag') (_hyper : St_hyper) (prime : St_prime) (degree : St_degree)
    (formula : St_formula') (nonzero : St_nonzero) : St_split := by
  intro κ _ _ d d' X Z f hf a b hab hb C
  obtain ⟨sm, n, e, he, hf⟩ : SmoothOfRelativeDimension d f ∧ IsProjective f := hf
  subst hf
  obtain ⟨T, ρ, B, B', ε, r, hT, bir, h⟩ := DiagonalIntersection.split cup maps graph flag prime degree formula nonzero e sm C _ hb a b hab rfl
  refine ⟨T, ρ, B, B', r⁻¹, -(r⁻¹ * ε), hT, bir, fun ℓ _ hl hy ω D hω => ?_⟩
  obtain ⟨h₁, h₂⟩ := h ℓ hl hy ω D
  rw [hω, mul_one] at h₁ h₂
  rw [Rat.cast_neg, Rat.cast_mul, Rat.cast_inv, neg_smul, mul_smul, ← sub_eq_add_neg, ← smul_sub, ← h₂, inv_smul_smul₀ h₁]

theorem st_core (cup : Cup) (maps : St_maps) (graph : St_graph) (flag : St_flag') (hyper : St_hyper) (prime : St_prime) (degree : St_degree)
    (formula : St_formula') (nonzero : St_nonzero) : St_core := by
  intro κ _ _ d X Z f hf a b hab C C'
  obtain ⟨sm, n, e, he, hf⟩ : SmoothOfRelativeDimension d f ∧ IsProjective f := hf
  subst hf
  let _ := C'.fin
  have : ∀ j : C'.I, ∃ q : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : κ) ≠ 0 → ∀ (ω : H ℓ (Space κ d) (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (D : Dual d (ω ∘ₗ C.trace ℓ)),
      ω (primeTrace ℓ d (C'.ι j ≫ b ≫ e ≫ Space.π κ n) (pull (C'.ι j) _ (D.diag a b))) = q := fun j => by
    obtain ⟨T, ρ, B, B', ε, r, hT, bir, h⟩ := DiagonalIntersection.split cup maps graph flag prime degree formula nonzero e sm C _ (C'.prime j) (C'.ι j ≫ a) (C'.ι j ≫ b)
      (by rw [Category.assoc, hab]) (Category.assoc _ _ _)
    obtain ⟨q, hq⟩ := DiagonalIntersection.number prime degree (C'.prime j) hT bir B B' ε
    refine ⟨q / r, fun ℓ _ hl ω D => ?_⟩
    obtain ⟨hy⟩ := hyper κ ℓ hl
    obtain ⟨h₁, h₂⟩ := h ℓ hl hy ω D
    rw [← DiagonalIntersection.pull_diag (cup ℓ), ← DiagonalIntersection.pull_diag (cup ℓ)] at h₂
    have h₃ := congrArg ω (hq ℓ hl hy _ _ h₂)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h₃
    rw [Rat.cast_div, eq_div_iff (left_ne_zero_of_mul h₁)]
    refine mul_right_cancel₀ (right_ne_zero_of_mul h₁) ?_
    rw [← h₃]; ring
  choose q hq using this
  refine ⟨∑ j, q j, fun ℓ _ hl ω D => ?_⟩
  have h : C'.trace ℓ (D.diag a b) = ∑ j, primeTrace ℓ d (C'.ι j ≫ b ≫ e ≫ Space.π κ n) (pull (C'.ι j) _ (D.diag a b)) := LinearMap.sum_apply _ _ _
  rw [h, map_sum, Rat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => hq j ℓ hl ω D

end MainClauses.ArithmeticGeometry.Chow
