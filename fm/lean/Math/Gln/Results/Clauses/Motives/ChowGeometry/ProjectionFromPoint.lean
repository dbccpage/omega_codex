import Gln.Results.Clauses.Motives.ChowGeometry.ProjectionFromPointLemmas

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace ProjectionFromPoint

variable {κ : Type} [Field κ] {d n N : ℕ}

theorem snd_tens (σ : Fin (N + 1) ≃ Fin (n + 1) × Fin (sq n + 1)) (M : Matrix (Fin (d + 1)) (Fin (N + 1)) κ) (c : Fin (n + 1) → DualNumber κ) (π : Fin (d + 1) → κ)
    (u : DualNumber κ) (h : M.map (algebraMap κ (DualNumber κ)) *ᵥ tens σ c (wedge (algebraMap κ (DualNumber κ) ∘ fun l => (c l).fst) c) = u • (algebraMap κ (DualNumber κ) ∘ π)) :
    M *ᵥ tens σ (fun l => (c l).fst) (wedge (fun l => (c l).fst) fun l => (c l).snd) = u.snd • π := by
  funext l
  have := congrArg TrivSqZeroExt.snd (congrFun h l)
  simpa [mulVec, dotProduct, tens, wedge, TrivSqZeroExt.snd_sum, TrivSqZeroExt.algebraMap_eq_inl, DualNumber.snd_mul] using this

theorem wedge_dual (c : Fin (n + 1) → DualNumber κ) (h : (wedge (fun l => (c l).fst) fun l => (c l).snd) = 0) :
    wedge (algebraMap κ (DualNumber κ) ∘ fun l => (c l).fst) c = 0 := by
  funext l
  have := congrFun h l
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [wedge, TrivSqZeroExt.algebraMap_eq_inl]
  · simpa [wedge, TrivSqZeroExt.algebraMap_eq_inl, DualNumber.snd_mul] using this

def tensorLeftLinear {n' : ℕ} (σ : Fin (N + 1) ≃ Fin (n + 1) × Fin (n' + 1)) (a : Fin (n + 1) → κ) : (Fin (n' + 1) → κ) →ₗ[κ] Fin (N + 1) → κ where
  toFun := tens σ a
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

def ProjectionLowersDegree (d : ℕ) {X : Scheme.{0}} (e : X ⟶ Space κ n) (x : Sp κ ⟶ X) : Prop :=
  ∃ (T : Scheme.{0}) (a : T ⟶ X) (k : T ⟶ Space κ (sq n)) (O : T.Opens), IsPrime d (a ≫ e ≫ Space.π κ n) ∧ Nonempty O ∧ (∀ y : T, y ∈ O ∨ a y ∈ Set.range x) ∧
    IsSecant (O.ι ≫ (a ≫ e ≫ Space.π κ n) ≫ x ≫ e) (O.ι ≫ a ≫ e) (O.ι ≫ k) ∧ ∃ (N : ℕ) (σ : _) (u : T ⟶ Space κ (sq n)) (u' : T ⟶ Space κ N) (ψ ψ' : T ⟶ Space κ d) (m : ℕ),
      IsSegre (pair n) (a ≫ e) (a ≫ e) u ∧ IsSegre σ (a ≫ e) k u' ∧ IsLinear u ψ ∧ IsLinear u' ψ' ∧ HasDegree ψ (m + 1) ∧ HasDegree ψ' m

theorem exists_other (maps : St_maps) (degreeAt : St_degreeAt) (proj : St_projection) [IsAlgClosed κ] {X : Scheme.{0}} (e : X ⟶ Space κ n) [IsClosedImmersion e]
    (hd : 0 < d) (pure : IsPure d (e ≫ Space.π κ n)) (x : Sp κ ⟶ X) : ∃ y : Sp κ ⟶ X, y ≫ e ≫ Space.π κ n = 𝟙 _ ∧ y ≠ x := by
  obtain ⟨M, φ, V, hφ, _, hV, het, dense, -⟩ := proj κ d n X e pure ⊥ (by simp)
  have : Nonempty X := ⟨x default⟩
  obtain ⟨m, ⟨V', hV', -, -, card⟩, pos⟩ := (degreeAt κ d X φ).2.2 V hV het
  obtain ⟨z, hz⟩ := dense.nonempty
  obtain ⟨q, hq⟩ := exists_coords_field (x ≫ φ)
  obtain ⟨p, π, hp, hpV, hπ, hW⟩ := avoid maps degreeAt (Submodule.span κ {q}) ((finrank_span_le_card _).trans (by simp; omega)) V' hV'
  obtain ⟨⟨y, hy⟩⟩ := (Nat.card_pos_iff.mp (card p hp hpV ▸ pos ⟨⟨z, hz⟩⟩)).1
  refine ⟨y, by rw [← hφ.1, reassoc_of% hy, hp], ?_⟩
  rintro rfl
  subst hy
  obtain ⟨u, -, rfl⟩ := exists_smul hq hπ
  exact hW (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self q))

theorem core (maps : St_maps) (graph : St_graph) (etale : St_etale) (degreeAt : St_degreeAt) (proj : St_projection) (secant : St_secant) (keep : St_keep)
    [IsAlgClosed κ] {X : Scheme.{0}} (e : X ⟶ Space κ n) [IsClosedImmersion e] (hd : 0 < d) (prime : IsPrime d (e ≫ Space.π κ n))
    (smooth : SmoothOfRelativeDimension d (e ≫ Space.π κ n)) (x : Sp κ ⟶ X) (hx : x ≫ e ≫ Space.π κ n = 𝟙 _) : ProjectionLowersDegree d e x := by
  have := prime.1
  have := Space.isProper κ n
  obtain ⟨ξ, hξ⟩ := exists_coords_field (x ≫ e)
  obtain ⟨A, hA⟩ := exists_wedge (R := κ) ξ
  obtain ⟨U, k₀, hk₀, hU, -⟩ := (maps κ).1 X n _ A e
  have inU (L : Type) [Field L] (ρ : κ →+* L) (s : Sp L ⟶ X) (hs : s ≫ e ≫ Space.π κ n = spectrumMap₂ ρ) (ne : s ≠ spectrumMap₂ ρ ≫ x) : Set.range s ⊆ U := by
    obtain ⟨c, hc⟩ := exists_coords_field (s ≫ e)
    exact (hU L ρ s c hs hc).mpr fun h => ne (eq_of_wedge e hx hξ hs hc (hA L ρ c ▸ h))
  have inU' (s : Sp κ ⟶ X) (hs : s ≫ e ≫ Space.π κ n = 𝟙 _) (ne : s ≠ x) : Set.range s ⊆ U :=
    inU κ (RingHom.id κ) s (by rw [hs, specMap_ringHom_id₈]) (by rwa [specMap_ringHom_id₈, Category.id_comp])
  obtain ⟨y₀, hy₀, ne₀⟩ := exists_other maps degreeAt proj e hd prime.2 x
  have hUne : Nonempty U := ⟨⟨_, inU' y₀ hy₀ ne₀ ⟨default, rfl⟩⟩⟩
  obtain ⟨T, a, k, hk, primeT, iso, hak, closed⟩ := (graph κ).2.1 d X _ U _ k₀ prime hUne (hk₀.1.trans (Category.assoc _ _ _))
  have := primeT.1
  have K (B : Type) [CommRing B] [IsLocalRing B] (ρ : κ →+* B) (t : Sp B ⟶ T) (c : Fin (n + 1) → B) (ht : Set.range (t ≫ a) ⊆ U)
      (hb : t ≫ a ≫ e ≫ Space.π κ n = spectrumMap₂ ρ) (hc : HasCoords (B := .of B) (t ≫ a ≫ e) c) : HasCoords (B := .of B) (t ≫ k) (wedge (ρ ∘ ξ) c) := by
    obtain ⟨t, rfl⟩ := exists_lift' a U t ht
    rw [Category.assoc, hak, ← Category.assoc, ← hA]
    refine hk₀.2 B ρ _ c ?_ ?_
    · simpa using hb
    · simpa using hc
  have hO : Nonempty (a ⁻¹ᵁ U) := by
    obtain ⟨z⟩ := hUne
    exact ⟨(inv (a ∣_ U)) z⟩
  have sec : IsSecant ((a ⁻¹ᵁ U).ι ≫ (a ≫ e ≫ Space.π κ n) ≫ x ≫ e) ((a ⁻¹ᵁ U).ι ≫ a ≫ e) ((a ⁻¹ᵁ U).ι ≫ k) := by
    refine ⟨by simp only [Category.assoc, hx, Category.comp_id, hk], by simp only [Category.assoc, hx, Category.comp_id], fun L _ s b c hb hc => ?_⟩
    obtain ⟨ρ, hρ⟩ := HomogeneousCoordinates.exists_base (B := .of L) ((s ≫ (a ⁻¹ᵁ U).ι) ≫ a ≫ e ≫ Space.π κ n)
    have h1 := K L ρ (s ≫ (a ⁻¹ᵁ U).ι) c (by rintro _ ⟨z, rfl⟩; exact (s z).2) hρ (by simpa only [Category.assoc] using hc)
    have h2 : HasCoords (B := .of L) (spectrumMap₂ ρ ≫ x ≫ e) b := by
      have hρ' : _ = spectrumMap₂ ρ := hρ
      rw [← hρ']
      simpa only [Category.assoc] using hb
    obtain ⟨u, hu, rfl⟩ := exists_smul (hasCoords_spm hξ ρ) h2
    have h3 := h1.scale hu
    rw [Category.assoc] at h3
    convert h3 using 1
    funext l
    simp only [wedge, Pi.smul_apply, smul_eq_mul]
    ring
  have hk' : (a ≫ e) ≫ Space.π κ n = k ≫ Space.π κ _ := (Category.assoc _ _ _).trans hk
  let σ : Fin (((sq n + 1) * n + sq n) + 1) ≃ Fin (n + 1) × Fin (sq n + 1) := (finCongr (by ring)).trans finProdFinEquiv.symm
  obtain ⟨u', hu', cl, -⟩ := (maps κ).2.1 T n _ (a ≫ e) k hk' _ σ
  have : IsClosedImmersion u' := by
    refine cl ?_
    have : MorphismProperty.IsStableUnderComposition (C := Scheme.{0}) @IsClosedImmersion := ⟨fun _ _ _ _ => inferInstance⟩
    have h1 : IsClosedImmersion (pullback.map (e ≫ Space.π κ n) (Space.π κ (sq n)) (Space.π κ n) (Space.π κ (sq n)) e (𝟙 _) (𝟙 _) (by simp) (by simp)) :=
      MorphismProperty.pullbackMap (P := @IsClosedImmersion) ‹_› inferInstance rfl (by simp)
    have h2 : pullback.lift (a ≫ e) k hk' = pullback.lift a k hk ≫
        pullback.map (e ≫ Space.π κ n) (Space.π κ (sq n)) (Space.π κ n) (Space.π κ (sq n)) e (𝟙 _) (𝟙 _) (by simp) (by simp) := by
      apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
    rw [h2]
    infer_instance
  have bu' : u' ≫ Space.π κ _ = a ≫ e ≫ Space.π κ n := hu'.1.trans (Category.assoc _ _ _)
  let W := (Submodule.span κ (tangents e κ x)).map (tensorLeftLinear σ ξ)
  have hW : Module.finrank κ W ≤ d := (Submodule.finrank_map_le _ _).trans ((secant κ n X e).1 d smooth κ x)
  have memW (w) (hw : w ∈ tangents e κ x) : tens σ ξ w ∈ W := ⟨w, Submodule.subset_span hw, rfl⟩
  obtain ⟨M, ψ', V, hψ', _, hV, het, -, inj⟩ := proj κ d _ T u' (bu' ▸ primeT.2) W (hW.trans d.le_succ)
  have bψ' : ψ' ≫ Space.π κ d = a ≫ e ≫ Space.π κ n := hψ'.1.trans bu'
  obtain ⟨p, π, hp, hpV, hπ, off⟩ := avoid maps degreeAt (W.map M.mulVecLin) ((Submodule.finrank_map_le _ _).trans hW) V hV
  have K' (B : Type) [CommRing B] [IsLocalRing B] (ρ : κ →+* B) (t : Sp B ⟶ T) (c : Fin (n + 1) → B) (ht : Set.range (t ≫ a) ⊆ U)
      (hb : t ≫ a ≫ e ≫ Space.π κ n = spectrumMap₂ ρ) (hc : HasCoords (B := .of B) (t ≫ a ≫ e) c) :
      HasCoords (B := .of B) (t ≫ ψ') (M.map ρ *ᵥ tens σ c (wedge (ρ ∘ ξ) c)) :=
    hψ'.2 B ρ t _ (bu' ▸ hb) (hu'.2.2 (.of B) t _ _ hc (K B ρ t c ht hb hc))
  have bt (t : Sp κ ⟶ T) (ht : t ≫ ψ' = p) : t ≫ a ≫ e ≫ Space.π κ n = 𝟙 _ := by rw [← bψ', reassoc_of% ht, hp]
  have miss (t : Sp κ ⟶ T) (ht : t ≫ ψ' = p) : t ≫ a ≠ x := by
    intro h
    have dr : DenseRange (a ⁻¹ᵁ U).ι := by
      obtain ⟨⟨z, hz⟩⟩ := hO
      rw [DenseRange, Scheme.Opens.range_ι]
      exact (a ⁻¹ᵁ U).isOpen.dense ⟨z, hz⟩
    have h' : t ≫ (a ≫ e ≫ Space.π κ n) ≫ x = x := by rw [← Category.assoc, bt t ht, Category.id_comp]
    obtain ⟨w, hw, hc⟩ := (secant κ n X e).2 T _ (a ⁻¹ᵁ U).ι a ((a ≫ e ≫ Space.π κ n) ≫ x) k dr (by simp only [Category.assoc, hx, Category.comp_id])
      (by simpa only [Category.assoc] using sec) κ t (h.trans h'.symm)
    rw [h'] at hw
    have h1 := hψ'.2 κ (RingHom.id κ) t _ (by rw [bu', bt t ht, specMap_ringHom_id₈]) (hu'.2.2 (.of κ) t ξ w (by rwa [reassoc_of% h]) hc)
    rw [ht] at h1
    obtain ⟨u, -, rfl⟩ := exists_smul h1 hπ
    exact off (Submodule.smul_mem _ _ ⟨_, memW w hw, rfl⟩)
  have inT (t : Sp κ ⟶ T) (ht : t ≫ ψ' = p) : Set.range (t ≫ a) ⊆ U := inU' _ (by rw [Category.assoc, bt t ht]) (miss t ht)
  obtain ⟨fin, deg'⟩ := (degreeAt κ d T ψ').2.1 p hp fun t ht => ⟨ψ' ⁻¹ᵁ V, by
    rintro _ ⟨z, rfl⟩
    exact hpV ⟨z, by rw [← ht, Scheme.Hom.comp_apply]⟩, by rw [← morphismRestrict_ι]; infer_instance⟩
  have co (s : Sp κ ⟶ X) := exists_coords_field (s ≫ e)
  choose co hco using co
  obtain ⟨i, hi⟩ := hξ.unit
  obtain ⟨j, hj⟩ := hπ.unit
  let Q (c : Fin (n + 1) → κ) : Fin (d + 1) → κ := M.map (RingHom.id κ) *ᵥ tens σ c (wedge (RingHom.id κ ∘ ξ) c)
  obtain ⟨r, hr⟩ := ((Set.finite_range fun t : {t : Sp κ ⟶ T // t ≫ ψ' = p} =>
    -Q (co (t.1 ≫ a)) j / (co (t.1 ≫ a) i * co (t.1 ≫ a) i * π j)).insert (0 : κ)).exists_notMem
  have hr0 : r ≠ 0 := fun h => hr (Or.inl h)
  obtain ⟨M₂, hM₂⟩ := exists_quadric σ ξ M π r i
  have Qξ : M₂.map (RingHom.id κ) *ᵥ tens (pair n) ξ ξ = (r * ξ i * ξ i) • π := by
    have z : tens σ ξ (wedge (RingHom.id κ ∘ ξ) ξ) = 0 := by
      have : wedge (RingHom.id κ ∘ ξ) ξ = 0 := wedge_self ξ
      rw [this]
      exact funext fun _ => mul_zero _
    rw [hM₂, z, mulVec_zero, zero_add]
    rfl
  obtain ⟨u₀, hu₀, -, cl₀⟩ := (maps κ).2.1 X n n e e rfl _ (pair n)
  have := cl₀ ‹_›
  obtain ⟨U₂, -, -, hU₂, top⟩ := (maps κ).1 X _ d M₂ u₀
  obtain ⟨ψ₀, hψ₀, fin₀⟩ := top (eq_top (e ≫ Space.π κ n) U₂ fun s hs => by
    have hs' : s ≫ u₀ ≫ Space.π κ _ = spectrumMap₂ (RingHom.id κ) := by rw [hu₀.1, hs, specMap_ringHom_id₈]
    by_cases h : s = x
    · subst h
      refine (hU₂ κ _ s _ hs' (hu₀.2.2 (.of κ) s ξ ξ hξ hξ)).mpr fun h0 => ?_
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hr0 hi.ne_zero) hi.ne_zero) hj.ne_zero (congrFun (Qξ.symm.trans h0) j)
    · refine (hU₂ κ _ s _ hs' (hu₀.2.2 (.of κ) s _ _ (hco s) (hco s))).mpr fun h0 => ?_
      obtain ⟨t, rfl⟩ := exists_over a U s (inU' s hs h)
      have h1 := K' κ (RingHom.id κ) t (co (t ≫ a)) (inU' _ hs h) (by rw [← Category.assoc, hs, specMap_ringHom_id₈]) (by rw [← Category.assoc]; exact hco _)
      have h2 : Q (co (t ≫ a)) = (-(r * co (t ≫ a) i * co (t ≫ a) i)) • π := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left ((hM₂ κ (RingHom.id κ) _).symm.trans h0)
      have h3 : HasCoords (B := .of κ) (t ≫ ψ') ((-(r * co (t ≫ a) i * co (t ≫ a) i)) • π) := h2 ▸ h1
      have h4 := eq_of_smul hπ h3 (by rw [hp, Category.assoc, bψ', ← Category.assoc, hs])
      have h5 : co (t ≫ a) i ≠ 0 := fun z => by
        obtain ⟨l, hl⟩ := h3.unit
        exact hl.ne_zero (by simp [z])
      refine hr (Or.inr ⟨⟨t, h4.symm⟩, ?_⟩)
      refine (div_eq_iff (mul_ne_zero (mul_ne_zero h5 h5) hj.ne_zero)).mpr ?_
      rw [h2, Pi.smul_apply, smul_eq_mul]
      ring)
  have := fin₀ inferInstance
  have bψ₀ : ψ₀ ≫ Space.π κ d = e ≫ Space.π κ n := hψ₀.1.trans hu₀.1
  have G (B : Type) [CommRing B] [IsLocalRing B] (ρ : κ →+* B) (s : Sp B ⟶ X) (c : Fin (n + 1) → B)
      (hb : s ≫ e ≫ Space.π κ n = spectrumMap₂ ρ) (hc : HasCoords (B := .of B) (s ≫ e) c) :
      HasCoords (B := .of B) (s ≫ ψ₀) (M₂.map ρ *ᵥ tens (pair n) c c) :=
    hψ₀.2 B ρ s _ (hu₀.1 ▸ hb) (hu₀.2.2 (.of B) s _ _ hc hc)
  have S (B : Type) [CommRing B] [IsLocalRing B] (ρ : κ →+* B) (t : Sp B ⟶ T) (c : Fin (n + 1) → B) (ht : Set.range (t ≫ a) ⊆ U)
      (hb : (t ≫ a) ≫ e ≫ Space.π κ n = spectrumMap₂ ρ) (hc : HasCoords (B := .of B) ((t ≫ a) ≫ e) c) : t ≫ ψ' = spectrumMap₂ ρ ≫ p ↔ (t ≫ a) ≫ ψ₀ = spectrumMap₂ ρ ≫ p :=
    swap (B := .of B) (K' B ρ t c ht (by rwa [← Category.assoc]) (by rwa [← Category.assoc])) (hM₂ B ρ c ▸ G B ρ _ c hb hc) (hasCoords_spm hπ ρ)
      (by simp only [Category.assoc, bψ', bψ₀])
  have S' (t : Sp κ ⟶ T) (ht : Set.range (t ≫ a) ⊆ U) (hb : (t ≫ a) ≫ e ≫ Space.π κ n = 𝟙 _) : t ≫ ψ' = p ↔ (t ≫ a) ≫ ψ₀ = p := by
    have := S κ (RingHom.id κ) t _ ht (by rw [hb, specMap_ringHom_id₈]) (hco _)
    rwa [specMap_ringHom_id₈, Category.id_comp] at this
  have bs (s : Sp κ ⟶ X) (hs : s ≫ ψ₀ = p) : s ≫ e ≫ Space.π κ n = 𝟙 _ := by rw [← bψ₀, reassoc_of% hs, hp]
  have xp : x ≫ ψ₀ = p := by
    have h1 := G κ (RingHom.id κ) x ξ (by rw [hx, specMap_ringHom_id₈]) hξ
    rw [Qξ] at h1
    exact (eq_of_smul hπ h1 (by rw [hp, Category.assoc, bψ₀, hx])).symm
  have sm : SmoothOfRelativeDimension d ((⊤ : X.Opens).ι ≫ ψ₀ ≫ Space.π κ d) := by
    rw [bψ₀]
    simpa using smoothOfRelativeDimension_comp 0 d (⊤ : X.Opens).ι (e ≫ Space.π κ n)
  obtain ⟨-, deg⟩ := (degreeAt κ d X ψ₀).2.1 p hp fun s hs => etale κ d X ψ₀ ⊤ sm κ s (fun _ _ => trivial) fun y ⟨hy, hy'⟩ => by
    rw [hs] at hy'
    have hb : y ≫ e ≫ Space.π κ n = spectrumMap₂ (algebraMap κ (DualNumber κ)) := by rw [← bψ₀, reassoc_of% hy', hp, Category.comp_id]
    by_cases h : s = x
    · subst h
      obtain ⟨c, hc, rfl⟩ := coords_dual (y ≫ e) (ξ := ξ) (by rwa [reassoc_of% hy])
      have hw : (wedge (fun l => (c l).fst) fun l => (c l).snd) ∈ tangents e κ s := ⟨y, c, ⟨hy, by rw [hb, hx, Category.comp_id]⟩, hc, rfl⟩
      have h1 := G _ _ y c hb hc
      rw [hy', hM₂] at h1
      obtain ⟨u, -, hu⟩ := exists_smul (hasCoords_spm hπ _) h1
      have h2 := snd_tens σ M c π _ ((eq_sub_of_add_eq hu).trans (sub_smul _ _ _).symm)
      generalize TrivSqZeroExt.snd (u - _) = v at h2
      have h3 : v = 0 := by
        by_contra ne
        refine off ((Submodule.smul_mem_iff _ ne).mp ⟨_, memW _ hw, h2⟩)
      rw [h3, zero_smul] at h2
      have h4 := inj _ (memW _ hw) h2
      refine eq_of_wedge e hx hξ hb hc (wedge_dual c (funext fun l => ?_))
      have h5 := congrFun h4 (σ.symm (i, l))
      simp only [tens, Equiv.apply_symm_apply, Pi.zero_apply] at h5
      exact (mul_eq_zero.mp h5).resolve_left hi.ne_zero
    · have hsU := inU' s (bs s hs) h
      have hyU : Set.range y ⊆ U := by
        rintro _ ⟨z, rfl⟩
        obtain ⟨z, rfl⟩ := surjective_dual (spectrumMap₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom) z
        exact hsU ⟨z, by rw [← hy, Scheme.Hom.comp_apply]⟩
      obtain ⟨c, hc, -⟩ := coords_dual (y ≫ e) (ξ := co s) (by rw [reassoc_of% hy]; exact hco s)
      obtain ⟨t, rfl⟩ := exists_over a U y hyU
      obtain ⟨t₀, rfl⟩ := exists_over a U s hsU
      have h1 := (S _ _ t c hyU hb hc).mpr hy'
      have h2 := (S' t₀ hsU (bs _ hs)).mpr hs
      have h3 : t₀ = spectrumMap₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ t := over_unique a U hsU (by rw [← hy, Category.assoc])
      have h4 : t = spectrumMap₂ (algebraMap κ (DualNumber κ)) ≫ t₀ := by
        refine unramified' _ (surjective_dual (spectrumMap₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom)) ψ' V ?_ ?_ ?_
        · rw [h1]
          rintro _ ⟨z, rfl⟩
          exact hpV ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
        · rw [← Category.assoc, fst_alg, Category.id_comp, h3]
        · rw [h1, Category.assoc, h2]
      rw [← Category.assoc, ← h4]
  have card : Nat.card {s : Sp κ ⟶ X // s ≫ ψ₀ = p} = Nat.card {t : Sp κ ⟶ T // t ≫ ψ' = p} + 1 := by
    rw [← Finite.card_option]
    symm
    refine Nat.card_eq_of_bijective (fun o => o.elim ⟨x, xp⟩ fun t => ⟨t.1 ≫ a, (S' t.1 (inT _ t.2) (by rw [Category.assoc, bt _ t.2])).mp t.2⟩) ⟨?_, ?_⟩
    · rintro (_ | t) (_ | t') h
      · rfl
      · exact (miss _ t'.2 (congrArg Subtype.val h).symm).elim
      · exact (miss _ t.2 (congrArg Subtype.val h)).elim
      · exact congrArg some (Subtype.ext (over_unique a U (inT _ t.2) (congrArg Subtype.val h)))
    · rintro ⟨s, hs⟩
      by_cases h : s = x
      · exact ⟨none, Subtype.ext h.symm⟩
      · have hsU := inU' s (bs s hs) h
        obtain ⟨t, rfl⟩ := exists_over a U s hsU
        exact ⟨some ⟨t, (S' t hsU (bs _ hs)).mpr hs⟩, rfl⟩
  refine ⟨T, a, k, a ⁻¹ᵁ U, primeT, hO, fun y => ?_, sec, _, σ, a ≫ u₀, u', a ≫ ψ₀, ψ', _, ⟨by rw [Category.assoc, hu₀.1, Category.assoc], rfl, fun B s b c hb hc => ?_⟩, hu',
    ⟨by rw [Category.assoc, hψ₀.1, Category.assoc], M₂, fun L _ ρ s c hb hc => ?_⟩, ⟨hψ'.1, M, fun L _ => hψ'.2 L⟩, keep κ d X T a ψ₀ _ ⟨U, hUne, iso⟩ (card ▸ deg), deg'⟩
  · obtain ⟨ρ, hρ⟩ := HomogeneousCoordinates.exists_base (X.fromSpecResidueField (a y) ≫ e ≫ Space.π κ n)
    have mem : a y ∈ Set.range (X.fromSpecResidueField (a y)) := by simp
    by_cases h : X.fromSpecResidueField (a y) = spectrumMap₂ ρ ≫ x
    · obtain ⟨z, hz⟩ := mem
      rw [h] at hz
      exact Or.inr ⟨_, (Scheme.Hom.comp_apply _ _ _).symm.trans hz⟩
    · exact Or.inl (inU (X.residueField (a y)) ρ _ hρ h mem)
  · rw [← Category.assoc] at hb hc ⊢
    exact hu₀.2.2 B _ b c hb hc
  · rw [← Category.assoc] at hc ⊢
    exact hψ₀.2 L ρ _ c (by simpa only [Category.assoc] using hb) hc

end ProjectionFromPoint

theorem st_drop (maps : St_maps) (graph : St_graph) (etale : St_etale) (degreeAt : St_degreeAt) (proj : St_projection) (secant : St_secant)
    (sheets : SheetsOfFiniteMap) (keep : St_keep) : St_drop := by
  intro κ _ _ d n X e _ hd smooth x hx
  have pure : IsPure d (e ≫ Space.π κ n) := ⟨⟨n, e, ‹_›, rfl⟩, ⊤, dense_univ, by simpa using smoothOfRelativeDimension_comp 0 d (⊤ : X.Opens).ι (e ≫ Space.π κ n)⟩
  obtain ⟨-, prime, opn, -⟩ := (sheets κ d X).2 _ pure
  let C : irreducibleComponents X := ⟨_, irreducibleComponent_mem_irreducibleComponents (x default)⟩
  have := opn smooth C
  have r : Set.range x ⊆ Set.range (component C) := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal, Subsingleton.elim z default]
    exact mem_irreducibleComponent
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ≫ component C = x := ⟨_, IsOpenImmersion.lift_fac _ _ r⟩
  obtain ⟨T, a, k, O, h1, h2, h3, h4, h5⟩ := ProjectionFromPoint.core maps graph etale degreeAt proj secant keep (component C ≫ e) hd (by simpa only [Category.assoc] using prime C)
    (by simpa using smoothOfRelativeDimension_comp 0 d (component C) (e ≫ Space.π κ n)) x₀ (by rw [Category.assoc, reassoc_of% hx₀, hx])
  rw [reassoc_of% hx₀] at h4
  refine ⟨T, a ≫ component C, k, O, by simpa only [Category.assoc] using h1, h2, fun y => (h3 y).imp_right fun ⟨z, hz⟩ => ⟨z, ?_⟩,
    by simpa only [Category.assoc] using h4, by simpa only [Category.assoc] using h5⟩
  rw [Scheme.Hom.comp_apply, ← hz, ← Scheme.Hom.comp_apply, hx₀]

end MainClauses.ArithmeticGeometry.Chow
