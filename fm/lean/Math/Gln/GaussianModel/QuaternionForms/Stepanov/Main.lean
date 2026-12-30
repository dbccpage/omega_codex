import Gln.GaussianModel.QuaternionForms.Stepanov.Bezout
import Gln.GaussianModel.QuaternionForms.Tree.Main

noncomputable section
namespace QuaternionForms
open Local GaussianFoundations.Lie Function MeasureTheory Ram Stepanov Subgroup

variable {N : ℝ} (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G]

theorem Stepanov.onto (n : 10 ^ 4 ≤ N) (h : Finite G → 3 * N / 2 < Nat.card G) : ∃ ε > 0,
    ∀ ⦃F D : Type⦄ [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D] ⦃S : Scaling F D⦄
      (Δ : Disc S) (χ : inertia D →* G), Continuous χ → Surjective χ → ∀ θ : D, expo θ = N → (∀ σ ∈ inertia D, Commute θ σ) →
        ∀ r ≥ 1, Δ.ram r = inertia D → Δ.ram (r + ε) ≠ ⊥ := by
  borelize G
  obtain ⟨ℓ, ϱ, b, k, one, small, large, high, degree⟩ := exists_size n h
  have pb : 0 < b := by nlinarith
  have : (prob (⊤ : Subgroup G)).IsMulLeftInvariant := ⟨fun _ => map_mul_left_prob isCompact_univ trivial⟩
  have pν : 0 < (prob ⊤).real {σ | ℓ σ ≤ 1} :=
    ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ ((ℓ.continuous.tendsto 1).eventually_le_const (by simp))).ne' (by simp)
  refine ⟨b ^ 4 * (prob ⊤).real {σ | ℓ σ ≤ 1} / 4 * (prob ⊤).real {σ | ℓ σ ≤ 1} ^ 2 / 100, by positivity, fun F D _ _ _ _ _ _ _ S Δ χ c s θ e t r l x y => ?_⟩
  let ℓ' : Size (inertia D) := ⟨ℓ ∘ χ, ℓ.continuous.comp c, by simp, by simp, by simp [ℓ.mul], fun _ _ => by simpa using ℓ.comm ..⟩
  have m (a) : (prob ⊤).real {σ | ℓ' σ ≤ a} = (prob ⊤).real {σ | ℓ σ ≤ a} := by
    rw [← map_top_of_surjective χ s, ← map_prob isCompact_univ χ c, map_measureReal_apply c.measurable (isClosed_le ℓ.continuous continuous_const).measurableSet]; rfl
  exact Params.not_sudden (θ := θ ^ k) (ℓ := ℓ') ⟨one, small, by rwa [expPosition_pow, e], pν, (m 1).ge.trans mass_bump.1,
    mass_bump.2.trans (by norm_num [m, high]), by rwa [expPosition_pow, e, ← mul_assoc]⟩ (fun σ m => (t σ m).pow_left k) ⟨⟨l, x⟩, by positivity, y⟩

theorem stepanov (n : 10 ^ 4 ≤ N) (h : Finite G → 3 * N / 2 < Nat.card G) : ∃ ε > 0,
    ∀ ⦃F D : Type⦄ [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D] ⦃S : Scaling F D⦄
      (Δ : Disc S), Δ.Plain → (inertia D ≃ₜ* G) → ∀ θ : D, expo θ = N → (∀ σ ∈ inertia D, Commute θ σ) →
        ∀ r ≥ 1, Δ.ram r = inertia D → Δ.ram (r + ε) ≠ ⊥ :=
  let ⟨ε, p, h⟩ := onto G n h; ⟨ε, p, fun _ _ _ _ _ _ _ _ _ _ Δ _ e => h Δ e e.continuous e.surjective⟩

theorem Stepanov.quotient (n : 10 ^ 4 ≤ N) (h : Finite G → 3 * N / 2 < Nat.card G) : ∃ ε > 0,
    ∀ ⦃F D : Type⦄ [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D] ⦃S : Scaling F D⦄
      (Δ : Disc S), Δ.Plain → ∀ χ : inertia D →* G, Continuous χ → (χ.ker.map (inertia D).subtype).Normal → ∀ θ : D, expo θ = N →
        (∀ a b : inertia D, b = θ * a * θ⁻¹ → χ b = χ a) → ∀ r ≥ 1, ((Δ.ram r).subgroupOf _).map χ = ⊤ → ¬(Δ.ram (r + ε)).subgroupOf _ ≤ χ.ker := by
  obtain ⟨ε, p, h⟩ := onto G n h
  refine ⟨ε, p, fun F D _ _ _ _ _ _ _ S Δ plain χ c _ θ e t r l x y => ?_⟩
  let K := χ.ker.map (inertia D).subtype
  have : CompactSpace K := isCompact_iff_compactSpace.1 ((isClosed_singleton.preimage c).isCompact.image continuous_subtype_val)
  have u := ScaledHom.surjective_quotient K
  have := Scaled.Discrete.map _ u
  obtain ⟨F', _, _, S', ψ, q, k⟩ := Δ.exists_quot u
  obtain ⟨Δ', -⟩ := Δ.exists_disc q fun a => (k a).1
  have ram := (plain.quotient _ u (Δ'.crossing_covers Δ q.nearQuot)).2
  let π : inertia D →* inertia (D ⧸ K) := ((QuotientGroup.mk' K).comp (inertia D).subtype).codRestrict _ Subtype.prop
  have s : Surjective π := fun ⟨σ, m⟩ => by induction σ using QuotientGroup.induction_on with | H σ => exact ⟨⟨σ, m⟩, rfl⟩
  have k : π.ker = χ.ker := by ext σ; exact Subtype.ext_iff.trans ((QuotientGroup.eq_one_iff _).trans (mem_map_iff_mem Subtype.val_injective))
  obtain ⟨χ', f⟩ : ∃ χ' : _ →* G, ∀ σ, χ' (π σ) = χ σ := ⟨π.liftOfSurjective s ⟨χ, k.le⟩, by simp⟩
  have i {a b} (e : χ a = χ b) : (a.1 : D ⧸ K) = b.1 := congrArg Subtype.val (π.eq_iff.2 (k.ge (χ.eq_iff.1 e)))
  have cπ : Continuous π := (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _
  refine h Δ' χ' ((cπ.isClosedMap.isQuotientMap cπ s).continuous_iff.2 (c.congr fun _ => (f _).symm))
    (fun g => let ⟨σ, _, e⟩ := x.ge (mem_top g); ⟨_, (f σ).trans e⟩) θ e (fun σ m => ?_) r l ((Δ'.ram_le r).antisymm fun σ m => ?_) ?_
  · obtain ⟨σ, rfl⟩ := u σ
    exact mul_inv_eq_iff_eq_mul.1 (i (t ⟨σ, m⟩ ⟨_, Normal.conj_mem inferInstance σ m θ⟩ rfl))
  · obtain ⟨σ, rfl⟩ := u σ
    obtain ⟨τ, n, e⟩ := x.ge (mem_top (χ ⟨σ, m⟩))
    exact (ram r).le ⟨τ, n, i e⟩
  · rw [← ram, Subgroup.map_eq_bot_iff]; exact fun σ m => i (a := ⟨σ, m.1⟩) ((y (x := ⟨σ, m.1⟩) m).trans χ.map_one.symm)

theorem stepanov_subquotient (n : 10 ^ 4 ≤ N) (h : Finite G → 3 * N / 2 < Nat.card G) : ∃ ε > 0,
    ∀ ⦃F D : Type⦄ [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D] ⦃S : Scaling F D⦄
      (Δ : Disc S), Δ.Plain → ∀ J ≤ Δ.ram 0, IsOpen (J : Set D) → ∀ χ : J →* G, Continuous χ → ∀ θ ∈ Subgroup.normalizer (J : Set D), expo θ = N →
        (∀ a b : J, b = θ * a * θ⁻¹ → χ b = χ a) → ∀ r ≥ 1, ((up Δ.ram J r).subgroupOf J).map χ = ⊤ → ¬(up Δ.ram J (r + ε)).subgroupOf J ≤ χ.ker := by
  obtain ⟨ε, p, h⟩ := Stepanov.quotient G n h
  refine ⟨ε, p, fun F D _ _ _ _ _ _ _ S Δ plain J le o χ c θ norm e t r l x y => ?_⟩
  let D' := J ⊔ zpowers θ
  have z : pos θ ≠ 0 := fun z => by linarith [discExp_eq_one_iff_pos_eq_zero.2 z]
  have m : θ ∈ D' := mem_sup_right (mem_zpowers θ)
  have o' : IsOpen (D' : Set D) := isOpen_mono le_sup_left o
  have := Scaled.finiteIndex_of_isOpen D' o' m z; have := D'.isClosed_of_isOpen o'
  have u := ScaledHom.isOpenEmbedding_subtype D'
  have := Scaled.Discrete.comap (.subtype D')
  obtain ⟨Δ'⟩ := Δ.nonempty_comp u
  obtain ⟨plain, ram⟩ := plain.subgroup (Δ' := Δ') _ u <| by
    rw [PreDisc.crossing, Δ.green_comp u (fun _ => rfl) Δ' (by simp [Point.depth]), Measure.restrict_smul, PreDisc.crossing, u.measurableEmbedding.comap_restrict]
    congr 2; ext; simp
  have mem {σ : D'} : σ ∈ inertia D' ↔ σ.1 ∈ J := by
    obtain ⟨a, m, _, ⟨k, rfl⟩, e⟩ := (mem_sup_iff (zpowers_le.2 norm)).1 σ.2
    exact ⟨by simp +contextual [← e, (le m).1, z, m], fun m => (le m).1⟩
  rw [show (inertia D').map (ScaledHom.subtype D' : D' →* D) = J from
    le_antisymm (map_le_iff_le_comap.2 fun _ => mem.1) fun σ m => ⟨⟨σ, mem_sup_left m⟩, mem.2 m, rfl⟩] at ram
  let π : inertia D' →* J := (D'.subtype.comp (inertia D').subtype).codRestrict _ fun σ => mem.1 σ.2
  refine h Δ' plain (χ.comp π) (c.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)) ?_ ⟨θ, m⟩ e
    (fun a b e => t _ _ (congrArg Subtype.val e)) r l (top_unique (x.ge.trans ?_)) fun σ m => y ((ram _).le ⟨σ, m, rfl⟩)
  · have k : D' ≤ normalizer (χ.ker.map J.subtype) := sup_le (by simpa [normalizer_eq_top, ← MonoidHom.range_eq_map] using χ.ker.le_normalizer_map J.subtype) <|
      zpowers_le.2 <| mem_normalizer_iff.2 fun σ => ⟨fun ⟨a, m, e⟩ => e ▸ ⟨⟨_, conj_mem norm a.2⟩, (t a _ rfl).trans m, rfl⟩,
        fun ⟨a, m, e⟩ => ⟨⟨σ, (mem_normalizer_iff.1 norm σ).2 (e ▸ a.2)⟩, (t ⟨σ, _⟩ a e).symm.trans m, rfl⟩⟩
    convert (normal_subgroupOf_iff_le_normalizer ((map_subtype_le _).trans le_sup_left)).2 k
    exact le_antisymm (map_le_iff_le_comap.2 fun σ m => ⟨π σ, m, rfl⟩) fun σ ⟨a, m, e⟩ =>
      ⟨⟨σ, mem.2 (show D'.subtype σ ∈ J from e ▸ a.2)⟩, (congrArg χ (Subtype.ext e.symm)).trans m, rfl⟩
  · rintro _ ⟨⟨_, k⟩, m, rfl⟩
    obtain ⟨σ, m, rfl⟩ := (ram r).ge m
    exact ⟨⟨σ, mem.2 k⟩, ‹_›, rfl⟩

end QuaternionForms
