import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.SheetPatterns
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.SheetRelations
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.PolesAndAgreement

noncomputable section

open Function MeasureTheory FontaineMazurTheory.Traces FontaineMazurTheory.Registers FontaineMazurTheory.Character
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Fine

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {K : Type} [Group K] {𝒮 : Set (K → RealFiltration G.Sub)}
  {I : Type} {S : Scale I} {A B C R : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)] [∀ i, AddCommGroup (C i)] [∀ i, Finite (C i)]
  [∀ i, AddCommGroup (R i)] [∀ i, Finite (R i)] {ι : ∀ i, A i →+ B i} {ε ε' : ℝ}

namespace IsSteady

variable (h : IsSteady 𝒮) {Z : K → ∀ i, G.points.Point (B i)} (near : ∀ i, NearSteady 𝒮 ε (Z · i))
include h near

theorem arrow {W : K → ∀ i, G.points.Point (C i)} (near' : ∀ i, NearSteady 𝒮 ε' (W · i)) {θ : ∀ i, B i → C i}
    (one : S.Arrow (P := fun _ => G.points) θ (Z 1) (W 1)) (k : K) : S.Arrow (P := fun _ => G.points) θ (Z k) (W k) :=
  (one.short.add (S.short_const (2 * (ε + ε' + (ε + ε'))))).arrow fun i => by
    have sum := (near i).sum h (near' i)
    simp only [Points.shearDist_eq]
    exact (sum.relabel h (shearBy (θ i))).dist_le h sum k 1

theorem isApproxSubgroupOn (one : S.IsCrudeSubgroupOn (P := fun _ => G.points) ι (Z 1)) (k : K) :
    S.IsCrudeSubgroupOn (P := fun _ => G.points) ι (Z k) :=
  ⟨h.arrow (Z := fun _ _ => 0) (fun _ => .zero h) near one.zero k, h.arrow near near one.self k,
    h.arrow (W := fun _ _ => G.points.neg _) near (fun _ => .block h _) one.neg k⟩

variable (E : Elements S fun _ => G.points.innerPairing) [a : S.Moderate A]
  (one : S.IsCrudeSubgroupOn (P := fun _ => G.points) ι (Z 1)) (inj : ∀ i, Injective (ι i))
include one inj

theorem dim_inf_ker (f : ∀ i, A i →+ C i) (k : K) :
    E.dim (E.groupOn (Z k) ι ⊓ (E.map f).ker) = E.dim (E.groupOn (Z 1) ι ⊓ (E.map f).ker) := by
  rw [E.dim_groupOn_inf_ker (h.isApproxSubgroupOn near one k) inj, E.dim_groupOn_inf_ker one inj]
  refine E.value_eq ((S.short_const (2 * ε)).mul (g := fun i => ‖G.points.subgroupPointNoise ((f i).ker.map (ι i))‖)
    (a.bounded.mono fun i => ?_)) fun i => ?_
  · rw [Points.norm_subgroupPointNoise_sq, AddSubgroup.card_map_of_injective (inj i)]
    exact Scale.log_natCast_mono (Finite.card_subtype_le _)
  · have := (NearSteady.noise_nearSteady_fibrePoint h (QuotientAddGroup.mk' ((f i).ker.map (ι i)))).inner_le h (near i)
    simp only [Points.innerPairing_pair, Points.subgroupPointNoise_eq, abs_sub_le_iff]
    constructor <;> linarith [this k 1, this 1 k]

theorem dim_groupOn (k : K) : E.dim (E.groupOn (Z k) ι) = E.dim (E.groupOn (Z 1) ι) := by
  have top : (E.map fun i => (0 : A i →+ A i)).ker = ⊤ := by ext; simp
  simpa only [top, inf_top_eq] using h.dim_inf_ker near E one inj (fun i => (0 : A i →+ A i)) k

end IsSteady

variable (E : Elements S fun _ => G.points.innerPairing)

variable (𝒮) in
inductive IsPattern (X : K → AddSubgroup (E.El C)) : Prop
  | mk {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]
    [S.Moderate A] (ι : ∀ i, A i →+ B i) (Z : K → ∀ i, G.points.Point (B i)) (π : ∀ i, A i →+ C i) {ε : ℝ}
    (near : ∀ i, NearSteady 𝒮 ε (Z · i)) (one : S.IsCrudeSubgroupOn (P := fun _ => G.points) ι (Z 1))
    (inj : ∀ i, Injective (ι i)) (eq : ∀ k, X k = (E.groupOn (Z k) ι).map (E.map π))

namespace IsPattern

variable {E} [S.Moderate C] (h : IsSteady 𝒮) {X Y : K → AddSubgroup (E.El C)}
include h

theorem dim_eq (p : IsPattern 𝒮 E X) (k : K) : E.dim (X k) = E.dim (X 1) := by
  obtain ⟨ι, Z, π, near, one, inj, eq⟩ := p
  have := h.isApproxSubgroupOn near one k
  rw [eq, eq]
  linarith [E.dim_map_add (E.groupOn (Z k) ι) (E.map π), E.dim_map_add (E.groupOn (Z 1) ι) (E.map π),
    h.dim_inf_ker near E one inj π k, h.dim_groupOn near E one inj k]

theorem bot : IsPattern (C := C) 𝒮 E fun _ => ⊥ :=
  ⟨fun i => .id (C i), fun _ _ => 0, fun _ => .id _, fun _ => .zero h, Scale.isCrudeSubgroup_zero.on _, fun _ => injective_id,
    fun _ => by rw [E.groupOn_id, E.group_zero, AddSubgroup.map_bot]⟩

theorem sup (p : IsPattern 𝒮 E X) (q : IsPattern 𝒮 E Y) : IsPattern 𝒮 E fun k => X k ⊔ Y k := by
  obtain ⟨ι, Z, π, near, one, inj, eq⟩ := p
  obtain ⟨ι', Z', π', near', one', inj', eq'⟩ := q
  refine ⟨_, fun k i => G.points.sum (Z k i) (Z' k i), fun i => (π i).coprod (π' i),
    fun i => (near i).sum h (near' i), one.sum one', fun i => (inj i).prodMap (inj' i), fun k => ?_⟩
  rw [Elements.groupOn, E.group_sum_of_arrow (h.isApproxSubgroupOn near one k).self (h.isApproxSubgroupOn near' one' k).self]
  ext y; simp [eq, eq', AddSubgroup.mem_sup, E.exists_pair, and_assoc]

theorem finsetSup {J : Type} (s : Finset J) {X : J → K → AddSubgroup (E.El C)} (p : ∀ j, IsPattern 𝒮 E (X j)) :
    IsPattern 𝒮 E fun k => s.sup (X · k) := by
  induction s using Finset.cons_induction with
  | empty => exact bot h
  | cons a s _ ih => simpa only [Finset.sup_cons] using (p a).sup h ih

end IsPattern

structure Multiplies (mul : ∀ i, ℂ → R i → R i) (M : ℂ →+ E.El R →+ E.El R) : Prop where
  isDef : ∀ c, E.IsDefHom (M c)
  map_mul : ∀ a b z, M (a * b) z = M a (M b z)
  crude : ∀ c, S.IsCrudeSubgroup₂ (P := fun _ => G.points) fun i => G.points.noise fun z : R i × R i => z.2 - mul i c z.1
  group_eq : ∀ c, (E.group fun i => G.points.noise fun z : R i × R i => z.2 - mul i c z.1) = E.graph (M c)

variable {E} [S.Moderate A] [S.Moderate R] {mul : ∀ i, ℂ → R i → R i} {M : ℂ →+ E.El R →+ E.El R}
  {Y : K → ∀ i, G.points.Point (B i × R i)} {l : ∀ i, G.points.Point (A i × R i)} {e : I → ℝ}
  {σ : ∀ i, K → A i →+ A i}

theorem Multiplies.exists_vectors (m : Multiplies E mul M) (h : IsSteady 𝒮) (near : ∀ i, NearSteady 𝒮 ε (Y · i))
    (small : S.Small e) (inj : ∀ i, Injective (ι i)) (σ_one : ∀ i a, σ i 1 a = a)
    (σ_mul : ∀ i k κ a, σ i k (σ i κ a) = σ i (k * κ) a) (vector : ∀ i, IsVectorUpTo (e i) (ι i) (Y 1 i))
    (form : ∀ i, IsFormUpTo (e i) (l i)) (pole : ∀ i, vectorPole G.points.innerPairing (ι i) (Y 1 i) ≤ e i)
    (pole' : ∀ i, formPole G.points.innerPairing (l i) ≤ e i) :
    ∃ (u : K → E.El R →+ E.El A) (L : E.El A →+ E.El R), (∀ k, E.IsDefHom (u k)) ∧ E.IsDefHom L ∧
      (∀ k b, (E.value fun i => Real.log (Nat.card (R i)) -
        agreement G.points.innerPairing ((ι i).comp (σ i k)) (Y k i) (l i) (mul i b)) = E.rank (L.comp (u k) - M b)) ∧
      ∀ {J : Type} (s : Finset J) (k : J → K) (b : J → ℂ) κ,
        E.dim (E.valued s (fun j => u (k j * κ)) fun j => M (b j)) =
          E.dim (E.valued s (fun j => u (k j)) fun j => M (b j)) := by
  have := m.isDef
  have one := small.isApproxSubgroupOn_of_upTo (P := fun _ => G.points) vector
  have crude := h.isApproxSubgroupOn near one
  have inj' (i) : Injective ((ι i).prodMap (.id (R i))) := (inj i).prodMap injective_id
  have hl := (small.isApproxSubgroupOn_of_upTo (P := fun _ => G.points) form).isCrudeSubgroup fun _ => surjective_id
  obtain ⟨L, hL, graph⟩ := E.exists_eq_graph (E.group l)
    (by rw [← E.groupOn_id]; exact E.le_dim_groupOn small form fun _ => injective_id)
    ((E.value_formPole hl).ge.trans (E.value_nonpos (small.mono pole')))
  choose v hv mem using fun k => E.exists_hom_of_dim (E.groupOn (Y k) fun i => (ι i).prodMap (.id (R i))) E.snd E.fst
    ((E.le_dim_groupOn small vector inj').trans (h.dim_groupOn near E one inj' k).ge)
    ((h.dim_inf_ker near E one inj' (fun _ => .snd _ _) k).trans_le
      ((E.value_vectorPole one inj).ge.trans (E.value_nonpos (small.mono pole))))
    (by simp +contextual [E.forall_pair])
  replace mem (k f z) : E.pair (E.map ι f) z ∈ E.group (Y k) ↔ v k z = f := by simpa using mem k (E.pair f z)
  have mul' (k κ) (f : E.El A) : E.map (σ · k) (E.map (σ · κ) f) = E.map (σ · (k * κ)) f :=
    E.map_map _ (σ_mul · k κ) f
  have one' (f : E.El A) : E.map (σ · 1) f = f := by rw [E.map_congr (g := fun _ => .id _) σ_one, E.id_map]
  refine ⟨fun k => (E.map (σ · k⁻¹)).comp (v k), L, inferInstance, hL, fun k b => ?_, fun s k b κ => ?_⟩
  · have twisted := (crude k).of_range (fun i => ((ι i).comp (σ i k)).prodMap (.id (R i)))
      fun i a => ⟨(σ i k a.1, a.2), rfl⟩
    rw [E.value_sub, E.value_agreement twisted (fun i => (inj i).comp
      (LeftInverse.injective (g := σ i k⁻¹) fun a => by simp [σ_mul, σ_one])) hl (m.crude b) (m.group_eq b),
      E.dim_agreeing _ _ _ ((E.map (σ · k⁻¹)).comp (v k)) L _ graph]
    · exact sub_sub_cancel ..
    · intro f z
      simp only [Elements.mem_groupOn, E.prodMap_map, E.comp_map, E.fst_pair, E.snd_pair, E.id_map, mem]
      exact ⟨fun e => by simp [e, mul', one'], fun e => by simp [← e, mul', one']⟩
  · have pattern (k : K) (b) : IsPattern 𝒮 E fun κ => (E.both ((E.map (σ · k⁻¹)).comp (v (k * κ))) (M b)).range := by
      refine ⟨fun i => ((ι i).prodMap (.fst (R i) (R i))).prod (.snd _ _),
        fun κ i => G.points.sum (Y (k * κ) i) (G.points.noise fun z : R i × R i => z.2 - mul i b z.1),
        fun i => (σ i k⁻¹).prodMap (.snd _ _), fun i => ((near i).translate h k).sum h (.noise_nearSteady_fibrePoint h _),
        ((crude _).sum ((m.crude b).on fun _ => .id _)).of_range _ fun i a => ⟨((a.1, a.2.1), a.2), rfl⟩,
        fun i a b e => Prod.ext (inj i congr($e.1.1)) congr($e.2), fun κ => ?_⟩
      rw [Elements.groupOn, E.group_sum_of_arrow (crude _).self (m.crude b).self, m.group_eq]
      ext y; simp [E.exists_pair, mem, and_assoc]
    have := (IsPattern.finsetSup h s fun j => pattern (k j) (b j)).dim_eq h κ
    simp only [mul_one] at this
    refine Eq.trans ?_ this
    rw [← E.dim_map _ (E.map fun i => (σ i κ).prodMap (.id (R i))) (E.forall_pair.2 fun f z _ e => by
      simpa [mul', one'] using congrArg (E.map fun i => (σ i κ⁻¹).prodMap (.id (R i))) e)]
    congr 1
    ext y
    simp only [AddSubgroup.mem_map, mem_sup_range, exists_exists_eq_and, map_sum]
    simp [mul']

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsHaarMeasure]

theorem exists_measurable_of_isCompact {T : ℕ → Set (K × ℂ)} (compact : ∀ j, IsCompact (T j))
    (unique : ∀ {i j k b c}, (k, b) ∈ T i → (k, c) ∈ T j → b = c) :
    ∃ F : K → ℂ, Measurable F ∧ ∀ j k b, (k, b) ∈ T j → F k = b := by
  have (k : K) : ∃ c, (∀ j b, (k, b) ∈ T j → c = b) ∧ ((∀ j b, (k, b) ∉ T j) → c = 0) := by
    by_cases! h : ∃ j b, (k, b) ∈ T j
    · obtain ⟨j, b, h⟩ := h
      exact ⟨b, fun _ _ => unique h, fun n => (n j b h).elim⟩
    · exact ⟨0, by simp [h]⟩
  choose F eq zero using this
  have meas {s : Set ℂ} (hs : IsClosed s) : MeasurableSet (⋃ j, Prod.fst '' (T j ∩ Prod.snd ⁻¹' s)) :=
    .iUnion fun j => (((compact j).inter_right (hs.preimage continuous_snd)).image continuous_fst).measurableSet
  refine ⟨F, measurable_of_isClosed fun s hs => ?_, fun j k => eq k j⟩
  convert (meas hs).union ((meas isClosed_univ).compl.inter (.const (0 ∈ s))) using 1
  ext k
  have := eq k
  have := zero k
  simp; grind

theorem Multiplies.exists_reading_matrixCoefficient (m : Multiplies E mul M) (detects : ∀ f, E.value f ≤ 0 ↔ S.Small f)
    (archimedean : ∀ f : I → ℝ, (∀ n : ℕ, S.Small fun i => n * f i - Real.log (Nat.card (A i))) → S.Small f)
    {s : ℕ} (big : E.entropy A < (s + 1) * E.rank (M 1)) (h : IsSteady 𝒮) (near : ∀ i, NearSteady 𝒮 ε (Y · i))
    (small : S.Small e) (inj : ∀ i, Injective (ι i)) (σ_one : ∀ i a, σ i 1 a = a)
    (σ_mul : ∀ i k κ a, σ i k (σ i κ a) = σ i (k * κ) a) (vector : ∀ i, IsVectorUpTo (e i) (ι i) (Y 1 i))
    (form : ∀ i, IsFormUpTo (e i) (l i)) (pole : ∀ i, vectorPole G.points.innerPairing (ι i) (Y 1 i) ≤ e i)
    (pole' : ∀ i, formPole G.points.innerPairing (l i) ≤ e i) {D : K → ℂ → I → ℝ}
    (hD : ∀ k b, D k b = fun i => Real.log (Nat.card (R i)) -
      agreement G.points.innerPairing ((ι i).comp (σ i k)) (Y k i) (l i) (mul i b))
    {T : ℕ → Set (K × ℂ)} (compact : ∀ j, IsCompact (T j)) {c : ℝ}
    (accepts : ∀ {j k b}, (k, b) ∈ T j → S.Small (D k b) ∧ ‖b‖ ≤ c) (ae : ∀ᵐ k ∂μ, ∃ j b, (k, b) ∈ T j) :
    ∃ f : K → ℂ, Continuous f ∧ Module.rank ℂ (translates f) ≤ s ∧ ∀ k b, S.Small (D k b) ↔ b = f k := by
  obtain ⟨u, L, _, _, value, inv⟩ := m.exists_vectors h near small inj σ_one σ_mul vector form pole pole'
  have := m.isDef
  simp only [← hD] at value
  have iff (k b) : S.Small (D k b) ↔ L.comp (u k) = M b := by rw [← detects, value, E.rank_nonpos_iff, sub_eq_zero]
  have unique {k b b'} (hb : S.Small (D k b)) (hb' : S.Small (D k b')) : b = b' := by
    rw [iff] at hb hb'
    by_contra ne
    have : M 1 = 0 := by ext z; rw [← inv_mul_cancel₀ (sub_ne_zero.2 ne), m.map_mul, map_sub, ← hb, ← hb']; simp
    rw [this, E.rank_zero, mul_zero, ← E.dim_top] at big
    exact big.not_ge (E.dim_nonneg _)
  obtain ⟨F, meas, hF⟩ := exists_measurable_of_isCompact compact fun a b => unique (accepts a).1 (accepts b).1
  obtain ⟨f, cont, rank, le⟩ := E.exists_reading_infinitesimal_rank u L M m.map_mul inv big meas (C := c) <| ae.mono fun k ⟨j, b, mem⟩ => by
    rw [hF j k b mem]
    exact (accepts mem).imp_left fun h => DFunLike.congr_fun ((iff k b).1 h)
  have good (k) : S.Small (D k (f k)) := archimedean _ fun n => by
    rw [← detects, E.value_sub, E.value_const_mul, value, map_natCast, sub_nonpos]; exact le k n
  exact ⟨f, cont, rank, fun k b => ⟨(unique · (good k)), (· ▸ good k)⟩⟩

end FontaineMazurTheory.Fine
