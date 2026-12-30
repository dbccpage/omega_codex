import Gln.GaussianModel.SteinbergRankThree.Labels.NormalBasis.Additivity

namespace SteinbergRankThree.NormalBasis
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory Set Lin.Map

variable {Γ H : Type} [MeasurableSpace H] {Ω : Lin} [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {μ : Measure H} {e : Set H → Ω.Map Unit Unit}

theorem exists_section [Complete Ω] (h : (⊤ : SubField Ω).Rich) (t : Ω.Map ι κ) : ∃ u : Ω.Map κ ι, rk (t.comp u - 1).range ≤ exc ⊤ t.range := by
  obtain ⟨C, -, i⟩ := h.exists_isCompl (X := t.ker) auxiliaryOperator_top
  have r {x y} : (t.graph.relSymm ⊓ C.comap .snd).Rel y x ↔ t x = y ∧ x ∈ C := and_congr (by simp : t.graph.relSymm.Rel y x ↔ _) (by simp [Lin.Sub.comap])
  obtain ⟨u, -, l, -⟩ := h.exists_extension (R := t.graph.relSymm ⊓ C.comap .snd) trivial (by rw [← i.inf_eq_bot]; ext; rw [mem_comap_inr, r]; simp)
  have : t.range ≤ (t.comp u - 1).ker := by
    rw [image_le_iff, ← i.sup_eq_top]
    exact sup_le (fun x m => by simp_all) fun x m => by simp [rel_graph.1 (l (r.2 ⟨rfl, m⟩))]
  exact ⟨u, by rw [excess_of_ge₂ le_top, rk_top]; linarith [rk_mono this, (t.comp u - 1).rk_ker_add_range]⟩

theorem exists_through [Complete Ω] (h : (⊤ : SubField Ω).Rich) (N N' : Ω.Sub ι) (E : Ω.Sub κ) :
    ∃ t : Ω.Map ι κ, (∀ x ∈ N, t x = 0) ∧ t.range ≤ E ∧ rk (t.image N') = min (exc N' N) (rk E) := by
  obtain ⟨C, -, i⟩ := h.exists_isCompl (X := N) auxiliaryOperator_top
  obtain ⟨f, -, l, r⟩ := h.exists_general_map (Y := fun _ : Unit => (projAlong i.symm).image N') (F := E) (fun _ => auxiliaryOperator_top) trivial
  exact ⟨f.comp (projAlong i.symm), fun x m => by simp [(projAlong_eq_zero i.symm).2 m], le_trans (by simpa using f.image_mono le_top) l,
    by rw [Lin.Map.image_comp, r (), rk_image, ker_projAlong]⟩

section
variable (c : IsCut (fun a : Ω.Map Unit Unit => rk a.range) μ e) {Z Z' : Set H}
include c

theorem cut_null (m : MeasurableSet Z) (z : μ Z = 0) : e Z = 0 := by
  have : (e Z).range = ⊥ := by simpa [Measure.real, z] using c.rank_eq m
  exact Lin.Map.ext fun x => Lin.Sub.mem_bot.1 (this ▸ by simp)

theorem cut_compl (m : MeasurableSet Z) : e Zᶜ = 1 - e Z := by
  rw [eq_sub_iff_add_eq, ← c.union m.compl m disjoint_compl_left, compl_union_self, c.univ]

theorem cut_cut (m : MeasurableSet Z) (m' : MeasurableSet Z') (x) : e Z (e Z' x) = e (Z ∩ Z') x := by rw [c.inter m m']; rfl

theorem sum_cut {α : Type} [Fintype α] {π : H → α} (m : ∀ s, MeasurableSet (π ⁻¹' s)) : ∑ a, e (π ⁻¹' {a}) = 1 := by
  suffices ∀ s : Finset α, ∑ a ∈ s, e (π ⁻¹' {a}) = e (π ⁻¹' s) by simp [this, c.univ]
  intro s
  induction s using Finset.cons_induction with
  | empty => simp [cut_null c]
  | cons a s n ih => rw [Finset.sum_cons, ih, ← c.union (m _) (m _) (.preimage _ (by simpa)), Finset.coe_cons]; rfl

end

variable [Group Γ] [MulAction Γ H]

variable (μ) in
structure Frame (ρ : Γ → SitedFieldEmbedding Ω Ω) (ε : ℝ) where
  n : ℕ
  N : Set H → Ω.Sub (Fin n × Unit)
  t : Ω.Map (Fin n × Unit) Unit
  u : Ω.Map Unit (Fin n × Unit)
  map (γ Z Z') : μ.restrict Z' ≤ (μ.restrict Z).map (γ • ·) → N Z ≤ ρ γ (N Z')
  corank (Z) : exc ⊤ (N Z) ≤ μ.real Z
  inverse : rk (t.comp u - 1).range ≤ ε

variable [TopologicalSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [ContinuousConstSMul Γ H]
  [Complete Ω] [IsProbabilityMeasure μ] {k : SubField Ω} {ρ : Γ → SitedFieldEmbedding Ω Ω}

theorem exists_frame (h : Separates H k ρ) (d : ∃ g : H, Dense (MulAction.orbit Γ g)) (c : IsCut (fun a : Ω.Map Unit Unit => rk a.range) μ e)
    {β : Type} [Finite β] {Z : β → Set H} (mZ : ∀ b, MeasurableSet (Z b)) {ε : ℝ} (p : 0 < ε) :
    ∃ F : Frame μ ρ ε, ∀ b, F.N (Z b) ≤ ((e (Z b)).comp F.t).ker := by
  obtain ⟨α, _, _, π, m, sat⟩ : ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (π : H → α), (∀ s, MeasurableSet (π ⁻¹' s)) ∧ ∀ b, ∃ s, Z b = π ⁻¹' s :=
    ⟨β → Prop, .ofFinite _, inferInstance, fun g b => g ∈ Z b, fun s => measurable_pi_iff.2 (fun b => (mZ b).mem) s.toFinite.measurableSet,
      fun b => ⟨{a | a b}, rfl⟩⟩
  have p' : 0 < ε / Fintype.card α := by positivity
  obtain ⟨n, N, anti, map, corank, large⟩ := exists_kernels μ h d (fun a => m {a}) p'
  choose f kill into r using fun a => exists_through h.top_rich_of_separates (N (π ⁻¹' {a})) (N (π ⁻¹' {a})ᶜ) (e (π ⁻¹' {a})).range
  obtain ⟨u, l⟩ := exists_section h.top_rich_of_separates (∑ a, f a)
  refine ⟨⟨n, N, ∑ a, f a, u, map, corank, l.trans ?_⟩, fun b x o => ?_⟩
  · have near (a) : exc (e (π ⁻¹' {a})).range (∑ a, f a).range ≤ ε / Fintype.card α := by
      have : (f a).image (N (π ⁻¹' {a})ᶜ) ≤ (∑ a, f a).range := image_le_iff.2 fun x o => Lin.Map.mem_preimage.2 <| Lin.Map.mem_image.2
        ⟨x, trivial, by rw [Lin.Map.sum_apply]; exact Fintype.sum_eq_single a fun b n => kill b x (anti (by rintro g rfl; exact n) o)⟩
      grw [← this, excess_of_ge₂ (((f a).image_mono le_top).trans (into a)), r, c.rank_eq (m _), sub_le_comm]
      exact le_min (large a) (by linarith)
    have sum (s : Finset α) : exc (∑ a ∈ s, e (π ⁻¹' {a})).range (∑ a, f a).range ≤ ∑ _ ∈ s, ε / Fintype.card α := by
      induction s using Finset.cons_induction with
      | empty => simp [exc]
      | cons a s n ih => grw [Finset.sum_cons, Finset.sum_cons, Lin.Map.range, image_add_le, excess_sup_le₂]; exact add_le_add (near a) ih
    simpa [sum_cut c m, mul_div_cancel₀] using sum .univ
  · obtain ⟨s, q⟩ := sat b
    simp only [q] at o
    simp only [Lin.Map.mem_preimage, comp_apply, Lin.Map.sum_apply, map_sum, Lin.Sub.mem_bot, q]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases i : a ∈ s
    · rw [kill a x (anti (Set.preimage_mono (by simpa)) o), map_zero]
    · obtain ⟨y, -, q⟩ := Lin.Map.mem_image.1 (into a (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩))
      rw [← q, cut_cut c (m _) (m _), ← preimage_inter, inter_singleton_eq_empty.2 i]; simp [cut_null c]

end SteinbergRankThree.NormalBasis
