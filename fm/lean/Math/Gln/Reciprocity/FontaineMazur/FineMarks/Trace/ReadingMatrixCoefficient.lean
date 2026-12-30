import Gln.Reciprocity.FontaineMazur.Character.Trace.Defs

noncomputable section

open MeasureTheory Filter Set Submodule FontaineMazurTheory.Character

namespace FontaineMazurTheory.Fine

theorem rank_span_range_le {ι V : Type} [AddCommGroup V] [Module ℂ V] {T : ι → V} {s : ℕ}
    (h : ∀ m (k : Fin m → ι), LinearIndependent ℂ (T ∘ k) → m ≤ s) :
    Module.rank ℂ (span ℂ (range T)) ≤ s := by
  obtain ⟨κ, a, -, eq, ind⟩ := exists_linearIndependent' ℂ T
  rw [← eq, rank_span ind]
  refine Cardinal.mk_range_le.trans (Cardinal.card_le_of fun t => ?_)
  exact h _ (fun j => a (t.equivFin.symm j))
    (ind.comp _ (Subtype.val_injective.comp t.equivFin.symm.injective))

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsHaarMeasure]

theorem coeFn_sum_smul {ι : Type} (t : Finset ι) (c : ι → ℂ) (g : ι → Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, (∑ j ∈ t, c j • g j) x = ∑ j ∈ t, c j * g j x := by
  classical
  induction t using Finset.induction with
  | empty => filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x h using h
  | insert a t ha ih =>
    filter_upwards [ih, Lp.coeFn_add (c a • g a) (∑ j ∈ t, c j • g j), Lp.coeFn_smul (c a) (g a)]
      with x h₁ h₂ h₃
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h₂, Pi.add_apply, h₁, h₃]; rfl

theorem ae_mul_left {p : K → Prop} (h : ∀ᵐ x ∂μ, p x) (k : K) : ∀ᵐ x ∂μ, p (k * x) :=
  (measurePreserving_mul_left μ k).quasiMeasurePreserving.ae h

theorem exists_continuous_ae_eq {F : K → ℂ} (meas : Measurable F) (hF : MemLp F 2 μ) {s : ℕ}
    (dep : ∀ m (k : Fin m → K), s < m → ∃ c ≠ (0 : Fin m → ℂ), ∀ᵐ x ∂μ, ∑ j, c j * F (k j * x) = 0) :
    ∃ f, Continuous f ∧ F =ᵐ[μ] f := by
  let g : C(K, C(K, K)) := ContinuousMap.curry ⟨fun x : K × K => x.1 * x.2, continuous_mul⟩
  let T (k : K) : Lp ℂ 2 μ := Lp.compMeasurePreserving (g k) (measurePreserving_mul_left μ k) (hF.toLp F)
  have cont : Continuous T := continuous_const.compMeasurePreservingLp g.continuous _ (by simp)
  have coe (k : K) : ∀ᵐ x ∂μ, T k x = F (k * x) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (hF.toLp F) (measurePreserving_mul_left μ k),
      ae_mul_left hF.coeFn_toLp k] with x h h' using h.trans h'
  have le : Module.rank ℂ (span ℂ (range T)) ≤ s := rank_span_range_le fun m k ind => by
    by_contra! lt
    obtain ⟨c, ne, h⟩ := dep m k lt
    refine ne (funext (Fintype.linearIndependent_iff.1 ind c (Lp.eq_zero_iff_ae_eq_zero.2 ?_)))
    filter_upwards [h, coeFn_sum_smul .univ c (T ∘ k), ae_all_iff.2 fun j => coe (k j)] with x h₁ h₂ h₃
    rw [h₂]; simpa only [Function.comp, h₃, Pi.zero_apply] using h₁
  have : Module.Finite ℂ (span ℂ (range T)) :=
    Module.rank_lt_aleph0_iff.1 (le.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℂ (span ℂ (range T))) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨a, ha, eq⟩ : ∃ a : Fin n → K → ℂ, (∀ j, Continuous (a j)) ∧ ∀ k, T k = ∑ j, a j k • (b j).1 := by
    refine ⟨fun j k => b.coord j ⟨T k, subset_span ⟨k, rfl⟩⟩,
      fun j => (b.coord j).continuous_of_finiteDimensional.comp (cont.subtype_mk _), fun k => ?_⟩
    simpa only [coe_sum, coe_smul, Module.Basis.coord_apply] using
      congrArg Subtype.val (b.sum_repr ⟨T k, subset_span ⟨k, rfl⟩⟩).symm
  have all : ∀ᵐ k ∂μ, ∀ᵐ x ∂μ, F (k * x) = ∑ j, a j k * (b j).1 x := .of_forall fun k => by
    filter_upwards [coe k, coeFn_sum_smul .univ (a · k) fun j => (b j).1] with x h₁ h₂
    rw [← h₁, ← h₂, eq]
  rw [Measure.ae_ae_comm (p := fun k x => F (k * x) = ∑ j, a j k * (b j).1 x)
    (measurableSet_eq_fun (meas.comp measurable_mul) (Finset.measurable_sum _ fun j _ =>
    ((ha j).measurable.comp measurable_fst).mul ((Lp.stronglyMeasurable _).measurable.comp measurable_snd)))] at all
  obtain ⟨x, hx⟩ := all.exists
  refine ⟨fun k => ∑ j, a j (k * x⁻¹) * (b j).1 x, by fun_prop, ?_⟩
  filter_upwards [(quasiMeasurePreserving_mul_right μ x⁻¹).ae hx] with k h
  simpa using h

theorem exists_coefficient {Reads : K → ℂ → Prop} {F : K → ℂ} (meas : Measurable F) {C : ℝ}
    (hF : ∀ᵐ k ∂μ, Reads k (F k) ∧ ‖F k‖ ≤ C) (Ann : ∀ m, (Fin m → K) → Submodule ℂ (Fin m → ℂ))
    (mem : ∀ m k κ b, (∀ j, Reads (k j * κ) (b j)) → b ∈ Ann m k) {s : ℕ}
    (le : ∀ m k, Ann m k = ⊤ → m ≤ s) :
    ∃ f : K → ℂ, Continuous f ∧ Module.rank ℂ (translates f) ≤ s ∧
      (∀ᵐ k ∂μ, Reads k (f k)) ∧ ∀ m k, (fun j => f (k j)) ∈ Ann m k := by
  have form (m k) (lt : s < m) : ∃ c ≠ (0 : Fin m → ℂ), ∀ b ∈ Ann m k, ∑ j, c j * b j = 0 := by
    obtain ⟨l, ne, ker⟩ := (Ann m k).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 fun h => (le m k h).not_gt lt)
    have eq (b : Fin m → ℂ) : l b = ∑ j, l (fun i => if j = i then 1 else 0) * b j := by
      rw [l.pi_apply_eq_sum_univ]; simp only [smul_eq_mul, mul_comm]
    refine ⟨fun j => l fun i => if j = i then 1 else 0, fun h => ne (LinearMap.ext fun b => ?_),
      fun b hb => (eq b).symm.trans (ker hb)⟩
    rw [eq]; exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (congrFun h j) _
  have mem' {F : K → ℂ} (h : ∀ᵐ k ∂μ, Reads k (F k)) (m k) : ∀ᵐ x ∂μ, (fun j => F (k j * x)) ∈ Ann m k :=
    (ae_all_iff.2 fun j => ae_mul_left h (k j)).mono fun x => mem m k x _
  obtain ⟨f, cont, eq⟩ := exists_continuous_ae_eq (μ := μ) (s := s) meas
    (.of_bound meas.aestronglyMeasurable C (hF.mono fun _ h => h.2)) fun m k lt =>
      (form m k lt).imp fun c h => ⟨h.1, (mem' (hF.mono fun _ h => h.1) m k).mono fun _ => h.2 _⟩
  have reads : ∀ᵐ k ∂μ, Reads k (f k) := by filter_upwards [hF, eq] with k h e using e ▸ h.1
  have all (m k x) : (fun j => f (k j * x)) ∈ Ann m k :=
    ((Ann m k).closed_of_finiteDimensional.preimage (f := fun x j => f (k j * x)) (by fun_prop)).closure_subset
      (μ.dense_of_ae (mem' reads m k) x)
  refine ⟨f, cont, rank_span_range_le fun m k ind => ?_, reads, fun m k => by simpa using all m k 1⟩
  · by_contra! lt
    obtain ⟨c, ne, h⟩ := form m k lt
    exact ne (funext (Fintype.linearIndependent_iff.1 ind c (funext fun x => by simpa using h _ (all m k x))))

theorem exists_general_position {p : K → Prop} (h : ∀ᵐ k ∂μ, p k) (k₀ : K) :
    ∃ k : ℕ → K, ∀ i j, i < j → p (k i * ((k j)⁻¹ * k₀)) := by
  obtain ⟨k, -, hk⟩ := exists_seq_of_forall_finset_exists (fun _ : K => True) (fun a b => p (a * (b⁻¹ * k₀)))
    fun t _ => by
      obtain ⟨x, hx⟩ := (t.eventually_all.2 fun a _ => ae_mul_left h a).exists
      exact ⟨k₀ * x⁻¹, trivial, by simpa using hx⟩
  exact ⟨k, hk⟩

end FontaineMazurTheory.Fine
