import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Defs

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Topology MeasureTheory Measure

namespace ConjLE
variable {G H : Type*} [Group G] [Group H] {A B C : Subgroup G}

theorem of_le (h : A ≤ B) : ConjLE A B := ⟨1, by simpa using! h⟩
@[refl, simp] theorem refl (A : Subgroup G) : ConjLE A A := of_le le_rfl
@[trans] theorem trans : ConjLE A B → ConjLE B C → ConjLE A C := fun ⟨g, h⟩ ⟨g', k⟩ => ⟨g * g', fun x m => by simpa [mul_assoc] using k _ (h x m)⟩
theorem le [n : B.Normal] : ConjLE A B → A ≤ B := fun ⟨g, h⟩ x m => by simpa [mul_assoc] using n.conj_mem _ (h x m) g
theorem le_of_normal [n : A.Normal] : ConjLE A B → A ≤ B := fun ⟨g, h⟩ x m => by simpa [mul_assoc] using h _ (n.conj_mem x m g)
theorem eq_top (h : ConjLE ⊤ B) : B = ⊤ := top_unique h.le_of_normal

theorem map (π : G →* H) : ConjLE A B → ConjLE (A.map π) (B.map π) := fun ⟨g, h⟩ => ⟨π g, fun _ ⟨x, m, e⟩ => ⟨_, h x m, by simp [e]⟩⟩

theorem iff_fixed : ConjLE A B ↔ ∃ t : G ⧸ B, ∀ x ∈ A, x • t = t := by
  simp [QuotientGroup.mk_surjective.exists, eq_comm (a := ((_ * _ : G) : G ⧸ B)), QuotientGroup.eq, ConjLE, mul_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem mem_iff (c : IsClosed (A : Set G)) {g : G} (h : ∀ x ∈ A, g⁻¹ * x * g ∈ A) {x} : g⁻¹ * x * g ∈ A ↔ x ∈ A := by
  refine ⟨fun m => ?_, h x⟩
  have : closure (range (g ^ · : ℕ → G)) ⊆ (fun k => k⁻¹ * (g⁻¹ * x * g) * k) ⁻¹' A :=
    closure_minimal (range_subset_iff.2 fun n => n.rec (by simpa) fun _ k => by simpa [pow_succ, mul_assoc] using h _ k) (c.preimage (by fun_prop))
  simpa [mul_assoc] using this ((closure_range_zpow_eq_pow g).le (subset_closure (mem_range_self (-1))))

theorem eq_of_le (h : ConjLE A B) (c : IsClosed (A : Set G)) (l : B ≤ A) : B = A := by
  obtain ⟨g, h⟩ := h
  refine l.antisymm fun x m => ?_
  simpa [mul_assoc] using h (g * x * g⁻¹) ((mem_iff c fun x m => l (h x m)).1 (by simpa [mul_assoc] using m))

theorem antisymm (h : ConjLE A B) (k : ConjLE B A) (c : IsClosed (B : Set G)) : ∃ g, A.map (conjHom g : G →ₜ* G) = B :=
  h.imp fun g h => (k.trans ⟨g, fun x m => by exact ⟨x, m, rfl⟩⟩).eq_of_le c (Subgroup.map_le_iff_le_comap.2 h)

end ConjLE

variable {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H]

instance isClosed_diagSub : IsClosed (diagSub G : Set (G × G)) := isClosed_eq continuous_fst continuous_snd

theorem exists_representatives (K : Subgroup G) [IsClosed (K : Set G)] : ∃ r : G ⧸ K → G, Measurable r ∧ ∀ t, ↑(r t) = t := by
  obtain ⟨f, c, s⟩ : ∃ f : cantorSet → G, Continuous f ∧ Surjective f :=
    let _ := TopologicalSpace.metrizableSpaceMetric G
    let ⟨_, c, s⟩ := exists_nat_bool_continuous_surjective_of_compact G
    ⟨_, c.comp cantorSetHomeomorphNatToBool.continuous, s.comp (Homeomorph.surjective _)⟩
  have := isCompact_iff_compactSpace.1 isCompact_cantorSet
  have k : Continuous fun x => (f x : G ⧸ K) := continuous_quot_mk.comp c
  choose r m l using fun t => ((isClosed_singleton (x := t)).preimage k).isCompact.exists_isLeast (QuotientGroup.mk_surjective.comp s t)
  refine ⟨f ∘ r, c.measurable.comp (Measurable.subtype_mk (f := fun t => (r t).1) (measurable_of_Iic fun x => ?_)), m⟩
  convert (((isClosed_Iic (a := x)).preimage continuous_subtype_val).isCompact.image k).measurableSet
  exact Set.ext fun t => ⟨fun h => ⟨r t, h, m t⟩, fun ⟨y, h, e⟩ => le_trans (α := ℝ) (l t e) h⟩

variable {μ : Measure G} [IsProbabilityMeasure μ]

theorem eq_haarLaw_of_left (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : μ = haarLaw G := by
  simpa using! haarMeasure_unique μ ⊤

instance : (haarLaw G).IsMulRightInvariant := ⟨fun _ => eq_haarLaw_of_left _⟩

instance : (haarLaw G).IsInvInvariant := ⟨have : IsProbabilityMeasure (haarLaw G).inv := ⟨by simp⟩; eq_haarLaw_of_left _⟩

theorem eq_haarLaw_of_right (h : ∀ g, μ.map (· * g) = μ) : μ = haarLaw G := by
  have : μ.IsMulRightInvariant := ⟨h⟩
  have : IsProbabilityMeasure μ.inv := ⟨by simp⟩
  rw [← μ.inv_inv, eq_haarLaw_of_left μ.inv, Measure.inv_eq_self]

theorem map_haarLaw (π : G →ₜ* H) (s : Surjective π) : (haarLaw G).map π = haarLaw H :=
  (π.toMonoidHom.measurePreserving π.continuous s (by simp)).map_eq

@[simp] theorem prod_haarLaw : (haarLaw G).prod (haarLaw H) = haarLaw (G × H) := eq_haarLaw_of_left _

theorem map_prod_of_slices {T U V : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V] {μ : Measure T} {ν : Measure U} {κ : Measure V}
    [SFinite μ] [IsProbabilityMeasure ν] {f : T × U → V} (m : Measurable f) (h : ∀ y, μ.map (fun x => f (x, y)) = κ) : (μ.prod ν).map f = κ := by
  ext B b
  rw [map_apply m b, prod_apply_symm (m b), lintegral_congr (g := fun _ => κ B) fun y => by rw [← h y, map_apply (by fun_prop) b]; rfl]; simp

theorem eq_haarLaw_of_ratio (h : (μ.prod μ).map (fun p => p.1 * p.2⁻¹) = haarLaw G) : μ = haarLaw G := by
  have int {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ}
    (c : Continuous f) : Integrable f ν := c.integrable_of_hasCompactSupport (.of_compactSpace f)
  have zero {f : G → ℝ} (c : Continuous f) (z : ∫ x, f x ∂haarLaw G = 0) : ∫ x, f x ∂μ = 0 := by
    have k : Continuous fun x => ∫ g, f (g * x) ∂μ := by
      simpa using continuous_parametric_integral_of_continuous (μ := μ) (f := fun x g => f (g * x)) (by fun_prop) isCompact_univ
    by_contra n
    refine ((k.mul k).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := haarLaw G) (x := 1) (.of_compactSpace _)
      (fun _ => mul_self_nonneg _) (by simpa)).ne' ?_
    calc _ = ∫ p, ∫ x, f (p.1 * x) * f (p.2 * x) ∂haarLaw G ∂μ.prod μ := by
            rw [integral_integral_swap (int (by fun_prop))]; simp [← integral_prod_mul]
      _ = ∫ p, ∫ x, f (p.1 * p.2⁻¹ * x) * f x ∂haarLaw G ∂μ.prod μ := by
            congr; ext p; rw [← integral_mul_left_eq_self _ p.2⁻¹]; simp [mul_assoc]
      _ = 0 := by
            have (x : G) : ∫ p, f (p.1 * p.2⁻¹ * x) ∂μ.prod μ = 0 := by
              rw [← z, ← integral_mul_right_eq_self f x, ← h, integral_map (by fun_prop) (by fun_prop)]
            rw [integral_integral_swap (int (by fun_prop))]; simp [integral_mul_const, this]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  simpa [integral_sub (int f.continuous), sub_eq_zero] using zero (f := fun x => f x - ∫ y, f y ∂haarLaw G) (by fun_prop)

end GaussianFoundations.Laurent
