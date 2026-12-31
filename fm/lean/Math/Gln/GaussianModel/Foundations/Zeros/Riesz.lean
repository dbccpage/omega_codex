import Gln.GaussianModel.Foundations.Zeros.TameProfiles

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set Function
open scoped NNReal CompactlySupported
variable {Z : Flow} {U : Set Z} {F G : Z → ℝ}

theorem linear_of_additive {f : ℝ → ℝ} (add : ∀ s ≥ 0, ∀ t ≥ 0, f (s + t) = f s + f t) (n : ∀ t ≥ 0, 0 ≤ f t) {t : ℝ}
    (p : 0 ≤ t) : f t = t * f 1 := by
  have nat (k : ℕ) (s) (q : 0 ≤ s) : f (k * s) = k * f s := by
    induction k with
    | zero => simpa using add 0 le_rfl 0 le_rfl
    | succ k ih => push_cast; rw [add_one_mul, add _ (by positivity) _ q, ih]; ring
  have mono s t (q : 0 ≤ s) (l : s ≤ t) : f s ≤ f t := by
    have := add s q (t - s) (sub_nonneg.2 l); rw [add_sub_cancel] at this; linarith [n _ (sub_nonneg.2 l)]
  have bd (k : ℕ) : k * |f t - t * f 1| ≤ f 1 := by
    have q : 0 ≤ k * t := by positivity
    have a := Nat.floor_le q; have b := (Nat.lt_floor_add_one (k * t)).le
    have h1 := mono _ _ (Nat.cast_nonneg _) a; have h2 := mono _ _ q b
    have e := nat ⌊k * t⌋₊ 1 zero_le_one; rw [mul_one] at e
    rw [add _ (Nat.cast_nonneg _) _ zero_le_one] at h2; rw [e, nat k t p] at h1 h2
    have := n 1 zero_le_one
    rcases abs_cases (f t - t * f 1) with h | h <;> rw [h.1] <;> nlinarith
  by_contra ne
  obtain ⟨k, h⟩ := exists_lt_nsmul (abs_pos.2 (sub_ne_zero.2 ne)) (f 1)
  exact (bd k).not_gt (by simpa using h)

structure Within (U : Set Z) (F : Z → ℝ) : Prop where
  continuous : Continuous F
  compact : HasCompactSupport F
  nonneg : 0 ≤ F
  sub : tsupport F ⊆ U

theorem Within.zero : Within U 0 := ⟨continuous_const, .zero, le_rfl, by simp⟩
theorem Within.add (h : Within U F) (h' : Within U G) : Within U (F + G) :=
  ⟨h.1.add h'.1, h.2.add h'.2, add_nonneg h.3 h'.3, (tsupport_add F G).trans (union_subset h.4 h'.4)⟩
theorem Within.smul (h : Within U F) {t : ℝ} (p : 0 ≤ t) : Within U (t • F) :=
  ⟨h.1.const_smul t, h.2.smul_left (f := fun _ => t), smul_nonneg p h.3, (tsupport_smul_subset_right (fun _ => t) F).trans h.4⟩
theorem Energy.Tame.within {𝓔 : Energy Z} (h : 𝓔.Tame F) (s : tsupport F ⊆ U) : Within U F := ⟨h.2, h.compact, h.nonneg, s⟩

structure RadonOn (U : Set Z) (μ : Measure Z) : Prop where
  null : μ Uᶜ = 0
  finite {K} : IsCompact K → K ⊆ U → μ K < ⊤
  sfinite : SFinite μ

theorem integrable_of_finite {μ : Measure Z} (c : Continuous F) (k : HasCompactSupport F) (h : μ (tsupport F) < ⊤) : Integrable F μ :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport F)).1 <|
    c.continuousOn.integrableOn_of_subset_isCompact k (isClosed_tsupport F).measurableSet subset_rfl h.ne

theorem RadonOn.integrable {μ} (r : RadonOn U μ) (h : Within U F) : Integrable F μ := integrable_of_finite h.1 h.2 (r.finite h.2 h.4)

theorem Within.exists_eq (h : Within U F) : ∃ f : C_c(U, ℝ≥0), ∀ x : U, (f x : ℝ) = F x :=
  ⟨⟨⟨fun x => (F x).toNNReal, continuous_real_toNNReal.comp (h.1.comp continuous_subtype_val)⟩,
    .intro (IsInducing.subtypeVal.isCompact_preimage' h.2 (by simpa using h.4)) fun x m => by
      simp [image_eq_zero_of_notMem_tsupport m]⟩, fun x => Real.coe_toNNReal _ (h.3 x)⟩

theorem riesz (o : IsOpen U) {φ : (Z → ℝ) → ℝ} (add : ∀ F G, Within U F → Within U G → φ (F + G) = φ F + φ G)
    (n : ∀ F, Within U F → 0 ≤ φ F) : ∃ μ, RadonOn U μ ∧ ∀ F, Within U F → ∫ z, F z ∂μ = φ F := by
  have := o.locallyCompactSpace
  let e (f : C_c(U, ℝ≥0)) : Z → ℝ := Subtype.val.extend (fun x => (f x : ℝ)) 0
  have ins (f) (x : U) : e f x = f x := Subtype.val_injective.extend_apply ..
  have off (f) (z) (h : z ∉ U) : e f z = 0 := extend_apply' _ _ _ (by simpa)
  have ext (f) (F : Z → ℝ) (h : ∀ x : U, (f x : ℝ≥0) = F x) (h' : ∀ z ∉ U, F z = 0) : e f = F :=
    funext fun z => by_cases (fun m : z ∈ U => (ins f ⟨z, m⟩).trans (h _)) fun m => by rw [off f z m, h' z m]
  have w (f) : Within U (e f) := by
    have k : HasCompactSupport fun x => (f x : ℝ) := f.hasCompactSupport.comp_left NNReal.coe_zero
    refine ⟨HasCompactSupport.continuous_extend_zero o (by fun_prop) k, k.extend_zero continuous_subtype_val, fun z => ?_,
      (k.tsupport_extend_zero_subset continuous_subtype_val).trans (by simp)⟩
    exact by_cases (fun m : z ∈ U => (f _).2.trans (ins f ⟨z, m⟩).ge) fun m => (off f z m).ge
  let Λ : C_c(U, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 :=
    { toFun f := (φ (e f)).toNNReal
      map_add' f g := by
        rw [ext (f + g) (e f + e g) (by simp [ins]) (by simp +contextual [off]), add _ _ (w f) (w g), Real.toNNReal_add (n _ (w f)) (n _ (w g))]
      map_smul' t f := by
        rw [ext (t • f) ((t : ℝ) • e f) (by simp [ins]) (by simp +contextual [off]),
          linear_of_additive (f := fun t => φ (t • e f)) (fun s p t q => by rw [add_smul, add _ _ ((w f).smul p) ((w f).smul q)])
            (fun t p => n _ ((w f).smul p)) t.coe_nonneg]
        simp [Real.toNNReal_mul] }
  have m := MeasurableEmbedding.subtype_coe o.measurableSet
  refine ⟨(NNRealRMK.rieszMeasure Λ).map Subtype.val, ⟨by simp [m.map_apply], fun k s => ?_, inferInstance⟩, fun F h => ?_⟩
  · rw [m.map_apply]; exact (IsInducing.subtypeVal.isCompact_preimage' k (by simpa)).measure_lt_top
  · obtain ⟨f, hf⟩ := h.exists_eq
    simp only [m.integral_map, ← hf, NNRealRMK.integral_rieszMeasure]
    rw [← ext f F hf fun z m => image_eq_zero_of_notMem_tsupport fun a => m (h.4 a)]
    exact Real.coe_toNNReal _ (n _ (w f))

theorem RadonOn.ext {μ ν} (o : IsOpen U) (r : RadonOn U μ) (r' : RadonOn U ν) (h : ∀ F, Within U F → ∫ z, F z ∂μ = ∫ z, F z ∂ν) :
    μ = ν := by
  have := o.locallyCompactSpace
  have m := MeasurableEmbedding.subtype_coe o.measurableSet
  have eq {μ} (r : RadonOn U μ) : (μ.comap (Subtype.val : U → Z)).map Subtype.val = μ := by
    rw [map_comap_subtype_coe o.measurableSet]; exact Measure.restrict_eq_self_of_ae_mem r.null
  have fin {μ} (r : RadonOn U μ) : IsFiniteMeasureOnCompacts (μ.comap (Subtype.val : U → Z)) :=
    ⟨fun K k => by rw [m.comap_apply]; exact r.finite (k.image continuous_subtype_val) (by simp)⟩
  have := fin r; have := fin r'
  rw [← eq r, ← eq r'] at h ⊢; congr 1
  refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f => ?_
  have k : HasCompactSupport fun x => (f x : ℝ) := f.hasCompactSupport.comp_left NNReal.coe_zero
  simpa only [m.integral_map, Subtype.val_injective.extend_apply] using h (Subtype.val.extend (fun x => (f x : ℝ)) 0)
    ⟨HasCompactSupport.continuous_extend_zero o (by fun_prop) k, k.extend_zero continuous_subtype_val,
      extend_nonneg (fun x => (f x).2) le_rfl, (k.tsupport_extend_zero_subset continuous_subtype_val).trans (by simp)⟩

theorem Energy.riesz (𝓔 : Energy Z) (o : IsOpen U) {φ : (Z → ℝ) → ℝ}
    (add : ∀ A B, 𝓔.Tame A → 𝓔.Tame B → tsupport A ⊆ U → tsupport B ⊆ U → φ (A + B) = φ A + φ B)
    (mono : ∀ A B, 𝓔.Tame A → 𝓔.Tame B → tsupport B ⊆ U → A ≤ B → φ A ≤ φ B) :
    ∃ μ, RadonOn U μ ∧ ∀ A, 𝓔.Tame A → tsupport A ⊆ U → ∫ z, A z ∂μ = φ A := by
  have z : φ 0 = 0 := by simpa using add 0 0 .zero .zero (by simp) (by simp)
  have sand {F} (w : Within U F) {ε : ℝ} (p : 0 < ε) :
      ∃ A B, 𝓔.Tame A ∧ 𝓔.Tame B ∧ tsupport B ⊆ U ∧ A ≤ F ∧ F ≤ B ∧ φ B ≤ φ A + ε := by
    obtain ⟨B, b, s, one⟩ := 𝓔.exists_one_le w.2 o w.4
    obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (φ B)
    obtain ⟨A, a, le, ge⟩ := 𝓔.exists_tame_le w.1 w.2 w.3 q
    have sA := (tsupport_subset_of_le a.nonneg le).trans w.4
    have sB {t : ℝ} (p : 0 ≤ t) := (b.within s).smul p
    refine ⟨A, _, a, a.add (b.smul q.le), ((a.within sA).add (sB q.le)).4, le, fun z => ?_, ?_⟩
    · by_cases m : z ∈ tsupport F
      · exact (ge z).trans (by simpa [q] using one z m)
      · rw [image_eq_zero_of_notMem_tsupport m]; exact (a.add (b.smul q.le)).nonneg z
    · rw [add _ _ a (b.smul q.le) sA (sB q.le).4, linear_of_additive (f := fun t => φ (t • B))
        (fun s p t q => by rw [add_smul, add _ _ (b.smul p) (b.smul q) (sB p).4 (sB q).4])
        (fun t p => z ▸ mono _ _ .zero (b.smul p) (sB p).4 (sB p).3) q.le, one_smul]
      linarith
  let ψ (F : Z → ℝ) := sSup (φ '' {A | 𝓔.Tame A ∧ A ≤ F})
  have up {F B} (w : Within U F) (b : 𝓔.Tame B) (s : tsupport B ⊆ U) (l : F ≤ B) : ψ F ≤ φ B :=
    csSup_le ⟨_, 0, ⟨.zero, w.3⟩, rfl⟩ (forall_mem_image.2 fun A h => mono _ _ h.1 b s (h.2.trans l))
  have low {F A} (w : Within U F) (a : 𝓔.Tame A) (l : A ≤ F) : φ A ≤ ψ F := by
    obtain ⟨-, B, -, b, s, -, g, -⟩ := sand w one_pos
    exact le_csSup ⟨φ B, forall_mem_image.2 fun A h => mono _ _ h.1 b s (h.2.trans g)⟩ ⟨A, ⟨a, l⟩, rfl⟩
  obtain ⟨μ, r, h⟩ := Zeros.riesz o (φ := ψ) (fun F G w w' => eq_of_forall_dist_le fun ε p => by
    obtain ⟨A, B, a, b, s, l, g, e⟩ := sand w (half_pos p)
    obtain ⟨A', B', a', b', s', l', g', e'⟩ := sand w' (half_pos p)
    have h1 := up (w.add w') (b.add b') ((b.within s).add (b'.within s')).4 (add_le_add g g')
    have h2 := low (w.add w') (a.add a') (add_le_add l l')
    rw [add _ _ b b' s s'] at h1
    rw [add _ _ a a' ((tsupport_subset_of_le a.nonneg l).trans w.4) ((tsupport_subset_of_le a'.nonneg l').trans w'.4)] at h2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [up w b s g, up w' b' s' g', low w a l, low w' a' l']) fun F w => z ▸ low w .zero w.3
  exact ⟨μ, r, fun A a s => (h A (a.within s)).trans ((up (a.within s) a s le_rfl).antisymm (low (a.within s) a le_rfl))⟩

end GaussianFoundations.Zeros
