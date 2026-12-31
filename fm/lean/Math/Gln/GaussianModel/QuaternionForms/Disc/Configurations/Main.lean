import Gln.GaussianModel.QuaternionForms.Disc.Configurations.Points

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {F E D R R' ι κ : Type} [VField F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] [NRing R']
  {c : Const F →ᵣ R} {e : Const F →ᵣ 𝒪 E} (S : Scaling F D) {σ : D} {s s' : ℝ} {p : Pt R}

namespace ConfigurationRing

theorem serves_base : (base F ι).Serves := RTensor.serves_base fun _ => VField.serves F
instance hasConst : HasConst (ConfigurationRing F ι) := serves_base.hasConst
@[simp] theorem lift_var_eq_id : lift (var F) = NHom.id (ConfigurationRing F ι) := by ext <;> simp
theorem comp_lift (x : ι → Point c) (φ : R →ᵣ R') : φ.comp (lift x) = lift fun i => (x i).map φ := by ext <;> simp

theorem exists_points (p : Pt (ConfigurationRing F ι)) :
    ∃ (E : Type) (_ : VField E) (_ : VComplete E) (e : Const F →ᵣ 𝒪 E) (x : ι → Point e), (lift x).pt = p :=
  ⟨p.Field, _, inferInstance, _, fun i => (var F i).map p.hom, by simp [← comp_lift]⟩

theorem eq_of_depth [Subsingleton ι] {p q : Pt (ConfigurationRing F ι)} (h : ∀ i, (var F i).depthAt p = (var F i).depthAt q) : p = q := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · refine Pt.comap_injective (base F ι) (RTensor.mem (Q := (base F ι).toRingHom.range) (⟨·, rfl⟩) isEmptyElim) (Pt.ext_rks fun s a n => ?_)
    simpa using ((p.hom.comp (base F ι)).rks_field a n).trans ((q.hom.comp (base F ι)).rks_field a n).symm
  · refine Pt.comap_injective (var F i).hom (RTensor.mem (Q := (var F i).hom.toRingHom.range) (fun a => ⟨_, (var F i).const a⟩)
      fun j a => ⟨a, by rw [Subsingleton.elim i j]; rfl⟩) ?_
    simpa only [Pt.comap_eq, NHom.pt_eq_iff_depth] using! h i

theorem eq_of_finite {p q : Pt (ConfigurationRing F ι)} (h : ∀ s : Finset ι, p.comap (lift fun i : s => var F i.1) = q.comap (lift fun i : s => var F i.1)) :
    p = q := by
  classical
  let Q (s : Finset ι) := (lift fun i : s => var F i.1).toRingHom.range
  have m : Monotone Q := by
    rintro s t l _ ⟨a, rfl⟩
    refine ⟨lift (fun i : s => var F ⟨i.1, l i.2⟩) a, ?_⟩
    simp only [NHom.coe_toRingHom, ← NHom.comp_apply]; congr 1; ext <;> simp
  ext r a
  obtain ⟨s, b, rfl⟩ := (Subring.mem_iSup_of_directed m.directed_le).1 <| RTensor.mem (Q := ⨆ s, Q s)
    (fun a => le_iSup Q ∅ ⟨_, lift_base _ a⟩) (fun i a => le_iSup Q {i} ⟨_, lift_var (ι := ({i} : Finset ι)) _ ⟨i, by simp⟩ a⟩) a
  exact congrArg (·.lenTo r b) (h s)

theorem comap_congr {x y : ι → Point c} (h : ∀ i, (x i).EqAt (y i) p) : p.comap (lift x) = p.comap (lift y) := by
  simp only [Point.EqAt] at h
  simp only [Pt.comap_eq, comp_lift, h]

theorem isCompact_depths {K : ι → Set ℝ≥0∞} (h : ∀ i, IsClosed (K i)) : IsCompact {p : Pt (ConfigurationRing F ι) | ∀ i, (var F i).depthAt p ∈ K i} := by
  rw [ofPred_forall]
  exact (isClosed_iInter fun i => (h i).preimage (var F i).continuous_depthAt).isCompact

end ConfigurationRing

namespace Scaling

private def steady {α : Type} (l : Filter α) (p : α → Pt R) (φ : α → R' →ᵣ R) (ψ : R' →ᵣ R) (s : ℝ) : Subring R' where
  carrier := {a | Tendsto (fun i => rks s (p i (φ i a) - p i (ψ a))) l (𝓝 0)}
  zero_mem' := by simp [tendsto_const_nhds]
  one_mem' := by simp [tendsto_const_nhds]
  neg_mem' := by simp [neg_add_eq_sub, rks_sub_comm]
  add_mem' h k := squeeze_zero (by simp) (fun i => by simp only [map_add, 𝒪.coe_add, add_sub_add_comm]; exact rks_add_le ..)
    (add_zero (0 : ℝ) ▸ Tendsto.add h k)
  mul_mem' {a b} h k := squeeze_zero (by simp) (fun i => by
    have l := rks_add_le s ((p i (φ i a) - p i (ψ a)) * p i (φ i b)) (p i (ψ a) * (p i (φ i b) - p i (ψ b)))
    grw [rks_mul_int_le ((p i).hom (φ i b)).v_nonneg, rks_int_mul_le ((p i).hom (ψ a)).v_nonneg] at l
    simpa [sub_mul, mul_sub] using l) (add_zero (0 : ℝ) ▸ Tendsto.add h k)

private theorem continuousOn_of_subring (x : ι → Point c) (φ : (ι → D) → R' →ᵣ R)
    (g : ∀ Q : Subring R', (∀ a b, (∀ σ, φ σ a = b) → a ∈ Q) → (∀ a i b, (∀ σ, φ σ a = S.move (σ i) (x i) b) → a ∈ Q) → ∀ a, a ∈ Q) :
    ContinuousOn (fun q : (ι → D) × Pt R => q.2.comap (φ q.1)) {q | ∀ i, (x i).depthAt q.2 ≠ 0} := by
  refine fun ⟨σ, p⟩ d => ContinuousAt.continuousWithinAt (Pt.tendsto_iff.2 fun s a => ?_)
  obtain n | n := le_or_gt s 0
  · simp [← Pt.lenTo_hom, lenTo, n]
  let f (a : R') (q : (ι → D) × Pt R) := rks s (q.2 (φ q.1 a) - q.2 (φ σ a))
  have k : Tendsto (f a) (𝓝 (σ, p)) (𝓝 0) := g (steady (𝓝 (σ, p)) (·.2) (φ ·.1) (φ σ) s) (fun a b e => by simp [steady, e]) (fun a i b e => by
    obtain ⟨t, -, t0, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 (d i).bot_lt
    replace t0 := ENNReal.ofReal_pos.1 t0
    refine squeeze_zero' (by simp) ?_ ((S.continuous b (σ i)).comp (((continuous_apply i).comp continuous_fst).tendsto (σ, p)) (s / t))
    filter_upwards [((x i).continuous_depthAt.snd'.tendsto (σ, p)).eventually_const_lt l] with q l
    simpa [e] using (Valued.Depth.ratio (q.2.hom.comp (x i).hom)).rks_le (u := s) (r := s / t)
      (lt_of_eq_of_lt (by rw [← ENNReal.ofReal_mul t0.le, mul_div_cancel₀ _ t0.ne']) (ENNReal.mul_lt_mul_left (by positivity) (by simp) l))
      (S.int (q.1 i) b - S.int (σ i) b)) a
  refine ((Pt.continuous_lenTo s (φ σ a)).snd'.tendsto (σ, p)).congr_dist (squeeze_zero (by simp) (fun q => ?_) (by simpa using k.const_mul s))
  simpa [Real.dist_eq, abs_sub_comm] using abs_lenTo_sub_le n.le (q.2 (φ q.1 a)) (q.2 (φ σ a))

theorem continuousOn_move (x : ι → Point c) :
    ContinuousOn (fun q : (ι → D) × Pt R => q.2.comap (ConfigurationRing.lift fun i => S.move (q.1 i) (x i))) {q | ∀ i, (x i).depthAt q.2 ≠ 0} :=
  S.continuousOn_of_subring x (fun σ => ConfigurationRing.lift fun i => S.move (σ i) (x i)) fun _ h k =>
    RTensor.mem (fun a => h _ _ fun _ => ConfigurationRing.lift_base _ a) fun i a => k _ i a fun _ => ConfigurationRing.lift_var _ i a

theorem continuousOn_comap (x : ι → Point c) (φ : (ι → D) → R →ᵣ R) (h : ∀ σ i a, φ σ (x i a) = S.move (σ i) (x i) a)
    (g : Subring.closure ({a | ∀ σ, φ σ a = a} ∪ ⋃ i, range (x i).hom) = ⊤) :
    ContinuousOn (fun q : (ι → D) × Pt R => q.2.comap (φ q.1)) {q | ∀ i, (x i).depthAt q.2 ≠ 0} :=
  S.continuousOn_of_subring x φ fun _ e k _ => (g.ge.trans <| Subring.closure_le.2 <|
    union_subset (fun a => e a a) (iUnion_subset fun i => range_subset_iff.2 fun a => k _ i a (h · i a))) trivial

end Scaling
end QuaternionForms
