import Gln.GaussianModel.QuaternionForms.Galois.NormalLabels
import Gln.GaussianModel.Foundations.Galois.Correspondence

noncomputable section
namespace GaussianFoundations.Laurent.OpAction
open Set Function MeasureTheory Filter Topology
open Galois (NoSmallSubgroups)
set_option linter.unusedSectionVars false

variable {F L E N Ω : Type} [OpField F] [OpField L] [OpField E] [OpField N] [OpField Ω]
  {Δ Δ' : Type} [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]
  [Group Δ'] [TopologicalSpace Δ'] [IsTopologicalGroup Δ'] [CompactSpace Δ'] {φ : F →ₒ L} {ρ : OpAction Δ L} {x : L}

theorem exists_over (ρ : OpAction Δ L) (c : φ.SameConstants) (h : ∀ d x, ρ d (φ x) = φ x) :
    ∃ (E : Type) (_ : OpField E) (i : F →ₒ E) (j : E →ₒ L), j.comp i = φ ∧ ρ.Over j := by
  obtain ⟨E, _, i, j, rfl, r⟩ := (IsOpSubfield.iInter fun d => .equalizer (ρ d) (.id L)).exists_field c (by simp [h])
  exact ⟨E, _, i, j, rfl, by simp [r], c.left⟩

theorem Faithful.t2Space (f : ρ.Faithful) : T2Space Δ :=
  .of_injective_continuous (f := fun d x => ρ d x) (fun _ _ e => f.eq (congrFun e)) (continuous_pi ρ.continuous)

def conjugateFixingSubgroup (ρ : OpAction Δ L) (S : Set L) : Subgroup Δ where
  carrier := {d | ∀ e, ∀ x ∈ S, ρ d (ρ e x) = ρ e x}
  one_mem' := by simp
  mul_mem' := by simp +contextual
  inv_mem' h e x m := (congrArg (ρ _) (h e x m)).symm.trans (inv_apply_apply _)

instance (S : Set L) : (ρ.conjugateFixingSubgroup S).Normal := ⟨fun d h g e x m => by simpa using congrArg (ρ g) (h (g⁻¹ * e) x m)⟩

instance (S : Set L) : IsClosed (ρ.conjugateFixingSubgroup S : Set Δ) := by
  change IsClosed {d | ∀ e, ∀ x ∈ S, _}
  simp only [ofPred_forall]; exact isClosed_iInter fun _ => isClosed_biInter fun _ _ => isClosed_eq (ρ.continuous _) continuous_const

theorem exists_kernel (ρ : OpAction Δ L) {S : Set L} (c : S.Countable) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : MeasurableSpace G) (_ : CGroup G) (π : Δ →ₜ* G), Surjective π ∧ ∀ d, π d = 1 ↔ d ∈ ρ.conjugateFixingSubgroup S := by
  have := c.to_subtype
  let f (d : Δ) (x : S) : C(Δ, L) := ContinuousMap.curry ⟨fun p : Δ × Δ => ρ (p.1 * p.2) x, (ρ.continuous _).comp continuous_mul⟩ d
  have k a b : f a = f b ↔ a⁻¹ * b ∈ ρ.conjugateFixingSubgroup S := by
    refine ⟨fun h e x m => ?_, fun h => funext fun x => ContinuousMap.ext fun e => ?_⟩
    · simpa [f] using congrArg (ρ a⁻¹) (DFunLike.congr_fun (congrFun h ⟨x, m⟩) e).symm
    · simpa [f] using congrArg (ρ a) (h e x x.2).symm
  let g : Δ ⧸ ρ.conjugateFixingSubgroup S → S → C(Δ, L) := Quotient.lift f fun a b r => (k a b).2 (QuotientGroup.leftRel_apply.1 r)
  have e : IsClosedEmbedding g := Continuous.isClosedEmbedding (Continuous.quotient_lift (by fun_prop) _) <| by
    rintro ⟨a⟩ ⟨b⟩ h; exact QuotientGroup.eq.2 ((k a b).1 h)
  have := e.metrizableSpace
  let _ := borel (Δ ⧸ ρ.conjugateFixingSubgroup S)
  exact ⟨_, _, _, _, { borel := ⟨rfl⟩ }, quotHom (ρ.conjugateFixingSubgroup S), QuotientGroup.mk_surjective, QuotientGroup.eq_one_iff⟩

theorem exists_metrisable (ρ : OpAction Δ L) {S : Set L} (c : S.Countable) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : MeasurableSpace G) (_ : CGroup G) (π : Δ →ₜ* G),
      Surjective π ∧ ∀ d, π d = 1 → ∀ x ∈ S, ρ d x = x :=
  let ⟨G, _, _, _, _, π, s, k⟩ := ρ.exists_kernel c; ⟨G, _, _, _, ‹_›, π, s, fun d e => by simpa using (k d).1 e 1⟩

theorem IsNormal.mem {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {ρ : OpAction G L} {u} (n : ρ.IsNormal u) (o : ρ.Over φ)
    {S : AddSubgroup L} (cl : IsClosed (S : Set L)) (m : ∀ V y, u V * φ y ∈ S) (h : x ⫫ u) : x ∈ S := by
  have i : u.Integrand (ρ · x) := ⟨(ρ.continuous x).stronglyMeasurable, h.of (by simp +contextual [funext_iff, ← map_smul])⟩
  obtain ⟨s, a, -⟩ := i.exists_approx
  have l := tendsto_integral_of_dominated_convergence (μ := u.law) (F := fun k t => ‖s k t - ρ t x‖) 1
    (fun k => ((s k).stronglyMeasurable.sub i.1).norm.aestronglyMeasurable) (integrable_const _) (fun _ => .of_forall fun _ => by simpa using rank_le_one _)
    (.of_forall fun t => tendsto_iff_norm_sub_tendsto_zero.1 (a.2 t))
  rw [integral_zero] at l
  refine cl.mem_of_tendsto (f := fun k => ∑ y ∈ (s k).range, u (s k ⁻¹' {y}) * u.directIntegral₂ fun g => ρ g⁻¹ y)
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) l))
    (.of_forall fun k => S.sum_mem (SimpleFunc.forall_mem_range.2 fun t => let ⟨y, e⟩ := n.directIntegral_mem_range o (a.1 k t); e ▸ m _ y))
  have v := (s k).measurableSet_fiber
  have e : x = ∑ y ∈ (s k).range, u (s k ⁻¹' {y}) * x := by
    rw [← Finset.sum_mul, u.sum (fun _ _ => v _) (pairwiseDisjoint_fiber _ _), Label.Riemann.cover]; simp
  nth_rw 1 [e]
  rw [← Finset.sum_sub_distrib, ← setIntegral_univ, ← Label.Riemann.cover (s k),
    integral_biUnion_finset (f := fun t => ‖s k t - ρ t x‖) _ (fun _ _ => v _) (pairwiseDisjoint_fiber _ _) fun _ _ => Label.integrable_rank ((s k).stronglyMeasurable.sub i.1) _]
  refine norm_sum_le_of_le _ (SimpleFunc.forall_mem_range.2 fun t => ?_)
  have j := ρ.integrand_conj (a.1 k t)
  nth_rw 1 [← mul_sub, ← Label.directIntegral_const h, ← j.directIntegral_sub (Label.integrand_const h), (j.sub (Label.integrand_const h)).norm_mul_directIntegral (v _)]
  exact (setIntegral_congr_fun (v _) fun g (q : s k g = _) => by rw [← (ρ g).rank_map]; simp [q]).le

namespace Over

theorem exists_small (o : ρ.Over φ) {S : Set L} (c : S.Countable) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : MeasurableSpace G) (_ : CGroup G) (π : Δ →ₜ* G) (E : Type) (_ : OpField E) (i : F →ₒ E) (j : E →ₒ L)
      (ρ' : OpAction G E), Surjective π ∧ j.comp i = φ ∧ ρ'.Over i ∧ ρ'.Faithful ∧ (∀ d x, j (ρ' (π d) x) = ρ d (j x)) ∧ S ⊆ range j ∧
        ∀ x, x ∈ range j ↔ ∀ d, π d = 1 → ρ d x = x := by
  obtain ⟨G, _, _, _, _, π, s, k⟩ := ρ.exists_kernel c
  obtain ⟨E, _, i, j, ρ', e, o', q, r⟩ := o.exists_quotient π s
  have m e x (h : x ∈ S) := (r (ρ e x)).2 fun d z => (k d).1 z e x h
  refine ⟨G, _, _, _, ‹_›, π, E, _, i, j, ρ', s, e, o', s.forall.2 fun d h => (k d).2 fun e x n => ?_, q, fun x h => by simpa using m 1 x h, r⟩
  obtain ⟨y, w⟩ := m e x n
  rw [← w, ← q, h]

theorem mem_of_fixing (o : ρ.Over φ) {S : Set L} (s : IsOpSubfield S) (l : ∀ y, φ y ∈ S) (h : ∀ d, (∀ y ∈ S, ρ d y = y) → ρ d x = x) : x ∈ S := by
  obtain ⟨E, _, i, j, -, rfl⟩ := s.exists_field o.constants l
  obtain ⟨H, -, m, k⟩ := o.exists_subgroup j l
  exact k.mem_range.2 fun d => h d (forall_mem_range.2 ((m d).1 d.2))

theorem exists_near (o : ρ.Over φ) {ε : ℝ} (h : ∀ d, ‖ρ d x - x‖ ≤ ε) : ∃ y, ‖φ y - x‖ ≤ ε := by
  obtain ⟨G, _, _, _, _, π, E, _, i, j, ρ', s, rfl, o', f, q, r, -⟩ := o.exists_small (countable_singleton x)
  obtain ⟨x, rfl⟩ := r rfl
  obtain ⟨u, n, a⟩ := o'.exists_isNormal f x
  obtain ⟨y, e⟩ := n.directIntegral_mem_range o' a.symm
  have p := ρ'.integrand_conj a.symm
  have c := Label.integrand_const a.symm
  refine ⟨y, ?_⟩
  rw [OpHom.comp_apply, ← map_sub, j.rank_map, ← Label.directIntegral_const a.symm, e, ← p.directIntegral_sub c, (p.sub c).norm_directIntegral]
  refine (integral_mono (Label.integrable_rank (p.sub c).1 _) (integrable_const ε) fun g => ?_).trans (by simp)
  obtain ⟨d, w⟩ := s g⁻¹
  simpa only [← q, ← map_sub, j.rank_map, w] using h d

theorem exists_lie (o : ρ.Over φ) (f : ρ.Faithful) (x : L) {ε : ℝ} (p : 0 < ε) {V : Set Δ} (v : V ∈ 𝓝 1) :
    ∃ (G : Type) (_ : Group G) (_ : MetricSpace G) (_ : MeasurableSpace G) (_ : CGroup G) (_ : IsIsometricSMul G G) (_ : IsIsometricSMul Gᵐᵒᵖ G)
      (π : Δ →ₜ* G), NoSmallSubgroups G ∧ Surjective π ∧ ∃ y, ‖y - x‖ < ε ∧ ∀ d, π d = 1 → d ∈ V ∧ ρ d y = y := by
  have := f.t2Space
  obtain ⟨G, _, _, _, _, _, π, n, c, s, k⟩ := Galois.exists_lie Δ (inter_mem v (Metric.tendsto_nhds.1 ((ρ.continuous x).tendsto 1) _ (half_pos p)))
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage c).isCompact
  obtain ⟨y, h⟩ := (o.over_ofFixed π.ker).exists_near (x := x) (ε := ε / 2) fun d => le_of_lt (by simpa [dist_eq_norm] using (k d d.2).2)
  borelize G
  have := s.compactSpace c
  exact ⟨G, _, _, _, {}, ‹_›, ‹_›, ⟨π, c⟩, n, s, _, h.trans_lt (half_lt_self p),
    fun d e => ⟨(k d e).1, (o.mem_range_ofFixed _).1 (mem_range_self y) d e⟩⟩

theorem exists_compositum (o : ρ.Over φ) (f : ρ.Faithful) (τ : L →ₒ Ω) (j : E →ₒ Ω) (l : ∀ x, τ (φ x) ∈ range j) :
    ∃ (N : Type) (_ : OpField N) (σ : L →ₒ N) (i : E →ₒ N) (k : N →ₒ Ω) (H : Subgroup Δ) (ρ' : OpAction H N),
      k.comp σ = τ ∧ k.comp i = j ∧ IsClosed (H : Set Δ) ∧ ρ'.Over i ∧ (∀ d x, ρ' d (σ x) = σ (ρ d x)) ∧
        ∀ x, τ x ∈ range j ↔ ∀ d ∈ H, ρ d x = x := by
  have := f.t2Space
  have A := AlgClosure.galois E
  obtain ⟨ψ, e⟩ := (τ.comp φ).exists_comp_eq j l
  obtain ⟨σ, p, q⟩ : ∃ σ : L →ₒ AlgClosure E, (∀ x, σ (φ x) = AlgClosure.emb E (ψ x)) ∧ ∀ x, j.toClosure (σ x) = AlgClosure.emb Ω (τ x) := by
    obtain ⟨σ, p⟩ := o.isGalois.exists_lift ((AlgClosure.emb E).comp ψ)
    simp only [OpHom.ext_iff, OpHom.comp_apply] at p e
    obtain ⟨d, q⟩ := o.conjugate (j.toClosure.comp σ) ((AlgClosure.emb Ω).comp τ) (by ext; simp [p, e])
    exact ⟨σ.comp (ρ d), by simp [o.fixes, p], fun x => (DFunLike.congr_fun q x).symm⟩
  obtain ⟨r, w⟩ := o.exists_restriction f σ (AlgClosure.action E) (by simp [p, A.fixes])
  let r' : AbsGal E →ₜ* r.toMonoidHom.range := ⟨r.toMonoidHom.rangeRestrict, r.continuous.subtype_mk _⟩
  have s : Surjective r' := MonoidHom.rangeRestrict_surjective _
  have ker d : r' d = 1 ↔ r d = 1 := Subtype.ext_iff
  obtain ⟨N, _, i, n, ρ', a, o', b, c⟩ := A.exists_quotient r' s
  obtain ⟨σ, rfl⟩ := σ.exists_comp_eq n fun x => (c _).2 fun d z => by simp [(ker d).1 z, w]
  obtain ⟨k, h⟩ := (j.toClosure.comp n).exists_comp_eq (AlgClosure.emb Ω) fun x =>
    A.mem_of_fixing ((IsOpSubfield.range _).preimage j.toClosure) (by simp) fun d m => (c _).1 (mem_range_self x) d <| (ker d).2 <|
      f _ fun y => (n.comp σ).injective ((w d y).symm.trans (m _ ⟨_, (q y).symm⟩))
  simp only [OpHom.ext_iff, OpHom.comp_apply] at h a q w ⊢
  have kσ x : k (σ x) = τ x := (AlgClosure.emb Ω).injective (by rw [h, q])
  have ki x : k (i x) = j x := (AlgClosure.emb Ω).injective (by simp [h, a])
  have eq : ∀ d x, ρ' d (σ x) = σ (ρ d x) := s.forall.2 fun d x => n.injective ((b ..).trans (w ..))
  refine ⟨N, _, σ, i, k, _, ρ', kσ, ki, (isCompact_range r.continuous).isClosed, o', eq, fun x => ?_⟩
  have := o'.mem_range (x := σ x)
  simp only [eq, σ.injective.eq_iff, Subtype.forall] at this
  rw [← this]; simp [← kσ, ← ki, k.injective.eq_iff]

theorem exists_baseChange (o : ρ.Over φ) (f : ρ.Faithful) (τ : L →ₒ Ω) (j : E →ₒ Ω) (l : ∀ x, τ x ∈ range j ↔ x ∈ range φ) :
    ∃ (N : Type) (_ : OpField N) (σ : L →ₒ N) (i : E →ₒ N) (k : N →ₒ Ω) (ρ' : OpAction Δ N),
      k.comp σ = τ ∧ k.comp i = j ∧ ρ'.Over i ∧ ∀ d x, ρ' d (σ x) = σ (ρ d x) := by
  obtain ⟨N, _, σ, i, k, H, ρ', a, b, c, o', e, r⟩ := o.exists_compositum f τ j fun x => (l _).2 (mem_range_self x)
  have m d : d ∈ H := o.mem_of_fixes f c fun x h => o.mem_range.1 ((l x).1 ((r x).2 h)) d
  exact ⟨N, _, σ, i, k, ρ'.comp ⟨(MonoidHom.id Δ).codRestrict H m, continuous_id.subtype_mk _⟩, a, b,
    ⟨o'.mem_range.trans ⟨fun h _ => h _, fun h d => h d⟩, o'.constants⟩, fun _ => e _⟩

theorem dense_compositum (o : ρ.Over φ) {ρ' : OpAction Δ' N} {i : E →ₒ N} (o' : ρ'.Over i) (σ : L →ₒ N) (l : ∀ x, σ (φ x) ∈ range i)
    (h : ∀ d, (∀ x, ρ' d (σ x) = σ x) → d = 1) : Dense (AddSubgroup.closure (range fun p : L × E => σ p.1 * i p.2) : Set N) := fun x => by
  have fx d x := o'.mem_range.1 (l x) d
  obtain ⟨α, e⟩ := ρ'.exists_restrict σ fun d x =>
    let ⟨g, e⟩ := o.conjugate σ ((ρ' d).comp σ) (OpHom.ext (fx d)); ⟨_, (DFunLike.congr_fun e x).symm⟩
  obtain ⟨_, _, -, _, -, a⟩ := α.exists_over o.constants fun d x => σ.injective (by rw [e, fx])
  obtain ⟨G, _, _, _, _, π, M, _, i, j, β, s, rfl, b, -, q, r, k⟩ := o'.exists_small (countable_singleton x)
  obtain ⟨x, rfl⟩ := r rfl
  obtain ⟨u, m⟩ := a.exists_label (fun d w => h d (by simp [← e, w])) π
  obtain ⟨c, p⟩ := Frame.exists_fresh x
  have mv d : ((u c).image σ).image (ρ' d) = ((u c).image σ).map (· * π d) := by rw [← Label.image_map, ← m d c]; ext; simp [e]
  obtain ⟨w, z⟩ := Label.exists_preimage (v := (u c).image σ) j fun V => (k _).2 fun d t => by rw [← Label.image_apply, mv]; simp [t]
  have n : β.IsNormal w := s.forall.2 fun d => (Label.image_inj j).1 (by rw [Label.image_map, z, ← mv, ← z]; ext; simp [q])
  refine n.mem b (S := (AddSubgroup.closure _).topologicalClosure.comap (j : M →+ N)) (isClosed_closure.preimage j.continuous)
    (fun V y => subset_closure (AddSubgroup.subset_closure ⟨(u c V, y), ?_⟩)) ((Label.image_apart_iff j).1 (z ▸ by apart)).symm
  simp [← Label.image_apply w, z]

theorem surjective_of_extends (o : ρ.Over φ) {τ τ' : L →ₒ L} (e : ∀ x, τ (τ' (φ x)) = φ x) : Surjective τ :=
  let ⟨d, h⟩ := o.conjugate (.id L) (τ.comp τ') (OpHom.ext e); fun x => ⟨τ' (ρ d⁻¹ x), by simpa using DFunLike.congr_fun h (ρ d⁻¹ x)⟩

theorem exists_extension [AlgClosed L] (o : ρ.Over φ) {α : F →ₒ F} (s : Surjective α) : ∃ τ : L →ₒ L, Surjective τ ∧ τ.comp φ = φ.comp α := by
  obtain ⟨β, e, -⟩ := α.exists_inverse s
  obtain ⟨τ, p⟩ := o.isGalois.exists_lift (φ.comp α)
  obtain ⟨τ', q⟩ := o.isGalois.exists_lift (φ.comp β)
  exact ⟨τ, o.surjective_of_extends (τ' := τ') (by simp_all [OpHom.ext_iff]), p⟩

theorem exists_flow (o : ρ.Over φ) (f : ρ.Faithful) (α : OpAction (Multiplicative ℝ) F) :
    ∃ β : OpAction (Multiplicative ℝ) L, (∀ t x, β t (φ x) = φ (α t x)) ∧ ∀ t d x, β t (ρ d x) = ρ d (β t x) := by
  have := f.t2Space
  obtain ⟨γ, p, q⟩ := ρ.toAction.exists_flow (faithful_iff.1 f) o.rich (over_iff.1 o) α.toAction
  obtain ⟨β, e⟩ := (ofAction γ).exists_restrict (toOp L) fun _ _ => toOp_surjective _
  replace e t x : (toOp L (β t x)).graph = γ t⁻¹ (toOp L x).graph := by simp [e]
  refine ⟨β, fun t x => (toOp L).injective (Op.graph_inj.1 ?_), fun t d x => (toOp L).injective (Op.graph_inj.1 ?_)⟩
  · simpa [e] using p t⁻¹ (toOp F x).graph
  · simpa [← e] using q t⁻¹ d⁻¹ (toOp L x).graph

theorem flow_unique (o : ρ.Over φ) (f : ρ.Faithful) {β β' : OpAction (Multiplicative ℝ) L} (e : ∀ t x, β' t (φ x) = β t (φ x))
    (c : ∀ t d x, β t (ρ d x) = ρ d (β t x)) (c' : ∀ t d x, β' t (ρ d x) = ρ d (β' t x)) :
    ∃ z : Multiplicative ℝ →ₜ* Δ, (∀ t, z t ∈ Subgroup.center Δ) ∧ ∀ t x, β' t x = β t (ρ (z t) x) := by
  have k s t x : β' s (β t x) = β t (β' s x) := by
    obtain ⟨d, h⟩ := o.conjugate (β s) (β' s) (OpHom.ext (e s))
    simp only [h, OpHom.comp_apply, ← c, ← β.mul_apply, mul_comm]
  let γ : OpAction (Multiplicative ℝ) L := ⟨fun t => (β t⁻¹).comp (β' t), by simp, fun s t x => by simp [-mul_inv_rev, mul_inv, k], fun x =>
    continuous_iff_continuousAt.2 fun s => tendsto_iff_dist_tendsto_zero.2 <| by
      refine (((β'.continuous x).dist (β.continuous (β s⁻¹ (β' s x)))).tendsto' s 0 (by simp)).congr fun t => ?_
      simpa using ((β t⁻¹).isometry.dist_eq (β' t x) (β t (β s⁻¹ (β' s x)))).symm⟩
  obtain ⟨z, h⟩ := o.exists_restriction f (.id L) γ (by simp [γ, e])
  replace h t x : ρ (z t) x = β t⁻¹ (β' t x) := (h t x).symm
  exact ⟨z, fun t => Subgroup.mem_center_iff.2 fun d => f.eq (by simp [h, c, c']), by simp [h]⟩

end GaussianFoundations.Laurent.OpAction.Over
