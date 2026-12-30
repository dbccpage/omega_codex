import Gln.GaussianModel.SteinbergRankThree.Surface.Profile.Area
import Gln.GaussianModel.SteinbergRankThree.Surface.Level
noncomputable section
namespace SteinbergRankThree
open Maass Divisor Filter Topology MeasureTheory Function
open scoped Pointwise

variable {G : HaarGroup} {ψ φ : Profile G} {c δ ε : ℝ} {V : Set G}

namespace Level
variable {U U' : Level G}

@[simp] theorem bot_fixes : (⊥ : Level G).Fixes ψ := by simp [Fixes]

theorem fixes_iff_about : U.Fixes ψ ↔ ∀ u ∈ U, ψ.about u = ψ :=
  ⟨fun f u m => by ext; simp [f _ (inv_mem m)], fun f u m g => by simpa using DFunLike.congr_fun (f _ (inv_mem m)) g⟩

theorem fixes_star_iff : U.Fixes ψ.star ↔ ∀ u ∈ U, ∀ g, ψ (u * g) = ψ g := by
  constructor <;> exact fun f u m g => by simpa using f _ (inv_mem m) g⁻¹

theorem Fixes.anti (f : U.Fixes ψ) (l : U' ≤ U) : U'.Fixes ψ := fun u m => f u (l m)

@[simp] theorem fixes_zero : U.Fixes 0 := fun _ _ _ => rfl

theorem Fixes.lower (f : U.Fixes ψ) (δ) : U.Fixes (ψ.lower δ) := fun u m g => by simp [f u m]

theorem Fixes.smul (f : U.Fixes ψ) (c : ℝ) : U.Fixes (c • ψ) := fun u m g => by simp [f u m]

theorem Fixes.translate (f : U.Fixes ψ) (g : G) : U.Fixes (g • ψ) := fun u m g => by simp [← mul_assoc, f u m]

theorem Fixes.add (f : U.Fixes ψ) (k : U.Fixes φ) : U.Fixes (ψ + φ) := fun u m g => by simp [f u m, k u m]

theorem Fixes.sub (f : U.Fixes ψ) (k : U.Fixes φ) : U.Fixes (ψ - φ) := fun u m g => by simp [f u m, k u m]

theorem Fixes.sup (f : U.Fixes ψ) (k : U.Fixes φ) : U.Fixes (ψ ⊔ φ) := fun u m g => by simp [f u m, k u m]

theorem Fixes.inf (f : U.Fixes ψ) (k : U.Fixes φ) : U.Fixes (ψ ⊓ φ) := fun u m g => by simp [f u m, k u m]

theorem Fixes.mul_mem_tsupport (f : U.Fixes ψ) {g u} (k : g ∈ tsupport ψ) (m : u ∈ U) : g * u ∈ tsupport ψ := by
  rw [← fixes_iff_about.1 f u m, tsupport_about_eq]; simpa

theorem eventually_thin {p : Profile G → Prop} : (∀ᶠ α in U.thin, p α) ↔
    ∃ V ∈ 𝓝ˢ (U : Set G), ∃ δ > 0, ∀ α : Profile G, α ≠ 0 → U.Fixes α → tsupport α ⊆ V → α.peak ≤ δ → p α := by
  rw [thin, ((((𝓝ˢ (U : Set G)).basis_sets.smallSets.comap _).inf (Metric.nhds_basis_closedBall.comap _)).inf_principal _).eventually_iff]
  exact ⟨fun ⟨(V, δ), ⟨n, d⟩, h⟩ => ⟨V, n, δ, d, fun α z f a b => h ⟨⟨a, by simpa [abs_of_nonneg]⟩, z, f⟩⟩,
    fun ⟨V, n, δ, d, h⟩ => ⟨(V, δ), ⟨n, d⟩, fun α m => h α m.2.1 m.2.2 m.1.1 (by simpa [abs_of_nonneg] using m.1.2)⟩⟩

variable (U)

theorem isCompact : IsCompact (U : Set G) := U.compact

theorem exists_cutoff {K : Set G} (c : IsCompact K) (i : ∀ g ∈ K, ∀ u ∈ U, g * u ∈ K) (v : V ∈ 𝓝ˢ K) :
    ∃ χ : Profile G, U.Fixes χ ∧ tsupport χ ⊆ V ∧ (∀ g ∈ K, χ g = 1) ∧ ∀ g, χ g ≤ 1 := by
  obtain ⟨W, o, k, w⟩ := c.exists_isOpen_closure_subset v
  obtain ⟨χ, a, b, r⟩ := exists_profile c o k
  let f (g : G) := sInf ((fun u => χ (g * u)) '' U)
  have e (g t) : t ≤ f g ↔ ∀ u ∈ U, t ≤ χ (g * u) :=
    (le_csInf_iff ⟨0, Set.forall_mem_image.2 fun _ _ => χ.nonneg _⟩ ⟨_, 1, one_mem U, rfl⟩).trans Set.forall_mem_image
  have n (g) : 0 ≤ f g := (e ..).2 (by simp)
  have l (g) : f g ≤ χ g := by simpa using (e g _).1 le_rfl 1 (one_mem U)
  have s : support f ⊆ support χ := fun g m z => m (le_antisymm (z ▸ l g) (n g))
  have t (g u) (m : u ∈ U) : f g ≤ f (g * u) := (e ..).2 fun v k => mul_assoc g u v ▸ (e g _).1 le_rfl _ (mul_mem m k)
  exact ⟨.ofFun f n (U.isCompact.continuous_sInf (χ.continuous.comp continuous_mul)) (χ.hasCompactSupport.mono s),
    fun u m g => le_antisymm (by simpa using t (g * u) _ (inv_mem m)) (t g u m), (closure_mono (s.trans b)).trans w,
    fun g m => le_antisymm ((l g).trans (r g)) ((e ..).2 fun u k => (a _ (i g m u k)).ge), fun g => (l g).trans (r g)⟩

theorem exists_flat (v : V ∈ 𝓝ˢ (U : Set G)) (e : 0 < ε) : ∃ β : Profile G, U.Fixes β ∧ tsupport β ⊆ V ∧ β.peak = 1 ∧
    (∀ᶠ g in 𝓝ˢ (U : Set G), β g = 1) ∧ volume.real (tsupport β) ≤ (1 + ε) * volume.real {g | β g = 1} := by
  obtain ⟨χ, f, s, a, -⟩ := U.exists_cutoff U.isCompact (fun _ m _ => mul_mem m) (isOpen_interior.mem_nhdsSet.2 (subset_interior_iff_mem_nhdsSet.2 v))
  let K := {g | 1 / 2 ≤ χ g}
  have l : K ⊆ tsupport χ := fun g m => subset_tsupport χ (one_half_pos.trans_le m).ne'
  have c : IsCompact K := .of_isClosed_subset χ.hasCompactSupport (isClosed_le continuous_const χ.continuous) l
  have n : K ∈ 𝓝ˢ (U : Set G) := mem_nhdsSet_iff_forall.2 fun g m => (χ.continuous.tendsto' g 1 (a g m)).eventually (le_mem_nhds one_half_lt_one)
  have n₁ := nhds_le_nhdsSet (s := (U : Set G)) (one_mem U) n
  have p : 0 < volume.real K := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ n₁).ne' c.measure_ne_top
  obtain ⟨W, k, o, w⟩ := K.exists_isOpen_lt_of_lt (μ := volume) (.ofReal ((1 + ε) * volume.real K))
    ((ENNReal.lt_ofReal_iff_toReal_lt c.measure_ne_top).2 (lt_mul_left p (by simpa)))
  obtain ⟨β, i, t, b, r⟩ := U.exists_cutoff c (fun g m u k => (f u k g).ge.trans' m)
    (inter_mem (subset_interior_iff_mem_nhdsSet.1 (l.trans s)) (o.mem_nhdsSet.2 k))
  refine ⟨β, i, fun _ m => (t m).1, le_antisymm (peak_le.2 r) (b 1 (mem_of_mem_nhds n₁) ▸ β.le_peak 1), mem_of_superset n b, ?_⟩
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono fun _ m => (t m).2).trans w.le)).trans ?_
  exact mul_le_mul_of_nonneg_left (measureReal_mono b (measure_ne_top_of_subset (fun g m => subset_tsupport β (ne_zero_of_eq_one m))
    (IsCompact.measure_ne_top β.hasCompactSupport))) (by positivity)

theorem mul_mem_nhdsSet (v : V ∈ 𝓝 1) : V * (U : Set G) ∈ 𝓝ˢ (U : Set G) := subset_interior_iff_mem_nhdsSet.1 fun u m =>
  subset_interior_mul_left ⟨1, mem_interior_iff_mem_nhds.2 v, u, m, one_mul u⟩

theorem mul_mem_nhdsSet' (v : V ∈ 𝓝 1) : (U : Set G) * V ∈ 𝓝ˢ (U : Set G) := subset_interior_iff_mem_nhdsSet.1 fun u m =>
  subset_interior_mul_right ⟨u, m, 1, mem_interior_iff_mem_nhds.2 v, mul_one u⟩

theorem exists_fixes_star : ∃ V ∈ 𝓝ˢ (U : Set G), ∀ α : Profile G, U.Fixes α → tsupport α ⊆ V → U.Fixes α.star := by
  refine ⟨_, U.mul_mem_nhdsSet (inv_mem_nhds_one G U.normal), fun α f s => fixes_star_iff.2 ?_⟩
  have k (u) (m : u ∈ U) (g) : α g ≤ α (u * g) := by
    by_cases z : α g = 0
    · simp [z]
    obtain ⟨a, n, b, k, rfl⟩ := s (subset_tsupport α z)
    simp only [← mul_assoc, f b k]
    simpa [mul_assoc] using (f _ (n u m) a).ge
  exact fun u m g => le_antisymm (by simpa using k _ (inv_mem m) (u * g)) (k u m g)

theorem exists_flat_mem {s : Set (Profile G)} (m : s ∈ U.thin) (v : V ∈ 𝓝ˢ (U : Set G)) (e : 0 < ε) : ∃ β : Profile G,
    (∀ᶠ η : ℝ in 𝓝[>] 0, η • β ∈ s) ∧ U.Fixes β ∧ U.Fixes β.star ∧ tsupport β ⊆ V ∧ β.peak = 1 ∧ (∀ᶠ g in 𝓝ˢ (U : Set G), β g = 1) ∧
      volume.real (tsupport β) ≤ (1 + ε) * volume.real {g | β g = 1} := by
  obtain ⟨W, w, δ, d, h⟩ := eventually_thin.1 m
  obtain ⟨N, n, k⟩ := U.exists_fixes_star
  obtain ⟨β, f, t, p, r⟩ := U.exists_flat (inter_mem v (inter_mem w n)) e
  simp only [Set.subset_inter_iff] at t
  exact ⟨β, mem_of_superset (Ioc_mem_nhdsGT d) fun η m => h _ (peak_pos.1 (by simp [p, m.1])) (f.smul η)
    ((tsupport_smul_subset ..).trans t.2.1) (by simp [p, m.2, d.le]), f, k β f t.2.2, t.1, p, r⟩

instance thin_neBot : U.thin.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m =>
  let ⟨_, h, _⟩ := U.exists_flat_mem m univ_mem one_pos; h.exists.elim fun _ k => ⟨_, k⟩

instance : (𝓝ˢ (U : Set G)).IsCountablyGenerated := by
  obtain ⟨s, b⟩ := (𝓝 (1 : G)).exists_antitone_basis
  refine HasBasis.isCountablyGenerated (p := fun _ => True) (s := fun n => s n * (U : Set G)) ⟨fun V => ⟨fun v => ?_, fun ⟨n, _, l⟩ => ?_⟩⟩
  · obtain ⟨W, w, l⟩ := compact_open_separated_mul_left U.isCompact isOpen_interior (subset_interior_iff_mem_nhdsSet.2 v)
    exact (b.mem_iff.1 w).imp fun n k => ⟨trivial, (Set.mul_subset_mul_right k).trans (l.trans interior_subset)⟩
  · exact mem_of_superset (U.mul_mem_nhdsSet (b.mem n)) l

instance : U.thin.IsCountablyGenerated := by
  obtain ⟨s, b⟩ := (𝓝ˢ (U : Set G)).exists_antitone_basis
  have := b.1.smallSets.isCountablyGenerated
  unfold thin; infer_instance

theorem thin_ne_zero : ∀ᶠ α in U.thin, α ≠ 0 := mem_inf_of_right fun _ => And.left

theorem thin_fixes : ∀ᶠ α in U.thin, U.Fixes α := mem_inf_of_right fun _ => And.right

theorem thin_support (v : V ∈ 𝓝ˢ (U : Set G)) : ∀ᶠ α : Profile G in U.thin, tsupport α ⊆ V :=
  eventually_thin.2 ⟨V, v, 1, one_pos, fun _ _ _ s _ => s⟩

theorem thin_fixes_star : ∀ᶠ α : Profile G in U.thin, U.Fixes α.star :=
  let ⟨V, v, h⟩ := U.exists_fixes_star; eventually_thin.2 ⟨V, v, 1, one_pos, fun α _ f s _ => h α f s⟩

theorem tendsto_peak : Tendsto Divisor.peak U.thin (𝓝 0) := tendsto_inf_left (tendsto_inf_right tendsto_comap)

theorem tendsto_area : Tendsto Divisor.area U.thin (𝓝 0) := by
  obtain ⟨K, c, n⟩ := exists_compact_superset U.isCompact
  refine squeeze_zero' (.of_forall area_nonneg) ?_ (by simpa using (U.tendsto_peak.pow 2).mul_const (volume.real K))
  filter_upwards [U.thin_support (subset_interior_iff_mem_nhdsSet.1 n)] with α s
  exact α.area_le.trans (mul_le_mul_of_nonneg_left (measureReal_mono s c.measure_ne_top) (sq_nonneg _))

theorem tendsto_thin {I : Type*} {l : Filter I} {α : I → Profile G} (s : ∀ V ∈ 𝓝ˢ (U : Set G), ∀ᶠ i in l, tsupport (α i) ⊆ V)
    (p : Tendsto (fun i => (α i).peak) l (𝓝 0)) (z : ∀ᶠ i in l, α i ≠ 0) (f : ∀ᶠ i in l, U.Fixes (α i)) : Tendsto α l U.thin :=
  tendsto_inf.2 ⟨tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_smallSets_iff.2 s), tendsto_comap_iff.2 p⟩, tendsto_principal.2 (z.and f)⟩

theorem tendsto_star : Tendsto Divisor.star U.thin U.thin := by
  refine U.tendsto_thin (fun V v => ?_) (by simpa using U.tendsto_peak) (U.thin_ne_zero.mono fun α => by simp only [← peak_pos, peak_star, imp_self])
    U.thin_fixes_star
  simpa only [tsupport_star_eq, Set.inv_subset] using U.thin_support (V := V⁻¹) (continuous_inv.tendsto_nhdsSet (fun _ m => inv_mem m) v)

theorem tendsto_smul (p : 0 < c) : Tendsto (c • ·) U.thin U.thin :=
  U.tendsto_thin (fun _ v => (U.thin_support v).mono fun _ => (tsupport_smul_subset ..).trans) (by simpa using U.tendsto_peak.const_mul (max c 0))
    (U.thin_ne_zero.mono fun α z => peak_pos.1 (by simp [p, peak_pos.2 z])) (U.thin_fixes.mono fun _ f => f.smul c)

@[simp] theorem thin_bot : (⊥ : Level G).thin = Maass.thin G := by
  have e : 𝓝ˢ ((⊥ : Level G) : Set G) = 𝓝 1 := nhdsSet_singleton
  refine Filter.ext' fun p => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨V, v, δ, d, h⟩ := eventually_thin.1 h
    filter_upwards [Maass.thin_ne_zero, Maass.thin_support (e ▸ v), thin_le d] with α z s l using h α z bot_fixes s (peak_le.2 l)
  · obtain ⟨V, v, δ, d, h⟩ := Maass.eventually_thin.1 h
    exact eventually_thin.2 ⟨V, e ▸ v, δ, d, fun α z _ s l => h α z ((subset_tsupport _).trans s) (peak_le.1 l)⟩

end Level

theorem tendsto_peak_thin : Tendsto Divisor.peak (thin G) (𝓝 0) := Level.thin_bot ▸ Level.tendsto_peak ⊥

theorem tendsto_area_thin : Tendsto Divisor.area (thin G) (𝓝 0) := Level.thin_bot ▸ Level.tendsto_area ⊥

end SteinbergRankThree
