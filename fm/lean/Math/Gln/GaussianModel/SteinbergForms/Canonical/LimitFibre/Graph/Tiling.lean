import Gln.GaussianModel.RankTwo.Foundations.Weights.LawOfLargeNumbersSample
import Gln.GaussianModel.RankTwo.Foundations.Weights.Measure
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticeMean

noncomputable section
namespace SteinbergForms.Canonical.Graph
open Filter Topology MeasureTheory Set Function
open scoped Pointwise
variable {G S P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group S] [TopologicalSpace S] [IsTopologicalGroup S] {Γ : Subgroup (G × S)} {U : OpenSubgroup S}

variable (Γ) in
structure Embeds : Prop where
  discrete : DiscreteTopology Γ
  compact : ∃ C, IsCompact C ∧ ∀ h, ∃ γ ∈ Γ, γ * h ∈ C
  free : ∀ γ ∈ Γ, γ.1 = 1 → γ = 1

theorem Embeds.of [T2Space G] [T2Space S] [LocallyCompactSpace G] [LocallyCompactSpace S] (h : IsLattice Γ.subtype) (free : ∀ γ ∈ Γ, γ.1 = 1 → γ = 1) : Embeds Γ :=
  let ⟨_, c, m⟩ := exists_compact_mem_nhds (1 : G × S)
  ⟨discreteTopology_of_isOpen_singleton_one (isOpen_singleton_of_finite_mem_nhds _ (continuous_subtype_val.tendsto (1 : Γ) m) (h.finite c)),
    h.cocompact.imp fun _ => And.imp_right fun h x => let ⟨γ, m⟩ := h x; ⟨γ, γ.2, m⟩, free⟩

variable (Γ U) in
def Stable (O : Set (G × S)) : Prop := ∀ γ ∈ Γ, ∀ u ∈ U, ∀ h ∈ O, γ * h * (1, u) ∈ O

variable {O : Set (G × S)} {Z : Set G} {k : S}

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup S] in
theorem Stable.compl (s : Stable Γ U O) : Stable Γ U Oᶜ := fun γ a u b h m z => m (by simpa [mul_assoc, Prod.mk_one_one] using s _ (inv_mem a) _ (inv_mem b) _ z)

protected theorem Stable.closure (s : Stable Γ U O) : Stable Γ U (closure O) := fun γ a u b _ m => map_mem_closure (f := (γ * · * (1, u))) (by fun_prop) m (s γ a u b)

variable (Γ U Z k) in
def tile : Set (G × S) := Γ * Z ×ˢ (k • (U : Set S))

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup S] in
theorem mem_tile {h} : h ∈ tile Γ U Z k ↔ ∃ γ ∈ Γ, γ.1 * h.1 ∈ Z ∧ k⁻¹ * (γ.2 * h.2) ∈ U :=
  ⟨by rintro ⟨γ, m, x, a, rfl⟩; exact ⟨_, inv_mem m, by simpa [mem_smul_set_iff_inv_smul_mem] using a⟩,
    fun ⟨γ, m, a, b⟩ => ⟨_, inv_mem m, γ * h, ⟨a, mem_smul_set_iff_inv_smul_mem.2 b⟩, by simp⟩⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup S] in
theorem stable_tile : Stable Γ U (tile Γ U Z k) := fun γ a u b _ m =>
  let ⟨_, c, x, y⟩ := mem_tile.1 m; mem_tile.2 ⟨_, mul_mem c (inv_mem a), by simpa [mul_assoc], by simpa [mul_assoc] using mul_mem y b⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup S] in
theorem Stable.slice (s : Stable Γ U O) {γ h} (m : γ ∈ Γ) (u : k⁻¹ * (γ.2 * h.2) ∈ U) (o : h ∈ O) : (γ.1 * h.1, k) ∈ O := by
  simpa [Prod.mul_def, mul_assoc] using s γ m _ (inv_mem u) h o

theorem Stable.tile_subset (s : Stable Γ U O) (l : ∀ g ∈ Z, (g, k) ∈ O) : tile Γ U (closure Z) k ⊆ closure O := fun _ m => by_contra fun z =>
  let ⟨_, c, x, y⟩ := mem_tile.1 m; s.closure.compl.slice c y z (map_mem_closure (f := (·, k)) (by fun_prop) x l)

variable [MeasurableSpace G] (μ : Measure G)

variable (Γ U) in
structure Partition (O : P → Set (G × S)) : Prop where
  isOpen (p) : IsOpen (O p)
  stable (p) : Stable Γ U (O p)
  disjoint : Pairwise (Disjoint on O)
  ae (k : S) : ∀ᵐ g ∂μ, ∃ p, (g, k) ∈ O p

variable {μ} [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] {O : P → Set (G × S)}

theorem Partition.exists_sample (h : Partition Γ U μ O) (L : Embeds Γ) {ε : ℝ} (p : 0 < ε) : ∃ m > 0, ∃ g : Fin m → G, ∀ x,
    (∑ j, (⋃ p, O p)ᶜ.indicator 1 (x * (g j, 1))) / m ≤ ε := by
  obtain ⟨C, c, back⟩ := L.compact
  have H (x : G × S) : ∃ B, μ.toFinite.real B < ε / 2 ∧ ∀ᶠ y in 𝓝 x, ∀ g ∉ B, y * (g, 1) ∈ ⋃ p, O p := by
    have o : IsOpen {z : (G × S) × G | z.1 * (z.2, 1) ∈ ⋃ p, O p} := (isOpen_iUnion h.isOpen).preimage (by fun_prop)
    obtain ⟨B, l, c, s⟩ := (o.preimage (Continuous.prodMk_right x)).measurableSet.exists_isCompact_sdiff_lt (μ := μ.toFinite) (by finiteness) (ENNReal.ofReal_pos.2 (half_pos p)).ne'
    refine ⟨Bᶜ, ENNReal.toReal_lt_of_lt_ofReal ((measure_mono_ae ((toFinite_absolutelyContinuous μ).ae_le ?_)).trans_lt s), by
      simpa only [mem_compl_iff, not_not] using! c.eventually_forall_of_forall_eventually (x₀ := x) (P := fun y g => y * (g, 1) ∈ ⋃ p, O p) fun g m => o.mem_nhds (l m)⟩
    exact ((eventually_mul_left_iff μ x.1).2 (h.ae (x.2 * 1))).mono fun g a b => ⟨mem_iUnion.2 a, b⟩
  choose B small near using H
  obtain ⟨t, -, cover⟩ := c.elim_nhds_subcover _ fun x _ => near x
  obtain ⟨m, pos, g, close⟩ := (RankTwoForms.Weight.ofMeasure μ.toFinite).exists_sample (fun x : t => (B x).indicator fun _ => 1) (half_pos p)
  refine ⟨m, pos, g, fun x => ?_⟩
  obtain ⟨γ, mem, i⟩ := back x
  obtain ⟨y, a, b⟩ := mem_iUnion₂.1 (cover i)
  have := ((le_abs_self _).trans_lt (close ⟨y, a⟩))
  refine le_trans ?_ ((sub_le_iff_le_add.1 this.le).trans ((add_le_add le_rfl ((RankTwoForms.Weight.prob_ofMeasure_le _).trans (small y).le)).trans (add_halves ε).le))
  gcongr with j
  exact indicator_apply_le' (fun z => (indicator_of_mem (by_contra fun e => z (mem_iUnion.2 ((mem_iUnion.1 (b _ e)).imp fun p k => by
    simpa [mul_assoc] using h.stable p _ (inv_mem mem) 1 (one_mem _) _ k))) 1).ge) fun _ => indicator_nonneg (by simp) _

variable [T2Space S] [SecondCountableTopology S]

variable (μ) in
theorem Embeds.exists_tile (L : Embeds Γ) (c : IsCompact (U : Set S)) (x : G × S) {N} (nhd : N ∈ 𝓝 x.1) : ∃ Z, x.1 ∈ Z ∧ IsOpen Z ∧ IsCompact (closure Z) ∧
    (∀ γ ∈ Γ, ∀ g ∈ closure Z, γ.1 * g ∈ closure Z → x.2⁻¹ * γ.2 * x.2 ∈ U → γ = 1) ∧
      (∀ k, ∀ᵐ g ∂μ, (g, k) ∈ closure (tile Γ U Z x.2) → (g, k) ∈ tile Γ U Z x.2) ∧ closure Z ⊆ N := by
  have := L.discrete
  let _ := TopologicalSpace.metrizableSpaceMetric G
  have cl : IsClosed (Γ : Set (G × S)) := Subgroup.isClosed_of_discreteTopology
  have : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 (inferInstanceAs (TopologicalSpace.SeparableSpace (Γ : Set (G × S))))
  have o := (cl.isClosedMap_subtype_val _ (isClosed_discrete ({1}ᶜ : Set Γ))).isOpen_compl
  obtain ⟨r, p, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (c.eventually_forall_of_forall_eventually (x₀ := (x.1, x.1))
    (P := fun g u => (g.2 * g.1⁻¹, x.2 * u * x.2⁻¹) ∉ Subtype.val '' ({1}ᶜ : Set Γ)) fun u _ => (o.preimage (by fun_prop)).mem_nhds fun ⟨γ, ne, e⟩ =>
      ne (Subtype.ext (L.free _ γ.2 (by simp [e]))))
  obtain ⟨s, q, k, small⟩ := ((Metric.eventually_isCompact_closedBall x.1).and (eventually_closedBall_subset nhd)).exists_gt
  obtain ⟨t, ⟨pos, lt⟩, null⟩ := exists_null_frontier_thickening μ {x.1} (lt_min p q)
  rw [Metric.thickening_singleton] at null
  have sub {r} (l : t < r) := Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (x := x.1) l.le)
  replace k := k.of_isClosed_subset isClosed_closure (sub (lt_min_iff.1 lt).2)
  refine ⟨_, Metric.mem_ball_self pos, Metric.isOpen_ball, k, fun γ m g a b u => by_contra fun ne => h (x := (g, γ.1 * g))
    ((closedBall_prod_same ..).le ⟨sub (lt_min_iff.1 lt).1 a, sub (lt_min_iff.1 lt).1 b⟩) _ u ⟨⟨γ, m⟩, by simpa, by simp [mul_assoc]⟩, fun y => ?_,
      (sub (lt_min_iff.1 lt).2).trans small⟩
  filter_upwards [ae_all_iff.2 fun γ : Γ => (eventually_mul_left_iff μ γ.1.1).2 (measure_eq_zero_iff_ae_notMem.1 null)] with g h m
  obtain ⟨γ, m, a, b⟩ := mem_tile.1 (closure_minimal (mul_subset_mul_left (prod_mono_left subset_closure)) (cl.mul_right_of_isCompact (k.prod (c.smul x.2))) m)
  exact mem_tile.2 ⟨γ, m, by_contra fun z => h ⟨γ, m⟩ ⟨a, mt (interior_subset ·) z⟩, b⟩

theorem Partition.exists_tiles [Finite P] (h : Partition Γ U μ O) (L : Embeds Γ) (c : IsCompact (U : Set S)) : ∃ (m : ℕ) (k : Fin m → S) (Z : P × Fin m → Set G),
    Partition Γ U μ (fun α => tile Γ U (Z α) (k α.2)) ∧ ∀ α, IsOpen (Z α) ∧ IsCompact (closure (Z α)) ∧ (∀ g ∈ Z α, (g, k α.2) ∈ O α.1) ∧
      ∀ γ ∈ Γ, ∀ g ∈ closure (Z α), γ.1 * g ∈ closure (Z α) → (k α.2)⁻¹ * γ.2 * k α.2 ∈ U → γ = 1 := by
  obtain ⟨C, cC, back⟩ := L.compact
  choose Z mem o cpt free null _ using fun x => L.exists_tile μ c x univ_mem
  have oT (x) : IsOpen (tile Γ U (Z x) x.2) := ((o x).prod (U.isOpen.smul _)).mul_left
  obtain ⟨t, cover⟩ := cC.elim_finite_subcover _ oT fun x _ => mem_iUnion.2 ⟨x, mem_tile.2 ⟨1, one_mem _, by simp [mem]⟩⟩
  obtain ⟨m, x, e⟩ := t.finite_toSet.fin_embedding
  let T (j) := tile Γ U (Z (x j)) (x j).2
  let R (α : P × Fin m) := O α.1 ∩ ⋂ j : Iio α.2, (closure (T j))ᶜ
  have oR (α) : IsOpen (R α) := (h.isOpen _).inter (isOpen_iInter_of_finite fun _ => isClosed_closure.isOpen_compl)
  have sR (α) : Stable Γ U (R α) := fun γ a u b y m => ⟨h.stable _ γ a u b y m.1, mem_iInter.2 fun j => stable_tile.closure.compl γ a u b y (mem_iInter.1 m.2 j)⟩
  have eq (α) : tile Γ U {g ∈ Z (x α.2) | (g, (x α.2).2) ∈ R α} (x α.2).2 = T α.2 ∩ R α := ext fun y => by
    simp only [T, mem_inter_iff (b := R α), mem_tile]
    exact ⟨fun ⟨γ, m, a, b⟩ => ⟨⟨γ, m, a.1, b⟩, by_contra ((sR α).compl.slice m b · a.2)⟩, fun ⟨⟨γ, m, a, b⟩, r⟩ => ⟨γ, m, ⟨a, (sR α).slice m b r⟩, b⟩⟩
  refine ⟨m, (x · |>.2), fun α => {g ∈ Z (x α.2) | (g, (x α.2).2) ∈ R α}, ⟨fun α => eq α ▸ (oT _).inter (oR α), fun _ => stable_tile, fun α β ne => ?_, fun k => ?_⟩,
    fun α => ⟨(o _).inter ((oR α).preimage (by fun_prop)), (cpt _).of_isClosed_subset isClosed_closure (closure_mono (sep_subset ..)), fun _ m => m.2.1,
      fun γ m g a b => free _ γ m g (closure_mono (sep_subset ..) a) (closure_mono (sep_subset ..) b)⟩⟩ <;> simp only [onFun, eq]
  · exact disjoint_left.2 fun y a b => ne (Prod.ext (h.disjoint.eq (not_disjoint_iff.2 ⟨y, a.2.1, b.2.1⟩)) (le_antisymm
      (le_of_not_gt fun l => mem_iInter.1 a.2.2 ⟨_, l⟩ (subset_closure b.1)) (le_of_not_gt fun l => mem_iInter.1 b.2.2 ⟨_, l⟩ (subset_closure a.1))))
  filter_upwards [h.ae k, ae_all_iff.2 fun j => null (x j) k] with g ⟨p, a⟩ b
  obtain ⟨γ, mem, i⟩ := back (g, k)
  obtain ⟨y, hy, i⟩ := mem_iUnion₂.1 (cover i)
  obtain ⟨j, rfl⟩ := e.ge hy
  obtain ⟨j, m, least⟩ := wellFounded_lt.has_min {j | (g, k) ∈ T j} ⟨j, by simpa [Prod.mk_one_one] using stable_tile _ (inv_mem mem) 1 (one_mem _) _ i⟩
  exact ⟨(p, j), m, a, mem_iInter.2 fun i z => least i (b i z) i.2⟩

end SteinbergForms.Canonical.Graph
