import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.CorankBounds
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Axioms

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Surface.Var Divisor Filter Topology MeasureTheory Numbers

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {𝓛 : LeafFamily v} {u : ℕ → ℝ} {β : Profile G} {p : Pair v u β} {d : ℕ} {q q' : ℝ} {Q Q' : ℕ → Set Site} {r r' : ℕ → ℕ → ℕ → Root Ω G P} {X : ℕ → Ω.Sub Unit}

theorem Numbers.IsCount.sub {F F' : ℕ → ℕ → ℝ} : IsCount d q F → IsCount d q F' → IsCount d q fun a b => F a b - F' a b
  | ⟨a, b, c, σ, h⟩, ⟨a', b', c', σ', k⟩ => ⟨a - a', b - b', c - c', σ - σ', fun _ _ x => by simp only [h _ _ x, k _ _ x]; ring⟩

namespace Pair

omit [IsRich Ω] in
theorem rank_swap (r r') : p.swap.rank X r' r = p.rank X r r' := by ext; rw [rank, rank, unit, unit, inf_comm (r _).source, sup_comm, mul_comm]

omit [IsRich Ω] in
theorem Apart.swap (a : p.Apart Q Q') : p.swap.Apart Q' Q := ⟨a.right, a.left, fun n => (a.roots n).symm⟩

omit [IsRich Ω] in
theorem Apart.off (a : p.Apart Q Q') (n) : Disjoint (Q n) (p.R n ∪ Q' n) := (a.left n).symm.union_right (a.roots n)

omit [IsRich Ω] in
theorem Tests.isCount {s} (t : p.Tests 𝓛 X s Q') (a : p.Apart Q Q') (c : Counts 𝓛 u β p.T Q d q r) :
    letI F (a b) := limUnder (hyperfilter ℕ) (p.rank X (r a b) s)
    IsCount d q F ∧ ∀ a b, Deep d a b → Tendsto (p.rank X (r a b) s) (hyperfilter ℕ) (𝓝 (F a b)) := by
  obtain ⟨Y, κ, t, l, e⟩ := t
  obtain ⟨F, ⟨c₀, c₁, c₂, σ, f⟩, h⟩ := c.count t fun n => (a.off n).mono_right (l n)
  have k (a b x) := (h a b x).congr' (e.mono fun _ e => e (r a b))
  exact ⟨⟨c₀, c₁, c₂, σ, fun a b x => (k a b x).limUnder_eq.trans (f a b x)⟩, fun a b x => tendsto_nhds_limUnder ⟨_, k a b x⟩⟩

variable (a : p.Apart Q Q') (c : Counts 𝓛 u β p.T Q d q r) (c' : Counts 𝓛 u β p.T' Q' d q' r')

include a c c'

theorem exists_counts (x : p.HasExactLeafNets 𝓛 X ∧ p.swap.HasExactLeafNets 𝓛 X) : ∃ Φ : ℕ → ℕ → ℕ → ℕ → ℝ, (∀ a b, Deep d a b → IsCount d q' (Φ a b) ∧ IsCount d q (Φ · · a b)) ∧
    ∀ {a b a' b'}, Deep d a b → Deep d a' b' → Tendsto (p.rank X (r a b) (r' a' b')) (hyperfilter ℕ) (𝓝 (Φ a b a' b')) :=
  have h {i j} (y : Deep d i j) := (x.1.tests_of_isFlat x.2 (c'.hung i j) a.right (c'.flat y)).isCount a c
  ⟨fun a b a' b' => limUnder (hyperfilter ℕ) (p.rank X (r a b) (r' a' b')),
    fun i j y => ⟨by simpa only [rank_swap] using ((x.2.tests_of_isFlat x.1 (c.hung i j) a.left (c.flat y)).isCount a.swap c').1, (h y).1⟩, fun y z => (h z).2 _ _ y⟩

theorem exists_branches (k k' : ℕ) : ∃ B B' : ThinBranchSequence 𝓛 u, p.Apart (fun n => (B.b n).sites) (fun n => (B'.b n).sites) ∧
    (∀ᶠ n in hyperfilter ℕ, ∑ j, (((B.b n).leaf j).frame (B.k j)).width ≤ (k + 1) * u n) ∧
    (∀ᶠ n in hyperfilter ℕ, ∑ j, (((B'.b n).leaf j).frame (B'.k j)).width ≤ (k' + 1) * u n) ∧ ∀ {X}, p.HasExactLeafNets 𝓛 X ∧ p.swap.HasExactLeafNets 𝓛 X →
      Tendsto (fun n => p.rank X (r k k) (r' k' k') n - p.rank X B.root B'.root n) (hyperfilter ℕ) (𝓝 0) := by
  obtain ⟨B, s, w, h⟩ := c.branch k
  obtain ⟨B', s', w', h'⟩ := c'.branch k'
  have left (n) := (a.left n).mono_right (s n)
  refine ⟨B, B', ⟨left, fun n => (a.right n).mono_right (s' n), fun n => (a.roots n).mono (s n) (s' n)⟩, w 1 one_pos, w' 1 one_pos, fun x => ?_⟩
  obtain ⟨Y, κ, t, l, e⟩ := x.1.tests_of_isFlat x.2 (c'.hung k' k') a.right (c'.flat (deep_self ..))
  obtain ⟨Y', κ', t', l', e'⟩ := x.2.tests_root_of_disjoint_sites B left
  refine (add_zero (0 : ℝ) ▸ (h Y κ t fun n => (a.off n).mono_right (l n)).add
    (h' Y' κ' t' fun n => (a.swap.off n).mono_right ((l' n).trans (Set.union_subset_union_right _ (s n))))).congr' ?_
  filter_upwards [e, e'] with n e e'
  rw [e (r k k), e B.root, e' (r' k' k'), e' B'.root, rank_swap, rank_swap]; ring

end Pair

omit [IsRich Ω] in
theorem IsGraph.whole_le {T T' : Frame Ω G P} {s U X} {ψ : Profile G} {g : G} (i : IsGraph T T' s U 0 X) (m : T ∈ S.frames) (m' : T' ∈ S.frames)
    (d : Disjoint T.sites T'.sites) (one : ∀ x ∈ closure U, 0 < ψ x) (near : ∀ x ∈ tsupport ψ, g⁻¹ * x ∈ S.nhd) : T.space ⊓ T'.space ≤ X := by
  have fits {T} (m : T ∈ S.frames) : ∀ᶠ t : ℝ in 𝓝[>] 0, S.Fits T (g⁻¹ • s • t • ψ) := nhdsWithin_le_nhds <|
    ((Continuous.tendsto' (f := fun t : ℝ => S.bound * (max s 0 * (max t 0 * ψ.peak))) (by fun_prop) 0 0 (by simp)).eventually_le_const T.width_pos).mono
      fun t l => ⟨m, fun x k => by rw [tsupport_translate_eq] at k; simpa using near _ (tsupport_smul_subset _ _ (tsupport_smul_subset _ _ k)), by simpa using l⟩
  refine excess_eq_zero₂.1 <| (exc_nonneg ..).antisymm' <| ge_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto' (f := fun t : ℝ =>
    T.unit * (T.width + T'.width + S.bound * (g⁻¹ • s • t • ψ).peak) ^ 2 * (T'.unit * (g⁻¹ • s • t • ψ).area))
      (by simp only [peak_translate, area_translate, peak_smul, area_smul]; fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [fits m, fits (S.translate_mem m' g), self_mem_nhdsWithin] with t f f' (z : 0 < t)
  refine le_trans (excess_mono₃ le_rfl ?_) (S.excess_diagonal_le₅ f f' d :)
  rw [Frame.D_translate_right, smul_inv_smul]; exact i.ge fun x k => mul_pos (lt_max_of_lt_left z) (one x k)

variable [v.Pointed] {y y' : v.variety.Cl}

namespace Small

variable (s : Small y) (s' : Small y')

include s

theorem nef (a b) : Variety.Nef (mixed y a b) := (s.add.smul a.cast_nonneg).add (s.sub.smul b.cast_nonneg)

include s'

theorem jointVolume_eq (a b a' b' : ℕ) (g : G) : jointVolume (mixed y a b) (mixed y' a' b') g =
    ((a + b + a' + b') / 2) ^ 2 + (a - b) ^ 2 * (y ⬝ y) + (a' - b') ^ 2 * (y' ⬝ y') + 2 * (a - b) * (a' - b') * (y ⬝ v.shiftCl g y') := by
  have h : v.shiftCl g v.H = v.H := (Surface.Var.Map.cl_H ..).trans (one_smul ..)
  have k : v.H ⬝ v.shiftCl g y' = 0 := by rw [← h, dot_shiftCl, s'.prim]
  simp only [Surface.Var.jointVolume_eq, mixed, map_add, map_sub, map_smul, h, add_dot, dot_add, sub_dot, dot_sub, smul_dot, dot_smul, dot_comm _ v.H, s.prim,
    s'.prim, k, show v.H ⬝ v.H = 1 from v.tower.H_dot_H]
  ring

theorem continuous : Continuous fun g : G => y ⬝ v.shiftCl g y' := continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε e => by
  filter_upwards [eventually_le_jointVolume (g := g) (s.nef 1 0) (s'.nef 1 0) (sub_lt_self _ e),
    eventually_le_jointVolume (g := g) (s.nef 1 0) (s'.nef 0 1) (sub_lt_self _ e)] with h a b
  simp only [s.jointVolume_eq s'] at a b
  push_cast at a b
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end Small

theorem exists_signed (rules : HasRules v.frames) (g : G) : ∃ N ∈ 𝓝 g, ∀ U ⊆ N, IsOpen U → volume (frontier U) = 0 →
    ∀ {good d} {y y' : v.variety.Cl}, Ample good → 0 < d → Small y → Small y' → ∀ ε > 0, ∀ᶠ t in 𝓝[≥] 0, ∀ᶠ β in thin G,
      ∀ {u} (p : Pair v u β) {𝓛 Q Q' r r' X}, p.Ready 𝓛 (good β) d y y' Q Q' r r' X → (∀ᶠ n in hyperfilter ℕ, IsGraph (p.T n) (p.T' n) (u n) U t (X n)) →
        ∀ᶠ n in hyperfilter ℕ, |signed d (fun a b a' b' => p.rank p.whole (r a b) (r' a' b') n - p.rank X (r a b) (r' a' b') n) -
          8 * (t ^ 2 * ∫ g in U, y ⬝ v.shiftCl g y')| ≤ ε * t ^ 2 := by
  obtain ⟨N, n, h⟩ := Eventually.exists_mem_of_smallSets rules
  obtain ⟨b, ⟨trees, rem⟩, b0⟩ := (h.and (eventually_gt_atTop 0)).exists
  obtain ⟨O, near, opn, mem⟩ := eventually_nhds_iff.1 (((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).eventually_mem (inter_mem n S.nhd_mem))
  obtain ⟨K, ⟨m, compact, closed⟩, le⟩ := (isCompact_isClosed_basis_nhds g).mem_iff.1 (opn.mem_nhds mem)
  refine ⟨K, m, fun U l o null good d y y' ample d0 s s' ε e => ?_⟩
  replace l := closure_minimal l closed
  have k := compact.of_isClosed_subset isClosed_closure l
  have trivial {u β} {p : Pair v u β} {𝓛 X} (x : p.HasExactLeafNets 𝓛 X) {n} (i : IsGraph (p.T n) (p.T' n) (u n) U 0 (X n)) (r r') :
      p.rank X r r' n = p.rank p.whole r r' n := by
    obtain ⟨ψ, one, sub, -⟩ := exists_outer k null opn (l.trans le) one_pos
    rw [Pair.rank, Pair.rank, (x.le n).antisymm (i.whole_le (v.subset (p.sized n).mem) (v.subset (p.sized' n).mem) (p.disjoint n)
      (fun x m => one_pos.trans (one x m)) fun x m => (near x (sub m)).2)]
  obtain rfl | ne := U.eq_empty_or_nonempty
  · refine .of_forall fun t => .of_forall fun β u p _ _ _ _ _ X x i => i.mono fun n i => ?_
    simp [trivial x.leafy.1 ⟨i.on, fun h => i.le (by simpa using h), fun _ => i.ge (by simp)⟩, signed]; positivity
  rw [← Set.Ioi_insert, nhdsWithin_insert, eventually_sup, eventually_pure]
  refine ⟨.of_forall fun β u p _ _ _ _ _ X x i => i.mono fun n i => by simp [trivial x.leafy.1 i, signed], ?_⟩
  have fin : volume U ≠ ⊤ := ne_top_of_le_ne_top k.measure_ne_top (measure_mono subset_closure)
  have pos : 0 < volume.real U := ENNReal.toReal_pos (o.measure_ne_zero _ ne) fin
  have int {f : G → ℝ} (c : Continuous f) := ((c.continuousOn.integrableOn_compact (μ := volume) k).mono_set subset_closure).integrable
  obtain ⟨M, range⟩ := exists_range d d0 (y ⬝ y) (y' ⬝ y') 12 (half_pos (div_pos e pos))
  obtain ⟨ψ, one, sub, area⟩ := exists_outer k null opn (l.trans le) (show 0 < volume.real U / (2 * M + 11) ^ 2 by positivity)
  have cont := s.continuous s'
  have lower := (Set.finite_Iic (M, M, M, M)).eventually_all.2 fun x _ => eventually_le_corank rem b0 ample o k (fun x m => (near x (le (l (subset_closure m)))).1)
    (f := jointVolume (mixed y x.1 x.2.1) (mixed y' x.2.2.1 x.2.2.2)) (by rw [funext (s.jointVolume_eq s' _ _ _ _)]; fun_prop)
    (fun g => have n := (s.nef x.1 x.2.1).add ((Map.act v g).towerHom.nef (s'.nef x.2.2.1 x.2.2.2)); n.dot_nonneg n) pos
  filter_upwards [lower, self_mem_nhdsWithin, ((((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const ψ.peak).const_mul b).eventually_le_const (u := 2⁻¹)
    (by simp)).filter_mono nhdsWithin_le_nhds] with t lower (t0 : 0 < t) peak
  filter_upwards [(Set.finite_Iic _).eventually_all.2 lower, thin_support (inv_mem_nhds_one G n),
    (tendsto_peak_thin.const_mul b).eventually_le_const (u := 2⁻¹) (by simp)] with β lower cell slim u p 𝓛 Q Q' r r' X x graph
  obtain ⟨Φ, count, lim⟩ := Pair.exists_counts x.apart x.left x.right x.whole
  obtain ⟨Ψ, count', lim'⟩ := Pair.exists_counts x.apart x.left x.right x.leafy
  have t₀ {a b a' b'} (i : Deep d a b) (j : Deep d a' b') := (lim i j).sub (lim' i j)
  have z := deep_near d
  suffices |signed d (fun a b a' b' => Φ a b a' b' - Ψ a b a' b') - 8 * (t ^ 2 * ∫ g in U, y ⬝ v.shiftCl g y')| < ε * t ^ 2 from
    (((((t₀ z z).sub (t₀ z z.symm)).sub (t₀ z.symm z)).add (t₀ z.symm z.symm)).sub_const _).abs.eventually_le_const this
  refine (range (t ^ 2 * volume.real U) _ _ (by positivity) (fun a b i => ⟨(count a b i).1.sub (count' a b i).1, (count a b i).2.sub (count' a b i).2⟩)
    ?_ fun i il j jl => ?_).trans_lt (by field_simp; norm_num)
  · rintro a ⟨a2, al⟩ c ⟨c2, cl⟩ a' al' c' cl' i j
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' a2
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' c2
    refine ge_of_tendsto (t₀ i j) <| (lower (a, c, a', c') ⟨by dsimp; omega, by dsimp; omega, al', cl'⟩ p x.apart (x.left.hung ..) (x.right.hung ..)
      (x.full i j) graph).mono fun n h => ?_
    simp only [s.jointVolume_eq s'] at h
    rw [integral_add (int continuous_const) (int (by fun_prop)), integral_const_mul, setIntegral_const, smul_eq_mul] at h
    push_cast; linarith only [h, Pair.rank_add_corank_le x.leafy.1.le (x.left.hung (a + 2) (c + 2)) (x.right.hung a' c') n]
  obtain ⟨B, B', apart, w, w', eq⟩ := Pair.exists_branches x.apart x.left x.right i j
  have lim := ((t₀ (deep_self d i) (deep_self d j)).sub (eq x.whole)).add (eq x.leafy)
  rw [sub_zero, add_zero] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [graph, p.eventually_corank_diagonal_le_area_mul (ψ := t • ψ) trees b0.le n apart (fun x m => (near x (sub (tsupport_smul_subset _ _ m))).1)
    (by simpa [tsupport_star_eq, Set.inv_subset] using cell) ⟨by simpa [t0.le] using peak, slim⟩ w w'] with n graph hi
  have h₁ := Pair.rank_add_corank x.leafy.1.on x.leafy.1.le B B' apart n
  have h₂ := p.corank_anti (r := B.root) (r' := B'.root) (X := p.diagonal (t • ψ)) (Y := X) (B.b n).unit_pos (B'.b n).unit_pos
    (graph.ge fun g m => by simp [one g m, t0, t0.le])
  have h₃ : ψ.area * (i + j + 11) ^ 2 ≤ volume.real U * (i + j + 12) ^ 2 := by
    have : volume.real U / (2 * M + 11) ^ 2 * (i + j + 11) ^ 2 ≤ volume.real U := by grw [il, jl, ← two_mul]; field_simp; rfl
    grw [area]; nlinarith only [this, pos, show 0 ≤ volume.real U * (i + j) by positivity]
  rw [area_smul, max_eq_left t0.le] at hi
  linarith only [h₁, h₂, hi, mul_le_mul_of_nonneg_left h₃ (sq_nonneg t)]

end SteinbergRankThree.Picard.Modules
