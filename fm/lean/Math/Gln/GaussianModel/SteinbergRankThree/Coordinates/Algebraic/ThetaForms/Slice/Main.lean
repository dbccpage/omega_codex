import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.Slice.Sum
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Mass
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Defs

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A : Addr → ℝ} {H δ : ℝ}

private theorem exists_steps (a : IsThickness A) (h : ∀ u, A u ≤ H) (p : 0 < H) (d : 0 < δ) : ∃ (B : Addr → ℝ) (F : Finset ℝ), Measurable B ∧
    (∀ u, A u - δ ≤ B u ∧ B u ≤ max (A u) 0) ∧ (∀ u, 0 < B u → B u ∈ F) ∧ (∀ r ∈ F, r ∈ Set.Ioc 0 H ∧ volume {u | B (-u) = r} ≠ ⊤) ∧
      ∑ r ∈ F, volume.real {u | B (-u) = r} * (r ^ 3 / 6) ≤ mass A / density := by
  let B (u) := ⌊A u / δ⌋₊ * δ
  have := a.continuous
  have m : Measurable B := by fun_prop
  have l (u) : B u ≤ max (A u) 0 := (le_div_iff₀ d).1 (le_trans (by gcongr; simp) (Nat.floor_le (by positivity)))
  have i := a.integrable_cube.comp_neg
  have s (r) : MeasurableSet {u | B (-u) = r} := m.comp measurable_neg (.singleton r)
  have k {r} (p : 0 < r) : ∀ u ∈ {u | B (-u) = r}, r ^ 3 / 6 ≤ max (A (-u)) 0 ^ 3 / 6 := by rintro u rfl; gcongr; apply l
  have f {r} (p : 0 < r) : volume {u | B (-u) = r} ≠ ⊤ := measure_ne_top_of_subset (k p) (i.measure_ge_lt_top (by positivity)).ne
  refine ⟨B, {r ∈ (Finset.Iic ⌊H / δ⌋₊).image fun n : ℕ => n * δ | r ∈ Set.Ioc 0 H}, m, fun u => ⟨?_, l u⟩,
    fun u q => Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_Iic.2 (by grw [h])), q, (l u).trans (max_le (h u) p.le)⟩,
    fun r m => have m := (Finset.mem_filter.1 m).2; ⟨m, f m.1⟩, ?_⟩
  · linarith [(div_lt_iff₀ d).1 (Nat.lt_floor_add_one (A u / δ))]
  refine (Finset.sum_le_sum fun r m => have p := (Finset.mem_filter.1 m).2.1; setIntegral_ge_of_const_le (s r) (f p) (k p) i.integrableOn).trans ?_
  rw [← integral_biUnion_finset _ (fun r _ => s r) (Set.pairwiseDisjoint_fiber (fun u => B (-u)) _) fun _ _ => i.integrableOn, mass,
    mul_div_cancel_left₀ _ density_pos.ne', ← integral_neg_eq_self _ volume]
  exact setIntegral_le_integral i (.of_forall fun _ => by dsimp; positivity)

theorem exists_store (L : Jets K Hs) (M : Cuts K AffineLeaf AffineTransversal) (d : Disjoint M.chart.sites L.chart.sites) {E : ∀ i, Finset (L.Idx i)} {c r : ℝ}
    (t : Tendsto (fun i => ((E i).card / σ.N i ^ 2 : ℝ)) σ.𝒰 (𝓝 c)) (p : 0 < r) (l : c * (r ^ 3 / 6) < 1 / 120) :
    ∃ X : Store L M.toJets E r, ∀ W, MeasurableSet W → (M.cut W * M.keep X.C).rank = M.unit * volume.real (W ∩ M.window) * (c * (r ^ 3 / 6)) := by
  have e (n) : (exponents n).card = Fintype.card (Jet (Fin 3 → Cl) n) := Finset.card_eq_of_equiv_fintype (upIdx.subtypeEquiv (by simp))
  have t : Tendsto (fun i => ((E i ×ˢ exponents (expo r i)).card / σ.N i ^ Fintype.card (Var AffineLeaf) : ℝ)) σ.𝒰 (𝓝 (c * (r ^ 3 / 6))) :=
    (t.mul (Lam.tendsto_card_jet (P := Fin 3 → Cl) (tendsto_exponent_div p.le) p)).congr fun i => by
      rw [Finset.card_product, e, div_mul_div_comm, ← pow_add, Nat.cast_mul]; rfl
  obtain ⟨C, h⟩ := M.exists_finsets t l
  have _ (i) : Nonempty (L.Idx i) := (L.exists_deg i (d := 0) (by simpa using σ.N_pos i)).nonempty
  obtain ⟨π, k⟩ := (skolem (P := fun i π => (C i).image π = E i ×ˢ exponents (expo r i))).1 (h.mono fun i h =>
    ((C i).finite_toSet.exists_bijOn_of_encard_eq (t := ↑(E i ×ˢ exponents (expo r i))) (by simp only [Set.encard_coe_eq_coe_finsetCard, h])).imp
      fun _ b => Finset.coe_injective (Finset.coe_image.trans b.image_eq))
  exact ⟨⟨d, C, π, k⟩, fun W m => M.rank_cut_keep m t h⟩

noncomputable def shrunk {L : Cuts K Hs G} {M : Lam.Label K AffineLeaf Aff AffineTransversal} (e : M.Part) {E Z₀} (s : L.sites ∪ L.chart.sites ⊆ e.sites)
    (q : e.op = L.cut Z₀ * L.keep E) (z : MeasurableSet Z₀) : Shrunk L (M.shrink e).toCuts e.sites Z₀ E :=
  have d : Disjoint M.sites e.sites := e.disjoint.mono_left Set.subset_union_left
  have k {x : Bop K} (o : x.On e.sites) (i : x * e.op = e.op) (W) : x * (M.cut W * e.op) = M.cut W * e.op := by
    rw [(o.commute (M.on_cut W) d.symm).left_comm, i]
  { cut := M.cut
    on_cut W := (M.on_cut W).mono (d.union_right M.disjoint).subset_compl_right
    cut_mul a b := (mul_assoc ..).symm.trans (congrArg (· * e.op) (M.cut_inter a b).symm)
    base_mul := k ((L.on_cut _).mono (by grind)) (by rw [q, ← mul_assoc, ← L.cut_inter z z, Set.inter_self])
    keep_mul := k ((L.on_keep _).mono (by grind)) (by rw [q, ← ((L.on_cut _).commute (L.on_keep _) L.disjoint).left_comm, L.keep_mul_keep])
    base_subset := s
    subset := Set.subset_union_right }

variable (K) in
theorem exists_slices : ∃ C > (0 : ℝ), ∀ (L : Cuts K Hs G) (M₀ : Lam.Label K AffineLeaf Aff AffineTransversal) {S : Set Site} {Z₀ Z₁ : Set G}, S.Countable →
    L.sites ∪ L.chart.sites ⊆ S → IsCompact Z₀ → Z₀ ⊆ L.window → 0 < volume.real Z₀ → IsCompact Z₁ → ∀ H > 0,
      ∃ M : Lam.Label K AffineLeaf Aff AffineTransversal, M.window = M₀.window ∧ S ⊆ M.sites ∧ ∀ A, IsThickness A → (∀ u, A u ≤ H) → ∀ δ > 0, ∀ w₀ > 0,
        Nonempty (Slice L M S Z₀ Z₁ A (fun u => A u - δ) w₀ (C * (w₀ + H))) := by
  refine ⟨6, by simp, fun L M₀ S Z₀ Z₁ n s z₀ i v z₁ H p => ?_⟩
  obtain ⟨M, w, d⟩ : ∃ M : Lam.Label K AffineLeaf Aff AffineTransversal, M.window = M₀.window ∧ Disjoint M.allSites S :=
    let ⟨g, d⟩ := Site.exists_disjoint (M₀.countable.union M₀.chart.sites.countable_toSet) n
    ⟨M₀.copy g, rfl, by simpa [Cuts.allSites, Lam.Label.copy, Set.image_union] using d.symm⟩
  obtain ⟨c, o, l, l'⟩ : ∃ c > (0 : ℝ), c * (H ^ 3 / 6) < 1 / 120 ∧ c < 1 / 2 :=
    ((((continuous_mul_const _).tendsto' 0 0 (zero_mul _)).eventually_lt_const (by simp)).and (eventually_lt_nhds (by simp))).exists_gt
  have t : Tendsto (fun i : σ => (⌊c * σ.N i ^ 2⌋₊ / σ.N i ^ 2 : ℝ)) σ.𝒰 (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop o.le).comp ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp σ.tendsto_N))
  obtain ⟨E, e⟩ := L.exists_finsets t l'
  have r := L.rank_cut_keep z₀.measurableSet t e
  rw [Set.inter_eq_left.2 i] at r
  have := L.unit_pos
  have := M.unit_pos
  let x : M.Part := ⟨L.cut Z₀ * L.keep E, S, n, d, ((L.on_cut _).mono (by grind)).mul ((L.on_keep _).mono (by grind)),
    by rw [((L.on_cut _).commute (L.on_keep _) L.disjoint).symm.mul_mul_mul_comm, L.keep_mul_keep,
      ← L.cut_inter z₀.measurableSet z₀.measurableSet, Set.inter_self],
    (norm_mul_le_of_le (L.norm_cut _) (L.norm_keep _)).trans_eq (one_mul 1), by rw [r]; positivity⟩
  refine ⟨M.shrink x, w, Set.subset_union_right, fun A a h δ q w₀ w => ?_⟩
  obtain ⟨B, F, b, k, f, g, m⟩ := exists_steps a h p q
  choose X u using fun r : F => exists_store L.toJets M.toCuts (E := E) (c := c) (Finset.disjoint_coe.1 (d.mono Set.subset_union_right (by grind)))
    (t.congr' (e.mono fun i e => by simp only [e])) (g r r.2).1.1 (by obtain ⟨_, h⟩ := (g r r.2).1; grw [h]; exact l)
  refine Shrunk.exists_slice (M := M.shrink x) (shrunk x s rfl z₀.measurableSet) X z₁.measurableSet b a.continuous.measurable
    (a.continuous.measurable.sub_const δ) k f (fun r m => (g r m).1.2) p w ?_
  change _ * ∑ r : F, (M.cut _ * M.keep (X r).C).rank ≤ M.unit * x.op.rank * _ * _ / _
  have (r : F) : (M.cut (Z₁ ×ˢ {u | B (-u) = r}) * M.keep (X r).C).rank ≤ M.unit * volume.real Z₁ * c * (volume.real {u | B (-u) = r} * (r ^ 3 / 6)) := by
    obtain ⟨⟨_, -⟩, f⟩ := g r r.2
    have e : volume (Z₁ ×ˢ {u | B (-u) = r}) = volume Z₁ * volume {u | B (-u) = r} := Measure.prod_prod ..
    rw [u r (Z₁ ×ˢ {u | B (-u) = r}) (z₁.measurableSet.prod (b.comp measurable_neg (.singleton r.1)))]
    grw [measureReal_mono Set.inter_subset_left (e ▸ ENNReal.mul_ne_top z₁.measure_ne_top f)]
    simp only [Measure.real, e, ENNReal.toReal_mul]; exact le_of_eq (by ring)
  grw [Finset.sum_le_sum fun r _ => this r, ← Finset.mul_sum, F.sum_coe_sort fun r => volume.real {u | B (-u) = r} * (r ^ 3 / 6), m]
  simp only [x, r]; exact le_of_eq (by ring)

end SteinbergRankThree.Coordinates.Theta
