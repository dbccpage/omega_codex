import Gln.GaussianModel.SteinbergForms.Canonical.Separation.DistinctTypes
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.EquivariantFibres

noncomputable section
namespace SteinbergForms.Canonical.FunctionFieldWithConstants
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology MeasureTheory Set Cover.Points
open Matrix.SpecialLinearGroup (transvection)

variable {K : Lin} [Tensor K] [ValuedField K] {P Q : Type} [TopologicalSpace Q] {𝓐 : FunctionFieldWithConstants K P} {w : Weight P} {pos : P → Q} {A : Set Q}

variable (w pos) in
def about (q : Q) : Filter P := w.ae ⊓ .comap pos (𝓝 q)

theorem eventually_about {q U} (h : U ∈ about w pos q) : ∀ᶠ r in 𝓝 q, U ∈ about w pos r := by
  obtain ⟨_, a, _, ⟨A, b, s⟩, rfl⟩ := h
  exact (eventually_mem_nhds_iff.2 b).mono fun _ b => inter_mem_inf a ⟨A, b, s⟩

variable [CompactSpace Q] [T2Space Q] [MeasurableSpace Q] [BorelSpace Q] {μ : Measure Q} [IsProbabilityMeasure μ] [w.IsMean]

section
variable (law : ∀ φ : C(Q, ℝ), w (φ <| pos ·) = ∫ q, φ q ∂μ)
include law

omit [w.IsMean] in
theorem prob_le_of_law {C} (c : IsClosed C) (o : IsOpen A) (l : C ⊆ A) : w.prob (pos ⁻¹' C) ≤ μ.real A := by
  obtain ⟨φ, a, b, m⟩ := exists_continuous_zero_one_of_isClosed o.isClosed_compl c (disjoint_compl_left_iff_subset.2 l)
  have := w.markov (s := pos ⁻¹' C) (fun y => (m (pos y)).1) (fun _ h => (b h).ge) ⟨1, fun y => abs_le.2 ⟨by linarith [(m (pos y)).1], (m _).2⟩⟩
  refine (mul_one _).ge.trans (this.trans ((law φ).trans_le ?_))
  rw [← integral_indicator_one o.measurableSet]
  exact integral_mono_of_nonneg (.of_forall (m · |>.1)) ((integrable_const _).indicator o.measurableSet) (.of_forall fun q => by
    by_cases h : q ∈ A; exacts [by simp [h, (m q).2], by simp [h, a h]])

theorem about_neBot [μ.IsOpenPosMeasure] (q) : (about w pos q).NeBot := by
  rw [about, inf_comm]
  refine ((nhds_basis_opens' q).comap pos).inf_neBot_iff.2 fun A h U u => ?_
  obtain ⟨n, o⟩ := h
  obtain ⟨C, m, c, l⟩ := exists_mem_nhds_isClosed_subset n
  have := prob_le_of_law law o.isClosed_compl c.isOpen_compl (compl_subset_compl.2 l)
  rw [preimage_compl, w.prob_compl, probReal_compl_eq_one_sub c.measurableSet, Weight.IsMean.mass_eq] at this
  have p : 0 < μ.real C := ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds m).ne' (by finiteness)
  exact ((w.frequently_iff.2 (show 0 < w.prob (pos ⁻¹' A) by linarith)).and_eventually u).exists

theorem separates_of_parts [μ.Regular] (z : μ (frontier A) = 0) (h : ∀ p ∈ A, ∀ q ∉ A, 𝓐.Parts (about w pos p) (about w pos q)) :
    𝓐.Separates w (pos ⁻¹' A) := separates_of fun ε e => ⟨1, one_pos, fun η p => by
  obtain ⟨U, l, o, small⟩ := (frontier A).exists_isOpen_lt_of_lt _ (z.trans_lt (ENNReal.ofReal_pos.2 e))
  obtain ⟨V, v, k, l⟩ := normal_exists_closure_subset isClosed_frontier o l
  have c {A} (k : frontier A ⊆ V) : IsCompact (A \ V) := by
    convert (isClosed_closure (s := A) |>.sdiff v).isCompact using 1; rw [closure_eq_self_union_frontier]; grind
  obtain ⟨_, a, _, b, h⟩ := Parts.compact (c k) (c (A := Aᶜ) (by simpa)) fun p a q b => h p a.1 q b.1
  obtain ⟨f, i, u, v⟩ := h (0 + 1) η p
  refine ⟨f, 0, i, le_trans (w.prob_mono_ae ?_) ((prob_le_of_law law isClosed_closure o l).trans (ENNReal.toReal_le_of_le_ofReal e.le small.le))⟩
  filter_upwards [mem_inf_principal.1 a, mem_inf_principal.1 b] with y a b m
  exact subset_closure (by_contra fun n => m ⟨fun s => u y (a ⟨s, n⟩), fun s => v y (b ⟨s, n⟩)⟩)⟩

end

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {p : ℕ} [Fact p.Prime] {𝔭 : SplitPrime B p} {π : Pos 𝔭 → Q}

variable (𝓐 w pos π) in
def Shifts (a : Pos 𝔭) : Prop := ∀ t ∈ 𝓐.valuedTestFunctions, ∃ u ∈ 𝓐.valuedTestFunctions, ∀ z, ∃ c, Tendsto u (about w pos (π z)) (𝓝 c) ∧ Tendsto t (about w pos (π (z * a))) (𝓝 c)

variable (𝓐 w pos π μ) in
structure Homogeneous : Prop where
  law (φ : C(Q, ℝ)) : w (φ <| pos ·) = ∫ q, φ q ∂μ
  continuous : Continuous π
  onto : π.Surjective
  left (γ z) : π (𝔭.diag γ * z) = π z
  right (g) : 𝓐.Shifts w pos π (g, 1)
  levi {i j : Fin n} (h : i ≠ j) (t) : i ≠ 0 → j ≠ 0 → 𝓐.Shifts w pos π (1, transvection h t)

variable (𝓐 w) in
def Constant : Prop := ∀ t ∈ 𝓐.valuedTestFunctions, ∃ c, Tendsto t w.ae (𝓝 c)

theorem Homogeneous.separates [μ.Regular] [μ.IsOpenPosMeasure] (h : 𝓐.Homogeneous w pos μ π) (ne : ¬𝓐.Constant w) (null : μ (frontier A) = 0)
    (twin : ∀ z z', Twin 𝔭 z z' → π z ∈ A → π z' ∈ A) : 𝓐.Separates w (pos ⁻¹' A) := by
  have := about_neBot h.law
  have lim (z) (t) (m : t ∈ 𝓐.valuedTestFunctions) : ∃ c, Tendsto t (about w pos (π z)) (𝓝 c) := have ⟨_, _, k⟩ := h.right 1 t m; (k z).imp fun _ k => mul_one z ▸ k.2
  choose! c tends using id lim
  let R := {q : _ × _ | ∀ t ∈ 𝓐.valuedTestFunctions, c q.2 t ≤ c q.1 t}
  have shift {a} (s : 𝓐.Shifts w pos π a) {x y} (r : (x, y) ∈ R) : (x * a, y * a) ∈ R := fun t m => by
    obtain ⟨u, k, s⟩ := s t m
    have e (z) : c (z * a) t = c z u := have ⟨_, a, b⟩ := s z; (tendsto_nhds_unique (tends _ t m) b).trans (tendsto_nhds_unique a (tends z u k))
    simpa only [e] using r u k
  have left (γ z t) (m : t ∈ 𝓐.valuedTestFunctions) : c (𝔭.diag γ * z) t = c z t := tendsto_nhds_unique (h.left γ z ▸ tends _ t m) (tends z t m)
  have cont (t) (m : t ∈ 𝓐.valuedTestFunctions) : Continuous (c · t) := continuous_iff_continuousAt.2 fun z => (closed_nhds_basis _).tendsto_right_iff.2 fun C k =>
    ((h.continuous.tendsto z).eventually (eventually_about (tends z t m k.1))).mono fun y => k.2.mem_of_tendsto (tends y t m)
  have f : Fibres 𝔭 R := by
    refine ⟨⟨_, univ_mem, fun _ _ _ _ _ _ a b t m => (b t m).trans (a t m)⟩, fun _ _ _ _ r t m => by simpa only [left _ _ t m] using r t m,
      fun g => shift (h.right g), fun d t _ _ i j => shift (h.levi d t i j), ?_, fun e => ne fun t m => ⟨c 1 t, (tendsto_iff_ultrafilter ..).2 fun 𝒰 l => ?_⟩⟩
    · simp only [R, ofPred_forall]; exact isClosed_biInter fun t m => isClosed_le (cont t m).snd' (cont t m).fst'
    obtain ⟨z, k⟩ := h.onto (𝒰.map pos).lim
    rw [le_antisymm (e.ge (mem_univ (z, 1)) t m) (e.ge (mem_univ (1, z)) t m)]
    exact (tends z t m).mono_left (le_inf l (map_le_iff_le_comap.1 (k ▸ (𝒰.map pos).le_nhds_lim)))
  refine separates_of_parts h.law null (h.onto.forall.2 fun x a => h.onto.forall.2 fun y b => ?_)
  obtain ⟨t, m, l⟩ : ∃ t ∈ 𝓐.valuedTestFunctions, c x t < c y t := by by_contra! r; exact b (twin x y (f.twin r) a)
  exact parts_of_lt m (lim x) (lim y) (tends x t m) (tends y t m) l

end SteinbergForms.Canonical.FunctionFieldWithConstants
