import Gln.GaussianModel.RankTwo.Points.FixedPoints.RandomRow
import Gln.GaussianModel.RankTwo.Points.FixedPoints.ColumnReciprocity
import Gln.GaussianModel.RankTwo.Points.RandomPoints.HaarLaw

noncomputable section
namespace RankTwoForms.Points.Fixed
open GaussianFoundations Maass Planes Filter Topology Finset Lattices MeasureTheory
open Weight (uniform)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (Y : Rules W) {α : Type} [Fintype α] (m : α → Member) {θ δ : ℝ}

theorem eventually_points {Λ : Planes.Levels W} (d : Disjoint Λ.sites Y.sites) (g : G) (o : 0 < θ) (e : 0 < δ) : ∀ᶠ n in atTop, ∀ F, Mirrored F Λ Y →
    ∀ (p) (X : (F.K.Red θ).Sub _), |F.columnMean Y p m X (fun _ => g) - uniform (Fin n) fun k => F.testOf Y p m X fun _ => (g * slide (k.1 : Adele), 0)| ≤ δ := by
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt e (6 * Fintype.card α)
  obtain ⟨M, h, σ⟩ := ((eventually_all.2 fun j => eventually_row Y d (m j * .translate g).mirror fricke o pos).natCast_atTop.and (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_all.2 h, eventually_gt_atTop 0] with n h n₀ F mirror p X
  have : Nonempty (Fin n) := ⟨0, n₀⟩
  replace h (j) := (mirror M σ n n₀ θ o (m j * .translate g)).trans_le (c := 3 * η) (by
    refine F.slope.le_const (fun k => ?_) (by apply bdd_excess)
    exact h j F fun a i => -node (Levels.shortLift (F.p i) (k i)) a)
  replace h := mul_le_mul_of_nonneg_left (sum_le_card_nsmul univ _ _ fun j _ => h j) zero_le_two
  rw [← Weight.map_sum, ← Weight.const_mul] at h
  simp only [← F.value_translate] at h; unfold Far.translate at h
  let T (b) (k : F.I → ℕ) := uniform (Fin n) fun a => F.testOf Y p m X fun i => (g * slide (node (Levels.shortLift (F.p i) (k i)) (b, a) : Adele), 0)
  refine le_trans ?_ ((F.slope.abs_sub_le (f := T true) (g := T false)).trans (((F.slope.mono fun k => ?_).trans h).trans (by simp; linarith)))
  · have this (a : Fin n) := F.slope_eq_columnMean Y p m X o (fun _ => g) (fun i k => node (Levels.shortLift (F.p i) k) (true, a)) (fun _ => .addRight ↑a.1) (by simp [node])
    simp only [T, Weight.IsFinite.comm (uniform (Fin n)) F.slope, this]
    simp [node]
  dsimp only [T]
  refine F.abs_sub_le_excess Y p m X d _ o n₀ (c := fun a i => intEmb (-node (Levels.shortLift (F.p i) (k i)) a))
    ((F.eventually_distinct n).mono fun i h => ⟨fun _ => Rows.powers_intEmb _, fun b a a' ne => ?_⟩) fun a i => (g * slide (node (Levels.shortLift (F.p i) (k i)) a : Adele), 0)
  simpa [Distinct, eq_comm, neg_add_eq_sub, node, num] using h 0 false ne.symm

theorem exists_move (e : 0 < δ) : ∃ η > 0, ∀ (F : Far W) (p) (X : (F.K.Red θ).Sub _) (g g' : F.I → G), (∀ᶠ i in F.𝒰, move (g i * (g' i)⁻¹) < η) →
    |F.testOf Y p m X (fun i => (g i, 0)) - F.testOf Y p m X fun i => (g' i, 0)| ≤ δ := by
  obtain ⟨r, o, small⟩ := exists_pos_mul_lt e (Fintype.card α)
  obtain ⟨η, pos, h⟩ := (eventually_all.2 fun j =>
    ((continuous_const_mul (size (m j).g ^ 2)).tendsto' 0 0 (by simp)).eventually_le_const (div_pos (pow_pos o 2) Y.C_pos)).exists_gt
  refine ⟨η, pos, fun F p X g g' k => (F.abs_testOf_sub_le ..).trans ((sum_le_card_nsmul _ _ r fun j _ => ?_).trans (by simpa using small.le))⟩
  refine F.dist_member_le Y o.le (k.mono fun i k => ?_)
  simpa [Member.problem, far, mul_assoc] using
    ((((Near.of_move (P := (far (F.p i) (g' i, 0)).scale ((m j).leg 0) ((m j).leg 1)) _).mono k.le).translate (m j).g).mono (h j)).symm

theorem ae_limUnder_mem (F : Far W) {U : Set Lattices.Lat} (u : MeasurableSet U) : ∀ᶠ x in F.lattice.ae, (∀ᶠ i in F.𝒰, x i ∈ U) → limUnder F.𝒰 x ∈ U := by
  refine (Weight.ae_iff _).2 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε e => ?_) (by simp))
  obtain ⟨K, le, closed, small⟩ := u.exists_isClosed_sdiff_lt (measure_ne_top volume _) (ε := .ofReal ε) (by simpa)
  refine (Weight.prob_mono_ae _ (F.ae_tendsto_lattice.mono fun x t h => ?_)).trans
    ((F.prob_lattice (u.diff closed.measurableSet)).trans_le (ENNReal.toReal_le_of_le_ofReal e.le small.le))
  exact (Classical.not_imp.1 h).1.and (t.eventually (closed.compl_mem_nhds fun k => h fun _ => le k))

def pick (S : Finset (Set Lattices.Lat)) (l : Lattices.Lat) : Lattices.Lat := Function.invFun (fun l (U : S) => l ∈ U.1) fun U => l ∈ U.1

theorem finite_pick (S) : (Set.range (pick S)).Finite := (Set.finite_range _).subset (Set.range_comp_subset_range (fun l (U : S) => l ∈ U.1) _)

theorem eventually_pick {Z : Type} [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] {f : Lattices.Lat → Z}
    (m : Measurable f) {O : Set (Z × Z)} (o : IsOpen O) (h : ∀ z, (z, z) ∈ O) (e : 0 < δ) : ∀ᶠ S in atTop, volume.real {x | (f x, f (pick S x)) ∉ O} ≤ δ := by
  choose U o mem le using fun x => exists_nhds_square (o.mem_nhds (h (f x)))
  obtain ⟨c, cover⟩ := (HereditarilyLindelofSpace.isLindelof (.range f)).indexed_countable_subcover U o (by rintro _ ⟨c, rfl⟩; exact Set.mem_iUnion.2 ⟨c, mem c⟩)
  have t := tendsto_measure_iInter_le (μ := volume) (s := fun n => (f ⁻¹' U (c n))ᶜ) (fun _ => (m (o _).measurableSet).compl.nullMeasurableSet) ⟨0, by finiteness⟩
  rw [(Set.iInter_eq_empty_iff (f := fun n => (f ⁻¹' U (c n))ᶜ)).2 fun x => (Set.mem_iUnion.1 (cover ⟨x, rfl⟩)).imp fun _ => not_not.2, measure_empty] at t
  obtain ⟨n, small⟩ := (t.eventually_le_const (ENNReal.ofReal_pos.2 e)).exists
  filter_upwards [(Set.finite_le_nat n).eventually_all.2 fun k _ => eventually_ge_atTop {f ⁻¹' U (c k)}] with S s
  refine ENNReal.toReal_le_of_le_ofReal e.le ((measure_mono fun x (bad : _ ∉ O) => Set.mem_iInter₂.2 fun k l h => bad (le _ ⟨h, ?_⟩)).trans small)
  exact (congrFun (Function.apply_invFun_apply (f := fun l (U : S) => l ∈ U.1) (a := x)) ⟨_, singleton_subset_iff.1 (s k l)⟩).mpr h

def sample (S : Finset (Set Lattices.Lat)) (n k : ℕ) : Weight G :=
  (((Weight.ofMeasure volume).map (pick S)).prod ((uniform (Fin n.factorial)).prod (uniform (Fin (k + 1))))).map
    fun a => basis a.1 * upper (a.2.1.1 : Adele) * slide (a.2.2.1 : Adele)

instance instNonemptyFinFactorial (n : ℕ) : Nonempty (Fin n.factorial) := ⟨0, n.factorial_pos⟩
instance (S n k) : (sample S n k).IsMean := inferInstanceAs (Weight.map ..).IsMean
instance (S n k) : (sample S n k).IsFinite := have := (Weight.ofMeasure volume).isFinite_map (finite_pick S); inferInstanceAs (Weight.map ..).IsFinite

theorem eventually_sample {Λ : Planes.Levels W} (d : Disjoint Λ.sites Y.sites) {φ : Lattices.Lat → ℝ} (meas : Measurable φ) (bdd : Bdd φ) {ε} (o : 0 < θ) (e : 0 < ε) :
    ∀ᶠ S in atTop, ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∀ F, Mirrored F Λ Y → ∀ (p) (X : (F.K.Red θ).Sub _),
      |(F.w fun z => φ (F.plane z) * F.testOf Y p m X z) - sample S n k fun g => φ g * F.testOf Y p m X fun _ => (g, 0)| ≤ ε := by
  obtain ⟨C, C₀, bound⟩ := bdd.exists_pos
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt e (3 * C + (1 + 2 * C) * Fintype.card α)
  obtain ⟨η, η₀, near⟩ := exists_move Y m (θ := θ) pos
  let U : Set ((G × ℝ) × G × ℝ) := {z | move (z.1.1 * z.2.1⁻¹) < η} ∩ {z | |z.1.2 - z.2.2| < δ}
  have u : IsOpen U := (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  have f := measurable_basis.prodMk meas
  filter_upwards [eventually_pick f u (fun _ => by simp [U, pos, η₀]) pos] with S rare
  filter_upwards [factorial_tendsto_atTop.eventually (eventually_columns Y m o pos)] with n columns
  have finite := finite_pick S
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (finite.eventually_all.2 fun c _ => eventually_all.2 fun x : Fin n.factorial =>
    eventually_points Y m d (basis c * upper (x.1 : Adele)) o pos)] with k points F mirror p X
  unfold sample; generalize pick S = r at *
  let A (l) := F.slope fun y => F.slope fun x => F.testOf Y p m X (F.point l y x)
  let B (l : F.I → _) := uniform (Fin n.factorial) fun x => F.columnMean Y p m X fun i => basis (l i) * upper (x.1 : Adele)
  let T (c) := uniform (Fin n.factorial) fun x => uniform (Fin (k + 1)) fun y => F.testOf Y p m X fun _ => (basis c * upper (x.1 : Adele) * slide (y.1 : Adele), 0)
  have t (c) : |T c| ≤ Fintype.card α := Weight.abs_le_const _ fun _ => Weight.abs_le_const _ fun _ => F.abs_testOf_le ..
  have b : Bdd T := ⟨_, t⟩
  have plane (l y x) : F.plane (F.point l y x) = limUnder F.𝒰 l := by simp [Far.plane, crossing]
  have fixed (c) (x y : ℕ) : (basis c * upper (x : Adele) * slide (y : Adele) : G) = c := by simpa [mul_assoc] using mk_mul_ofInt (basis c) (.upper x * .slide y)
  have law := Weight.ulim_ultrafilterLimitMean_comm (𝒰 := F.𝒰) (fun _ => .ofMeasure volume) (f := fun _ l => φ (r l) * T (r l)) (.of_forall fun _ _ => (bdd.mul b).choose_spec _)
  simp only [Weight.const, Weight.IsMean.mass_eq, one_mul] at law
  simp only [F.w_apply, plane, Weight.map_apply, Weight.prod_apply, fixed, Weight.const_mul]
  rw [← law]
  have bad := le_of_tendsto' (Weight.tendsto_prob_ulim_eventually F.𝒰 (fun _ => .ofMeasure volume) fun _ l => ((basis l, φ l), basis (r l), φ (r l)) ∉ U)
    fun _ => (Weight.prob_ofMeasure_le _).trans rare
  refine F.lattice.abs_sub_le.trans ((F.lattice.le_add_prob {l | ¬∃ c ∈ Set.range r, (∀ᶠ i in F.𝒰, r (l i) = c ∧ move (basis (l i) * (basis c)⁻¹) < η) ∧
    |φ (limUnder F.𝒰 l) - φ c| ≤ δ} (g := fun l => C * |A l - B l| + (2 * C + Fintype.card α) * δ) (c := 2 * C * Fintype.card α) ?_ fun l _ => ?_).trans ?_)
  · intro l h
    obtain ⟨c, mem, h, close⟩ := not_not.1 h
    have a : |B l - B fun _ => c| ≤ δ := Weight.abs_sub_le_const _ fun x => F.slope.abs_sub_le_const fun y =>
      near F p X _ _ (h.mono fun i h => by simpa [mul_assoc] using h.2)
    have b : |(B fun _ => c) - T c| ≤ δ := Weight.abs_sub_le_const _ fun x => points c mem x F mirror p X
    rw [ultrafilterLimitMean_eq (a := φ c * T c) (tendsto_const_nhds.congr' (h.mono fun i h => by simp only [h.1]))]
    change |_ * A l - _| ≤ _
    grw [show ∀ x, x * A l - φ c * T c = x * (A l - B l + (B l - B fun _ => c) + ((B fun _ => c) - T c)) + (x - φ c) * T c by intro; ring,
      abs_add_le, abs_mul, abs_mul, bound, close, t, abs_add_three, a, b]
    linarith
  · have a : |A l| ≤ Fintype.card α := Weight.abs_le_const _ fun _ => Weight.abs_le_const _ fun _ => F.abs_testOf_le ..
    change |_ * A l - _| ≤ _
    grw [abs_sub, (ultrafilterLimitMean F.𝒰).abs_le_const (c := C * Fintype.card α) fun _ => by grw [abs_mul, bound, t], abs_mul, bound, a]
    exact le_add_of_nonneg_of_le (by positivity) (by linarith)
  rw [Weight.map_add, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq]
  grw [columns F p X, (F.lattice.prob_mono_ae _).trans bad]
  · linarith
  filter_upwards [finite.eventually_all.2 fun c _ => ae_limUnder_mem F (f.prodMk (measurable_const (a := (basis c, φ c))) u.measurableSet)] with l h no
  refine Ultrafilter.eventually_not.2 fun good => no ?_
  obtain ⟨c, mem, e⟩ := (Ultrafilter.eventually_exists_mem_iff finite).1 (Eventually.of_forall (f := F.𝒰) fun i => (⟨_, ⟨l i, rfl⟩, rfl⟩ : ∃ c ∈ Set.range r, r (l i) = c))
  replace good : ∀ᶠ i in F.𝒰, ((basis (l i), φ (l i)), basis c, φ c) ∈ U := (e.and good).mono fun _ h => h.1 ▸ h.2
  exact ⟨c, mem, e.and (good.mono fun _ h => h.1), (h c mem good).2.le⟩

end RankTwoForms.Points.Fixed
