import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.TwistedFunction
import Gln.GaussianModel.Ramanujan.Automorphic.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal Pointwise
open IsLocalRing
variable {n a b : ℕ} {E : Type} [Field E] [NumberField E] {e : E} {F : GA (a + b) E → ℂ}

theorem eventually_compact {C : Set (GA n E)} (c : IsCompact C) : ∀ᶠ p in cofinite, ∀ g ∈ C, comp p g ∈ maximalCompact n p := by
  filter_upwards [eventually_all.2 fun i : Fin n × Fin n => eventually_integral ((c.union c.inv).image (Units.continuous_val.matrix_elem i.1 i.2))] with p l g m
  exact Bounded.mem_maximalCompact.2 fun i j => ⟨mem_integers.2 (l (i, j) _ ⟨g, .inl m, rfl⟩), mem_integers.2 (l (i, j) _ ⟨g⁻¹, .inr m, rfl⟩)⟩

theorem eventually_near (u : Place E) : ∀ᶠ g : GA n E in 𝓝 1, Near u g := by
  filter_upwards [Bounded.eventually_away u, eventually_all.2 fun i : Fin n × Fin n =>
    (((Units.continuous_val.comp (continuous_comp (v := u))).matrix_elem i.1 i.2).tendsto 1).eventually (eventually_norm_sub_lt _ one_pos)]
  rintro g ⟨k, q⟩ l
  refine ⟨k, .trans (Matrix.ext fun i j => residue_eq.2 ?_) (map_one (residue (LocalIntegers₂ u)).mapMatrix), q⟩
  simpa [← q, one_apply, apply_ite Subtype.val] using l (i, j)

theorem mass_le_of_low {Y : Levi a b E → ℂ} (m : Measurable Y) {s B : ℝ} (p : 0 ≤ s) (l : ∀ m, Y m ≠ 0 → B ≤ detPos m.1) (X) :
    mass s X Y ≤ .ofReal (-s * B).exp * eLpNorm Y 2 (vol₂ a b E) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (measurable_weighted m).aestronglyMeasurable (.of_forall fun g => ?_) _
  obtain z | z := eq_or_ne (Y g) 0
  · simp [z]
  · grw [norm_mul, norm_weight_le, neg_mul, neg_mul, l g z]

theorem exists_bound (pa : 0 < a) (pb : 0 < b) (t : ∀ p : Place E, Tempered a p) (t' : ∀ p : Place E, Tempered b p) (ne : e ≠ 0) (k : IsCompactSeed e F) :
    ∃ V ∈ 𝓝 1, ∀ s > 0, ∃ C < ⊤, ∀ X, ∫⁻ g in V, mass s X (term fun x => F (x * g)) ^ 2 ∂.haar ≤ C := by
  obtain ⟨⟨G, most, cut⟩, ⟨W, w, nw⟩, C, c, supp⟩ := exists_cut pa pb t t' ne, exists_compact_mem_nhds (1 : GA (a + b) E), k.compact
  obtain ⟨S, h⟩ := (eventually_cofinite.1 (Eventually.and most (k.unramified.and ((eventually_compact c).and (eventually_compact w))))).exists_finset
  replace h {p} (out : p ∉ S) := not_not.1 ((h p).not.1 out)
  have basic {p} (out : p ∉ S) : Basic p F := ⟨(h out).2.1, fun g z => (supp g z).elim fun y m => ⟨_, by
    simpa only [map_mul, show comp p (upper y) = _ from map_upper ..] using (h out).2.2.1 _ m⟩⟩
  have := infinite_places E
  obtain ⟨T, -⟩ := exists_twist S.exists_notMem.choose_spec
  obtain ⟨V, nv, sub, v⟩ := local_compact_nhds (inter_mem nw (eventually_near T.u))
  have cK := (c.mul w.inv).image (continuous_minor (a := a) (b := b))
  obtain ⟨B, low⟩ := exists_low (a := a) (b := b) cK ne
  have tw := seed_twisted T k.isSeed
  have fin := (hasType_twisted T k.isSeed (basic T.notMem)).lt_top tw.measurable_series (tw.series_memLp 2) tw.series_bounded.choose_spec v fun _ m => (sub m).2
  refine ⟨V, nv, fun s pos => ?_⟩
  obtain ⟨A, cut⟩ := cut s pos
  refine ⟨_, ENNReal.mul_lt_top (a := (A * (A * .ofReal (-s * B).exp)) ^ 2) (by finiteness) fin, fun X => ?_⟩
  obtain ⟨U, U', p, q, eq⟩ := norm_twisted (a := a) (b := b) T cK ne X
  refine .trans (setLIntegral_mono' v.measurableSet fun g m => ?_) (lintegral_const_mul' _ _ (by finiteness)).le
  have seed := seed_translate k.isSeed g
  have seed' := seed_twisted T seed
  have basic' {p} (out : p ∉ S) := (basic out).translate ((h out).2.2.2 g (sub m).1)
  have conf : Confined (minor '' (C * W⁻¹)) fun x => F (x * g) := fun x z => (supp _ z).elim fun y l =>
    ⟨_, Set.mul_mem_mul l (Set.inv_mem_inv.2 (sub m).1), by simp [mul_assoc]⟩
  have mt : Measurable (term _) := measurable_res seed'.measurable_series
  grw [(cut U _ _ X seed cK conf fun _ m => ⟨(h (p _ m)).1, basic' (p _ m)⟩).1,
    mass_mono (Y := term _) (measurable_res (seed_units seed U).measurable_series) le_rfl fun m l => (eq _ seed conf m l).le,
    (cut U' _ _ X seed' cK (conf.times _) fun _ m => ⟨(h (q _ m).1).1, (basic' (q _ m).1).times fun x y e => by rw [e _ (q _ m).2]⟩).2,
    mass_le_of_low mt pos.le (low _ seed' (conf.times _))]
  simp only [← mul_assoc (G := ℝ≥0∞)]
  rw [mul_pow, eLpNorm_sq mt, twisted_translate T (basic T.notMem) (sub m).2]
  simp only [term, series_mul_right, le_rfl]

end RamanujanBound.Change.Constant
