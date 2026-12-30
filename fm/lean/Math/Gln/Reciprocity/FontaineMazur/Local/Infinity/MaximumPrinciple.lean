import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.OnePoint
import Gln.Reciprocity.FontaineMazur.Local.Transport.Comparison
import Gln.Reciprocity.FontaineMazur.Local.Lattice.RepresentationBoxes
import Gln.Reciprocity.FontaineMazur.Local.Infinity.GraphMaximumPrinciple

noncomputable section

open MeasureTheory Set Real Filter CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open FontaineMazurTheory.Local.Principle (IsBand IsAnalytic)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped RealInnerProductSpace NNReal

namespace FontaineMazurTheory.Local.Infinity

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}

section

variable {T : Sites K Λ} {𝒱 A : Set T.Place}

variable (T) in
def bands : Filter (Set T.Place) where
  sets := {P | ∃ L : List (Set T.Place), (∀ A ∈ L, MeasurableSet A) ∧ ∀ B, IsBand B → (∀ A ∈ L, B ⊆ A ∨ B ⊆ Aᶜ) → B ∈ P}
  univ_sets := ⟨[], by simp⟩
  sets_of_superset := fun ⟨L, m, h⟩ le => ⟨L, m, fun B b d => le (h B b d)⟩
  inter_sets := fun ⟨L, m, h⟩ ⟨L', m', h'⟩ => ⟨L ++ L', List.forall_mem_append.2 ⟨m, m'⟩, fun B b d =>
    (List.forall_mem_append.1 d).imp (h B b) (h' B b)⟩

theorem depth_smul_pos {a : ℝ} (pos : 0 < a) (b : IsBand 𝒱) : 0 < a • T.depth 𝒱 :=
  (smul_nonneg pos.le b.depth_pos.le).lt_of_ne' (smul_ne_zero pos.ne' b.depth_pos.ne')

theorem eventually_isBand : ∀ᶠ B in bands T, IsBand B := ⟨[], by simp, fun _ b _ => b⟩

theorem eventually_subset (m : MeasurableSet A) : ∀ᶠ B in bands T, ∀ v ∈ B, v ∈ A → B ⊆ A :=
  ⟨[A], by simpa, fun _ _ d _ hv hA => (d A (by simp)).resolve_right fun h => h hv hA⟩

theorem exists_subset_apply_depth_neg {Q : Set T.Place → ℝ → Prop} (h : ∀ᶠ B in bands T, ∀ᶠ l in atTop, Q B l) (m : MeasurableSet 𝒱) (fin : volume 𝒱 ≠ ⊤) :
    ∀ᶠ l in atTop, ∀ f : Λ → ℝ, (∀ δ η, δ ⊓ η = 0 → f (δ + η) = f δ + f η) → f (T.depth 𝒱) < 0 → ∃ B ⊆ 𝒱, Q B l ∧ f (T.depth B) < 0 := by
  obtain ⟨L, mL, h⟩ := h
  replace h : ∀ B ⊆ 𝒱, IsBand B → (∀ A ∈ L, B ⊆ A ∨ B ⊆ Aᶜ) → ∀ᶠ l in atTop, Q B l := fun B _ => h B
  have int {B : Set T.Place} (m : MeasurableSet B) (fin : volume B ≠ ⊤) : Integrable (B.indicator (1 : T.Place → ℝ)) :=
    (integrableOn_const fin).integrable_indicator m
  induction L generalizing 𝒱 with
  | nil =>
    by_cases z : volume 𝒱 = 0
    · refine .of_forall fun l f add lt => ?_
      rw [Sites.depth, T.chart.congr_ae (int m fin) (indicator_meas_zero z), Chart.map_zero] at lt
      exact absurd (by simpa using add 0 0) lt.ne
    exact (h 𝒱 le_rfl ⟨m, ENNReal.toReal_pos z fin⟩ nofun).mono fun l q f _ lt => ⟨𝒱, le_rfl, q, lt⟩
  | cons A L ih =>
    obtain ⟨mA, mL⟩ := List.forall_mem_cons.1 mL
    have fin' X : volume (X ∩ 𝒱) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right fin
    filter_upwards [ih (mA.inter m) (fin' _) mL fun B s b d => h B (s.trans inter_subset_right) b (List.forall_mem_cons.2 ⟨.inl (s.trans inter_subset_left), d⟩),
      ih (mA.compl.inter m) (fin' _) mL fun B s b d => h B (s.trans inter_subset_right) b (List.forall_mem_cons.2 ⟨.inr (s.trans inter_subset_left), d⟩)]
      with l a b f add lt
    rw [Sites.depth, ← T.chart.indicator_add_compl (int m fin) mA, indicator_indicator, indicator_indicator,
      add _ _ (T.chart.inf_eq_zero (int (mA.inter m) (fin' _)) (int (mA.compl.inter m) (fin' _)) (indicator_inf_indicator_eq_zero zero_le_one zero_le_one
        (disjoint_compl_right.mono inter_subset_left inter_subset_left)))] at lt
    rcases lt_or_lt_of_add_lt_add (lt.trans_eq (add_zero 0).symm) with k | k
    · exact (a f add k).imp fun _ => And.imp_left (·.trans inter_subset_right)
    · exact (b f add k).imp fun _ => And.imp_left (·.trans inter_subset_right)

variable (T G) in
theorem eventually_principle : ∃ C : ℕ, ∀ {g M} {y : Pt K → RealFiltration G.Sub} {o a δ : ℝ} (R : ℝ), IsAnalytic T g 1 M y →
    0 < δ → δ ≤ (1 / M) ^ C * exp o * a → ∀ᶠ B in bands T, ∀ᶠ l in atTop, ∀ v ∈ B, ∀ Φ : Set (Pt K), (∀ φ ∈ Φ, φ.u ∈ Icc 1 R) →
      .ofReal a ≤ T.kernel v Φ → ∀ u I, (∀ φ ∈ Φ, I ≤ ⟪u, y (.central (l + o) * φ)⟫) →
      I - 321 * ‖u‖ ≤ pairing ((exp l * δ) • T.depth B) u (y (.central (l + o))) / size ((exp l * δ) • T.depth B) := by
  classical
  obtain ⟨C, one⟩ := Principle.one_point
  refine ⟨C, fun {g M y o a δ} R an pos le => ?_⟩
  have M0 := an.ratio.1
  have window := isCompact_u_mem (K := K) 1 R
  obtain ⟨t, cover⟩ := window.elim_finite_subcover (g.ball · (M⁻¹ / 2)) (fun _ => g.isOpen_ball ..) fun x _ => mem_iUnion.2 ⟨x, by simp [Gauge.ball, M0]⟩
  let Ψ (s : Finset t) := ⋃ c ∈ s, {x : Pt K | x.u ∈ Icc 1 R} ∩ {x | g.dist c x ≤ M⁻¹ / 2}
  have compact s : IsCompact (Ψ s) := s.isCompact_biUnion fun _ _ => window.inter_right (isClosed_le (by fun_prop) continuous_const)
  obtain ⟨u₀, cont⟩ := an.isRegular.continuous
  filter_upwards [eventually_isBand, eventually_all.2 fun s => eventually_subset (A := {v | .ofReal a ≤ T.kernel v (Ψ s)}) <|
    measurableSet_le measurable_const ((Measure.measurable_coe (compact s).measurableSet).comp T.measurable_kernel)] with B band sub
  filter_upwards [eventually_ge_atTop (u₀ - o), eventually_all.2 fun s => eventually_imp_distrib_left.2 fun mass =>
    one (x := .central o) band.1 band.2 an (compact s) (fun φ m => let ⟨_, _, m⟩ := mem_iUnion₂.1 m
      one_pos.trans_le (m.1.1.trans (le_of_abs_le (g.abs_u_le φ)))) mass pos le] with l far h v hv Φ range mass u I ge
  have e (φ : Pt K) : .central l * (φ * .central o) = .central (l + o) * φ := by ext <;> simp; ring
  have := h {c | ∃ φ ∈ Φ, g.dist c φ ≤ M⁻¹ / 2} (sub _ v hv <| mass.trans <| measure_mono fun φ m =>
    let ⟨c, hc, lt⟩ := mem_iUnion₂.1 (cover (range φ m))
    mem_iUnion₂.2 ⟨⟨c, hc⟩, (Finset.mem_filter_univ _).2 ⟨φ, m, le_of_lt lt⟩, range φ m, le_of_lt (α := ℝ) lt⟩) u (I - ‖u‖) fun φ' m => by
      obtain ⟨c, hc, -, (near : g.dist c φ' ≤ M⁻¹ / 2)⟩ := mem_iUnion₂.1 m
      obtain ⟨φ, m, near'⟩ := (Finset.mem_filter_univ _).1 hc
      have d := cont (.central (l + o) * φ) (.central (l + o) * φ') (by simp; linarith [(range φ m).1])
        (by rw [g.dist_mul_left]; linarith [g.dist_triangle φ c φ', g.dist_comm φ c])
      rw [e]
      linarith [ge φ m, (inner_sub_inner_le u _ _).trans (mul_le_of_le_one_right (EuclideanCone.norm_nonneg u) d)]
  rw [show (.central l * .central o : Pt K) = .central (l + o) by ext <;> simp] at this
  linarith

theorem exists_hull (ne : volume A ≠ 0) : ∃ 𝒱 : Set T.Place, IsBand 𝒱 ∧ ∀ B ⊆ 𝒱, IsBand B → (A ∩ B).Nonempty := by
  obtain ⟨𝒱, m, sub, pos, fin⟩ := Measure.exists_subset_measure_lt_top (μ := volume) (measurableSet_toMeasurable volume A)
    (r := 0) (by rwa [measure_toMeasurable, pos_iff_ne_zero])
  refine ⟨𝒱, ⟨m, ENNReal.toReal_pos pos.ne' fin.ne⟩, fun B s b => nonempty_of_measure_ne_zero (μ := volume) ?_⟩
  rw [← Measure.measure_toMeasurable_inter_of_sFinite b.1, inter_eq_right.2 (s.trans sub)]
  exact (ENNReal.toReal_pos_iff.1 b.2).1.ne'

end

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Registers G] {T : Tower K Ω G} {V : ℕ → Type}
  [∀ k, AddCommGroup (V k)] [∀ k, Finite (V k)] {y : ∀ k, Pt K → G.points.Point (V k)}

def Deep (δ : ℕ → Λ) (l : ℕ → ℝ) : Prop := levels.Small fun k => l k - log (size (δ k))

variable (y) in
def Obeys (κ : ℕ → Measure (Pt K)) (δ : ℕ → Λ) (l R a : ℕ → ℝ) : Prop :=
  ∀ Φ : ℕ → Set (Pt K), (∀ k, ∀ φ ∈ Φ k, φ.u ∈ Icc 1 (R k)) → (∀ k, .ofReal (a k) ≤ κ k (Φ k)) →
    Specialises levels (P := fun _ => G.points) (fun k => G.pairingAt (δ k)) (fun k => y k (.central (l k)))
      ((fun φ k => y k (.central (l k) * φ k)) '' {φ : ℕ → Pt K | ∀ k, φ k ∈ Φ k})

theorem exists_places {N M} (regular : T.IsRegularFamily N M y) (conductor : T.LogConductor) {A : Set T.Place} (ne : volume A ≠ 0)
    {J : Type} [Finite J] (o : J → ℕ → ℝ) (start R : ℕ → ℝ) {m : ℝ} (pos : 0 < m) :
    ∃ (l : ℕ → ℝ) (δ₀ : ℕ → Λ), (∀ k, start k ≤ l k) ∧ Deep δ₀ l ∧ ∀ {W C : ℕ → Type} [∀ k, AddCommGroup (W k)] [∀ k, Finite (W k)]
      [∀ k, AddCommGroup (C k)] [levels.Moderate W] [levels.Moderate C] {f : ∀ k, W k →+ C k} {Z : ∀ k, G.points.Point (W k)},
      Injects levels (P := fun _ => G.points) (fun k => G.pairingAt (δ₀ k)) f Z → levels.IsCrudeSubgroup₂ (P := fun _ => G.points) Z →
      ∃ (δ : ℕ → Λ) (v : ℕ → T.Place), (∀ k, v k ∈ A) ∧ Injects levels (P := fun _ => G.points) (fun k => G.pairingAt (δ k)) f Z ∧
        ∀ j, Obeys y (fun k => T.kernel (v k)) δ (fun k => l k + o j k) R fun k => m * exp (-o j k) := by
  obtain ⟨𝒱, band, meets⟩ := exists_hull ne
  obtain ⟨C, principle⟩ := eventually_principle G T.toSites
  obtain ⟨c, c0, analytic⟩ := ((eventually_gt_atTop 0).and (regular.eventually_isAnalytic fun _ => .inr conductor)).exists
  obtain ⟨k₀, analytic⟩ := eventually_atTop.1 analytic
  let θ (k : ℕ) : ℝ := (1 / (k + 1) ^ c) ^ C * m / c
  have θ0 k : 0 < θ k := by positivity
  have each k j : ∀ᶠ B in bands T.toSites, ∀ᶠ l in atTop, ∀ v ∈ B, ∀ Φ : Set (Pt K), (∀ φ ∈ Φ, φ.u ∈ Icc 1 (R k)) →
      .ofReal (m * exp (-o j k)) ≤ T.kernel v Φ → ∀ u, ∃ φ ∈ Φ, k₀ ≤ k → ⟪u, y k (.central (l + o j k) * φ)⟫ -
        (G.pairingAt ((exp l * θ k) • T.depth B)).pair u (y k (.central (l + o j k))) ≤ 321 * c * ‖u‖ + 1 := by
    by_cases large : k₀ ≤ k
    swap
    · exact .of_forall fun _ => .of_forall fun _ _ _ Φ _ mass _ =>
        (nonempty_of_measure_ne_zero ((ENNReal.ofReal_pos.2 (by positivity)).trans_le mass).ne').imp fun _ h => ⟨h, (absurd · large)⟩
    have an := analytic k large
    filter_upwards [eventually_isBand, principle (o := o j k) (a := m * exp (-o j k)) (δ := c * θ k) (R k) an (by positivity) (by
      have := an.ratio.1
      rw [mul_div_cancel₀ _ (by positivity), mul_assoc, mul_left_comm (exp _), ← exp_add, add_neg_cancel, exp_zero, mul_one]
      gcongr; simp)] with B b h
    filter_upwards [h] with l h v hv Φ range mass u
    by_contra! lt
    have d0 : 0 < (exp l * θ k) • T.depth B := depth_smul_pos (by positivity) b
    have := h v hv Φ range mass (Registers.Point.filt u) _ fun φ mem => (mul_le_mul_of_nonneg_left
      (lt_sub_iff_add_lt.1 (lt φ mem).2).le (NNReal.coe_nonneg (c : ℝ≥0)⁻¹)).trans (EuclideanCone.inner_smul_right _ u _).ge
    change _ - 321 * ‖u‖ ≤ pairing _ _ ((c : ℝ≥0)⁻¹ • Registers.Point.filt _) / _ at this
    rw [mul_left_comm (exp l), mul_smul (c : ℝ), pairing_smul_right (smul_nonneg c.cast_nonneg d0.le), NNReal.coe_inv, NNReal.coe_natCast,
      inv_smul_smul₀ (by positivity), size_smul (c : ℝ), mul_comm (c : ℝ), ← div_div, ← G.pairingAt_pair d0] at this
    field_simp at this
    linarith
  choose l far good using fun k => ((eventually_ge_atTop (start k)).and (exists_subset_apply_depth_neg ((eventually_isBand.and (eventually_all.2 (each k))).mono
    fun _ h => (Eventually.of_forall fun _ => h.1).and (eventually_all.2 h.2)) band.1 band.ne_top)).exists
  have d0 k : 0 < exp (l k) * θ k := by positivity
  refine ⟨l, fun k => (exp (l k) * θ k) • T.depth 𝒱, far, ?_, fun {W C} _ _ _ _ _ f Z inj crude => ?_⟩
  · refine ((((levels.bounded_size.add (levels.small_const 1).bounded).small_log fun k => show 0 ≤ (k : ℝ) + 1 by positivity).const_mul
      (C * c)).add (levels.small_const (log c - log m - log (volume.real 𝒱)))).mono fun k => ?_
    have := band.pos
    change _ ≤ _ * log ((k : ℝ) + 1) + _
    simp (disch := positivity) only [size_smul, band.size_depth, θ, log_mul, log_div, log_pow, log_exp, log_one]
    linarith
  let p k B := (G.pairingAt ((exp (l k) * θ k) • T.depth B)).pair (G.points.noise (f k)) (Z k)
  let F k (δ : Λ) := pairing ((exp (l k) * θ k) • δ) (Registers.Point.filt (G.points.noise (f k))) (Registers.Point.filt (Z k)) -
    (p k 𝒱 + 1) * size ((exp (l k) * θ k) • δ)
  have iff k {B} (b : IsBand B) : F k (T.depth B) < 0 ↔ p k B < p k 𝒱 + 1 := by
    have := depth_smul_pos (d0 k) b
    rw [show p k B = _ from G.pairingAt_pair this _ _, div_lt_iff₀ (size_pos this)]; exact sub_neg
  choose B sub q lt using fun k => good k (F k) (fun δ η h => by
    simp only [F, smul_add, size_add, pairing_add_depth (Depth.smul_inf_smul_eq_zero h (d0 k).le (d0 k).le)]; ring) ((iff k band).2 (lt_add_one _))
  choose v hv using fun k => meets _ (sub k) (q k).1
  refine ⟨fun k => (exp (l k) * θ k) • T.depth (B k), v, fun k => (hv k).1, injects_iff.2 <|
    ((injects_iff.1 inj).add levels.small_one).mono fun k => ((iff k (q k).1).1 (lt k)).le, fun j Φ range mass u bounded => ?_⟩
  choose φ mem le using fun k => (q k).2 j _ (hv k).2 (Φ k) (range k) (mass k) (u k)
  refine ⟨_, ⟨φ, mem, rfl⟩, fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop k₀, (((levels.short_const (321 * c)).mul bounded).add levels.small_one) ε hε] with k large h
  exact (le k large).trans h

end FontaineMazurTheory.Local.Infinity
