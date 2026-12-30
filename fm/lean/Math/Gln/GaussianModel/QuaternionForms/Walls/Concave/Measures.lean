import Gln.GaussianModel.QuaternionForms.Walls.Concave.OneArgumentLimit
import Gln.GaussianModel.QuaternionForms.Walls.Brackets.Main

noncomputable section
namespace QuaternionForms.Walls.Concave
open Brackets Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {X ι κ β : Type} [Fintype ι] [Fintype κ]

theorem exists_tuple (c : Multiset β) : ∃ (κ : Type) (_ : Fintype κ) (g : κ → β), Finset.univ.val.map g = c := by
  classical exact ⟨c, inferInstance, _, c.map_univ_coe⟩

theorem map_equiv (e : ι ≃ κ) (g : κ → β) : Finset.univ.val.map (fun i => g (e i)) = Finset.univ.val.map g := by
  rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]; rfl

theorem map_sum_elim (f : ι → β) (g : κ → β) : Finset.univ.val.map (Sum.elim f g) = Finset.univ.val.map f + Finset.univ.val.map g := by
  rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]; rfl

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ℝ≥0∞)} [IsCone H] [Boxed H] [LocallyCompactSpace X]
  {K U : Set X} {f f' g φ : X → ℝ} {c : Multiset (X → ℝ)} {x : X}

theorem exists_compact_box_conc (a : x ∈ concaveSet H c) (m : U ∈ boxes H x) : ∃ K ∈ boxes H x, IsCompact K ∧ K ⊆ U ∧ ∀ f ∈ c, IsUniformLimitOfMinima H K f := by
  have : ∀ᶠ K in (boxes H x).smallSets, ∀ f ∈ c, PolyhedralLimitOn H f K :=
    c.finite_toSet.eventually_all.2 fun f m => (eventually_smallSets' fun _ _ s a => a.mono s).2 (a f m)
  obtain ⟨B, b, h⟩ := eventually_smallSets.1 this
  obtain ⟨K, m, s, k, -⟩ := exists_box (inter_mem m b)
  exact ⟨K, m, k, s.trans inter_subset_left, fun f m => conc_of_polyhedralLimitOn k (h K (s.trans inter_subset_right) f m)⟩

theorem measurable_concaveSet : MeasurableSet (concaveSet H c) := IsOpen.measurableSet <| IsRegion.isOpen (H := H) fun x a =>
  c.finite_toSet.eventually_all.2 fun f m => isRegion_concaveAt x (a f m)

theorem tendsto_of_local {m : ℕ → Measure X} {ν : Measure X} (c : Continuous φ) (k : HasCompactSupport φ)
    (h : ∀ x ∈ tsupport φ, ∃ V ∈ boxes H x, (∀ n, Radon V (m n)) ∧ Radon V ν ∧ ∀ ψ, IsCompactlySupportedIn V ψ → Tendsto (fun n => ∫ x, ψ x ∂m n) atTop (𝓝 (∫ x, ψ x ∂ν))) :
    Tendsto (fun n => ∫ x, φ x ∂m n) atTop (𝓝 (∫ x, φ x ∂ν)) := by
  choose! V v a b t using h
  obtain ⟨s, χ, p, e⟩ := exists_partition k v
  have cc {y} (m : y ∈ s) : IsCompactlySupportedIn (V y) fun x => φ x * χ y x := ⟨c.mul (continuous_iff_continuousAt.2 fun x => ((p y m).2.smooth x).continuousAt),
    k.mul_right, tsupport_mul_subset_right.trans (p y m).2.tsupport_subset⟩
  have {μ} (r : ∀ y ∈ tsupport φ, Radon (V y) μ) : ∫ x, φ x ∂μ = ∑ y ∈ s, ∫ x, φ x * χ y x ∂μ := by
    rw [← integral_finsetSum _ fun y m => (r y (p y m).1).integrable (cc m)]
    simp only [← Finset.mul_sum]
    rw [Elem.mul_eq_mul (g := 1) fun x m => (mem_of_mem_boxes (e x m) :)]
    simp
  simp only [this b, fun n => this fun y m => a y m n]
  exact tendsto_finsetSum _ fun y m => t y (p y m).1 _ (cc m)

namespace Setup.AreLims
variable [DecidableEq ι] {S : Setup H ι} {z : (ι → X → ℝ) → Measure X} {μ : Multiset (X → ℝ) → Measure X} (L : S.AreLims z μ)
include L

theorem radon (k : IsCompact K) (a : ∀ f ∈ c, IsUniformLimitOfMinima H K f) : Radon (inside H K) (μ c) := by
  obtain e | n := eq_or_ne c.card (Fintype.card ι)
  · obtain ⟨κ, _, g, rfl⟩ := exists_tuple c
    have e : ι ≃ κ := Fintype.equivOfCardEq (by simpa using e.symm)
    choose ψ p using fun i => S.exists_approx i k (a (g (e i)) (by simp))
    exact map_equiv e g ▸ (L.conv _ k p).1
  · exact ⟨L.inner c, by simp [L.card n]⟩

theorem tendsto {f : ℕ → κ → X → ℝ} {g : κ → X → ℝ} (k : IsCompact K) (a : ∀ n i, IsUniformLimitOfMinima H K (f n i)) (u : ∀ i, TendstoUniformlyOn (f · i) (g i) atTop K)
    (c : IsCompactlySupportedIn (inside H K) φ) : Tendsto (fun n => ∫ x, φ x ∂μ (Finset.univ.val.map (f n))) atTop (𝓝 (∫ x, φ x ∂μ (Finset.univ.val.map g))) := by
  obtain n | e := ne_or_eq (Fintype.card κ) (Fintype.card ι)
  · simp [fun g : κ → X → ℝ => L.card (c := Finset.univ.val.map g) (by simpa)]
  have e := Fintype.equivOfCardEq e.symm
  simp only [← map_equiv e]
  have (n : ℕ) : ∃ ψ : ι → X → ℝ, (∀ i, S.Proper i (ψ i)) ∧ (∀ i, Near H K (1 / (n + 1)) (ψ i) (f n (e i))) ∧
      dist (∫ x, φ x ∂z ψ) (∫ x, φ x ∂μ (Finset.univ.val.map fun i => f n (e i))) < 1 / (n + 1) := by
    choose ψ p using fun i => S.exists_approx i k (a n (e i))
    have q : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨j, h⟩ := ((eventually_all.2 fun i => (p i).2 _ q).and (Metric.tendsto_nhds.1 ((L.conv _ k p).tendsto c) _ q)).exists
    exact ⟨_, fun i => (p i).1 j, h⟩
  choose ψ p n d using this
  refine ((L.conv _ (ψ := ψ) k fun i => ⟨(p · i), fun δ q => ?_⟩).tendsto c).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (d n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos q), Metric.tendstoUniformlyOn_iff.1 (u (e i)) _ (half_pos q)] with j l u
  exact add_halves δ ▸ ((n j i).le l).trans ⟨0, zero_mem _, fun x m => by simpa [Real.dist_eq, abs_sub_comm] using (u x m).le⟩

variable (Z : S.IsZeros z)
include Z

theorem slots (k : IsCompact K) (a : ∀ f ∈ c, IsUniformLimitOfMinima H K f) : (∀ f, μ (f ::ₘ c) = 0) ∨ ∃ i m, S.Slots K i m fun f => μ (f ::ₘ c) := by
  obtain n | e := ne_or_eq (c.card + 1) (Fintype.card ι)
  · exact .inl fun f => L.card (by simpa)
  obtain ⟨κ, _, g, rfl⟩ := exists_tuple c
  have e : ι ≃ Unit ⊕ κ := Fintype.equivOfCardEq (by simpa [add_comm] using e.symm)
  choose ψ p using fun i => S.exists_approx i k (f := Sum.elim 0 g (e i)) <| by
    cases e i
    exacts [(isMin_const le_rfl).poly.isUniformLimitOfMinima₂, a _ (by simp)]
  refine .inr ⟨e.symm (.inl ()), _, k, fun n => Z.slot (fun j => (p j).1 n) _, fun {f w} q => ?_⟩
  convert L.conv _ k (approx_update p q) using 2
  rw [show f ::ₘ Finset.univ.val.map g = _ from (map_sum_elim (fun _ : Unit => f) g).symm, ← map_equiv e]
  congr 1; ext1 i
  rcases h : e i with _ | _ <;> simp [update_apply, e.eq_symm_apply, h]

theorem congr {A} (m : MeasurableSet A) (s : A ⊆ concaveSet H (f ::ₘ c)) (e : ∀ x ∈ A, f =ᶠ[boxes H x] g) :
    (μ (f ::ₘ c)).restrict A = (μ (g ::ₘ c)).restrict A := by
  refine restrict_eq_of_local (L.inner _) (L.inner _) m fun x m => ?_
  obtain ⟨K, b, k, e, a⟩ := exists_compact_box_conc (s m) (e x m)
  rw [Multiset.forall_mem_cons] at a
  refine ⟨_, isOpen_inside.mem_nhds b, ?_⟩
  obtain h | ⟨i, m, M⟩ := L.slots Z k a.2
  exacts [by simp [h], M.congr a.1 e]

theorem reciprocity {C} (k : IsCompact K) (s : K ⊆ U) (l : IsCompact C) (t : C ⊆ inside H K) (a : Tented H U f) (a' : Tented H U f')
    (b : ∀ f ∈ c, PolyhedralLimitOn H f U) (p : ∀ i, ∃ ψ : ℕ → X → ℝ, S.Approx atTop K i g ψ) (q : ContinuousOn g K) (e : ∀ x ∉ C, f =ᶠ[boxes H x] f') :
    ∫ x in C, f x - f' x ∂μ (g ::ₘ c) = ∫ x in C, g x ∂μ (f ::ₘ c) - ∫ x in C, g x ∂μ (f' ::ₘ c) := by
  obtain h | ⟨i, m, M⟩ := L.slots Z k fun f m => conc_of_polyhedralLimitOn k ((b f m).mono s)
  · simp [h]
  refine M.reciprocity (conc_and_continuousOn_of_tented k s a) (conc_and_continuousOn_of_tented k s a') (p i).choose_spec q l t (fun x m => (mem_of_mem_boxes (e x m) :)) ?_
  refine L.congr Z (isOpen_inside.measurableSet.inter l.measurableSet.compl) (fun x m => ?_) fun x m => e x m.2
  exact mem_concaveSet_cons.2 ⟨concaveAt_of_tented a (inside_mono s m.1), fun f n => ⟨U, inside_mono s m.1, b f n⟩⟩

theorem isWalls : IsWalls H (Fintype.card ι) fun c => (μ c).restrict (concaveSet H c) where
  card n := by simp [L.card n]
  outside c := by simp [Measure.restrict_apply' measurable_concaveSet]
  innerRegular c := inner_restrict (L.inner c) measurable_concaveSet
  finite k s := (Measure.restrict_le_self _).trans_lt <| k.measure_lt_top_of_nhdsWithin fun x m => by
    obtain ⟨K, b, k, -, a⟩ := exists_compact_box_conc (s m) univ_mem
    obtain ⟨C, b, s, l, -⟩ := exists_box (inside_mem b)
    exact ⟨C, mem_nhdsWithin_of_mem_nhds (nhds_le_boxes b), (L.radon k a).finite l s⟩
  congr {f g c A} m e := by
    have : A ∩ concaveSet H (g ::ₘ c) = A ∩ concaveSet H (f ::ₘ c) := Set.ext fun x => and_congr_right fun m => by
      simp only [mem_concaveSet_cons, Iff.intro (concaveAt_congr · (e x m)) (concaveAt_congr · (e x m).symm)]
    simpa [Measure.restrict_apply m, this] using
      congr($(L.congr Z (c := c) (m.inter measurable_concaveSet) inter_subset_right fun x m => e x m.1) univ)
  add {f g c A} m a := by
    have t {f} (a : ∀ x ∈ A, ConcaveAt H f x) : A ∩ concaveSet H (f ::ₘ c) = A ∩ concaveSet H c :=
      Set.ext fun x => and_congr_right fun m => by simp [mem_concaveSet_cons, a x m]
    simp only [Measure.restrict_apply m, t fun x m => (a x m).1, t fun x m => (a x m).2, t fun x m => concaveAt_add (a x m).1 (a x m).2]
    have := L.inner
    rw [← Measure.add_apply, ← Measure.restrict_apply_univ, restrict_eq_of_local (ν := μ (f ::ₘ c) + μ (g ::ₘ c)) (L.inner _) inferInstance
      (m.inter measurable_concaveSet), Measure.restrict_apply_univ]
    intro x m
    obtain ⟨K, b, k, -, a⟩ := exists_compact_box_conc (mem_concaveSet_cons.2 ⟨(a x m.1).1, mem_concaveSet_cons.2 ⟨(a x m.1).2, m.2⟩⟩) univ_mem
    simp only [Multiset.forall_mem_cons] at a
    refine ⟨_, isOpen_inside.mem_nhds b, ?_⟩
    obtain h | ⟨i, m, M⟩ := L.slots Z k a.2.2
    exacts [by simp [h], M.add a.1 a.2.1]
  smul {f c r} p := by
    have : concaveSet H ((r : ℝ) • f ::ₘ c) = concaveSet H (f ::ₘ c) := Set.ext fun x => by
      simp only [mem_concaveSet_cons]
      exact and_congr_left' ⟨fun a => by simpa [p.ne'] using concaveAt_smul r⁻¹.coe_nonneg a, concaveAt_smul r.2⟩
    rw [this, ← Measure.restrict_smul]
    have := L.inner
    refine restrict_eq_of_local (L.inner _) inferInstance measurable_concaveSet fun x m => ?_
    obtain ⟨K, b, k, -, a⟩ := exists_compact_box_conc m univ_mem
    rw [Multiset.forall_mem_cons] at a
    refine ⟨_, isOpen_inside.mem_nhds b, ?_⟩
    obtain h | ⟨i, m, M⟩ := L.slots Z k a.2
    exacts [by simp [h], M.smul a.1 p]
  wall f c := by
    have o {x δ} (a : ConcaveAt H f x) (p : δ < f x) : ∀ᶠ y in 𝓝 x, δ < f y :=
      let ⟨_, m, a⟩ := a; Tendsto.eventually_const_lt p (a.continuousOn.continuousAt (nhds_le_boxes m))
    have m : IsOpen {x | ConcaveAt H f x ∧ 0 < f x} := isOpen_iff_mem_nhds.2 fun x a => inter_mem (isRegion_concaveAt.isOpen.mem_nhds a.1) (o a.1 a.2)
    rw [Measure.restrict_apply m.measurableSet, ← Measure.restrict_eq_zero,
      restrict_eq_of_local (ν := 0) (L.inner _) inferInstance (m.measurableSet.inter measurable_concaveSet), Measure.restrict_zero]
    rintro x ⟨⟨a, p⟩, n⟩
    obtain ⟨V, l, v, j⟩ := mem_nhds_iff.1 (o a (half_lt_self p))
    obtain ⟨K, b, k, -, a⟩ := exists_compact_box_conc (mem_concaveSet_cons.2 ⟨a, (mem_concaveSet_cons.1 n).2⟩) univ_mem
    rw [Multiset.forall_mem_cons] at a
    refine ⟨_, (isOpen_inside.inter v).mem_nhds ⟨b, j⟩, ?_⟩
    obtain h | ⟨i, m, M⟩ := L.slots Z k a.2
    · simp [h]
    · simpa using M.wall a.1 (isOpen_inside.inter v) inter_subset_left (half_pos p) fun _ m => l m.2
  tendsto {κ _ f g B c φ} a u cont comp s := by
    have b (i) : PolyhedralLimitOn H (g i) B := .of_approx fun ε p =>
      let ⟨n, h⟩ := (Metric.tendstoUniformlyOn_iff.1 (u i) ε p).exists; ⟨_, a n i, fun x m => (h x m).le⟩
    have all {g : κ → X → ℝ} {P : (X → ℝ) → Prop} (a : ∀ i, P (g i)) (b : ∀ f ∈ c, P f) : ∀ f ∈ Finset.univ.val.map g + c, P f := by
      simpa [or_imp, forall_and, a]
    have e {g : κ → X → ℝ} (b : ∀ i, PolyhedralLimitOn H (g i) B) (ν : Measure X) : ∫ x in concaveSet H (Finset.univ.val.map g + c), φ x ∂ν = ∫ x, φ x ∂ν :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => image_eq_zero_of_notMem_tsupport fun m => n (all (fun i => ⟨B, (s x m).1, b i⟩) (s x m).2)
    simp only [e b, e (a _)]
    refine tendsto_of_local (H := H) cont comp fun x m => ?_
    obtain ⟨K, m, k, s, d⟩ := exists_compact_box_conc (s x m).2 (s x m).1
    have r {f} (a : PolyhedralLimitOn H f B) := conc_of_polyhedralLimitOn k (a.mono s)
    refine ⟨_, inside_mem m, fun n => L.radon k (all (fun i => r (a n i)) d), L.radon k (all (fun i => r (b i)) d), fun ψ t => ?_⟩
    obtain ⟨τ, _, h, rfl⟩ := exists_tuple c
    simp only [← map_sum_elim]
    exact L.tendsto k (fun n => Sum.forall.2 ⟨fun i => r (a n i), fun i => d _ (by simp)⟩)
      (Sum.forall.2 ⟨fun i => (u i).mono ‹K ⊆ B›, fun i => Metric.tendstoUniformlyOn_iff.2 fun ε p => by simp [p]⟩) t
  reciprocity {x B} m := by
    obtain ⟨K, m, s, k, -⟩ := exists_box m
    refine ⟨_, inside_mem m, fun C t l f f' g c a a' b e => ?_⟩
    rw [Multiset.forall_mem_cons] at b
    have r {f} (a : Tented H B f) : C ⊆ concaveSet H (f ::ₘ c) := fun x m =>
      mem_concaveSet_cons.2 ⟨concaveAt_of_tented a (inside_mono s (t m)), fun f n => ⟨B, inside_mono s (t m), b.2 f n⟩⟩
    rw [Measure.restrict_restrict_of_subset (r a), Measure.restrict_restrict_of_subset (r a'), Measure.restrict_restrict_of_subset (r (.conc b.1))]
    exact L.reciprocity Z k s l t a a' b.2 (fun i => S.exists_approx i k (conc_of_polyhedralLimitOn k (b.1.mono s))) (b.1.mono s).continuousOn e

theorem eq {ψ : ι → X → ℝ} (p : ∀ i, S.Proper i (ψ i)) (r : (z ψ).InnerRegular) : μ (Finset.univ.val.map ψ) = z ψ := by
  rw [← (z ψ).restrict_univ, ← restrict_eq_of_local (L.inner (Finset.univ.val.map ψ)) r .univ, Measure.restrict_univ]
  intro x _
  obtain ⟨K, m, k⟩ := Boxed.out (H := H) x
  exact ⟨_, isOpen_inside.mem_nhds m, (L.conv ψ k fun i => approx_const (p i)).unique (conv_const (Z.finite ψ) r) isOpen_inside (by simp)⟩

end Setup.AreLims
end QuaternionForms.Walls.Concave
