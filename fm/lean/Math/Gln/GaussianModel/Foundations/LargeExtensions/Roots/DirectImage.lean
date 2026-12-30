import Gln.GaussianModel.Foundations.LargeExtensions.Roots.Descent
import Gln.GaussianModel.Foundations.Galois.Label.DirectIntegral

noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Galois MeasureTheory Topology Set
open Filter hiding map comap
variable {L Ω : Lin} [World L] [Tensor Ω] {ι G : Type} [Finite ι] {T : Set Site} {X : Ω.Sub ι} [MeasurableSpace G] {u : Label Ω G}

theorem exists_measure (h : u.Inv X) : ∃ ν : Measure G, ∀ V, MeasurableSet V → ν V = .ofReal (rk (X ⊓ (u V).pow ι)) := by
  refine ⟨.ofMeasurable (fun V _ => .ofReal (rk (X ⊓ (u V).pow ι))) (by simp) fun W w d => ?_, Measure.ofMeasurable_apply⟩
  have m n : MeasurableSet (⋃ i < n, W i) := .iUnion fun i => .iUnion fun _ => w i
  have t := u.tendsto m (.iUnion w) fun t => by
    by_cases h : ∃ i, t ∈ W i
    · obtain ⟨i, h⟩ := h; filter_upwards [eventually_gt_atTop i]; simp; grind
    · simp_all
  refine tendsto_nhds_unique ((ENNReal.tendsto_ofReal ((Continuous.tendsto (f := fun Q => rk (X ⊓ pow ι Q)) (by fun_prop) _).comp t)).congr
    fun n => ?_) (ENNReal.tendsto_nat_tsum _)
  induction n with
  | zero => simp
  | succ n ih =>
    have d : Disjoint (⋃ i < n, W i) (W n) := by simpa using fun i (l : i < n) => d l.ne
    rw [Finset.sum_range_succ, ← ih]
    simp only [Function.comp]
    rw [← ENNReal.ofReal_add (rk_nonneg _) (rk_nonneg _), ← rk_sup_add_inf, biUnion_lt_succ, (h _ (m n)).inf_union (m n) (w n) d,
      ← inf_inf_distrib_left, ← pow_inf, ← u.inter (m n) (w n), d.inter_eq]
    simp

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] {ρ : Action G Ω}

theorem rk_inf_event [SecondCountableTopology G] (n : ρ.Normal u) (f : ρ.fixed X) (h : u.Inv X) {V} (v : MeasurableSet V) :
    rk (X ⊓ (u V).pow ι) = rk (u V) * rk X := by
  have k {ι : Type} [Finite ι] {X : Ω.Sub ι} (f : ρ.fixed X) (h : u.Inv X) : ∃ ν : Measure G, IsFiniteMeasure ν ∧ ν.IsMulRightInvariant ∧
      ∀ V, MeasurableSet V → ν V = .ofReal (rk (X ⊓ (u V).pow ι)) :=
    (exists_measure h).imp fun ν e => ⟨⟨by simp [e]⟩, ⟨fun g => Measure.ext fun V v => by
      rw [Measure.map_apply (by fun_prop) v, e _ v, e _ (measurable_mul_const g v), ← (ρ g⁻¹).rk_eq (X ⊓ (u V).pow ι)]
      simp [n _ _ v, ρ.fixed_apply.1 f]⟩, e⟩
  obtain ⟨ν, _, _, e⟩ := k f h
  obtain ⟨μ, _, _, e'⟩ := k (X := (⊤ : Ω.Sub Unit)) (by simp) (by simp)
  have := congrArg (·.real V⁻¹) (measure_eq_div_smul ν.inv μ.inv (s := univ) (by simp [e']) (by simp))
  simpa [Measure.real, e, e', v, mul_comm] using this

variable [CompactSpace G]

theorem eq_bot_of_translates {O : Set G} {R : Ω.Sub Unit} {a} (o : IsOpen O) (m : a ∈ O) (h : ∀ t, R ≤ u ((· * t⁻¹) ⁻¹' Oᶜ)) : R = ⊥ := by
  obtain ⟨V, -, l, h⟩ := isCompact_univ.induction_on (p := fun s => ∃ V, MeasurableSet V ∧ s ⊆ V ∧ R ≤ u Vᶜ) ⟨∅, by simp⟩
    (fun _ _ l ⟨V, v, k, h⟩ => ⟨V, v, l.trans k, h⟩)
    (fun _ _ ⟨V, v, k, h⟩ ⟨W, w, k', h'⟩ => ⟨_, v.union w, union_subset_union k k', by simp [u.inter v.compl w.compl, h, h']⟩)
    fun x _ => ⟨_, mem_nhdsWithin_of_mem_nhds ((o.preimage (continuous_mul_const _)).mem_nhds (by simpa using m)), _,
      measurable_mul_const _ o.measurableSet, subset_rfl, h (a⁻¹ * x)⟩
  simpa [univ_subset_iff.1 l] using h

variable [Complete Ω] (ρ) (o : u.In (On T))
include o

omit [IsTopologicalGroup G] [Complete Ω] in
theorem hasImage (x : On Tᶜ X) : u.HasIntegral (ρ · X) (u.integral (ρ · X)) :=
  Label.hasIntegral_of_continuous (ρ.continuous X) o fun g => (ρ g).on x

def image : PartialRankEmbedding (On Tᶜ : Class Ω) Ω where
  toFun X := u.integral (ρ · X)
  map_inf x y := by simpa using ((hasImage ρ o x).inf (hasImage ρ o y)).eq
  map_map f _ x := by simpa using ((hasImage ρ o x).map f).eq
  map_comap f _ x := by simpa using ((hasImage ρ o x).comap f).eq
  rk_eq x := by simpa using (hasImage ρ o x).rk_eq

variable {ρ} [SecondCountableTopology G] (n : ρ.Normal u)

def mean [Degrees Ω] (k : u.In Neutral) (h : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, On Tᶜ X → Bdl X →
    Bdl (u.integral (ρ · X)) ∧ ∀ D, deg D (u.integral (ρ · X)) = deg D X) : Mean ρ.fixed.toClass T where
  I := {V : Set G // MeasurableSet V}
  cut V := ⟨u V, u V.1ᶜ, u.isCompl V.2, k _, k _⟩
  on_cut _ := o _
  on_cut' _ := o _
  even f s V := rk_inf_event n f (Label.inv_iff.2 fun V v => s ⟨V, v⟩) V.2
  small := (𝓝 1).smallSets.comap Subtype.val
  pos := frequently_comap.2 <| frequently_smallSets.2 fun O m => ⟨_, interior_subset, ⟨_, measurableSet_interior⟩, rfl,
    (rk_nonneg _).lt_of_ne' fun e => by
      have t := (u.isCompl (measurableSet_interior (s := O))).sup_eq_top
      rw [show u (interior O) = ⊥ from rk_eq_zero.1 e, bot_sup_eq] at t
      simpa using congrArg rk (eq_bot_of_translates (u := u) (R := ⊤) isOpen_interior (mem_interior_iff_mem_nhds.2 m) fun g => by
        rw [← n g _ measurableSet_interior.compl, t, Lax.map_top])⟩
  av := image ρ o
  mem := n.fixed_integral o
  on x l s := (hasImage ρ o x).mem (On.closed _) (o.subset l) fun g => (ρ g).on s
  bdl x b := (h x b).1
  deg_eq D x b := (h x b).2 D
  splits x V := Label.inv_iff.1 (hasImage ρ o x).inv V V.2
  near {ι _ X} x ε p := by
    have := (((ρ.continuous X).dist continuous_const).tendsto' 1 0 (by simp; rfl)).eventually_le_const p
    filter_upwards [(eventually_smallSets_forall.2 this).comap Subtype.val] with V v
    refine ((hasImage ρ o x).dist_inf_event (Label.hasIntegral_on o x) V.2).trans_le ((le_abs_self _).trans ?_)
    rw [u.rk_eq V.2, mul_comm]
    exact norm_setIntegral_le_of_norm_le_const (E := ℝ) (by simp) (by simpa using v)

variable {j : SitedFieldEmbedding L Ω} (f : ρ.fixed = j.range) (c : T.Countable) {N : SubField Ω} (m : u.In N.toClass) (gen : j.range ⊔ N = ⊤)
  (h : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X → On Tᶜ X → ∃ Y, Neutral Y ∧ j Y = u.integral (ρ · X))
include n f c gen h

theorem exists_degrees : ∃ (_ : Degrees Ω) (_ : Invariant Ω) (φ : Ext L Ω), φ.toEmb = j.toEmb ∧ φ.Keeps ∧ Function.Surjective φ.div ∧
    N.toClass ≤ Neutral ∧ ∀ (g : Equiv.Perm Site) {ι : Type} [Finite ι] {X : Ω.Sub ι}, On (g '' T)ᶜ X →
      letI Y := (u.image (perm g)).integral (ρ · X)
      (Bdl Y ↔ Bdl X) ∧ (Bdl X → ∀ D, deg D Y = deg D X) := by
  have r ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄ (x : On Tᶜ X) : (j.toPartialRankEmbedding ⊤).range (image ρ o X) := f.le (n.fixed_integral o x)
  let av := (j.toPartialRankEmbedding ⊤).symm.comp (image ρ o) r
  have e {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : On Tᶜ X) : j (av X) = u.integral (ρ · X) := (j.toPartialRankEmbedding ⊤).apply_symm_apply (r x)
  let d : Descent j T := ⟨c, av, fun {_ _ X} x => j.eq_iff.1 <| (e (j.on x)).trans <|
      (hasImage ρ o (j.on x)).unique (Label.hasIntegral_on o (j.on x)) (ρ.fixed_apply.1 (f.ge (j.range_self X))),
    fun {_ _ X g} k x => j.eq_iff.1 <| by
      rw [e (on_perm.2 (On.mono x fun s a b => a (g.injective (k _ b) ▸ b))), j.map_perm, e x, ← ((hasImage ρ o x).copy g).eq, o.fixed k]; simp⟩
  have l : N ≤ d.constants := fun ι _ X x => by
    obtain ⟨g, p⟩ := exists_on_compl c X
    obtain ⟨Y, y, q⟩ := h (N.perm_mem g x) p
    exact (SubField.perm_iff g).1 ((d.constants_off p).2 (j.eq_iff.1 (q.trans (e p).symm) ▸ y))
  obtain ⟨_, i, φ, q, k, b, l', same⟩ := d.exists_degrees (top_unique (gen ▸ sup_le_sup_left l _))
  refine ⟨_, i, φ, q, k, b, le_trans l l', fun g ι _ X x => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ Y, perm g Y = X := ⟨_, perm_perm_inv g X⟩
  rw [← g.image_compl, on_image_perm] at x
  have := ((hasImage ρ o x).copy g).eq
  obtain ⟨s, t⟩ := e x ▸ same x
  simp +contextual [this, deg_perm, s, t]

include m in
theorem exists_rules : ∃ (_ : Degrees Ω) (_ : Invariant Ω) (φ : Ext L Ω), φ.toEmb = j.toEmb ∧ φ.Keeps ∧ N.toClass ≤ Neutral ∧
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (D E) {S} {X' X : Ω.Sub ι} {Y' Y : Ω.Sub κ},
      On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → IsSubbundlePair X' X → IsSubbundlePair Y' Y → Rules D E X' X Y' Y := by
  obtain ⟨_, i, φ, q, k, s, l, same⟩ := exists_degrees o n f c gen h
  have b : Base j.range.toClass := by convert base_range φ k s; simp [q]
  refine ⟨_, i, φ, q, k, l, fun D E => (f ▸ b).rules_of_mean (fun A a => ?_) D E⟩
  obtain ⟨g, p⟩ := Site.exists_disjoint c a
  exact ⟨_, c.image g, p, ⟨mean (o.copy g) (n.copy g) (fun V => l (m.perm_mem g V)) fun x y => ⟨(same g x).1.2 y, (same g x).2 y⟩⟩⟩

end GaussianFoundations.Roots
