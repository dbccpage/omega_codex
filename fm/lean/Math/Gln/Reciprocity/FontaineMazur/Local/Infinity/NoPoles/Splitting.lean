import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.SamePlaces
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.RandomMatrices

noncomputable section

open Real NumberField Filter MeasureTheory CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : Rep T B ι} {σ : InfinitePlace B.E} {bad : Finset ℕ}

open Set Topology
open scoped Matrix

theorem continuousAt_real {k : K} (hk : T.gal k ∈ V.sub) : (∀ᶠ x in 𝓝 k, T.gal x ∈ V.sub) ∧ ContinuousAt V.real k := by
  obtain ⟨L, lip⟩ := V.lipschitz
  have move : Tendsto (k⁻¹ * ·) (𝓝 k) (𝓝 1) := (continuous_const_mul _).tendsto' _ _ (by simp)
  have near : ∀ᶠ x in 𝓝 k, T.gal (k⁻¹ * x) ∈ V.sub := (((T.continuous_gal.tendsto' 1 1 (map_one _)).comp move).eventually_mem
    ((V.level 0).isOpen.mem_nhds (one_mem _))).mono fun _ h => (V.of_mem h).1
  have one : Tendsto V.real (𝓝 1) (𝓝 1) := tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun l => tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ => _root_.norm_nonneg _) (lip · j l) (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine ⟨near.mono fun x h => by simpa using mul_mem hk h, ?_⟩
  rw [ContinuousAt, ← mul_one (V.real k)]
  exact ((one.comp move).const_mul _).congr' (near.mono fun x h => by simp [← V.real_mul hk h])

variable (V) in
def nearly (Q : Matrix ι ι ℂ) (ε : ℝ) : Set T.Place :=
  {v | localSet (T.kernel v) ⊆ {φ | T.gal φ.sheet ∈ V.sub → ∀ a b, ‖(Q * V.real φ.sheet - Q) a b‖ ≤ ε}}

theorem measurableSet_nearly (Q : Matrix ι ι ℂ) (ε : ℝ) : MeasurableSet (nearly V Q ε) := by
  have general {Z : Set (Pt K)} (closed : IsClosed Z) : MeasurableSet {v | localSet (T.kernel v) ⊆ Z} := by
    convert (MeasurableSet.const (1 ∈ Z)).inter (((Measure.measurable_coe closed.measurableSet.compl).comp T.measurable_kernel) (.singleton 0))
    exact Set.ext fun v => insert_subset_iff.trans (and_congr_right' ⟨mem_of_superset (f := ae _) Measure.support_mem_ae, Measure.support_subset_of_isClosed closed⟩)
  refine general (IsClosed.preimage (t := {k | T.gal k ∈ V.sub → ∀ a b, ‖(Q * V.real k - Q) a b‖ ≤ ε}) TowerGroup.continuous_sheet ?_)
  refine isClosed_iff_frequently.2 fun k often hk a b => ?_
  obtain ⟨near, cont⟩ := continuousAt_real hk
  exact isClosed_Iic.mem_of_frequently_of_tendsto ((often.and_eventually near).mono fun x h => h.1 h.2 a b)
    (((continuous_id.matrix_elem a b).continuousAt.comp ((cont.const_mul Q).sub_const Q)).norm)

theorem gal_eq_one {v : T.Place} (real : T.IsRealPlace v) {H : Subgroup Gal(Ω/ℚ)} (complex : ∀ c ∈ H, ∀ e : Ω →+* ℂ, ¬ComplexEmbedding.IsConj e c)
    {φ : Pt K} (mem : φ ∈ localSet (T.kernel v)) (h : T.gal φ.sheet ∈ H) : T.gal φ.sheet = 1 :=
  have ⟨_, _, _, ⟨e, conj⟩, two⟩ := real.exists_conj
  (two φ mem).resolve_right fun eq => complex _ h e (eq ▸ conj)

theorem Effective.Spans.exists_sum {F : Effective V bad σ} {v} (h : F.Spans v) : ∃ Q : F.Index → ι → ι → ℂ, ∑ j, Matrix.of (Q j) = 1 ∧
    ∀ j, ∀ φ ∈ localSet (F.tower.kernel v), F.tower.gal φ.sheet = 1 → Matrix.of (Q j) * (F.twist j).real φ.sheet = .of (Q j) := by
  classical
  have each (l : ι → ℂ) : ∃ q : F.Index → ι → ℂ, ∑ j, q j = l ∧
      ∀ j, ∀ φ ∈ localSet (F.tower.kernel v), F.tower.gal φ.sheet = 1 → q j ᵥ* (F.twist j).real φ.sheet = q j := by
    induction h.ge (Submodule.mem_top (x := l)) using Submodule.span_induction with
    | mem l m =>
      obtain ⟨j, fix⟩ := m
      exact ⟨Pi.single j l, by simp, fun k => by by_cases e : k = j <;> simp +contextual [e, fix]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨a, rfl, ha⟩ := a
      obtain ⟨b, rfl, hb⟩ := b
      exact ⟨a + b, Finset.sum_add_distrib, by simp +contextual [Matrix.add_vecMul, ha, hb]⟩
    | smul c _ _ a =>
      obtain ⟨a, rfl, ha⟩ := a
      exact ⟨c • a, by simp [Finset.smul_sum], by simp +contextual [Matrix.smul_vecMul, ha]⟩
  choose q sum fix using fun a => each ((1 : Matrix ι ι ℂ) a)
  exact ⟨fun j a => q a j, Matrix.ext fun a b => by simpa [Matrix.sum_apply] using congrFun (sum a) b, fun j φ m e => funext fun a => fix a j φ m e⟩

variable (F : ∀ σ, Effective V bad σ)

structure Splitting (𝒱 : Set T.Place) (a : ℝ) (h : ℕ) where
  J : Type
  [fintype : Fintype J]
  part : SimpleFunc T.Place J
  matrix : J → ∀ σ, (F σ).Index → Matrix ι ι ℂ
  sum_eq : ∀ j σ, ∑ k, matrix j σ k = 1
  le : ∀ j σ k p q, ‖matrix j σ k p q‖ ≤ a
  near : ∀ v ∈ 𝒱, ∀ σ k, (F σ).same.equiv v ∈ nearly ((F σ).twist k) (matrix (part v) σ k) (a / 2 ^ h)

attribute [instance] Splitting.fintype

theorem exists_splitting [IsAlgClosed Ω] (twist : Poles.IsTwist V bad) (carries : T.CarriesInfinity)
    (spans : ∃ᵐ v, T.IsRealPlace v ∧ ∀ σ, (F σ).Spans ((F σ).same.equiv v)) : ∃ 𝒱, ∃ a > (0 : ℝ), Poles.IsBoundedBelowRealPlaces T 𝒱 ∧
      (∀ v ∈ 𝒱, ∀ σ, (F σ).tower.IsRealPlace ((F σ).same.equiv v) ∧ a⁻¹ ≤ (F σ).tower.archMass ((F σ).same.equiv v)) ∧ ∀ h, Nonempty (Splitting F 𝒱 a h) := by
  classical
  obtain ⟨R, full, mR, real⟩ := (ae_all_iff.2 fun σ => (F σ).same.ae_isRealPlace (F σ).places_eq (F σ).emb_eq (F σ).carries).exists_measurable_mem
  let X (a : ℕ) := {Q : ∀ σ, (F σ).Index → ι → ι → ℂ | ‖Q‖ ≤ a ∧ ∀ σ, ∑ k, Matrix.of (Q σ k) = 1}
  have entry (Q : ∀ σ, (F σ).Index → ι → ι → ℂ) σ k p q : ‖Q σ k p q‖ ≤ ‖Q‖ :=
    (((norm_le_pi_norm _ q).trans (norm_le_pi_norm _ p)).trans (norm_le_pi_norm _ k)).trans (norm_le_pi_norm _ σ)
  choose net sub fin cover using fun a h : ℕ => Metric.finite_approx_of_totallyBounded (s := X a)
    ((isCompact_closedBall 0 a).totallyBounded.subset fun Q m => mem_closedBall_zero_iff.2 m.1) (1 / 2 ^ h) (by positivity)
  let near (a h : ℕ) v (Q : net a h) := ∀ σ k, (F σ).same.equiv v ∈ nearly ((F σ).twist k) (.of (Q.1 σ k)) (a / 2 ^ h)
  have meas a h Q : Measurable (near a h · Q) := .forall fun σ => .forall fun _ => (measurableSet_nearly ..).mem.comp (F σ).same.equiv.measurable
  have finite a h := (fin a h).to_subtype
  let A (a : ℕ) := {v | 0 < a ∧ v ∈ R ∧ (∀ σ, (a : ℝ)⁻¹ ≤ (F σ).tower.archMass ((F σ).same.equiv v)) ∧ ∀ h, ∃ Q, near a h v Q}
  obtain ⟨a, ne⟩ : ∃ a, volume (A a ∩ {v | 0 < T.archMass v}) ≠ 0 := by
    by_contra! null
    obtain ⟨v, ⟨hv, span⟩, mem, out⟩ := (spans.and_eventually (Eventually.and full (ae_all_iff.2 fun a => measure_eq_zero_iff_ae_notMem.1 (null a)))).exists
    choose Q sum fix using fun σ => (span σ).exists_sum
    obtain ⟨a, big, le, mass⟩ := ((eventually_gt_atTop (Fintype.card ι)).and <| (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖Q‖).and <|
      eventually_all.2 fun σ => tendsto_inv_atTop_nhds_zero_nat.eventually_le_const (real v mem σ hv).pos).exists
    refine out a ⟨⟨by omega, mem, mass, fun h => ?_⟩, hv.pos⟩
    obtain ⟨Q', m, lt⟩ := mem_iUnion₂.1 (cover a h (show Q ∈ X a from ⟨le, sum⟩))
    refine ⟨⟨Q', m⟩, fun σ k φ hφ hk p q => ?_⟩
    have small p q : ‖(Matrix.of (Q' σ k) - .of (Q σ k)) p q‖ ≤ 1 / 2 ^ h := (entry (Q' - Q) σ k p q).trans (mem_ball_iff_norm'.1 lt).le
    rw [← sub_sub_sub_cancel_right _ _ (Matrix.of (Q σ k))]
    nth_rw 1 [← fix σ k φ hφ (gal_eq_one (real v mem σ hv) twist.complex hφ ((F σ).sub_eq k ▸ hk))]
    rw [← sub_mul]
    refine (norm_sub_le_of_le (norm_mul_entry_le small (Rep.norm_le _ hk) p q) (small p q)).trans ?_
    field_simp; exact_mod_cast big
  obtain ⟨𝒱, inside, m, m0, m𝒱, ne, top, each⟩ := carries.exists_places (B := A a) (measurableSet_setOf.2 <| measurable_const.and <| mR.mem.and <|
    .and (.forall fun σ => measurable_const.le' ((F σ).tower.measurable_archMass.comp (F σ).same.equiv.measurable)) (.forall fun h => .exists (meas a h))) ne
  obtain ⟨v₀, mem⟩ := nonempty_of_measure_ne_zero ne
  refine ⟨𝒱, a, mod_cast (inside mem).1, ⟨m𝒱, ENNReal.toReal_pos ne top, m, m0, each⟩,
    fun v m σ => ⟨real v (inside m).2.1 σ (each v m).1, (inside m).2.2.1 σ⟩, fun h => ?_⟩
  have : Nonempty (net a h) := ((inside mem).2.2.2 h).nonempty
  have := (fin a h).fintype
  exact ⟨net a h, .map Classical.epsilon ⟨near a h, fun p => measurable_pi_iff.2 (meas a h) (.singleton p), toFinite _⟩, fun Q σ k => .of (Q.1 σ k),
    fun Q => (sub a h Q.2).2, fun Q σ k p q => (entry Q.1 σ k p q).trans (sub a h Q.2).1, fun v m => Classical.epsilon_spec ((inside m).2.2.2 h)⟩

end FontaineMazurTheory.Local.Infinity.NoPoles
