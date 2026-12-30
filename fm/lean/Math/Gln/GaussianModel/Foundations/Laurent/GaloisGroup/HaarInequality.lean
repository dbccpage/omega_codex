import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Basic
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.RankComparison

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Topology MeasureTheory Label
variable {R R' : Type} [OpField R] [OpField R'] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {r : ℝ}

theorem Label.exists_weights {T ι : Type*} [MeasurableSpace T] (u : Label R T) (X : R) {N : ι → Set T} (m : ∀ i, MeasurableSet (N i)) (s : Finset ι) :
    ∃ ν : ι → ℝ, (∀ i, 0 ≤ ν i) ∧ ∑ i ∈ s, ν i = ‖u (⋃ i ∈ s, N i) * X‖ ∧ ∀ (M : R) (Z : ι → R), (∀ B, Commute (u B) M) → (∀ i, (u, X) ⫫ Z i) →
      (∀ i, ∃ w, w * M = Z i * u (N i)) → ∑ i ∈ s, ν i * ‖Z i‖ ≤ ‖M * (u (⋃ i ∈ s, N i) * X)‖ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert i s n h => ?_
  obtain ⟨ν, p, t, h⟩ := h
  have b := s.measurableSet_biUnion fun i _ => m i
  simp only [Finset.set_biUnion_insert, Finset.sum_insert n]
  generalize ⋃ i ∈ s, N i = B at *
  have e : u B * (u (N i ∪ B) * X) = u B * X := by rw [← mul_assoc, u.mul b ((m i).union b), inter_eq_left.2 subset_union_right]
  have up c j (m : j ∈ s) : update ν i c j = ν j := update_of_ne (by grind) ..
  refine ⟨update ν i (‖u (N i ∪ B) * X‖ - ‖u B * X‖), fun j => ?_, by simp +contextual [up, t], fun M Z c a w => ?_⟩
  · have := e ▸ rank_mul_le_right ..; grind
  obtain ⟨y, q, f⟩ : ∃ y, u B * X * y * (u B * X) = u B * X ∧ y ⫫ Z i := by
    obtain ⟨y, q⟩ := OpField.regular (u B * X)
    obtain ⟨g, e, f⟩ := (a i).exists_copy y
    simp at e; exact ⟨_, by simpa [← Label.smul_apply, e] using congrArg (g • ·) q, f⟩
  obtain ⟨_, _⟩ := prod_apart.1 (a i)
  have mul := Apart.rank_mul (by apart : Z i ⫫ u (N i) * X * (1 - y * (u B * X)))
  set k := 1 - y * (u B * X)
  have z : u B * X * k = 0 := by rw [mul_one_sub, ← mul_assoc, q, sub_self]
  have v : u (N i ∪ B) * X * k = u (N i) * X * k := by simp only [mul_assoc] at z; simp [u.union (m i) b, sub_mul, add_mul, mul_assoc, z]
  have l₁ : ‖u (N i ∪ B) * X‖ - ‖u B * X‖ ≤ ‖u (N i) * X * k‖ := by
    rw [← v, mul_one_sub, ← mul_assoc]; exact (sub_le_sub_left (rank_mul_le_right ..) _).trans (norm_sub_norm_le ..)
  have l₂ : ‖Z i‖ * ‖u (N i) * X * k‖ ≤ ‖M * (u (N i) * X * k)‖ := by
    obtain ⟨w, e⟩ := w i
    convert rank_mul_le_right w _ using 1
    rw [← mul, ← mul_assoc w, e]; simp [mul_assoc, ← mul_assoc (u _) (u _)]
  have l₃ := rank_frobenius (u B) (M * (u (N i ∪ B) * X)) k
  rw [(c B).left_comm, e, mul_assoc M _ k, mul_assoc M _ k, v, z, mul_zero, norm_zero] at l₃
  simp +contextual only [up, update_self]
  nlinarith [h M Z c a w, norm_nonneg (Z i)]

theorem exists_tube (μ : Measure H) [IsFiniteMeasure μ] {T : Type*} [TopologicalSpace T] {W : Set (T × H)} (o : IsOpen W) {ε : ℝ} (p : 0 < ε) (t) :
    ∃ N K, IsOpen N ∧ t ∈ N ∧ MeasurableSet K ∧ N ×ˢ K ⊆ W ∧ μ.real (Prod.mk t ⁻¹' W) < μ.real K + ε := by
  obtain ⟨K, s, c, l⟩ := (o.preimage (.prodMk_right t)).measurableSet.exists_isCompact_lt_add (μ := μ) (by simp) (ENNReal.ofReal_pos.2 p).ne'
  obtain ⟨N, V, n, -, m, k, w⟩ := generalized_tube_lemma (isCompact_singleton (x := t)) c o (prod_subset_iff.2 (by simpa using! s))
  refine ⟨N, K, n, m rfl, c.measurableSet, (prod_mono_right k).trans w, ?_⟩
  simpa [ENNReal.toReal_add, p.le] using! ENNReal.toReal_strict_mono (by finiteness) l

theorem Label.rank_of_translates (u : Label R G) (X : R) (μ : Measure H) [IsProbabilityMeasure μ] {W : Set (G × H)} (o : IsOpen W) {m : ℝ}
    (l : ∀ t, r ≤ μ.real (Prod.mk t ⁻¹' W)) (h : ∀ γ, ‖u {t | (t, γ) ∈ W} * X‖ ≤ m) : r * ‖X‖ ≤ m := le_of_forall_pos_le_add fun ε p => by
  choose N K n i k w e using exists_tube μ o p
  obtain ⟨s, c⟩ := finite_cover_nhds fun t => (n t).mem_nhds (i t)
  obtain ⟨ν, z, t, q⟩ := u.exists_weights X (fun t => (n t).measurableSet) s
  simp only [c, Label.univ, one_mul] at t q
  have f γ : ∑ t ∈ s, ν t * (K t).indicator 1 γ ≤ m := by
    classical
    convert (q _ (fun t => if γ ∈ K t then 1 else 0) (u.commute_apply · _) (fun t => by split <;> apart) fun t => ?_).trans (h γ)
    · split <;> simp [*]
    split_ifs with g
    · exact ⟨u (N t), by rw [u.mul (n t).measurableSet (B := {t | (t, γ) ∈ W}) (measurable_prodMk_right o.measurableSet), inter_eq_left.2 fun x m => by exact w t (mk_mem_prod m g), one_mul]⟩
    · exact ⟨0, by simp⟩
  have int t (_ : t ∈ s) : Integrable (fun γ => ν t * (K t).indicator 1 γ) μ := ((integrable_const 1).indicator (k t)).const_mul _
  have := integral_mono (integrable_finsetSum s int) (integrable_const m) f
  simp [integral_finsetSum s int, integral_const_mul, k] at this
  have : ‖X‖ * (r - ε) ≤ m := by rw [← t, s.sum_mul]; exact this.trans' (s.sum_le_sum fun t _ => by nlinarith [z t, l t, e t])
  nlinarith [rank_le_one X]

theorem Label.rank_of_slices {u : Label R H} {v : Label R G} {X X' : R} (a : (v, X') ⫫ (u, X)) {W : Set (G × H)} (o : IsOpen W)
    (l : ∀ t, r ≤ ‖u (Prod.mk t ⁻¹' W) * X‖) : r * ‖X'‖ ≤ ‖v.pair u W * X * X'‖ := le_of_forall_pos_le_add fun ε p => by
  choose N K n i k w e using exists_tube u.law o p
  obtain ⟨s, c⟩ := finite_cover_nhds fun t => (n t).mem_nhds (i t)
  obtain ⟨ν, z, t, q⟩ := v.exists_weights X' (fun t => (n t).measurableSet) s
  simp only [c, Label.univ, one_mul] at t q
  simp only [prod_apart, apart_prod] at a
  obtain ⟨⟨vu, _⟩, _, _⟩ := a
  replace q := q (v.pair u W * X) (fun t => u (K t) * X) (fun B => ((Label.Commute.refl v).pair_right vu.labels B W).mul_right (Apart.commute (by apart)))
    (fun _ => by apart) fun t => ⟨v.pair u (N t ×ˢ K t), by
      rw [← mul_assoc, Label.mul _ ((n t).measurableSet.prod (k t)) o.measurableSet, inter_eq_left.2 (w t),
        vu.labels.pair_apply (n t).measurableSet (k t), mul_assoc]; exact Apart.commute (by apart)⟩
  have b t : r - ε ≤ ‖u (K t) * X‖ := by
    have m := measurable_prodMk_left (x := t) o.measurableSet
    have s : K t ⊆ Prod.mk t ⁻¹' W := fun _ m => w t ⟨i t, m⟩
    have := rank_mul_le_left (u (Prod.mk t ⁻¹' W) - u (K t)) X
    rw [u.rank_sub m (k t), symmDiff_of_ge s, measureReal_sdiff s (k t), sub_mul] at this
    linarith [(norm_sub_norm_le ..).trans this, l t, e t]
  have : ‖X'‖ * (r - ε) ≤ ‖v.pair u W * X * X'‖ := by rw [← t, s.sum_mul]; exact q.trans' (s.sum_le_sum fun t _ => by nlinarith [z t, b t])
  nlinarith [rank_le_one X']

variable {Γ : Subgroup G} {B C : Set G}

theorem exists_least_share (Γ : Subgroup G) [IsClosed (Γ : Set G)] (o : IsOpen B) :
    ∃ g g' : G, ∀ k k' : G, (haarLaw Γ).real {γ | g * γ * g' ∈ B} ≤ (haarLaw Γ).real {γ | k * γ * k' ∈ B} := by
  have : LowerSemicontinuous fun p : G × G => (haarLaw Γ).real {γ | p.1 * γ * p.2 ∈ B} := fun p r l => by
    obtain ⟨N, K, n, i, -, w, e⟩ := exists_tube (haarLaw Γ) (o.preimage (by fun_prop : Continuous fun q : (G × G) × Γ => q.1.1 * q.2 * q.1.2)) (sub_pos.2 l) p
    filter_upwards [n.mem_nhds i] with q m
    exact lt_of_lt_of_le (by simp [preimage] at e; linarith) (measureReal_mono (s₁ := K) fun _ k => w (mk_mem_prod m k))
  obtain ⟨p, -, l⟩ := (this.lowerSemicontinuousOn _).exists_isMinOn univ_nonempty isCompact_univ
  exact ⟨p.1, p.2, by simpa [isMinOn_iff] using l⟩

def haarShare (Γ : Subgroup G) [IsClosed (Γ : Set G)] (C : Set G) : ℝ := ⨆ p : G × G, (haarLaw Γ).real {γ | p.1 * γ * p.2 ∈ C}

namespace Cover
variable {Y : Cover R G} {a b : Frame} {X : R} {X' : R'}

theorem HasGroup.exists_share [IsClosed (Γ : Set G)] (h : Y.HasGroup Γ) (φ : R →ₒ R') (s : (a, X) ⫫ (b, X')) (o : IsOpen B) :
    ∃ g g' : G, (haarLaw Γ).real {γ | g * γ * g' ∈ B} * ‖X‖ * ‖X'‖ ≤ ‖φ (Y a b B) * φ X * X'‖ := by
  obtain ⟨g, g', l⟩ := exists_least_share Γ o
  obtain ⟨f, ⟨u, k⟩, e⟩ := h.exists_hom
  simp only [prod_apart, apart_prod] at s
  obtain ⟨⟨ab, _⟩, _, _⟩ := s
  have c := o.preimage (by fun_prop : Continuous fun p : G × G => p.2 * p.1⁻¹)
  have := rank_of_slices (r := (haarLaw Γ).real {γ | g * γ * g' ∈ B} * ‖X‖) (u := imageOn u φ.toClosure a) (v := imageOn u φ.toClosure b)
    (X := φ.toClosure (AlgClosure.emb R X)) (X' := AlgClosure.emb R' X') (by apart) c fun t => by
      rw [imageOn_apply, Label.image_apply, ← map_mul, OpHom.rank_map]
      refine (AlgClosure.emb R).rank_map X ▸ (u a).rank_of_translates _ (haarLaw Γ)
        (o.preimage (by fun_prop : Continuous fun p : G × Γ => p.1 * p.2 * t⁻¹)) (l · t⁻¹) fun ⟨γ, m⟩ => ?_
      obtain ⟨d, rfl⟩ := e.ge m
      refine le_of_eq_of_le ?_ ((AlgClosure.action R d).rank_map _).le
      rw [map_mul, k.1.fixes, ← Label.image_apply, k.3, map_apply _ (measurable_prodMk_left c.measurableSet)]; rfl
  rw [OpHom.rank_map] at this
  refine ⟨g, g', this.trans_eq (.trans ?_ ((AlgClosure.emb R').rank_map _))⟩
  obtain ⟨P, x, y, z⟩ := (k.2.image φ.toClosure).exists_joint ab
  have z := congr($z B)
  simp [o.measurableSet] at z
  rw [x, y]; simp [z, c.measurableSet, preimage_preimage]

theorem HasGroup.haar_inequality [IsClosed (Γ : Set G)] (h : Y.HasGroup Γ) (φ : R →ₒ R') (s : (a, X) ⫫ (b, X')) (c : IsClosed C) :
    (1 - haarShare Γ C) * ‖X‖ * ‖X'‖ ≤ ‖φ (Y a b Cᶜ) * φ X * X'‖ := by
  obtain ⟨g, g', l⟩ := h.exists_share φ s c.isOpen_compl
  grw [← l]; gcongr
  refine le_of_le_of_eq ?_ (probReal_compl_eq_one_sub (s := {γ : Γ | g * γ * g' ∈ C}) (c.preimage (by fun_prop)).measurableSet).symm
  gcongr; exact le_ciSup_of_le ⟨1, forall_mem_range.2 fun _ => measureReal_le_one⟩ (g, g') le_rfl

theorem HasGroup.mul_ne_zero (h : Y.HasGroup Γ) (φ : R →ₒ R') (s : (a, X) ⫫ (b, X')) (o : IsOpen B) (m : ∀ g g', ∃ γ ∈ Γ, g * γ * g' ∈ B)
    (x : X ≠ 0) (x' : X' ≠ 0) : φ (Y a b B) * φ X * X' ≠ 0 := by
  have := h.isClosed
  obtain ⟨g, g', l⟩ := h.exists_share φ s o
  have : 0 < (haarLaw Γ).real {γ | g * γ * g' ∈ B} :=
    ENNReal.toReal_pos (IsOpen.measure_ne_zero _ (o.preimage (by fun_prop)) (by simpa [Set.Nonempty] using m g g')) (by simp)
  exact norm_pos_iff.1 (l.trans_lt' (by positivity))

theorem Connected.mul_ne_zero (h : Y.Connected) (φ : R →ₒ R') (s : (a, X) ⫫ (b, X')) (o : IsOpen B) (n : B.Nonempty) (x : X ≠ 0) (x' : X' ≠ 0) :
    φ (Y a b B) * φ X * X' ≠ 0 := h.hasGroup.mul_ne_zero φ s o (fun g g' => ⟨g⁻¹ * n.some * g'⁻¹, by simpa [mul_assoc] using n.some_mem⟩) x x'

theorem HasGroup.exists_quotients (h : Y.HasGroup Γ) (φ : R →ₒ R') (s : (a, X) ⫫ (b, X')) (c : IsClosed C)
    (l : ‖φ (Y a b Cᶜ) * φ X * X'‖ < ‖X‖ * ‖X'‖ / 2) : ∃ Γ', Y.HasGroup Γ' ∧ ∀ γ ∈ Γ', ∃ x ∈ C, γ * x ∈ C := by
  have := h.isClosed
  obtain ⟨g, g', k⟩ := h.exists_share φ s c.isOpen_compl
  set A := {γ : Γ | g * γ * g' ∈ Cᶜ}
  refine ⟨_, h.conj g⁻¹, ?_⟩
  rintro _ ⟨γ, m, rfl⟩
  by_contra! n
  have := measureReal_union_le (μ := haarLaw Γ) A ((⟨γ, m⟩ * ·) ⁻¹' A)
  rw [eq_univ_of_forall (s := A ∪ _) fun x => imp_iff_not_or.1 fun i => by simpa [A, mul_assoc] using n _ i, measureReal_def _ (_ ⁻¹' A),
    measure_preimage_mul, ← measureReal_def, probReal_univ] at this
  nlinarith [mul_nonneg (norm_nonneg X) (norm_nonneg X')]

end Cover
end GaussianFoundations.Laurent
