import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.Defs
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.Frobenius
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.SchmidtIndependence
import Gln.GaussianModel.QuaternionForms.Cone.Theorems
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.ExplicitFormulas

noncomputable section
namespace QuaternionForms.Weil
open GaussianFoundations (Flow)
open GaussianFoundations.Motives Conductors GaussianFoundations.Statement MeasureTheory Filter Topology Set Cone WeilGroup Group Numbers
variable {Z : Flow} {γ : Z →ₜ* GalQ} {D : Spot → Subgroup Z} {μ : Spot → Measure Z} {p : Nat.Primes} {j : ℕ} {κ : Measure Z} {z z' : Z}

theorem Numbers.exists_degree (s : Splits κ D μ) (m : z ∈ D p) : ∃ n : ℤ, Z.pos z = n * Real.log p := by
  obtain ⟨n, e⟩ := (s.periods p).le ⟨z, m, rfl⟩; exact ⟨n, by simpa using e.symm⟩

theorem Numbers.ae_slice (s : Splits κ D μ) (pos : 0 < j) {T : Set GalQ} (o : IsOpen T) (c : ∀ x g, x * g * x⁻¹ ∈ T ↔ g ∈ T) :
    (∀ᵐ z ∂slice κ p j, γ z ∉ T) ↔ ∀ z ∈ D p, Z.pos z = j * Real.log p → γ z ∉ T := by
  have e := s.restrict_prime p (n := j) (by omega)
  have l := p.2.log_pos
  replace o := o.preimage (map_continuous γ)
  push_cast at e
  have := isFiniteMeasure_restrict.2 (s.finite p (Z.isCompact_preimage_pos (isCompact_singleton (x := j * Real.log p))) (by simpa using (mul_pos (Nat.cast_pos.2 pos) l).ne)).ne
  have : slice κ p j (γ ⁻¹' T) = μ p (γ ⁻¹' T ∩ Z.pos ⁻¹' {j * Real.log p}) := by
    rw [slice, e, conjMean, Measure.map_apply (by fun_prop) o.measurableSet, Measure.prod_apply (o.measurableSet.preimage (by fun_prop)),
      ← Measure.restrict_apply o.measurableSet]
    simp [preimage, c]
  refine (measure_eq_zero_iff_ae_notMem (s := γ ⁻¹' T)).symm.trans (this ▸ ⟨fun null z m d t => ?_, fun h =>
    measure_eq_zero_iff_ae_notMem.2 ((s.mem p).mono fun z m k => h z m.1 k.2 k.1)⟩)
  obtain ⟨y, ⟨t, near⟩, ⟨m, -⟩, n⟩ := ((frequently_ae_mem_iff.2 ((Measure.mem_support_iff_forall z).1
    (s.support m (by rintro rfl; exact (mul_pos (Nat.cast_pos.2 pos) l).ne (Z.pos_one ▸ d))) _
    ((o.inter ((Metric.isOpen_ball (x := j * Real.log p) (ε := Real.log p)).preimage Z.continuous_pos)).mem_nhds ⟨t, by simpa [d]⟩)).ne').and_eventually
    ((s.mem p).and (measure_eq_zero_iff_ae_notMem.1 null))).exists
  obtain ⟨k, e⟩ := Numbers.exists_degree s m
  have : |k - (j : ℝ)| < 1 := by simpa [e, Real.dist_eq, ← sub_mul, abs_of_pos, l] using near
  exact n ⟨t, by simp [e, sub_eq_zero.1 (Int.abs_lt_one_iff (a := k - j).1 (mod_cast this))]⟩

namespace IsTower
variable (h : IsTower γ D μ)
include h

theorem ext (a : Z.pos z = Z.pos z') (b : γ z = γ z') : z = z' := div_eq_one.1 (h.bij.injOn (by simp [a]) Z.pos_one (by simp [b]))

variable [Fact (p : ℕ).Prime] (ι : Qbar →ₐ[ℚ] PadicAlgCl p)

theorem conjugates_eq (pos : 0 < j) : conjugatesOfSet (γ '' (D p ∩ Z.pos ⁻¹' {j * Real.log p})) = weilElementsOfDegree ι j := by
  obtain ⟨𝓔, κ, S, t, s⟩ := h.splits
  have d : HasDegree p j (conjugatesOfSet (γ '' (D p ∩ Z.pos ⁻¹' {j * Real.log p}))) := fun m _ cop g k => by
    have ae := t.cyclotomic p.2 pos cop
    have o := (exists_cyclotomic m).choose_spec.1
    generalize (exists_cyclotomic m).choose = c at *
    obtain ⟨x, _, ⟨z, d, rfl⟩, rfl⟩ := mem_conjugates.1 k
    have : Continuous c := continuous_of_continuousAt_one c (tendsto_const_nhds.congr' ((o.eventually_mem (one_mem c.ker)).mono (by simp +contextual)))
    simpa using (ae_slice (γ := γ) s pos ((isOpen_discrete {u : (ZMod m)ˣ | u.1 ≠ (p : ℕ) ^ j}).preimage this) (by simp)).1 (by simpa using ae) z d.1 d.2
  suffices ∀ V : Subgroup GalQ, IsOpen (V : Set GalQ) → (_ ↔ _) from (d.subset (hasDegree_weilElementsOfDegree ι) pos (isCompact_weilElementsOfDegree ι).isClosed fun V o => Iff.mp (this V o)).antisymm ((hasDegree_weilElementsOfDegree ι).subset d pos
    (isCompact_conjugates (((Z.isCompact_preimage_pos isCompact_singleton).inter_left (s.closed p)).image γ.continuous)).isClosed fun V o => Iff.mpr (this V o))
  intro V o
  have := V.quotient_finite_of_isOpen o
  have := t.finite p.2 pos
  have fix g : (MulAction.fixedBy (GalQ ⧸ V) g).ncard = 0 ↔ g ∉ {g | ∃ x, x⁻¹ * (g * x) ∈ V} := by
    rw [ncard_eq_zero, eq_empty_iff_forall_notMem, QuotientGroup.forall_mk]
    exact (forall_congr' fun x => (eq_comm.trans QuotientGroup.eq).not).trans not_exists.symm
  have ae := ae_slice (γ := γ) (p := p) s pos (T := {g | ∃ x, x⁻¹ * (g * x) ∈ V}) (ofPred_exists _ ▸ isOpen_iUnion fun x => o.preimage (by fun_prop))
    fun x g => ⟨fun ⟨y, m⟩ => ⟨x⁻¹ * y, by simpa [mul_assoc] using m⟩, fun ⟨y, m⟩ => ⟨x * y, by simpa [mul_assoc] using m⟩⟩
  have int : Integrable (fun z => ((MulAction.fixedBy (GalQ ⧸ V) (γ z)).ncard : ℝ)) (slice κ p j) := by
    obtain ⟨σ, e⟩ := (isChar_fixed o).exists_unitaryRep_char_eq₂ γ
    simpa [e] using (Integrable.of_bound (μ := slice κ p j) σ.continuous_char.aestronglyMeasurable _ (.of_forall σ.norm_char_le)).re
  obtain ⟨F, _, rfl⟩ := exists_fixed o
  rw [← mangoldt_iff ι F pos, ← t.terms (reciprocal_field F) (Hecke.primitive_of_top _ rfl) Hecke.one_t p.2 pos]
  simp only [← Complex.ofReal_natCast, integral_complex_ofReal, ne_eq, Complex.ofReal_eq_zero, integral_eq_zero_iff_of_nonneg (fun _ => Nat.cast_nonneg _) int,
    EventuallyEq, Pi.zero_apply, Nat.cast_eq_zero, fix, ae, mem_conjugates]
  push Not
  exact ⟨fun ⟨_, ⟨x, _, ⟨z, k, a⟩, b⟩, m⟩ => ⟨z, k.1, k.2, x⁻¹, by simpa [← a, ← b, mul_assoc] using m⟩,
    fun ⟨z, a, b, x, m⟩ => ⟨_, ⟨x⁻¹, _, ⟨z, ⟨a, b⟩, rfl⟩, by group⟩, m⟩⟩

theorem exists_embedding : ∃ Φ : WeilGroup p →* Z, IsClosedEmbedding Φ ∧ (∀ w, Z.pos (Φ w) = deg w * Real.log p) ∧ ∀ w, γ (Φ w) = res ι w := by
  let e : Z.ker ≃* GalQ := .ofBijective (γ.1.comp Z.ker.subtype)
    ⟨fun a b k => Subtype.ext (h.bij.injOn a.2 b.2 k), fun g => let ⟨z, m, k⟩ := h.bij.surjOn (mem_univ g); ⟨⟨z, m⟩, k⟩⟩
  have c : Continuous e.symm := (γ.continuous.comp continuous_subtype_val).continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)
  let Φ : WeilGroup p →* Z := .mk' (fun w => Z.real (deg w * Real.log p) * e.symm (res ι w)) fun v w => by
    simpa [add_mul, Z.real_add] using Commute.mul_mul_mul_comm (Z.real_comm _ _) _ _
  have pos w : Z.pos (Φ w) = deg w * Real.log p := by simpa [Φ, Z.pos_mul, Z.pos_real] using Z.mem_ker.1 (e.symm _).2
  have gal w : γ (Φ w) = res ι w := .trans (show _ = γ (e.symm (res ι w)) by simp [Φ]) (e.apply_symm_apply _)
  have := continuous_deg (p := p)
  replace c : Continuous Φ := by simp only [Φ, MonoidHom.mk', MonoidHom.coe_mk, OneHom.coe_mk]; fun_prop
  refine ⟨Φ, .of_continuous_injective_isClosedMap c (fun v w e => Local.gal_injective (restrict_injective ι (by simpa only [gal] using! congrArg γ e)))
    (isProperMap_iff_isCompact_preimage.2 ⟨c, fun K k => ?_⟩).isClosedMap, pos, gal⟩
  have := tendsto_cofinite_cocompact_iff.1 (Int.tendsto_zmultiplesHom_cofinite p.2.log_pos.ne') _ (k.image Z.continuous_pos)
  exact (this.isCompact_biUnion fun n _ => isCompact_deg n).of_isClosed_subset (k.isClosed.preimage c) fun w m =>
    mem_biUnion (x := deg w) ⟨_, m, by simp [pos]⟩ rfl

theorem exists_prime : ∃ ι : Qbar →ₐ[ℚ] PadicAlgCl p, ∀ z ∈ D p, ∃ w, Z.pos z = deg w * Real.log p ∧ res ι w = γ z := by
  obtain ⟨-, κ, -, -, s⟩ := h.splits
  have l := p.2.log_pos
  have each (ι : Qbar →ₐ[ℚ] PadicAlgCl p) {z} (m : z ∈ D p) (pos : 0 < Z.pos z) : ∃ (g : GalQ) (w : _), Z.pos z = deg w * Real.log p ∧ res (ι.comp g) w = γ z := by
    obtain ⟨n, e⟩ := Numbers.exists_degree s m
    replace pos : 0 < n := by simpa [e, l] using pos
    lift n to ℕ using pos.le
    obtain ⟨x, _, ⟨w, d, rfl⟩, k⟩ := mem_conjugates.1 ((h.conjugates_eq ι (j := n) (by omega)).le (subset_conjugatesOfSet ⟨z, ⟨m, e⟩, rfl⟩))
    exact ⟨x⁻¹, w, d.out ▸ e, (restrict_comp ..).trans (by rwa [inv_inv])⟩
  have ne {z} (m : z ∈ D p) (pos : 0 < Z.pos z) : γ z ≠ 1 := fun one => by
    obtain ⟨g, w, d, e⟩ := each IsAlgClosed.lift m pos
    obtain rfl : w = 1 := Local.gal_injective (restrict_injective _ (e.trans (by simpa)))
    simp [d] at pos
  obtain ⟨θ, t, d⟩ := (s.periods p).ge (AddSubgroup.mem_zmultiples _)
  obtain ⟨ι, v, a, b⟩ : ∃ (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (w : _), Z.pos θ = deg w * Real.log p ∧ res ι w = γ θ :=
    let ⟨_, k⟩ := each IsAlgClosed.lift t (d ▸ l); ⟨_, k⟩
  refine ⟨ι, fun z m => ?_⟩
  wlog pos : 0 < Z.pos z generalizing z
  · obtain ⟨n, k⟩ := exists_lt_nsmul l (-Z.pos z)
    obtain ⟨w, e, f⟩ := this _ (mul_mem m (pow_mem t n)) (by simpa [Z.pos_mul, d, neg_lt_iff_pos_add'] using k)
    exact ⟨w * (v ^ n)⁻¹, by simp [Z.pos_mul, a] at e ⊢; linarith, by simp [f, b]⟩
  obtain ⟨g, w, e, f⟩ := each ι m pos
  obtain ⟨σ, rfl⟩ := mem_of_products (g := g) (b ▸ res_mem v) (f ▸ res_mem w) fun n _ => by
    obtain ⟨_, w, -, e⟩ := each ι (mul_mem (pow_mem t n) (pow_mem m n)) (by simp only [Z.pos_mul, Z.pos_pow, d]; positivity)
    simp only [← map_pow, ← map_mul]
    exact ⟨ne (pow_mem t n) (by simpa [d, l]), ne (pow_mem m n) (by simpa [pos]), _, e ▸ res_mem w⟩
  obtain ⟨w', a, b⟩ := exists_conj σ⁻¹ w
  exact ⟨w', a ▸ e, by simp [← f, res, restrict_comp, b]⟩

theorem exists_isWeil : ∃ (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (e : WeilGroup p ≃ₜ* D p), IsWeil γ ι e := by
  obtain ⟨-, κ, -, -, s⟩ := h.splits
  obtain ⟨ι, sub⟩ := h.exists_prime (p := p)
  obtain ⟨Φ, c, pos, gal⟩ := h.exists_embedding ι
  replace sub : D p ≤ Φ.range := fun z m => (sub z m).imp fun w k => h.ext (by rw [pos, k.1]) (by rw [gal, k.2])
  have top : (D p).comap Φ = ⊤ := eq_top_of_classes ((s.closed p).preimage c.continuous) fun w n l d => by
    obtain ⟨x, _, ⟨z, ⟨m, e⟩, rfl⟩, k⟩ := mem_conjugates.1 ((h.conjugates_eq ι l).ge (subset_conjugatesOfSet ⟨w, d, rfl⟩))
    obtain ⟨v, rfl⟩ := sub m
    replace e : deg v = n := Int.cast_injective <| mul_right_cancel₀ p.2.log_pos.ne' ((pos v).symm.trans e)
    rw [gal] at k
    obtain ⟨σ, rfl⟩ := mem_of_conj (fun one => by
      obtain rfl : v = 1 := Local.gal_injective (restrict_injective ι (one.trans (by simp)))
      simp at e; omega) (res_mem v) (k ▸ res_mem w)
    exact ⟨σ, v, m, e, restrict_injective ι (by simpa [res] using k)⟩
  rw [← le_antisymm (a := Φ.range) (fun _ ⟨w, e⟩ => e ▸ top.ge (Subgroup.mem_top w)) sub]
  exact ⟨ι, .mk' c.toHomeomorph fun v w => Subtype.ext (map_mul Φ v w), pos, gal⟩

end IsTower
end QuaternionForms.Weil
