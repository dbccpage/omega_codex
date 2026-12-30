import Gln.GaussianModel.SteinbergForms.Crossing.LevelPairs
import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.MeanProduct
import Gln.GaussianModel.SteinbergForms.Model.CartanDecomposition
import Gln.GaussianModel.SteinbergForms.Model.FixingAdeles
import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.Main

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations.Ideles Filter Topology MeasureTheory ComplexConjugate IsLattice Function
open scoped Pointwise

variable [Datum] {N : ℕ} {a : Place F → ℂ} {φ : (Full D)ˣ → ℂ} {h h' k : (Full D)ˣ}

theorem IsForm.unseen (f : IsForm a φ) {x : NormOneGroup D FullAdeleRing} (e : Full.toGc x = 1) (g) : φ (g * x) = φ g := by
  refine f.fixed.of_pow ⟨fun w y => ?_, fun v l y => ?_⟩ (fun v _ => ⟨1, by simp⟩) g
  · obtain ⟨r, -, k⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (ArchimedeanGroup.ofD_eq_one.1 (by rw [← proj_toG, Full.toGc_toG, e, map_one]) w)
    exact (show _ = (realSplit D ∅ w).mat x.1 from k) ▸ (Matrix.scalar_commute r (.all r) y).symm
  · have o : v ∉ lams := fun m => l <| by
      obtain ⟨i, e⟩ := mem_places_iff_exists_index.1 m
      rw [← e, ← norm_int_lt_iff, ← norm_embL]; simpa only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_natCast] using Padic.norm_p_lt_one
    obtain ⟨r, k⟩ := (G.mem_unseen.1 (G.toGc_eq_one.1 e)).2.1 v o l
    exact (Full.fin_addr_eq_iff o).1 k ▸ Algebra.commute_algebraMap_right ..

def corrAt (φ : (Full D)ˣ → ℂ) (h h' : (Full D)ˣ) (u : LeafGroup) : ℂ := corr φ h (h' * (surjInv Full.isOpenQuotientMap_toGc.surjective u).1)

theorem toGc_conj (h g) : Full.toGc (G.conj h g) = LeafGroup.conj (Full.toAddr h) (Full.toGc g) :=
  congrArg G.toGc (Subtype.ext (show Full.toAddr (h * g.1 * h⁻¹) = Full.toAddr h * Full.toAddr g.1 * (Full.toAddr h)⁻¹ by simp only [map_mul, map_inv]))

namespace IsForm
variable (f : IsForm a φ)
include f

theorem corrAt_toGc (g) : corrAt φ h h' (Full.toGc g) = corr φ h (h' * g) := integral_congr_ae <| .of_forall fun x => congrArg _ <| by
  simpa [mul_assoc] using f.unseen (x := g⁻¹ * surjInv Full.isOpenQuotientMap_toGc.surjective (Full.toGc g)) (by simp [surjInv_eq]) (x * (h' * g))

theorem exists_bound (h) : ∃ B, ∀ x : NormOneGroup D FullAdeleRing, ‖φ (x * h)‖ ≤ B := by
  obtain ⟨s, -, c, all⟩ := exists_domain (NormOneGroup.of (B := D) FullAdeleRing)
  refine (c.exists_bound_of_continuousOn (f.continuous.comp (continuous_subtype_val.mul_const h)).continuousOn).imp fun B l x => ?_
  obtain ⟨γ, m, -⟩ := all x
  simpa [mul_assoc, f.left] using l _ (subset_closure m)

theorem bounded_corrAt (h h') : Continuous (corrAt φ h h') ∧ ∃ B, ∀ u, ‖corrAt φ h h' u‖ ≤ B := by
  obtain ⟨A, p⟩ := f.exists_bound h
  obtain ⟨B, q⟩ := f.exists_bound h'
  have k (g x : NormOneGroup D FullAdeleRing) : ‖conj (φ (x * h)) * φ (x * (h' * g))‖ ≤ A * B := norm_mul_le_of_le (by simpa using p x) (by simpa [mul_assoc] using q (x * G.conj h' g))
  have := f.continuous
  simp only [← Full.isOpenQuotientMap_toGc.continuous_comp_iff, Full.isOpenQuotientMap_toGc.surjective.forall, comp_def, f.corrAt_toGc]
  exact ⟨continuous_of_dominated (fun _ => (f.integrable ..).1) (fun g => .of_forall (k g)) (integrable_const _) (.of_forall fun _ => by fun_prop),
    _, fun g => norm_integral_le_of_norm_le_const (.of_forall (k g))⟩

theorem translateMeanProduct_self_re_pos {x : NormOneGroup D FullAdeleRing} (ne : φ (x * h) ≠ 0) : 0 < (corr φ h h).re := by
  have i := (f.integrable h h).re
  refine lt_of_lt_of_eq ?_ (integral_re (f.integrable h h))
  simp only [Complex.conj_mul', RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.ofReal_re] at i ⊢
  have o : IsOpen (support fun x : NormOneGroup D FullAdeleRing => ‖φ (x * h)‖ ^ 2) := Continuous.isOpen_support (by have := f.continuous; fun_prop)
  rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) i, pos_iff_ne_zero]
  refine fun z => o.measure_ne_zero volume ⟨x, by simpa⟩ ((isFundamentalDomain (NormOneGroup.of (B := D) FullAdeleRing)).measure_zero_of_invariant _ ?_ ?_)
  · rintro ⟨_, γ, rfl⟩; ext y
    simp only [Set.mem_smul_set_iff_inv_smul_mem, Subgroup.smul_def, Subgroup.coe_inv, ← map_inv, smul_eq_mul, mem_support, Subgroup.coe_mul, Γ.val_normOneGroup_of, mul_assoc, f.left]
  · rw [prob, Measure.smul_apply, Measure.restrict_apply o.measurableSet] at z
    exact (mul_eq_zero.1 z).resolve_left fun e => IsProbabilityMeasure.ne_zero (prob (NormOneGroup.of (B := D) FullAdeleRing)) (by rw [prob, e, zero_smul])

end IsForm

variable (N φ) in
structure Smoothing where
  e : LeafGroup → ℝ
  integrable : Integrable e
  symm (u) : e u⁻¹ = e u
  keeps {h : (Full D)ˣ} (u) : h ∈ steady N → e (LeafGroup.conj (Full.toAddr h) u) = e u
  support {u} : e u ≠ 0 → ∃ g ∈ NormOneGroup.level D ∅ N, ∃ r, Full.toGc (g * NormOneGroup.real D ∅ r) = u
  level (g) {h : (Full D)ˣ} : h ∈ steady N → φ (g * h) = φ g

def Smoothing.gram (e : Smoothing N φ) (h h' : (Full D)ˣ) : ℂ := ∫ u, e.e u * corrAt φ h h' u

theorem toGc_mul_real (g r) : Full.toGc (g * NormOneGroup.real D ∅ r) = Full.toGc g * realFactor.incl (ArchimedeanGroup.ofD r) := by rw [map_mul, incl_ofD]; rfl

theorem proj_level {g} (m : g ∈ NormOneGroup.level D ∅ N) : realFactor.proj (Full.toGc g) = 1 := by rw [← Full.toGc_toG, proj_toG, G.realPart_of_level m, map_one]

theorem conj_steady (m : h ∈ steady N) : (∀ r, LeafGroup.conj (Full.toAddr h) (realFactor.incl r) = realFactor.incl r) ∧ ∀ g ∈ NormOneGroup.level D ∅ N, G.conj h g ∈ NormOneGroup.level D ∅ N := by
  obtain ⟨-, z, k, m, rfl⟩ := m
  have e (g : NormOneGroup D FullAdeleRing) : G.conj (central z * k) g = G.conj k g := by
    rw [map_mul]; exact Subtype.ext (mul_inv_eq_of_eq_mul (Units.ext (Algebra.commutes z.1 _)))
  refine ⟨ArchimedeanGroup.ofD_surjective.forall.2 fun r => ?_, fun g l => e g ▸ (mul_mem (mul_mem m l) (inv_mem m) : _ ∈ Adelic.level D ∅ N)⟩
  have one {k} (m : k ∈ Adelic.level D ∅ N) : realMat k.1 = 1 := by simpa [sub_eq_zero] using realMat_eq_zero.2 m.1.1
  rw [incl_ofD, Full.toGc_toG, ← toGc_conj, e]
  refine congrArg _ (G.ext_real (funext fun w => Subtype.ext (congrFun (f := realMat (k * _ * k⁻¹).1) (g := realMat _) ?_ w)) fun v l => ?_)
  · simp only [Units.val_mul, map_mul, one m, one (inv_mem m), one_mul, mul_one]
  · rw [G.val_conj, Units.val_mul, Units.val_mul, map_mul, map_mul, G.fin_real, mul_one, ← map_mul]; simp

theorem exists_bump {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [LocallyCompactSpace R] {V} (n : V ∈ 𝓝 (1 : R)) :
    ∃ b : R → ℝ, Continuous b ∧ HasCompactSupport b ∧ 0 ≤ b ∧ b 1 = 1 ∧ (∀ r, b r⁻¹ = b r) ∧ support b ⊆ V := by
  obtain ⟨b, one, zero, c, m⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := 1)) (isOpen_interior (s := V)).isClosed_compl
    (Set.disjoint_singleton_left.2 (not_not.2 (mem_interior_iff_mem_nhds.2 n)))
  exact ⟨fun r => b r * b r⁻¹, by fun_prop, c.mul_right, fun _ => mul_nonneg (m _).1 (m _).1, by simp [one rfl], by simp [mul_comm],
    fun r z => interior_subset (by_contra fun n => left_ne_zero_of_mul z (zero n))⟩

set_option maxHeartbeats 500000 in
theorem IsForm.exists_smoothing (f : IsForm a φ) (pos : N ≠ 0) (level : ∀ g, ∀ k ∈ Adelic.level D ∅ N, φ (g * k) = φ g) {α : realFactor.R ≃ₜ* realFactor.R}
    (keeps : MeasurePreserving (realFactor.extend α)) {T : Set (Full D)ˣ} (fin : T.Finite) :
    ∃ s : Smoothing N φ, (∃ e, Minors.IsFinite e ∧ e ∘ realFactor.extend α = s.e) ∧ ∀ h ∈ T, s.gram h h = 0 → ∀ x : NormOneGroup D FullAdeleRing, φ (x * h) = 0 := by
  let ι := realFactor.incl.toMonoidHom
  have : ι.range.Normal := ⟨by rintro _ ⟨r, rfl⟩ g; exact ⟨_, (realFactor.conj_incl g r).symm⟩⟩
  let Λ := (NormOneGroup.level D ∅ N).map Full.toGc ⊔ ι.range
  have mem {u} : u ∈ Λ ↔ ∃ g ∈ NormOneGroup.level D ∅ N, ∃ r, Full.toGc g * realFactor.incl r = u := by
    simp only [Λ, Subgroup.mem_sup_of_normal_right, Subgroup.mem_map, MonoidHom.mem_range, exists_exists_and_eq_and, exists_exists_eq_and]; rfl
  have incl (r) : realFactor.incl r ∈ Λ := Subgroup.mem_sup_right ⟨r, rfl⟩
  have nhd : (Λ : Set LeafGroup) ∈ 𝓝 1 := by
    rw [← Full.toGc.map_one, ← Full.isOpenQuotientMap_toGc.map_nhds_eq]
    exact (G.eventually_level pos).mono fun g m => by simpa [incl_ofD] using mul_mem (incl (ArchimedeanGroup.ofD (G.realPart g))) (Subgroup.mem_sup_left ⟨_, m, rfl⟩)
  have o := Λ.isOpen_of_mem_nhds nhd
  replace fin := fin.sep fun h => ∃ x : NormOneGroup D FullAdeleRing, φ (x * h) ≠ 0
  obtain ⟨b, cb, kb, b0, b1, sb, small⟩ := exists_bump (fin.eventually_all.2 fun h ⟨_, _, ne⟩ =>
    ((Complex.continuous_re.comp ((f.bounded_corrAt h h).1.comp ((map_continuous realFactor.incl).comp (map_continuous α.symm)))).tendsto' 1 _
      (by simpa using congrArg Complex.re (f.corrAt_toGc (h := h) (h' := h) 1))).eventually_const_lt (f.translateMeanProduct_self_re_pos ne))
  let ψ := (Λ : Set LeafGroup).indicator (b ∘ realFactor.proj)
  have cψ : Continuous ψ := IsClopen.continuous_indicator ⟨Λ.isClosed_of_isOpen o, o⟩ (by fun_prop)
  have supp {u} (z : ψ u ≠ 0) : ∃ g ∈ NormOneGroup.level D ∅ N, ∃ r, b r ≠ 0 ∧ Full.toGc g * realFactor.incl r = u := by
    obtain ⟨m, z⟩ := Set.indicator_apply_ne_zero.1 z
    obtain ⟨g, l, r, rfl⟩ := mem.1 m
    exact ⟨g, l, r, by simpa [proj_level l] using z, rfl⟩
  have kψ : HasCompactSupport ψ := .intro ((G.isCompact_level.image Full.isOpenQuotientMap_toGc.continuous).mul (IsCompact.image kb (map_continuous realFactor.incl)))
    fun u => Not.imp_symm fun z => let ⟨g, l, r, z, e⟩ := supp z; ⟨_, ⟨g, l, rfl⟩, _, ⟨r, subset_closure z, rfl⟩, e⟩
  have same {u v} (m : u ∈ Λ ↔ v ∈ Λ) (p : u ∈ Λ → realFactor.proj u = realFactor.proj v) : ψ u = ψ v := by by_cases l : v ∈ Λ <;> simp [ψ, l, m, p]
  have iψ := keeps.integrable_comp_of_integrable (cψ.integrable_of_hasCompactSupport kψ)
  choose cont B bound using fun h => f.bounded_corrAt h h
  have int {e : LeafGroup → ℝ} (i : Integrable e) (h) : Integrable fun u => e u * corrAt φ h h u := i.ofReal.mul_bdd (cont h).aestronglyMeasurable (.of_forall (bound h))
  have tw {u} : realFactor.extend α u ∈ Λ ↔ u ∈ Λ := Λ.mul_mem_cancel_right (incl _)
  have big (h) (m : h ∈ {h ∈ T | ∃ x : NormOneGroup D FullAdeleRing, φ (x * h) ≠ 0}) : 0 < ‖∫ u, ψ (realFactor.extend α u) * corrAt φ h h u‖ := by
    have k {u} (z : ψ (realFactor.extend α u) ≠ 0) : 0 < (corrAt φ h h u).re := by
      obtain ⟨k, z⟩ := Set.indicator_apply_ne_zero.1 z
      obtain ⟨g, l, r, rfl⟩ := mem.1 (tw.1 k)
      have := small (a := α r) (by simpa [realFactor.extend_eq_self α (proj_level l), proj_level l] using z) h m
      obtain ⟨x, e⟩ := Full.isOpenQuotientMap_toGc.surjective (realFactor.incl r)
      simpa only [comp_apply, α.symm_apply_apply, (realFactor.commute (proj_level l) r).eq] using this.trans_eq (by
        simp only [comp_apply, α.symm_apply_apply, ← e, ← map_mul, f.corrAt_toGc, corr, Subgroup.coe_mul, ← mul_assoc, level _ g.1 l] :
          _ = (corrAt φ h h (realFactor.incl r * Full.toGc g)).re)
    refine lt_of_lt_of_le ?_ ((integral_re (int iψ h)).trans_le (RCLike.re_le_norm _))
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, comp_apply]
    have one : ψ (realFactor.extend α 1) ≠ 0 := by simp [ψ, b1]
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) (kψ.comp_homeomorph (realFactor.extend α).toHomeomorph).mul_right
      (fun u => ?_) (mul_ne_zero one (k one).ne')
    by_cases z : ψ (realFactor.extend α u) = 0
    exacts [by simp [z], mul_nonneg (Set.indicator_nonneg (fun _ _ => b0 _) _) (k z).le]
  obtain ⟨ε, pε, lt⟩ := (fin.eventually_all.2 fun h m => ((continuous_mul_const (B h)).tendsto' 0 0 (zero_mul _)).eventually_lt_const (big h m)).exists_gt
  obtain ⟨M, pM, deep⟩ := G.exists_level_subset (G.continuous_toGc.tendsto' 1 1 (map_one _) nhd)
  obtain ⟨e, fe, se, near, zero, inv⟩ := Minors.exists_isFinite_symm cψ kψ (fun u => by by_cases l : u ∈ Λ <;> simp [ψ, l, sb]) pM
    (fun u g m => same (Λ.mul_mem_cancel_right (deep m)) fun _ => by simp [G.realPart_of_level m]) pε
  have both {u} (r s) : realFactor.incl r * u * realFactor.incl s ∈ Λ ↔ u ∈ Λ := (Λ.mul_mem_cancel_right (incl _)).trans (Λ.mul_mem_cancel_left (incl _))
  simp only [← realFactor_incl] at zero inv
  have out {u} (l : u ∉ Λ) : e (realFactor.extend α u) = 0 := zero _ fun _ _ => Set.indicator_of_notMem (fun m => l (tw.1 ((both ..).1 m))) _
  have normal {h u} (m : h ∈ steady N) (k : u ∈ Λ) : LeafGroup.conj (Full.toAddr h) u ∈ Λ ∧ realFactor.proj (LeafGroup.conj (Full.toAddr h) u) = realFactor.proj u := by
    obtain ⟨g, l, r, rfl⟩ := mem.1 k
    rw [map_mul, (conj_steady m).1, ← toGc_conj, map_mul, map_mul, proj_level l, proj_level ((conj_steady m).2 g l)]
    exact ⟨mem.2 ⟨_, (conj_steady m).2 g l, r, rfl⟩, rfl⟩
  have ie := keeps.integrable_comp_of_integrable fe.integrable
  refine ⟨⟨_, ie, by simp [se], fun {h} u m => ?_, fun z => ?_, ?_⟩, ⟨e, fe, rfl⟩, fun h m z x => by_contra fun ne => (lt h ⟨m, x, ne⟩).not_ge ?_⟩
  · by_cases l : u ∈ Λ
    · rw [comp_apply, realFactor.extend_apply, (normal m l).2, ← (conj_steady m).1, ← map_mul, ← realFactor.extend_apply]
      refine inv _ _ fun r s => ?_
      have l := (both (ArchimedeanGroup.toReal r) (ArchimedeanGroup.toReal s)).2 (tw.2 l)
      simpa only [map_mul, (conj_steady m).1] using same (iff_of_true (normal m l).1 l) fun _ => (normal m l).2
    · exact (out fun k => l (by simpa [← LeafGroup.conj_mul] using (normal (inv_mem m) k).1)).trans (out l).symm
  · simpa only [toGc_mul_real, ArchimedeanGroup.ofD_surjective.exists] using mem.1 (Not.imp_symm out z)
  · rintro g _ ⟨-, z, k, m, rfl⟩
    rw [← mul_assoc, level _ _ m, ← f.fixed.central z g]; exact congrArg φ (Units.ext (Algebra.commutes z.1 g.1).symm)
  · rw [← sub_zero (∫ _, _), ← z, norm_sub_rev]
    refine (congrArg norm (integral_sub (int ie h) (int iψ h))).ge.trans ((norm_integral_le_of_norm_le ((ie.sub' iψ).abs.mul_const (B h)) (.of_forall fun u => ?_)).trans ?_)
    · rw [← sub_mul, ← Complex.ofReal_sub]; exact norm_mul_le_of_le (Complex.norm_real _).le (bound h u)
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right ((keeps.integral_comp (realFactor.extend α).toHomeomorph.measurableEmbedding _).trans_le near) ((norm_nonneg _).trans (bound h 1))

end SteinbergForms.Crossing
