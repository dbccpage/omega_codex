import Gln.GaussianModel.SteinbergForms.Definite.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.BumpFunctions.Centre
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HeckeNeighbours

noncomputable section
namespace SteinbergForms.Definite
open NumberField GaussianFoundations.Ideles Filter Topology MeasureTheory Crossing
open scoped NNReal
variable [Datum] {p N : ℕ} [Fact p.Prime] {P : SplitPrime D p} {U : Wide} {e : LeafGroup → ℝ} {a : Place F → ℂ} {φ : (Full D)ˣ → ℂ} {h : (Full D)ˣ}

theorem exists_map_toGc : ∃ c : ℝ≥0, 0 < c ∧ volume.map Full.toGc = c • (volume : Measure LeafGroup) :=
  have := Measure.isHaarMeasure_map volume Full.toGc Full.isOpenQuotientMap_toGc.continuous Full.isOpenQuotientMap_toGc.surjective
    (isProperMap_iff_tendsto_cocompact.1 Canonical.Share.isProperMap_toGc).2
  ⟨_, Measure.haarScalarFactor_pos_of_isHaarMeasure .., Measure.isMulLeftInvariant_eq_smul ..⟩

namespace Forms

theorem integrable_toGc (i : Integrable e) : Integrable fun g => e (Full.toGc g) :=
  let ⟨_, _, h⟩ := exists_map_toGc
  Integrable.comp_measurable (g := e) (h ▸ i.smul_measure_nnreal) Full.isOpenQuotientMap_toGc.continuous.measurable

structure IsAuto (φ : (Full D)ˣ → ℂ) : Prop where
  continuous : Continuous φ
  left (δ g) : φ (Alg.unitOf FullAdeleRing δ * g) = φ g
  central (z g) : φ (central z * g) = φ g

theorem isAuto (f : IsForm a φ) : IsAuto φ := ⟨f.continuous, f.left, f.fixed.central⟩

theorem IsAuto.bounded (f : IsAuto φ) : ∃ B, ∀ g, ‖φ g‖ ≤ B := by
  obtain ⟨C, c, all⟩ := Full.cocompact_central (B := D)
  refine (c.exists_bound_of_continuousOn f.continuous.continuousOn).imp fun B l g => ?_
  obtain ⟨z, δ, m⟩ := all g
  simpa only [f.left, ← (commute_central z g).eq, f.central] using l _ m

theorem IsAuto.integrable (f : IsAuto φ) (i : Integrable e) (x) : Integrable fun g : NormOneGroup D FullAdeleRing => e (Full.toGc g) * φ (x * g) :=
  let ⟨_, l⟩ := f.bounded
  (integrable_toGc i).ofReal.mul_bdd (f.continuous.comp (continuous_subtype_val.const_mul x)).aestronglyMeasurable (.of_forall fun _ => l _)

theorem IsAuto.act (f : IsAuto φ) (i : Integrable e) : IsAuto (act e φ) := by
  obtain ⟨B, l⟩ := f.bounded
  exact ⟨continuous_of_dominated (fun x => (f.integrable i x).1) (fun _ => .of_forall fun _ => norm_mul_le_of_le (Complex.norm_real _).le (l _))
    ((integrable_toGc i).norm.mul_const B) (.of_forall fun _ => continuous_const.mul (f.continuous.comp (continuous_mul_const _))),
    by simp only [Definite.act, mul_assoc, f.left, implies_true], by simp only [Definite.act, mul_assoc, f.central, implies_true]⟩

theorem exists_level (U : Wide) {M} (pos : M ≠ 0) : ∃ N ≠ 0, Adelic.level D ∅ N ≤ Adelic.level D ∅ M ∧ Adelic.level D ∅ N ≤ U.group := by
  obtain ⟨A, a, le⟩ := U.level
  obtain ⟨B, b, sub⟩ := exists_level_subset units_mem_nhds
  exact ⟨M * (A * B), by positivity, level_le (.intro _ rfl), fun k m => le ⟨sub (level_le ⟨M * A, by ring⟩ m), 1, k, level_le ⟨M * B, by ring⟩ m, by simp⟩⟩

theorem toGL_slAt (g : NormOneGroup D FullAdeleRing) : (P.full.slAt g).toGL = P.full.glAt g := Units.ext rfl

variable (P) in
def rest (g : NormOneGroup D FullAdeleRing) : NormOneGroup D FullAdeleRing := g * (P.full.sl (P.full.slAt g))⁻¹

@[simp] theorem glAt_rest (g) : P.full.glAt (rest P g) = 1 := by simp [rest, toGL_slAt]
theorem commute_rest (g k) : Commute (rest P g).1 (P.full.gl k) := P.full.commute_gl (by simp)

variable (P) in
def Unramified (φ : (Full D)ˣ → ℂ) : Prop := ∀ g {k}, k ∈ integralGL ℚ_[p] → φ (g * P.full.gl k) = φ g

variable (P) in
def Supported (e : LeafGroup → ℝ) : Prop := ∀ g : NormOneGroup D FullAdeleRing, e (Full.toGc g) ≠ 0 → P.full.glAt g ∈ integralGL ℚ_[p]

theorem Supported.mul_rest (s : Supported P e) (u : Unramified P φ) (x g) : e (Full.toGc g) * φ (x * rest P g) = e (Full.toGc g) * φ (x * g) := by
  by_cases z : e (Full.toGc g) = 0
  · simp [z]
  rw [← u _ (s g z)]; simp [rest, toGL_slAt, mul_assoc]

theorem Supported.swap (s : Supported P e) (u : Unramified P φ) (x k g) :
    e (Full.toGc g) * φ (x * P.full.gl k * g) = e (Full.toGc g) * φ (x * rest P g * P.full.gl k) := by rw [← s.mul_rest u, (commute_rest g k).right_comm]

theorem Supported.sum_act (s : Supported P e) (i : Integrable e) (f : IsAuto φ) (u : Unramified P φ) {ψ} (v : Unramified P ψ) {ι : Type} [Fintype ι] {t : ι → GL (Fin n) ℚ_[p]}
    (sum : ∀ g, ∑ j, φ (g * P.full.gl (t j)) = ψ g) (x) : ∑ j, act e φ (x * P.full.gl (t j)) = act e ψ x := by
  refine (integral_finsetSum _ fun _ _ => f.integrable i _).symm.trans (integral_congr_ae (.of_forall fun g => ?_))
  simp only [s.swap u, ← Finset.mul_sum, sum, s.mul_rest v]

theorem scalar_unitAt {v : Place F} (l : (ℓ : 𝓞 F) ∈ v.asIdeal) (k) : Full.Scalar (Addr.unitAt v (Finset.notMem_empty _) k) := by
  refine ⟨fun w x => ?_, fun w o x => ?_⟩
  · rw [Addr.val_unitAt, map_add, show (realSplit D ∅ w).mat (Addr.single v _ (k.1 - 1)) = 0 from
      congrFun (realMat_eq_zero.2 (Addr.single_mem_finite (Finset.notMem_empty v) (k.1 - 1))) w]; simp
  · rw [Addr.fin_unitAt_ne _ _ (by rintro rfl; exact o l)]; exact .one_right x

end Forms
open Forms

namespace IsTest
variable (t : IsTest U e)
include t

theorem act_mul (m : h ∈ U.group) (φ x) : act e φ (x * h) = act e (φ <| · * h) x := by
  rw [act, act, ← (G.measurePreserving_conj h⁻¹).integral_comp
    (equivOfBijective (G.conj h⁻¹).toMonoidHom (G.continuous_conj continuous_const continuous_id) (G.conj h⁻¹).bijective).toHomeomorph.measurableEmbedding]
  simp only [toGc_conj, t.keeps _ (inv_mem m), G.val_conj, inv_inv, mul_assoc, mul_inv_cancel_left]

theorem integral_mul_left {g : NormOneGroup D FullAdeleRing} (k : ∀ u, e (u * Full.toGc g) = e u) (f : NormOneGroup D FullAdeleRing → ℂ) : ∫ y, e (Full.toGc y) * f (g * y) = ∫ y, e (Full.toGc y) * f y := by
  have this (u) : e (Full.toGc g * u) = e u := by rw [← t.symm, ← k, mul_inv_rev, inv_mul_cancel_right, t.symm]
  simpa only [map_mul, this] using integral_mul_left_eq_self (μ := volume) (fun y => e (Full.toGc y) * f y) g

theorem fixed_act (f : IsAuto φ) : Fixed (act e φ) := ⟨(f.act t.isFinite.integrable).central, fun {v} x k l one => by
  simpa only [act, mul_assoc, Subgroup.coe_mul] using
    t.integral_mul_left (g := ⟨_, Addr.unitAt_mem (Finset.notMem_empty v) one⟩) (fun u => t.central u (scalar_unitAt l k)) fun y => φ (x * y)⟩

omit t in
theorem isForm (hasse : HassePrinciple) (t : IsTest U e) (f : IsForm a φ) : IsForm a (act e φ) := by
  have i := t.isFinite.integrable
  obtain ⟨M, pos, l⟩ := f.level
  obtain ⟨N, pos, le, sub⟩ := exists_level U pos
  refine ⟨((isAuto f).act i).continuous, ((isAuto f).act i).left, t.fixed_act (isAuto f), fun a b => (hasse.two a b).elim,
    ⟨N, pos, fun g k m => by simp only [t.act_mul (sub m), l _ k (le m)]⟩, ?_⟩
  filter_upwards [f.trace, t.support] with v tr s p _ P eq int
  obtain ⟨u, ι, _, k, card, sum⟩ := tr p P eq int
  replace s : Supported P e := s p P eq int
  refine ⟨fun g k m => ?_, ι, _, k, card, fun g => (s.sum_act i (isAuto f) u (fun g _ m => by rw [u g m]) sum g).trans ?_⟩
  · simpa using s.sum_act i (isAuto f) u u (t := fun _ : Unit => k) (by simp [u _ m]) g
  · simp only [act, ← integral_const_mul, mul_left_comm]

end IsTest
end SteinbergForms.Definite
