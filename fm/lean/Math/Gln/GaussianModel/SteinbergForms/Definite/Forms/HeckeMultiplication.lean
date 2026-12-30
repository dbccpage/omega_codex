import Gln.GaussianModel.SteinbergForms.Definite.Forms.HeckeNormality

noncomputable section
namespace SteinbergForms.Definite.Forms
open GaussianFoundations.Ideles Filter Topology MeasureTheory Crossing Minors
open scoped MatrixGroups
variable [Datum] {p : ℕ} [Fact p.Prime] {P : SplitPrime D p} {U : Wide} {e : LeafGroup → ℝ} {c : ℝ} {f : NormOneGroup D FullAdeleRing → ℂ}

def tame : Submodule ℝ (LeafGroup → ℝ) where
  carrier := {e | IsTame e ∧ Minors.IsFinite e}
  zero_mem' := ⟨⟨continuous_const, 0, integrable_zero .., by simp⟩, integrable_zero .., 0, 0, zero_mem _, fun _ => ⟨continuous_const, .zero⟩, by simp,
    by simp +contextual [Metric.tendstoUniformly_iff, kernel]⟩
  add_mem' := fun ⟨⟨c, _, i, l⟩, f⟩ ⟨⟨c', _, i', l'⟩, f'⟩ => ⟨⟨c.add c', _, i.add i', (l.and l').mono fun _ h u => (abs_add_le ..).trans (add_le_add (h.1 u) (h.2 u))⟩, f.add f'⟩
  smul_mem' := fun a _ ⟨⟨c, _, i, l⟩, f⟩ => ⟨⟨c.const_smul a, _, i.const_mul |a|, l.mono fun _ h u =>
    (abs_mul a _).trans_le (mul_le_mul_of_nonneg_left (h u) (abs_nonneg a))⟩, f.smul a⟩

theorem mul_mem_tame (m : e ∈ tame) (g) : (e <| · * g) ∈ tame := by
  obtain ⟨⟨c, _, i, l⟩, int, f, K, m, b, near, lim⟩ := m
  refine ⟨⟨c.comp (continuous_mul_const g), _, i.comp_mul_right g, l.mono fun _ h u => by simpa only [mul_assoc] using h _⟩, int.comp_mul_right g,
    fun i u => f i (u * g), fun x => K (x.1 * g, x.2), ?_, fun i => ⟨(b i).1.comp (continuous_mul_const g), (b i).2.comp_homeomorph (.mulRight g)⟩,
    near.congr fun i => (integral_mul_right_eq_self _ g).symm, by simpa only [kernel, Function.comp_def, mul_assoc] using lim.comp fun x : LeafGroup × LeafGroup => (x.1 * g, x.2)⟩
  exact (Submodule.span_le (p := finiteRank.comap (LinearMap.funLeft ℝ ℝ fun x : LeafGroup × LeafGroup => (x.1 * g, x.2)))).2
    (Set.range_subset_iff.2 fun w => Submodule.subset_span ⟨(w.1.compContinuous (.mulRight g), w.2), rfl⟩) m

variable (P c e) in
def times (u : LeafGroup) : ℝ := ∑ i, e ((Full.toGc (P.full.sl (square P i)))⁻¹ * u) - c * e u

variable (P c) in
def heckeOperatorOnForms : Module.End ℂ (NormOneGroup D FullAdeleRing → ℂ) := ∑ i, LinearMap.funLeft ℂ ℂ (· * P.full.sl (square P i)) - (c : ℂ) • 1

theorem heckeSquareSub_apply (x) : heckeOperatorOnForms P c f x = ∑ i, f (x * P.full.sl (square P i)) - c * f x := by simp [heckeOperatorOnForms]

theorem conv_times (i : Integrable e) (q : IsPeriodic f) : conv (times P e c) f = heckeOperatorOnForms P c (conv e f) := funext fun x => by
  have int (s) : Integrable fun g => e ((Full.toGc s)⁻¹ * Full.toGc g) * f (x * g) := by simpa [mul_assoc] using (q.integrable i (x * s)).comp_mul_left s⁻¹
  simp only [heckeSquareSub_apply, conv, times]; push_cast
  simp only [sub_mul, Finset.sum_mul, mul_assoc]
  rw [integral_sub (integrable_finsetSum _ fun _ _ => int _) ((q.integrable i x).const_mul _), integral_finsetSum _ fun _ _ => int _, integral_const_mul]
  refine congrArg (· - _) (Finset.sum_congr rfl fun j _ => (integral_mul_left_eq_self _ (P.full.sl (square P j))).symm.trans (by simp only [map_mul, inv_mul_cancel_left]))

theorem image_times (i : Integrable e) : image (times P e c) ≤ (image e).map (heckeOperatorOnForms P c) :=
  Submodule.span_le.2 fun _ ⟨_, a, b, eq⟩ => ⟨_, (mem_image i).2 ⟨_, ⟨a, b⟩, rfl⟩, (conv_times i ⟨a, b⟩).symm.trans eq⟩

theorem support_times {q} [Fact q.Prime] {Q : SplitPrime D q} (ne : Q.place ≠ P.place) {g} (z : times P e c (Full.toGc g) ≠ 0) :
    ∃ g', e (Full.toGc g') ≠ 0 ∧ Q.full.glAt g' = Q.full.glAt g := by
  contrapose! z
  rw [times, of_not_not (z g · rfl), mul_zero, sub_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← map_inv, ← map_mul]
  exact of_not_not fun h => z _ h (by simp [((Q.isAt_split _).apart (P.isAt_split _) ne).glAt_gl])

theorem eventually_wide (U : Wide) : ∀ᶠ v in cofinite, ∀ (p) [Fact p.Prime] (P : SplitPrime D p), P.place = v → P.full.Integral →
    ∀ h ∈ U.group, ∃ z, P.full.glAt (h * central z) ∈ integralGL ℚ_[p] := by
  have := U.finite one_ne_zero
  filter_upwards [eventually_all.2 fun q : U.group ⧸ (steady 1).subgroupOf U.group => eventually_integral q.out.1] with v all p _ P eq int h mem
  obtain ⟨⟨s, _, z, k, m, e : _ = s.1⟩, o⟩ := QuotientGroup.mk_out_eq_mul ((steady 1).subgroupOf U.group) ⟨h, mem⟩
  have := all (QuotientGroup.mk ⟨h, mem⟩) p P eq int
  rw [o, Subgroup.coe_mul, ← e, ← mul_assoc, map_mul] at this
  exact ⟨z, ((integralGL ℚ_[p]).mul_mem_cancel_right (x := P.full.glAt k) ⟨int.norm_le_one m, int.norm_le_one (inv_mem m)⟩).1 this⟩

theorem rest_eq (g) : rest P g = (P.full.sl (P.full.slAt g))⁻¹ * g := Subtype.ext <| by
  simpa [rest, toGL_slAt] using (P.full.commute_gl (h := g.1) (.refl _)).inv_right.eq

theorem times_eq (s : Supported P e) (l : ∀ u, ∀ k : SL(n, ℚ_[p]), k.toGL ∈ integralGL ℚ_[p] → e (u * Full.toGc (P.full.sl k)) = e u) (g) :
    times P e c (Full.toGc g) = e (Full.toGc (rest P g)) * (cosetMultiplicity (fun i => (square P i).toGL) (P.full.glAt g) - c * unit (P.full.glAt g)) := by
  have eq (a) : e (Full.toGc ((P.full.sl a)⁻¹ * g)) = e (Full.toGc (rest P g)) * unit ((P.full.glAt g)⁻¹ * a.toGL) := by
    by_cases m : (P.full.glAt g)⁻¹ * a.toGL ∈ integralGL ℚ_[p]
    · rw [unit, Set.indicator_of_mem m, Pi.one_apply, mul_one, show rest P g = rest P ((P.full.sl a)⁻¹ * g) by simp [rest_eq, mul_assoc], rest, map_mul _ (_ * _),
        ← map_inv _ (P.full.slAt _), l]
      simpa [toGL_slAt] using m
    · rw [unit, Set.indicator_of_notMem m, of_not_not (mt (s _) fun h => m (by simpa using inv_mem h))]; simp
  have := eq 1
  simp only [map_one, inv_one, one_mul, mul_one, unit_inv] at this
  simp only [map_mul, map_inv] at eq
  simp [times, eq, this, cosetMultiplicity, mul_sub, Finset.mul_sum, mul_left_comm]

theorem eventually_isTest (t : IsTest U e) : ∀ᶠ v in cofinite, ∀ (p) [Fact p.Prime] (P : SplitPrime D p), P.place = v → P.full.Integral → ∀ c, IsTest U (times P e c) := by
  obtain ⟨N, pos, level⟩ := t.level
  filter_upwards [t.support, eventually_level pos, eventually_wide U, eventually_cofinite_ne U.P.place]
  rintro _ s l wide ne p _ P rfl int c
  have eq := times_eq (c := c) (s p P rfl int) fun u k m => level u _ (l p P rfl int _ m)
  have onto := Full.isOpenQuotientMap_toGc.surjective
  have symm : ∀ u, times P e c u⁻¹ = times P e c u := onto.forall.2 fun g => Complex.ofReal_injective <| by
    rw [← map_inv, eq, eq, show rest P g⁻¹ = (rest P g)⁻¹ by rw [rest_eq, rest]; simp]
    simp only [Subgroup.coe_inv, map_inv, t.symm, unit_inv, cosetMultiplicity_square_inv]
  have right {g} (h : ∀ u, e (u * g) = e u) (u) : times P e c (u * g) = times P e c u := by simp only [times, ← mul_assoc, h]
  have mem : times P e c ∈ tame := by
    have m : e ∈ tame := ⟨t.1, t.isFinite⟩
    convert sub_mem (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem_tame m (Full.toGc (P.full.sl (square P i)))) (tame.smul_mem c m)
    ext u; rw [← symm]; simp [times, ← mul_inv_rev, t.symm]
  have := t.finite
  refine ⟨mem.1, mem.2, Submodule.finiteDimensional_of_le (image_times t.isFinite.integrable), symm, fun {h} => onto.forall.2 fun g m => Complex.ofReal_injective ?_,
    fun {α} u k => ?_, fun u m => right (t.central · m) u, ⟨N, pos, fun u g m => right (level · g m) u⟩, ?_,
    fun z => let ⟨_, z, e⟩ := support_times ne.symm z; e ▸ t.iwahori_support z, fun u m => right (t.iwahori_level · m) u⟩
  · obtain ⟨z, i⟩ := wide p P rfl int h m
    have a : rest P (G.conj h g) = G.conj h (rest P g) := by
      rw [rest, rest, map_mul (G.conj h), map_inv (G.conj h)]; congr 2
      exact Subtype.ext (by simp only [Split.val_sl, toGL_slAt, G.val_conj, Split.conj_gl, map_mul P.full.glAt, map_inv P.full.glAt])
    have b : (G.conj h g).1 = h * central z * g.1 * (h * central z)⁻¹ := by rw [(commute_central z g.1).right_comm]; simp [mul_assoc]
    rw [← toGc_conj, eq, eq, a, toGc_conj, t.keeps _ m, b, map_mul, map_mul, map_inv, (isEven_square P).cosetMultiplicity_mul i (inv_mem i), unit_mul _ (inv_mem i), mul_unit _ i]
  · rw [times, t.twist _ k]
    refine congrArg (· - _) (Finset.sum_congr rfl fun i _ => .trans ?_ (t.twist _ k))
    rw [map_mul, map_inv, realFactor.extend_eq_self α (c := Full.toGc _)]
    rw [← Full.toGc_toG, proj_toG, show G.realPart (P.full.sl (square P i)) = 1 from funext fun w => ((P.isAt_split _).apart_real w).symm.slAt_sl _, map_one]
  · filter_upwards [t.support, eventually_cofinite_ne P.place]
    rintro _ s ne q _ Q rfl int g z
    obtain ⟨g, z, e⟩ := support_times ne z
    exact e ▸ s q Q rfl int g z

end SteinbergForms.Definite.Forms
