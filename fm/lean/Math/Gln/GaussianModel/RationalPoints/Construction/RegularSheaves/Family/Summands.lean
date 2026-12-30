import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.RanksAndDegrees

noncomputable section
namespace GaussianFoundations.Points.Construction.RegularFamily
open Finset Filter Lin.Sub Fam MeasureTheory
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι J σ : Type} [Finite ι] [Finite J] [Fintype σ] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {V : Vars c} (R : RegularFamily k ι J σ V)
  (s : Finset σ) (a : σ) (x : Axis c → c.spectrum.N) (t : J → ℤ)

open Classical in
def bundles (a : σ) : (Fam (J → M k) L).Sub ι := if a ∈ s then R.E a else R.E' a

theorem isStep_bundles : IsStep (R.bundles s a) := by unfold bundles; split; exacts [(R.line a).right, (R.line a).left]

theorem bundles_mono {s s' : Finset σ} (l : s ⊆ s') (a) : R.bundles s a ≤ R.bundles s' a := by
  have := (R.line a).le; have := @l a; unfold bundles; split_ifs <;> simp_all

def step : (Fam (J → M k) L).Sub ι := R.mix R.E (R.bundles s)

theorem step_mono : Monotone R.step := fun _ _ l => R.mix_mono (R.bundles_mono l)
theorem bare_E : Bare k J c (R.E a) := (R.line a).right.bare
theorem bare_bundles : Bare k J c (R.bundles s a) := (R.isStep_bundles s a).bare

theorem bounded_step : (toDeg k ι L t).Bounded (R.step s) := R.direct_block.bounded t (·.rec (fun a => (R.line a).right) (R.isStep_bundles s)) _

theorem fin_step : Fam.Fin t (R.step s) := (R.bounded_step s t).elim fun _ h => h.mem

@[simp] theorem step_empty : R.step ∅ = R.lo := by rw [lo_eq, step]; congr 1
@[simp] theorem step_univ : R.step univ = R.hi := by rw [hi_eq, step]; congr 1; ext1; simp [bundles]

theorem famFin_step : V.FamFin x (R.step s) := R.famFin_mix R.bare_E (R.bare_bundles s) x

theorem step_eq : R.step s = s.sup R.part ⊔ R.lo := eq_of_forall_ge_iff fun T => by
  have l a := inf_le_inf_left (fixed k ι J (R.block (.inr a))) (R.line a).le
  simp only [lo_eq, step, mix, total, sup_le_iff, Finset.sup_le_iff, part, ← sup_block, fixed_sup_inf (Bare.on (R.bare_E _)), mem_univ, forall_const, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, bundles, ← forall_and]
  refine forall_congr' fun a => ?_
  by_cases h : a ∈ s <;> simp only [h, ↓reduceIte, false_imp_iff, true_and, forall_const]
  exact iff_self_and.2 (.imp_right (l a).trans)

omit [c.Equipped k] [c.spectrum.Growth] in
theorem sum_bundles (f : σ → ℝ) : ∑ a, R.weight a * (rk (R.bundles s a) - rk (R.bundles ∅ a)) * f a = ∑ a ∈ s, R.weight a * f a := by
  classical
  rw [← Fintype.sum_ite_mem s]; exact sum_congr rfl fun a _ => by by_cases h : a ∈ s <;> simp [bundles, h, (R.line a).rk_eq]

theorem rk_step : rk (R.step s) - rk R.lo = ∑ a ∈ s, R.weight a := by
  rw [← step_empty]; exact (R.rk_mix R.bare_E (R.bare_bundles s) (R.bare_bundles ∅)).trans (by simpa using R.sum_bundles s 1)

theorem famDeg_step : V.famDeg x (R.step s) - V.famDeg x R.lo = ∑ a ∈ s, R.weight a * R.chern a x := by
  rw [← step_empty]; exact (R.famDeg_mix R.bare_E (R.bare_bundles s) (R.bare_bundles ∅) (R.bundles_mono (empty_subset s)) x).trans (R.sum_bundles s _)

theorem deg_step : Fam.deg t (R.step s) - Fam.deg t R.lo = ∑ a ∈ s, R.weight a * (R.form a).1 t := by
  classical
  rw [← step_empty, ← Fintype.sum_ite_mem s]
  refine (R.deg_mix R.bare_E (R.bare_bundles s) (R.bare_bundles ∅) (fun a => (R.line a).right.plain.2 t) (fun a => (R.isStep_bundles _ a).plain.2 t)
    fun a => (R.isStep_bundles _ a).plain.2 t).trans (sum_congr rfl fun a _ => ?_)
  by_cases h : a ∈ s <;> simp [bundles, h, (R.line a).deg_eq]

theorem famDeg_hi : V.famDeg x R.hi - V.famDeg x R.lo = ∑ a, R.weight a * R.chern a x := by rw [← step_univ, famDeg_step]
theorem deg_hi : Fam.deg t R.hi - Fam.deg t R.lo = ∑ a, R.weight a * (R.form a).1 t := by rw [← step_univ, deg_step]

theorem regular : ∀ᶠ p in general _, V.Regular (R.lo.fibre p) (R.hi.fibre p) ∧
    ∀ x v, V.euler (R.hi.fibre p) x v - V.euler (R.lo.fibre p) x v = ∑ a, R.weight a * R.chi a x v := by
  rw [← step_empty, ← step_univ]
  filter_upwards [R.fibre_mix R.bare_E (R.bare_bundles univ) (R.bare_bundles ∅) (R.bundles_mono (empty_subset _))] with p h
  exact ⟨h.1, fun x v => ((h.2 x).2 v).trans (R.sum_bundles _ _)⟩

variable {s a} (m : a ∉ s) {T : (Fam (J → M k) L).Sub ι}

theorem same (D : Peel.Deg ((Fam (J → M k) L).Sub ι)) (f : D.C (fixed k ι J (R.block (.inr a)) ⊓ R.E a))
    (e : D.d (R.step (.cons a s m)) - D.d (R.step s) = D.d (fixed k ι J (R.block (.inr a)) ⊓ R.E a) - D.d (fixed k ι J (R.block (.inr a)) ⊓ R.E' a)) :
    D.Same (fixed k ι J (R.block (.inr a)) ⊓ R.E' a) (fixed k ι J (R.block (.inr a)) ⊓ R.E a) (R.step s) (R.step (.cons a s m)) := by
  have l i : _ ≤ R.step s := le_sup (f := fun i => fixed k ι J (R.block i) ⊓ Sum.elim R.E (R.bundles s) i) (mem_univ i)
  refine ⟨f, inf_le_inf_left _ (R.line a).le, by simpa [bundles, m] using l (.inr a), ?_, ?_, e⟩
  · rw [R.step_eq (.cons ..), sup_cons, sup_assoc, ← step_eq, part, ← sup_block, fixed_sup_inf (Bare.on (R.bare_E _)), sup_right_comm]
    exact congrArg (· ⊔ _) (right_eq_sup.2 (l (.inl a)))
  · rw [rk_fixed_inf (Bare.on (R.bare_E a)), rk_fixed_inf (Plain.on (R.line a).left.plain), (R.line a).rk_eq]
    rw [rk_block]; linarith [R.rk_step s, (R.rk_step _).trans (sum_cons m)]

theorem deg_le (f : Fam.Fin t T) (l : R.step s ≤ T) (u : T ≤ R.step (.cons a s m)) :
    Fam.deg t T - Fam.deg t (R.step s) ≤ (R.form a).1 t * (rk T - rk (R.step s)) := by
  refine (R.same m (toDeg k ι L t) (Class.inf _ fin_fixed ((R.line a).right.plain.2 t)) ?_).slopesLe ((R.line a).fixed_le _ t) T f l u
  simp only [toDeg_d]
  rw [deg_fixed_inf (Bare.on (R.bare_E a)), deg_fixed_inf (Plain.on (R.line a).left.plain), (R.line a).deg_eq, rk_block]
  linarith [R.deg_step s t, (R.deg_step _ t).trans (sum_cons m)]

omit [c.Equipped k] in
theorem _root_.GaussianFoundations.Points.Construction.Vars.coef_inf {G : L.Sub Unit} {C C' : L.Sub ι} (g : V.Fin x G) (l : G ≤ V.amb) (o : On V.sites G) (h' : V.Coef C')
    (h : V.Coef C) (le : C' ≤ C) : V.IsFiniteDegreeSubquotient x (C' ⊓ G.pow ι) (C ⊓ G.pow ι) ∧ V.deg x (C ⊓ G.pow ι) - V.deg x (C' ⊓ G.pow ι) = (rk C - rk C') * V.deg x G ∧
      ∀ u, V.h0 x (C' ⊓ G.pow ι) (C ⊓ G.pow ι) u = (rk C - rk C') * V.h0 x ⊥ G u := by
  have m := V.moving_of_subsheaf g.1
  have f {C : L.Sub ι} (h : V.Coef C) : V.Fin x (C ⊓ G.pow ι) := Class.inf _ (V.fin_of_coef h) (Class.pow _ g)
  have e {C : L.Sub ι} (h : V.Coef C) : V.ev (V.lift x) (C ⊓ G.pow ι) = C ⊓ (V.ev (V.lift x) G).pow ι := by
    rw [(V.ev _).map_inf (V.moving_of_rational (V.rat_of_coef h)) (Class.pow _ m), (V.ev _).map_pow m, V.ev_rat (V.rat_of_coef h)]
  have r {C : L.Sub ι} (h : V.Coef C) := rk_inf_pow (Indep.symm (On.indep_compl o h.2))
  have k := Adds.alike_right (adds_pow_sub (Q := V.ev (V.lift x) G) ⟨c.finiteHeight_of_const h'.1, c.finiteHeight_of_const h.1, le⟩ g.2.2
    (Indep.symm (On.indep_compl ((V.lifts x).fits.on_ev m subset_rfl o) (Class.prod _ h'.2 h.2)))) (c.C.neutral h'.1) (c.C.neutral h.1)
  refine ⟨⟨f h', f h, inf_le_inf_right _ le, inf_le_of_right_le (pow_mono l)⟩, ?_, fun u => by simp [Vars.h0, e h, e h', k.h0_eq]⟩
  have := k.ht_eq
  simp only [Vars.deg, e h, e h', r h, r h', ht_bot] at this ⊢; linarith

theorem famDeg_le (f : V.FamFin x T) (l : R.step s ≤ T) (u : T ≤ R.step (.cons a s m)) (w : ℝ) :
    V.famDeg x T - V.famDeg x (R.step s) + w * (rk T - rk (R.step s)) ≤ rk (R.consts (.inr a)) * V.h0 x ⊥ (R.bonds a) w := by
  set A := fixed k ι J (R.block (.inr a)) ⊓ R.E' a
  set B := fixed k ι J (R.block (.inr a)) ⊓ R.E a
  have g := (R.isGas a).exact
  have fib {E : (Fam (J → M k) L).Sub ι} (b : Bare k J c E) : ∀ᶠ p in general _, let C := (R.consts (.inr a)).pow ι ⊓ E.fibre p
      V.Coef C ∧ rk C = rk (R.consts (.inr a)) * rk E ∧ (fixed k ι J (R.block (.inr a)) ⊓ E).fibre p = C ⊓ (R.bonds a).pow ι := by
    filter_upwards [b, fibre_rk E, fibre_inf (fixed k ι J (R.block (.inr a))) E, fibre_const _ ((R.block (.inr a)).pow ι)] with p b r i e
    exact ⟨Class.inf _ (Class.pow _ (R.coef_consts _)) ⟨b.1, On.mono b.2 (Set.empty_subset _)⟩,
      by rw [inf_comm, rk_inf_pow (On.indep_compl b.2 (by simpa using on_univ _)), r, mul_comm], by rw [i, fixed, e, block, pow_inf, inf_assoc, inf_comm]; rfl⟩
  have key : ∀ᶠ p in general _, V.IsFiniteDegreeSubquotient x (A.fibre p) (B.fibre p) ∧ V.deg x (B.fibre p) - V.deg x (A.fibre p) = R.weight a * R.chern a x ∧
      V.h0 x (A.fibre p) (B.fibre p) w = rk (R.consts (.inr a)) * V.h0 x ⊥ (R.bonds a) w := by
    filter_upwards [fib (R.bare_E a), fib (R.line a).left.bare, le_iff.1 (R.line a).le] with p ⟨h, r, e⟩ ⟨h', r', e'⟩ l
    obtain ⟨q, d, z⟩ := V.coef_inf x (g.fin x) (by simpa using g.le) (R.isGas a).on h' h (inf_le_inf_left _ l)
    rw [e, e', d, z, r, r', (R.line a).rk_eq, deg_bonds, weight_eq]
    exact ⟨q, by ring, by ring⟩
  have fa : V.FamFin x A := key.mono fun _ h => ⟨h.1.left, h.1.le.trans h.1.le_ambient_pow⟩
  have fb : V.FamFin x B := key.mono fun _ h => ⟨h.1.right, h.1.le_ambient_pow⟩
  have ft : V.FamFin x (T ⊓ B) := (V.degreeAlongProbe (J → M k) ι x).inf f fb
  have S := R.same m (V.degreeAlongProbe (J → M k) ι x) fb <| eventually_const (f := general (J → M k)).1 <| by
    filter_upwards [key, Vars.deg_general fa.fin, Vars.deg_general fb.fin] with p h i j
    simp only [Vars.degreeAlongProbe_d]; linarith [h.2.1, R.famDeg_step s x, (R.famDeg_step _ x).trans (sum_cons m)]
  obtain ⟨d, r⟩ := S.meet f l u
  refine eventually_const (f := general (J → M k)).1 ?_
  filter_upwards [key, ft, Vars.deg_general fa.fin, Vars.deg_general ft.fin, fibre_rk A, fibre_rk (T ⊓ B), le_iff.1 (le_inf (S.le'.trans l) S.le),
    le_iff.1 (inf_le_right : T ⊓ B ≤ B)] with p h f i j ra rt l u
  have := Vars.le_h0 h.1 f.1 l u w
  rw [i, j, ra, rt, h.2.2] at this
  simp only [Vars.degreeAlongProbe_d] at d; rw [r]; linarith

theorem exists_law (a x) {U : Submodule ℝ c.spectrum.N} [FiniteDimensional ℝ U] (u : ∀ F, x F ∈ U) : ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ),
    MemLp (fun t => t) 2 μ ∧ μ.real .univ = R.weight a ∧ ∫ t, t ∂μ = R.weight a * R.chern a x ∧
    (∀ w, ∫ t, max (t + w) 0 ∂μ = rk (R.consts (.inr a)) * V.h0 x ⊥ (R.bonds a) w) ∧
    ∫ t, (t - R.chern a x) ^ 2 ∂μ ≤ R.weight a * (2 * WeightedConfiguration.spread U ^ 2 * ∑ F ∈ V.axes, (R.matching a).size x F ^ 2) := by
  obtain ⟨b, ⟨K, ge⟩, -⟩ := (R.isGas a).exact.tame x
  have q := isSubbundlePair_bot b
  have : IsFiniteMeasure (V.slopes x ⊥ (R.bonds a)) := by unfold Vars.slopes; infer_instance
  let μ := (rk (R.consts (.inr a))).toNNReal • V.slopes x ⊥ (R.bonds a)
  have e (f : ℝ → ℝ) : ∫ t, f t ∂μ = rk (R.consts (.inr a)) * ∫ t, f t ∂V.slopes x ⊥ (R.bonds a) := by simp [μ, NNReal.smul_def]
  have m (f : ℝ → ℝ) : ∫ t, f t ∂V.slopes x ⊥ (R.bonds a) = _ := (measurableEmbedding_addRight _).integral_map f
  have z : V.ev (V.lift x) (⊥ : L.Sub Unit) = ⊥ := by simp
  rw [z] at m
  refine ⟨μ, inferInstance, .smul_measure ((measurableEmbedding_addRight _).memLp_map_measure_iff.2 (.add ?_ (memLp_const _))) ENNReal.coe_ne_top,
    ?_, ?_, fun w => ?_, ?_⟩
  · rw [z]; exact memLp_of_bounded (((slopesGe_iff_ae q).1 ge).and ((slopesLe_iff_ae (a := 0) q).1 fun X b _ _ => by simpa using Degrees.ht_nonneg b))
      aestronglyMeasurable_id _
  · rw [weight_eq, mul_comm]; simpa [slopes_univ q, (V.ev _).rk_eq (V.moving_of_subsheaf (R.isGas a).exact.sh)] using (e 1).trans (congrArg _ (m 1))
  · have := R.deg_bonds a x
    rw [e, m, integral_add (integrable_slopes q) (integrable_const _), integral_slopes q, integral_const, slopes_univ q, weight_eq]
    simp only [Vars.deg, ht_bot, rk_bot, smul_eq_mul, (V.ev _).rk_eq (V.moving_of_subsheaf (R.isGas a).exact.sh)] at this ⊢; linear_combination rk (R.consts (.inr a)) * this
  · rw [e, m, Vars.h0, z, h0_eq_integral q]; simp only [add_assoc, add_comm w]
  · rw [e, weight_eq, mul_comm (rk (R.bonds a)), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((R.presents a).variance_le (R.closed a) fun F _ => u F) (rk_nonneg _)

end GaussianFoundations.Points.Construction.RegularFamily
