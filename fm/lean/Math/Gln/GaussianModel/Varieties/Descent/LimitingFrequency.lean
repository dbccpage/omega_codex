import Gln.GaussianModel.Varieties.Descent.DistributiveSubspaces
import Gln.GaussianModel.Cohomology.CommutingProjectors.Completeness
import Gln.GaussianModel.Cohomology.CommutingProjectors.Cocycle.DyadicMeans
noncomputable section
namespace GaussianVarieties.Descent
open Set Function Filter Topology MeasureTheory GaussianCohomology Formula GaussianFoundations.Laurent Spin.Cocycle
open scoped BigOperators
variable {F ι κ ν Ω Ω' : Type} [OpField F] [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Label F Ω} {P' : Label F Ω'} [Fintype κ]

section
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {Z Z' : ℕ → Ω → ℝ} {L L' : Ω → ℝ} {m : ℝ}

theorem integral_lim_mul (h : Lim μ Z L) (k : Lim μ Z' L') (e : ∀ i, ∀ᶠ j in atTop, ∫ ω, Z i ω * Z' j ω ∂μ = m) : ∫ ω, L ω * L' ω ∂μ = m :=
  h.integral k.bdd (.of_forall fun i => k.integral (h.terms i) (e i))

theorem lim_ae_eq (h : Lim μ Z L) (k : Lim μ Z' L') (a : Pairwise fun i j => ∫ ω, Z i ω * Z j ω ∂μ = m) (b : Pairwise fun i j => ∫ ω, Z' i ω * Z' j ω ∂μ = m)
    (e : ∫ ω, L ω * L' ω ∂μ = m) : ∀ᵐ ω ∂μ, L ω = L' ω := by
  simpa using h.bdd.ae_eq k.bdd 1 <| by
    rw [e, integral_lim_mul h h fun i => (eventually_gt_atTop i).mono fun _ l => a l.ne, integral_lim_mul k k fun i => (eventually_gt_atTop i).mono fun _ l => b l.ne]
    ring

theorem integral_prod_lim [Fintype ν] {Z : ν → ℕ → Ω → ℝ} {L : ν → Ω → ℝ} (h : ∀ i, Lim μ (Z i) (L i)) (e : ∀ j : ν → ℕ, ∫ ω, ∏ i, Z i (j i) ω ∂μ = m) :
    ∫ ω, ∏ i, L i ω ∂μ = m := by
  classical
  suffices ∀ s : Finset ν, Bdd μ (∏ i ∈ s, L i ·) ∧ ∀ G, Bdd μ G → (∀ j : ν → ℕ, ∫ ω, (∏ i ∈ s, Z i (j i) ω) * G ω ∂μ = m) → ∫ ω, (∏ i ∈ s, L i ω) * G ω ∂μ = m by
    simpa using (this .univ).2 _ .one (by simpa)
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨.one, fun _ _ e => e 0⟩
  | insert i s n ih =>
    simp only [Finset.prod_insert n, mul_assoc]
    refine ⟨(h i).bdd.mul ih.1, fun G g e => (h i).integral (ih.1.mul g) (.of_forall fun k => ?_)⟩
    simp only [mul_assoc]
    refine ih.2 _ (g.mul ((h i).terms k)) fun j => .trans (congrArg _ (funext fun ω => ?_)) (e (update j i k))
    rw [Finset.prod_congr rfl fun a m => congrArg (Z a · ω) (update_of_ne (ne_of_mem_of_not_mem m n) k j), update_self]; ring
end

def score (c : κ → ℝ) (A : κ → Set Ω) (ω : Ω) : ℝ := ∑ k, c k * (A k).indicator 1 ω

namespace Splits
variable {A : ι → Set Ω} {A' : ι → Set Ω'} {V : ι → Submodule F F} (h : Splits P A V) {c : κ → ℝ}
include h

theorem comp (f : ν → ι) : Splits P (A ∘ f) (V ∘ f) := ⟨fun _ => h.meas _, fun _ => h.projects _⟩

theorem inf (s : Finset ι) : Projects (P (⋂ i ∈ s, A i)) (s.inf V) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨trivial, by simp⟩
  | insert i s _ ih =>
    rw [Finset.set_biInter_insert, ← P.mul (h.meas i) (s.measurableSet_biInter fun i _ => h.meas i), Finset.inf_insert]
    exact (h.projects i).inf ih (by simp)

theorem bdd (l : ∑ k, |c k| ≤ 1) (f : κ → ι) : Bdd P.law (score c (A <| f ·)) :=
  ⟨(Finset.measurable_sum _ fun _ _ => (measurable_one.indicator (h.meas _)).const_mul _).aestronglyMeasurable, .of_forall fun ω =>
    (Finset.abs_sum_le_sum_abs ..).trans (le_trans (Finset.sum_le_sum fun k _ => by by_cases m : ω ∈ A (f k) <;> simp [m]) l)⟩

theorem integral (c : κ → ℝ) (f : κ → ι) {B} (b : MeasurableSet B) : ∫ ω in B, score c (A <| f ·) ω ∂P.law = ∑ k, c k * rdim F (img (V (f k)) (P B)) := by
  refine (integral_finsetSum _ fun _ _ => ((integrable_const 1).indicator (h.meas _)).const_mul _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [integral_const_mul, ← (h.projects _).span, img_span, realDim_span_singleton, P.mul (h.meas _) b, P.rank ((h.meas _).inter b)]
  simp [h.meas]

theorem integral_univ (c : κ → ℝ) (f : κ → ι) : ∫ ω, score c (A <| f ·) ω ∂P.law = ∑ k, c k * rdim F (V (f k)) := by
  rw [← setIntegral_univ, h.integral c f .univ]; congr! 2; rw [P.univ, img_one]

theorem integral_prod [Fintype ν] [DecidableEq ν] (c : κ → ℝ) (f : ν → κ → ι) :
    ∫ ω, ∏ i, score c (A <| f i ·) ω ∂P.law = ∑ k : ν → κ, (∏ i, c (k i)) * rdim F ↥(⨅ i, V (f i (k i))) := by
  have : Splits P (fun k : ν → κ => ⋂ i, A (f i (k i))) fun k => ⨅ i, V (f i (k i)) :=
    ⟨fun _ => .iInter fun _ => h.meas _, fun k => by simpa [Finset.inf_eq_iInf] using (h.comp fun i => f i (k i)).inf .univ⟩
  refine .trans (congrArg _ (funext fun ω => ?_)) (this.integral_univ _ id)
  classical
  simp only [score, Fintype.prod_sum, Finset.prod_mul_distrib, indicator_apply, Pi.one_apply, Finset.prod_boole, Finset.mem_univ, true_imp_iff, mem_iInter, id]

theorem integral_mul (c : κ → ℝ) (f g : κ → ι) :
    ∫ ω, score c (A <| f ·) ω * score c (A <| g ·) ω ∂P.law = ∑ k, ∑ l, c k * c l * rdim F ↥(V (f k) ⊓ V (g l)) := by
  have : Splits P (fun k : κ × κ => A (f k.1) ∩ A (g k.2)) fun k => V (f k.1) ⊓ V (g k.2) :=
    ⟨fun _ => (h.meas _).inter (h.meas _), fun k => P.mul (h.meas _) (h.meas _) ▸ (h.projects _).inf (h.projects _) (by simp)⟩
  rw [← Fintype.sum_prod_type']
  refine .trans (congrArg _ (funext fun ω => ?_)) (this.integral_univ _ id)
  simp only [score, Finset.sum_mul_sum, Fintype.sum_prod_type, inter_indicator_one, Pi.mul_apply, id, mul_mul_mul_comm]

theorem triangular (h' : Splits P' A' V) (s : Finset ι) {B B'} (b : MeasurableSet B) (b' : MeasurableSet B')
    (k : ∀ ω ∈ B, ∀ ω' ∈ B', ∃ i ∈ s, ω ∈ A i ∧ ω' ∉ A' i) : P B * P' B' = 0 := by
  classical
  induction s using Finset.induction generalizing B B' with
  | empty =>
    obtain rfl | ⟨ω, m⟩ := B.eq_empty_or_nonempty; · simp
    simp [eq_empty_of_forall_notMem (s := B') (by simpa using k ω m)]
  | insert i s _ ih =>
    have a := h.meas i
    have a' := h'.meas i
    have x := ih (b.diff a) b' (by grind)
    have y := ih b (a'.inter b') (by grind)
    rw [P.diff b a, ← P.mul b a, sub_mul, sub_eq_zero] at x
    rw [← P'.mul a' b'] at y
    rw [x, ← (h'.projects i).mul (h.projects i).mem, ← mul_assoc, (P.commute_apply B _).eq, mul_assoc, mul_assoc, y, mul_zero]

theorem smul (g : Sym) {V' : ι → Submodule F F} (e : ∀ i v, g • v ∈ V' i ↔ v ∈ V i) : Splits (g • P) A V' := ⟨h.meas, fun i => ⟨(e ..).2 (h.projects i).mem, fun {x} m => by
  simpa using congr(g • $((h.projects i).mul ((e i (g⁻¹ • x)).1 (by simpa))))⟩⟩
end Splits

variable {A : ℕ × κ → Set Ω} {A' : ℕ × κ → Set Ω'} {V : ℕ × κ → Submodule F F} {c d : κ → ℝ} {K m : ℝ} {L : Ω → ℝ} {L' : Ω' → ℝ}

theorem Splits.triangular_mean (h : Splits P A V) (h' : Splits P' A' V) (pos : ∀ k, 0 ≤ c k) (l : ∀ᵐ ω ∂P.law, HasMean (fun j => score c (A ⟨j, ·⟩) ω) (L ω))
    (l' : ∀ᵐ ω ∂P'.law, HasMean (fun j => score c (A' ⟨j, ·⟩) ω) (L' ω)) {B B'} (b : MeasurableSet B) (b' : MeasurableSet B') (τ : ℝ)
    (hi : ∀ ω ∈ B, τ < L ω) (lo : ∀ ω ∈ B', L' ω < τ) : P B * P' B' = 0 := by
  have meas {Ω : Type} [MeasurableSpace Ω] {A : ℕ × κ → Set Ω} (a : ∀ i, MeasurableSet (A i)) n : Measurable fun ω => 𝔼 j ∈ dyadicBlock n, score c (A ⟨j, ·⟩) ω := by
    simp only [Finset.expect_eq_sum_div_card]
    exact (Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ => (measurable_one.indicator (a _)).const_mul _).div_const _
  have x n := b.inter (meas h.meas n (measurableSet_Ioi (a := τ)))
  have y n := b'.inter (meas h'.meas n (measurableSet_Iio (a := τ)))
  refine tendsto_nhds_unique ((P.tendsto x b (l.mono fun ω l => ?_)).mul (P'.tendsto y b' (l'.mono fun ω l => ?_))) (tendsto_const_nhds.congr fun n => .symm ?_)
  · simpa [-eventually_atTop] using fun m => l.eventually_const_lt (hi ω m)
  · simpa [-eventually_atTop] using fun m => l.eventually_lt_const (lo ω m)
  refine h.triangular h' (dyadicBlock n ×ˢ .univ) (x n) (y n) fun ω a ω' a' => by_contra fun k => (lt_trans (b := τ) (mem_Iio.1 a'.2) (mem_Ioi.1 a.2)).not_ge ?_
  refine Finset.expect_le_expect fun j m => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (pos i)
  by_cases p : ω ∈ A (j, i)
  · simp [p, show ω' ∈ A' (j, i) from by_contra fun q => k ⟨_, by simpa, p, q⟩]
  · simp [p, indicator_nonneg]

variable (c d K m V) in
structure Steady : Prop where
  abs_le (k) : |c k| ≤ d k
  sum_le : ∑ k, d k ≤ 1
  mean (j) : ∑ k, d k * rdim F (V (j, k)) = K
  null : Pairwise fun i j => ∑ k, ∑ l, d k * d l * rdim F ↥(V (i, k) ⊓ V (j, l)) = K ^ 2
  pair : Pairwise fun i j => ∑ k, ∑ l, c k * c l * rdim F ↥(V (i, k) ⊓ V (j, l)) = m

variable (c V) in
def IsLimitFrequency (g : Label F ℝ) : Prop := ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Label F Ω) (A : _) (L : Ω → ℝ) (m : Measurable L),
  Splits P A V ∧ Lim P.law (fun j => score c (A ⟨j, ·⟩)) L ∧ P.map L m = g

theorem IsLimitFrequency.small {g} : IsLimitFrequency V c g → Spin.Small g | ⟨_, _, _, _, _, _, _, l, e⟩ => e ▸ Spin.small_map.2 l.bdd.le

namespace Steady
variable (s : Steady V c d K m) {f : ℕ → ℕ} {g g' : Label F ℝ}
include s

theorem comp (i : Injective f) : Steady (fun x => V (f x.1, x.2)) c d K m :=
  ⟨s.abs_le, s.sum_le, fun j => s.mean (f j), fun a b n => s.null (i := f a) (j := f b) (i.ne n), fun a b n => s.pair (i := f a) (j := f b) (i.ne n)⟩

theorem integral (h : Splits P A V) : Pairwise fun i j => ∫ ω, score c (A ⟨i, ·⟩) ω * score c (A ⟨j, ·⟩) ω ∂P.law = m :=
  fun _ _ n => (h.integral_mul ..).trans (s.pair n)

theorem exists_lim (h : Splits P A V) : ∃ L, Measurable L ∧ Lim P.law (fun j => score c (A ⟨j, ·⟩)) L := by
  obtain ⟨L, l, -⟩ := Spin.Cocycle.exists_lim (fun j => h.bdd ((Finset.sum_le_sum fun k _ => s.abs_le k).trans s.sum_le) (j, ·)) (.of_forall fun _ => trivial)
    fun _ _ _ _ n => s.integral h n
  exact ⟨_, l.bdd.meas.measurable_mk, l.terms, by filter_upwards [l.ae, l.bdd.meas.ae_eq_mk] with ω a e using e ▸ a⟩

theorem nonneg (h : Splits P A V) : 0 ≤ m := by
  obtain ⟨L, -, e⟩ := Spin.Cocycle.exists_lim (fun j => h.bdd ((Finset.sum_le_sum fun k _ => s.abs_le k).trans s.sum_le) (j, ·)) (.of_forall fun _ => trivial)
    fun _ _ _ _ n => s.integral h n
  exact e ▸ integral_nonneg fun _ => mul_self_nonneg _

theorem ae_const (h : Splits P A V) : ∀ᵐ ω ∂P.law, HasMean (fun j => score d (A ⟨j, ·⟩) ω) K := by
  obtain ⟨L, l, e⟩ := Spin.Cocycle.exists_lim (fun j => h.bdd (c := d) (by simpa [abs_of_nonneg ((abs_nonneg _).trans (s.abs_le _))] using s.sum_le) (j, ·))
    (.of_forall fun _ => trivial) fun _ _ _ _ n => (h.integral_mul ..).trans (s.null n)
  have := l.integral .one (c := K) (.of_forall fun j => by simpa using (h.integral_univ d (j, ·)).trans (s.mean j))
  filter_upwards [l.ae, l.bdd.ae_eq .one K (by rw [e, this]; simp; ring)] with ω a e
  simpa [e] using a

theorem unique (a : IsLimitFrequency V c g) (a' : IsLimitFrequency V c g') : g = g' := by
  refine Spin.eq_of_gap a.small a'.small (integral_eq_zero_of_ae (Spin.ae_unif.2 ?_)).le
  have atoms (g : Label F ℝ) : ∀ᵐ τ, g (Iio τ) = 1 - g (Ioi τ) := by
    filter_upwards [(Measure.countable_meas_level_set_pos (μ := g.law) measurable_id).ae_notMem volume] with τ n
    rw [← g.compl measurableSet_Ioi, g.eq_iff_ae measurableSet_Iio measurableSet_Ioi.compl]
    exact (measure_eq_zero_iff_ae_notMem.1 (show g.law {τ} = 0 by simpa using n)).mono (by grind)
  filter_upwards [atoms g, atoms g'] with τ x y _
  obtain ⟨Ω, _, P, A, L, m, h, l, rfl⟩ := a
  obtain ⟨Ω', _, P', A', L', m', h', l', rfl⟩ := a'
  have mean {Ω : Type} [MeasurableSpace Ω] {P : Label F Ω} {A L} (h : Splits P A V) (l : Lim P.law (fun j => score c (A ⟨j, ·⟩)) L) (σ : ℝ) :
      ∀ᵐ ω ∂P.law, HasMean (fun j => score (fun k => d k + σ * c k) (A ⟨j, ·⟩) ω) (K + σ * L ω) := by
    filter_upwards [s.ae_const h, l.ae] with ω a b
    simpa only [score, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc] using a.add (b.mul σ)
  have u := h.triangular_mean h' (fun k => by linarith [(_root_.abs_le.1 (s.abs_le k)).1]) (mean h l 1) (mean h' l' 1)
    (m (measurableSet_Ioi (a := τ))) (m' (measurableSet_Iio (a := τ))) (K + τ) (by simp) (by simp)
  have v := h.triangular_mean h' (fun k => by linarith [(_root_.abs_le.1 (s.abs_le k)).2]) (mean h l (-1)) (mean h' l' (-1))
    (m (measurableSet_Iio (a := τ))) (m' (measurableSet_Ioi (a := τ))) (K + -τ) (by grind) (by grind)
  simp only [Label.map_apply _ measurableSet_Iio, Label.map_apply _ measurableSet_Ioi] at x y ⊢
  rw [y, mul_one_sub, sub_eq_zero] at u
  rw [x, one_sub_mul, sub_eq_zero] at v
  simp [u.trans v.symm]

theorem subsequence (a : IsLimitFrequency V c g) (i : Injective f) : IsLimitFrequency (fun x => V (f x.1, x.2)) c g := by
  obtain ⟨Ω, _, P, A, L, m, h, l, rfl⟩ := a
  have h' := h.comp fun x : ℕ × κ => (f x.1, x.2)
  obtain ⟨L', m', l'⟩ := (s.comp i).exists_lim h'
  exact ⟨Ω, _, P, _, L', m', h', l', P.map_congr (lim_ae_eq l' l ((s.comp i).integral h') (s.integral h)
    (integral_lim_mul l' l fun j => (eventually_gt_atTop (f j)).mono fun _ n => s.integral h n.ne))⟩
end Steady
end GaussianVarieties.Descent
