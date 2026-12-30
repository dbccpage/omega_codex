import Gln.GaussianModel.MaassForms.RichFields.DirectIntegral
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Filter Topology
variable {L : Lin} [World L] {ι : Type} [Finite ι] {α T : Type*} [Fintype α] [MeasurableSpace T] {S : Set Site} {X Y Z : L.Sub ι} {c : ℝ}

namespace Maass

theorem ht_sup_of_neutral {N N' : L.Sub ι} (x : Bdl X) (y : Bdl Y) (n : Neutral N) (n' : Neutral N') (l : X ≤ N) (l' : Y ≤ N')
    (d : Disjoint N N') : ht (X ⊔ Y) = ht X + ht Y := by
  rw [Lin.Sub.sup_eq_map, ht_map_of_injOn (Bdl.prod x y) (Neutral.prod n n') (prod_mono l l'), Degrees.ht_prod x y]
  have := rk_exact (.fst + .snd) (N.prod N')
  rw [← Lin.Sub.sup_eq_map, rk_prod, ← rk_sup_add_inf N N', d.eq_bot, rk_bot] at this
  exact rk_eq_zero.1 (by linarith)

variable (L) in
private def constants : SubField L := ⟨Neutral, closed_neutral, fun g _ h => ⟨Invariant.bdl_perm g h.1, (Invariant.ht_perm g h.1).trans h.2⟩⟩

theorem exists_neutral_partition {p : α → ℝ} (p0 : ∀ a, 0 ≤ p a) (p1 : ∑ a, p a = 1) (c : S.Countable) :
    ∃ Q : Partition L α, (∀ a, rk (Q a) = p a) ∧ Q.In Neutral ∧ Q.In (On Sᶜ) :=
  SubField.HasPackings.exists_partition (k := constants L) World.exists_packing p0 p1 c

theorem exists_neutral_label [StandardBorelSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (c : S.Countable) :
    ∃ (u : Label L T) (R : Set Site), u.law = μ ∧ u.In Neutral ∧ R.Countable ∧ Disjoint S R ∧ u.In (On R) :=
  SubField.HasPackings.exists_label (k := constants L) World.exists_packing μ c

namespace Partition.In
variable {Q : Partition L α} {X : α → L.Sub ι} (n : Q.In Neutral) (b : ∀ a, Bdl (X a))
include n b

theorem bdl_mixture : Bdl (Q.mix X) := (n.mono neutral_class_le_bdl).mix b

theorem ht_mix' : ht (Q.mix X) = ∑ a, ht (X a ⊓ (Q a).pow ι) := by
  have p a := Bdl.inf (b a) (Bdl.pow (n a).1)
  unfold Partition.mix
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons a s m e =>
    rw [Finset.sup_cons, Finset.sum_cons, ← e]
    refine ht_sup_of_neutral (N' := (s.sup Q).pow ι) (p a) (Bdl.finsetSup fun a _ => p a) (Neutral.pow (n a))
      (Neutral.pow (Neutral.finsetSup fun a _ => n a)) inf_le_right (Finset.sup_le fun _ h => inf_le_right.trans (pow_mono (Finset.le_sup h))) ?_
    have := (Q.disjoint_sup (Finset.disjoint_singleton_left.2 m)).eq_bot
    rw [Finset.sup_singleton] at this
    rw [disjoint_iff, ← pow_inf, this, pow_bot]

theorem ht_mix (x : ∀ a, Q.Off (X a)) : ht (Q.mix X) = ∑ a, rk (Q a) * ht (X a) := by
  simp [n.ht_mix' b, ht_inf_pow (b _) (n _).1 (x _ _), (n _).2]

end Partition.In

def softHt (n : ℕ) (Y : L.Sub ι) : ℝ := ⨅ Z : {Z : L.Sub ι // Bdl Z}, (ht Z.1 + n * dist Y Z.1)

section
variable {n : ℕ}

theorem softHt_le (z : Bdl Z) : softHt n Y ≤ ht Z + n * dist Y Z :=
  ciInf_le (f := fun Z : {Z : L.Sub ι // Bdl Z} => ht Z.1 + n * dist Y Z.1)
    ⟨0, Set.forall_mem_range.2 fun Z => add_nonneg (ht_nonneg Z.2) (by positivity)⟩ ⟨Z, z⟩

theorem le_softHt (h : ∀ Z, Bdl Z → c ≤ ht Z + n * dist Y Z) : c ≤ softHt n Y :=
  have : Nonempty {Z : L.Sub ι // Bdl Z} := ⟨⊤, Bdl.top⟩
  le_ciInf fun Z => h _ Z.2

theorem softHt_nonneg : 0 ≤ softHt n Y := le_softHt fun _ z => add_nonneg (ht_nonneg z) (by positivity)
theorem softHt_le_ht (y : Bdl Y) : softHt n Y ≤ ht Y := by simpa using softHt_le (Y := Y) y

theorem softHt_le_add (X Y : L.Sub ι) : softHt n X ≤ softHt n Y + n * dist X Y := sub_le_iff_le_add.1 <| le_softHt fun Z z => by
  linarith [softHt_le (n := n) (Y := X) z, mul_le_mul_of_nonneg_left (dist_triangle X Y Z) n.cast_nonneg]

theorem continuous_softHt : Continuous (softHt n : L.Sub ι → ℝ) := (LipschitzWith.of_le_add_mul' n softHt_le_add).continuous

theorem tendsto_softHt (y : Bdl Y) : Tendsto (softHt · Y) atTop (𝓝 (ht Y)) := by
  refine tendsto_order.2 ⟨fun a l => ?_, fun a l => .of_forall fun _ => (softHt_le_ht y).trans_lt l⟩
  obtain ⟨b, l, l'⟩ := exists_between l
  obtain ⟨ε, e0, e⟩ := Metric.isOpen_iff.1 (Degrees.closed (L := L) (ι := ι) b).isOpen_compl Y fun h => l'.not_ge h.2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (b / ε)] with n h
  refine l.trans_le (le_softHt fun Z z => ?_)
  obtain k | k := lt_or_ge (dist Y Z) ε
  · exact le_add_of_le_of_nonneg (le_of_not_ge fun h => e (Metric.mem_ball'.2 k) ⟨z, h⟩) (by positivity)
  · exact le_add_of_nonneg_of_le (ht_nonneg z) (((div_le_iff₀ e0).1 h).trans (by gcongr))

theorem Partition.In.mul_softHt_le {Q : Partition L α} (q : Q.In Neutral) (x : Bdl X) (y : Q.Off Y) (a) :
    rk (Q a) * softHt n Y ≤ ht (X ⊓ (Q a).pow ι) + n * dist (Y ⊓ (Q a).pow ι) (X ⊓ (Q a).pow ι) := by
  classical
  obtain ⟨E, e, i, top, r⟩ : ∃ E, Neutral E ∧ Indep Y E ∧ Q a ⊔ E = ⊤ ∧ rk (Q a) = 1 - rk E :=
    ⟨(Finset.univ.erase a).sup Q, Neutral.finsetSup fun a _ => q a, (Indep.finsetSup fun a _ => (y a).symm).symm,
      by rw [← Finset.sup_insert]; simp, by simp [Q.rk_sup]⟩
  obtain ⟨S, R, s, r', d, o, o'⟩ := i.exists_countable
  have p := Bdl.inf x (Bdl.pow (q a).1)
  have key Z (z : Bdl Z) :
      softHt n Y - (ht (X ⊓ (Q a).pow ι) + n * dist (Y ⊓ (Q a).pow ι) (X ⊓ (Q a).pow ι)) ≤ (ht Z + n * dist Y Z) * rk E := by
    obtain ⟨U, u, d', oz⟩ := exists_on_union S Z
    obtain ⟨g, f, k⟩ := exists_copy s u r' d'
    have j := On.indep (On.copy oz f) o' (d.union_left k.symm)
    have z' := Invariant.bdl_perm g z
    have p' := Bdl.inf z' (Bdl.pow e.1)
    have b := dist_sup_sup (Y ⊓ (Q a).pow ι) (Y ⊓ E.pow ι) (X ⊓ (Q a).pow ι) (perm g Z ⊓ E.pow ι)
    have c : dist Y (perm g Z) = dist Y Z := by rw [← (perm g).dist_eq Y Z, On.fixed o f]
    rw [dist_inf_pow i j, c, ← inf_pow_sup (y a) i, top, pow_top, inf_top_eq] at b
    have h := ht_sup_le p p'
    rw [ht_inf_pow z' e.1 j, e.2, Invariant.ht_perm g z] at h
    linarith [softHt_le (n := n) (Y := Y) (Bdl.sup p p'), mul_le_mul_of_nonneg_left b n.cast_nonneg]
  rw [r]
  obtain z | z := (rk_nonneg E).eq_or_lt
  · simpa [← z] using key ⊤ Bdl.top
  · linarith [(div_le_iff₀ z).1 (le_softHt fun Z b => (div_le_iff₀ z).2 (key Z b))]

end

theorem stronglyMeasurable_ht {A : T → L.Sub ι} (m : StronglyMeasurable A) (b : ∀ t, Bdl (A t)) : StronglyMeasurable fun t => ht (A t) :=
  stronglyMeasurable_of_tendsto _ (fun _ => continuous_softHt.comp_stronglyMeasurable m) (tendsto_pi_nhds.2 fun t => tendsto_softHt (b t))

end Maass

namespace GaussianFoundations.Galois.Label.HasIntegral
open Maass
variable {u : Label L T} {A : T → L.Sub ι}

private theorem sum_fibres {μ : Measure T} {f : T → α} (m : ∀ a, MeasurableSet (f ⁻¹' {a})) {g : T → ℝ} (i : Integrable g μ) :
    ∑ a, ∫ t in f ⁻¹' {a}, g t ∂μ = ∫ t, g t ∂μ := by
  rw [← integral_iUnion_fintype m (pairwise_disjoint_fiber f) fun _ => i.integrableOn, ← Set.preimage_iUnion, Set.iUnion_of_singleton]; simp

variable (h : u.HasIntegral A X) (q : u.In Neutral) (b : ∀ t, Bdl (A t))
include h q b

private theorem upper (i : Integrable (fun t => ht (A t)) u.law) : Bdl X ∧ ht X ≤ ∫ t, ht (A t) ∂u.law := bdl_and_height_le_of_approximation fun ε e0 => by
  have H : 0 ≤ ∫ t, ht (A t) ∂u.law := integral_nonneg fun t => ht_nonneg (b t)
  obtain ⟨N, n0, e⟩ : ∃ N > 0, N * ε = ∫ t, ht (A t) ∂u.law + 2 * ε := ⟨_ / ε, by positivity, div_mul_cancel₀ _ e0.ne'⟩
  obtain ⟨n, f, m, s, l, l'⟩ := h.exists_mix (div_pos e0 n0)
  rw [lt_div_iff₀' n0] at l l'
  have j := (integrable_dist (μ := u.law) h.measurable (hasIntegral_mix f m fun a => h.off (s a)).measurable).const_mul N
  have pick a : ∃ r, rk (u.partition f m a) * (ht (A r) + N * dist (A r) (A (s a))) ≤
      ∫ t in f ⁻¹' {a}, (ht (A t) + N * dist (A t) (A (s (f t)))) ∂u.law := by
    rw [partition_apply, u.rk_eq (m a)]
    by_cases z : u.law (f ⁻¹' {a}) = 0
    · exact ⟨s a, by simp [Measure.real, z, Measure.restrict_eq_zero.2 z]⟩
    obtain ⟨r, (rfl : f r = a), l⟩ := exists_le_setAverage z (by finiteness) (i.add j).integrableOn
    exact ⟨r, (mul_le_mul_of_nonneg_left l measureReal_nonneg).trans (measure_smul_setAverage _ (by finiteness)).le⟩
  choose r k using pick
  have k := (Finset.sum_le_sum fun a _ => k a).trans (sum_fibres m (i.add j)).le
  have o (s : Fin n → T) a : (u.partition f m).Off (A (s a)) := off_partition (h.off _)
  simp only [mul_add, mul_left_comm _ N, Finset.sum_add_distrib, ← Finset.mul_sum, Pi.add_apply] at k
  rw [← q.partition.ht_mix (fun _ => b _) (o r), ← Partition.dist_mix _ (o r) (o s), integral_add i j, integral_const_mul] at k
  have y := (q.partition (m := m)).bdl_mixture fun a => b (r a)
  generalize ((u.partition f m).mix fun a => A (r a)) = Y at k y
  generalize ((u.partition f m).mix fun a => A (s a)) = Z at k l'
  exact ⟨Y, y, le_of_mul_le_mul_left (by linarith [ht_nonneg y, mul_le_mul_of_nonneg_left (dist_triangle_right Y X Z) n0.le]) n0,
    by linarith [mul_nonneg n0.le (dist_nonneg (x := Y) (y := Z))]⟩

theorem ht_eq (i : Integrable (fun t => ht (A t)) u.law) : Bdl X ∧ ht X = ∫ t, ht (A t) ∂u.law := by
  classical
  obtain ⟨x, l⟩ := h.upper q b i
  have sm N := ((continuous_softHt (n := N)).comp_stronglyMeasurable h.measurable).aestronglyMeasurable (μ := u.law)
  have le N : ∀ᵐ t ∂u.law, ‖softHt N (A t)‖ ≤ ht (A t) := .of_forall fun t => (abs_of_nonneg softHt_nonneg).trans_le (softHt_le_ht (b t))
  refine ⟨x, l.antisymm (le_of_tendsto' (tendsto_integral_of_dominated_convergence _ sm i le (.of_forall fun t => tendsto_softHt (b t))) fun N => ?_)⟩
  refine le_of_forall_pos_le_add fun ε e0 => ?_
  obtain ⟨δ, d0, d⟩ := exists_pos_mul_lt e0 (2 * N)
  obtain ⟨n, f, m, s, l, -⟩ := h.exists_mix d0
  have i := i.mono' (sm N) (le N)
  have j := integrable_dist (μ := u.law) h.measurable (hasIntegral_mix f m fun a => h.off (s a)).measurable
  have e : ((u.partition f m).mix fun _ => X) = X := by
    refine (HasIntegral.finsetSup (A := fun t a => A t ⊓ if t ∈ f ⁻¹' {a} then ⊤ else ⊥) fun a _ => h.inf (u.hasIntegral_event (m a))).unique h ?_
    exact fun t => le_antisymm (Finset.sup_le fun _ _ => inf_le_left) (Finset.le_sup_of_le (Finset.mem_univ (f t)) (by simp))
  have k a : ∫ t in f ⁻¹' {a}, softHt N (A t) ∂u.law ≤
      ht (X ⊓ (u.partition f m a).pow ι) + 2 * N * ∫ t in f ⁻¹' {a}, dist (A t) (A (s (f t))) ∂u.law := by
    have k := (q.partition (m := m)).mul_softHt_le (n := N) x (off_partition (h.off (s a))) a
    rw [partition_apply, u.rk_eq (m a), dist_comm, h.dist_inf_event (hasIntegral_const (h.off _)) (m a)] at k
    have j := (integrable_dist (μ := u.law.restrict (f ⁻¹' {a})) h.measurable (stronglyMeasurable_const (b := A (s a)))).const_mul N
    have := integral_mono i.restrict ((integrable_const (softHt N (A (s a)))).add j) fun t => softHt_le_add _ _
    rw [integral_add' (integrable_const _) j, integral_const_mul, setIntegral_const, smul_eq_mul] at this
    rw [partition_apply, setIntegral_congr_fun (m a) (f := fun t => dist (A t) (A (s (f t)))) (g := fun t => dist (A t) (A (s a))) (by rintro t rfl; rfl)]
    linarith
  have k := Finset.sum_le_sum (s := .univ) fun a _ => k a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fibres m i, sum_fibres m j, ← q.partition.ht_mix' fun _ => x, e] at k
  linarith [mul_le_mul_of_nonneg_left l.le N.cast_nonneg]

theorem ht_le (l : ∀ t, ht (A t) ≤ c) : Bdl X ∧ ht X ≤ c := by
  have i : Integrable (fun t => ht (A t)) u.law := .of_bound (stronglyMeasurable_ht h.measurable b).aestronglyMeasurable c
    (.of_forall fun t => (abs_of_nonneg (ht_nonneg (b t))).trans_le (l t))
  exact (h.ht_eq q b i).imp_right fun e => by simpa [e] using integral_mono i (integrable_const c) l

end GaussianFoundations.Galois.Label.HasIntegral
