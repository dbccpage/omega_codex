import Gln.GaussianModel.Foundations.Galois.SplittingField
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace Maass.Legs.Frozen
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology MeasureTheory Set

variable {Ω : Lin} [Tensor Ω] {T : Type} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {S : Set Site} {A : T → Ω.Sub Unit}

theorem exists_label (κ : Set T → Ω.Sub Unit)
    (anti : ∀ {V W}, MeasurableSet V → MeasurableSet W → V ⊆ W → κ W ≤ κ V) (rank : ∀ {V}, MeasurableSet V → rk (κ V) = 1 - μ.real V)
    (crt : ∀ V W, MeasurableSet V → MeasurableSet W → Disjoint V W → rk (κ V ⊓ κ W) ≤ 1 - (μ.real V + μ.real W)) :
    ∃ u : Label Ω T, u.law = μ ∧ ∀ V, MeasurableSet V → u V = κ Vᶜ := by
  classical
  have inf {V W} (v : MeasurableSet V) (w : MeasurableSet W) : rk (κ V ⊓ κ W) ≤ 1 - μ.real (V ∪ W) := by
    grw [anti (w.diff v) w sdiff_subset, crt _ _ v (w.diff v) disjoint_sdiff_right, ← measureReal_union_le, union_sdiff_self]
  refine ⟨⟨fun V => if MeasurableSet V then κ Vᶜ else ⊥, μ, ‹_›, fun {V W} v w => ?_, fun v => by simp [v, rank v.compl, measureReal_compl],
    fun v => ite_eq_right v⟩, rfl, fun _ v => ite_eq_left v⟩
  have m := v.compl.inter w.compl
  rw [ite_eq_left v, ite_eq_left w, ite_eq_left (v.union w), compl_union]
  refine (eq_of_le_of_rk_le (sup_le (anti m v.compl (by simp)) (anti m w.compl (by simp))) ?_).symm
  linarith [inf v.compl w.compl, rk_sup_add_inf (κ Vᶜ) (κ Wᶜ), rank m, rank v.compl, rank w.compl, measureReal_union_add_inter (μ := μ) (s := Vᶜ) w.compl]

variable [Complete Ω]

theorem le_integral {u : Label Ω T} {P X} (h : u.HasIntegral A X) (c : Continuous A)
    (near : ∀ ε > 0, ∀ t, ∀ᶠ V in (𝓝 t).smallSets, MeasurableSet V → exc P (u Vᶜ ⊔ A t) ≤ ε * u.law.real V) : P ≤ X := by
  classical
  have cut {V B Y} (m : MeasurableSet V) (h : u.HasIntegral B Y) : u.HasIntegral (fun t => if t ∈ V then B t else ⊤) (u Vᶜ ⊔ Y) := by
    simpa using ((Label.hasIntegral_event u m.compl).sup h).congr (B := fun t => if t ∈ V then B t else ⊤) fun t => by by_cases t ∈ V <;> simp [*]
  refine excess_eq_zero₂.1 (le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (exc_nonneg ..))
  suffices ∃ W ⊇ (univ : Set T), MeasurableSet W ∧ ∀ V ⊆ W, MeasurableSet V → exc P (u Vᶜ ⊔ X) ≤ ε * u.law.real V by
    obtain ⟨W, l, -, h⟩ := this; simpa using h _ l .univ
  refine isCompact_univ.induction_on (p := fun s => ∃ W ⊇ s, MeasurableSet W ∧ ∀ V ⊆ W, MeasurableSet V → exc P (u Vᶜ ⊔ X) ≤ ε * u.law.real V)
    ⟨∅, by simp [excess_eq_zero₂.2 le_top]⟩ (fun _ _ l ⟨W, l', h⟩ => ⟨W, l.trans l', h⟩) ?_ fun t _ => ?_
  · rintro _ _ ⟨W, l, w, a⟩ ⟨W', l', w', b⟩
    refine ⟨_, union_subset_union l l', w.union w', fun V l v => ?_⟩
    grw [(cut v h).unique ((cut (v.inter w) h).inf (cut (v.diff w) h)) fun t => by by_cases t ∈ V <;> by_cases t ∈ W <;> simp [*], excess_inf_le₂,
      a _ (by simp) (v.inter w), b _ (sdiff_subset_iff.2 l) (v.diff w), ← mul_add, measureReal_inter_add_sdiff w]
  obtain ⟨W, n, w, small⟩ := ((near _ (half_pos e) t).and (eventually_smallSets_forall.2 (Metric.tendsto_nhds.1 (c.tendsto t) _ (half_pos e)))
    |> eventually_smallSets.1).elim fun _ k => (Eventually.exists_measurable_mem k.1).imp fun W h => And.intro h.1 (And.intro h.2.1 fun V (l : V ⊆ W) => k.2 V (l.trans h.2.2))
  refine ⟨W, by simpa, W, le_rfl, w, fun V l v => ?_⟩
  grw [excess_triangle₄ P (u Vᶜ ⊔ A t), (small V l).1 v, (cut v (Label.hasIntegral_const (h.apart t))).exc_eq_integral (cut v h),
    integral_mono_of_nonneg (.of_forall fun _ => exc_nonneg ..) ((integrable_const (ε / 2)).indicator v) (.of_forall fun s => ?_), integral_indicator_const _ v]
  · simp; linarith
  by_cases m : s ∈ V
  · simpa [m] using (excess_le_dist₂ ..).trans (dist_comm (A s) _ ▸ ((small V l).2 s m).le)
  · simp [m]

structure Jets (K : SubField Ω) (μ : Measure T) (S : Set Site) (A : T → Ω.Sub Unit) {I : Type} (l : Filter I) (E : I → Set T → Ω.Sub Unit)
    (Γ : I → Ω.Sub Unit) (j : I → ℝ) : Prop where
  pos (i) : 0 < j i
  on (i) : ∃ U : Set Site, U.Countable ∧ Disjoint S U ∧ ∀ V, On U (E i V)
  mem (i) : K (E i univ) ∧ K (Γ i)
  anti (i) {V W} : MeasurableSet V → MeasurableSet W → V ⊆ W → E i W ≤ E i V
  rank (i) {V} : MeasurableSet V → rk (E i V) = 1 - j i * μ.real V
  chineseRemainder₂ (V W) : MeasurableSet V → MeasurableSet W → Disjoint V W → ∀ ε > 0, ∀ᶠ i in l, j i * (μ.real V + μ.real W - ε) ≤ 1 - rk (E i V ⊓ E i W)
  fills : ∀ ε > 0, ∀ t, ∀ᶠ i in l, (rk (A t) - ε) * j i ≤ exc (Γ i) (E i univ)
  values : ∀ ε > 0, ∀ t, ∀ᶠ V in (𝓝 t).smallSets, MeasurableSet V → ∀ᶠ i in l, exc (Γ i) (E i V ⊔ A t) ≤ ε * μ.real V * j i

theorem Jets.isRoots {K : SubField Ω} {I : Type} [Countable I] {l : Filter I} [l.NeBot] {E Γ j} (h : Jets K μ S A l E Γ j) (rich : K.Rich)
    (open' : μ.IsOpenPosMeasure) (s : S.Countable) (on : ∀ t, On S (A t)) (co : Continuous A)
    (same : ∀ t t', rk (A t) = rk (A t')) : (K.upow (.of l)).IsRoots (range fun t => udiag _ Ω (A t)) := by
  have le := Ultrafilter.of_le l
  generalize Ultrafilter.of l = 𝒰 at le ⊢
  choose U n dis oE using h.on
  choose R m oΓ using fun i => exists_on (Γ i)
  have size i : rk (⊤ : Ω.Sub Unit) - rk (E i univ) = j i := by simp [h.rank]
  choose c inK new using fun i => rich.exists_cancel (le_baseConstantPart (h.mem i).1) K.top (Ne.lt_top fun e => (h.pos i).ne (by simp [← size, e])) (n i) (oE i univ)
    (Class.top _) (s.union (m i))
  have e i V : On (c i).newᶜ (E i V) := (c i).off_new (oE i V)
  have g i : On (c i).newᶜ (Γ i) := On.mono (On.inr (oΓ i)) (new i).subset_compl_left
  have a i t : On (U i ∪ (c i).new)ᶜ (A t) := On.mono (on t) (by have := new i; have := dis i; grind)
  have down i {X} (o : On (c i).newᶜ X) : rk ((c i).down X) = exc X (E i univ) / j i := by rw [(c i).rk_down o, size]; simp
  have above i {X} (o : On (c i).newᶜ X) (l : E i univ ≤ X) : rk ((c i).down X) = 1 - (1 - rk X) / j i := by
    rw [down i o, excess_of_ge₂ l, one_sub_div (h.pos i).ne', h.rank i .univ]; simp; ring
  have low i {V} (v : MeasurableSet V) := h.anti i v .univ (subset_univ _)
  have rank i {V} (v : MeasurableSet V) : rk ((c i).down (E i V)) = 1 - μ.real V := by simp [above i (e i V) (low i v), h.rank i v, (h.pos i).ne']
  let κ V : (FieldUltrapower 𝒰 Ω).Sub Unit := ulim 𝒰 fun i => (c i).down (E i V)
  have rκ {V} (v : MeasurableSet V) : rk (κ V) = 1 - μ.real V := rk_ultralimit_eq (by simp [rank _ v])
  obtain ⟨u, rfl, eq⟩ := exists_label κ (fun v w l => ultralimit_mono₄ (.of_forall fun i => (c i).down_mono (h.anti i v w l))) rκ fun V W v w d => by
    refine le_of_forall_pos_le_add fun ε p => ?_
    rw [← ultralimit_inf]
    refine rk_ultralimit_le (le ((h.chineseRemainder₂ V W v w d ε p).mono fun i k => ?_))
    rw [← (c i).down_inf (by simpa using low i v), above i (Class.inf _ (e ..) (e ..)) (le_inf (low i v) (low i w))]
    linarith [(le_div_iff₀' (h.pos i)).2 k]
  have off : u.In (On Sᶜ) := fun V => by
    by_cases v : MeasurableSet V
    · exact eq V v ▸ on_ultralimit (.of_forall fun i => On.mono ((c i).on_down (oE i _)) (by have := new i; have := dis i; grind))
    · simp [u.junk v]
  have oA t : On Sᶜᶜ (udiag 𝒰 Ω (A t)) := by simp [on]
  have cA : Continuous fun t => udiag 𝒰 Ω (A t) := (udiag 𝒰 Ω).continuous.comp co
  have int := Label.hasIntegral_of_continuous cA off oA
  refine ⟨⟨u, open'⟩, _, cA, by simpa, .of_hasIntegral off oA int ?_, rfl⟩
  suffices k : ulim 𝒰 (fun i => (c i).down (Γ i)) = u.integral fun t => udiag 𝒰 Ω (A t) from
    k ▸ SubField.uprod_ultralimit (.of_forall fun i => (inK i).down (h.mem i).1 (h.mem i).2)
  refine eq_of_le_of_rk_le (le_integral int cA fun ε p t => (h.values ε p t).mono fun V k v => ?_) (le_of_forall_sub_le fun ε p => ?_)
  · rw [eq _ v.compl, compl_compl, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_sup]
    refine excess_ultralimit_le (le ((k v).mono fun i k => ?_))
    have o : On (c i).newᶜ (A t) := On.mono (a i t) (by simp)
    rw [← (c i).down_sup_off (e i V) (a i t) (by simp)]
    grw [(c i).excess_down_le (g i) (Class.sup _ (e i V) o), size]
    exact (div_le_iff₀ (h.pos i)).2 k
  · obtain ⟨t⟩ := nonempty_of_isProbabilityMeasure u.law
    simp only [int.rk_eq, Emb.rk_eq, same _ t, integral_const, probReal_univ, one_smul]
    exact le_rk_ultralimit (le ((h.fills ε p t).mono fun i k => by rwa [down i (g i), le_div_iff₀ (h.pos i)]))

end Maass.Legs.Frozen
