import Gln.GaussianModel.RationalPoints.Construction.Reading.HeightLattice
import Gln.GaussianModel.RationalPoints.Isotropic.JointLaw

noncomputable section
namespace GaussianFoundations.Points.Construction.Scale
open Filter Topology Set MeasureTheory Galois Lin.Sub
open scoped ENNReal
variable {L : Lin} [Ranked L] {T : Type} [MeasurableSpace T] {P : L.Sub Unit → Prop} {h : L.Sub Unit → ℝ} {G : ℝ → L.Sub Unit} {η η' : Label L ℝ}

theorem real_generate : Real.measurableSpace = .generateFrom (range Iic) := borel_eq_generateFrom_Iic ℝ

theorem tendsto_right (η : Label L ℝ) (s) : Tendsto (fun t => η (Iic t)) (𝓝[>] s) (𝓝 (η (Iic s))) := tendsto_iff_seq_tendsto.2 fun x t =>
  η.tendsto (by simp) (by simp) fun r => by
    obtain ⟨t, e⟩ := tendsto_nhdsWithin_iff.1 t
    obtain l | l := le_or_gt r s
    exacts [e.mono (by grind), (t.eventually_lt_const l).mono (by grind)]

theorem tendsto_top (η : Label L ℝ) : Tendsto (fun t => η (Iic t)) atTop (𝓝 ⊤) := tendsto_iff_seq_tendsto.2 fun x t =>
  η.univ ▸ η.tendsto (by simp) .univ fun r => (t.eventually_ge_atTop r).mono (by simp)

theorem forall_events (lat : Flag.IsLat P) (closed : IsClosed {a | P a}) (p : ∀ s, P (η (Iic s)) ∧ P (η (Iic s)ᶜ)) (B) : P (η B) :=
  η.induction₂ η real_generate (fun a _ => P a) (closed.preimage continuous_fst) lat.bot lat.top lat.sup lat.inf (forall_mem_range.2 p) B

variable (g : Scale P h G)
include g

theorem label_unique (p : ∀ B, P (η B)) (p' : ∀ B, P (η' B)) (e : ∀ s, η (Iic s) = G s) (e' : ∀ s, η' (Iic s) = G s) : η = η' :=
  Label.ext_of_generators real_generate <| forall_mem_range.2 fun s =>
    ⟨by rw [e, e'], g.compl_unique (p _) (p' _) (e s ▸ η.isCompl measurableSet_Iic) (e' s ▸ η'.isCompl measurableSet_Iic)⟩

theorem commute (p : ∀ B, P (η B)) (e : ∀ s, η (Iic s) = G s) {w : Label L T} (q : ∀ B, P (w B)) : w.Commute η :=
  η.in_of_generators real_generate w.closed_inv <| forall_mem_range.2 fun s => by
    have i := η.isCompl (measurableSet_Iic (a := s))
    have c B := e s ▸ g.central (p _) (e s ▸ i) (q B)
    have key {a b} (i : IsCompl a b) (c : ∀ B, w B ⊓ a ⊔ w B ⊓ b = w B) : w.Inv a := w.inv_iff.2 fun B m => by
      rw [pow_unit, pow_unit, ← sup_bot_eq (_ ⊔ _), ← i.symm.inf_eq_bot, ← sup_inf_assoc_of_le _ (by simp)]
      have := c B; have := c Bᶜ; have := (w.isCompl m).sup_eq_top; order
    exact ⟨key i c, key i.symm fun B => (sup_comm ..).trans (c B)⟩

theorem exists_function (w : Label L T) (V : ℚ → Set T) (m : ∀ q, MeasurableSet (V q)) (e : ∀ q, w (V q) = G q) :
    ∃ f m, ∀ s : ℝ, w.map f m (Iic s) = G s := by
  classical
  let f x : ℝ≥0∞ := ⨅ q, if x ∈ V q then .ofReal q else ⊤
  have k : Measurable f := .iInf fun q => .ite (m q) measurable_const measurable_const
  have low {q x} (i : x ∈ V q) : f x ≤ .ofReal q := iInf_le_of_le q (by simp [i])
  have n : MeasurableSet {x | f x ≠ ⊤} := k (measurableSet_singleton _).compl
  have fin : w {x | f x ≠ ⊤} = ⊤ := top_unique <| le_of_tendsto' g.top fun s => (exists_rat_gt s).elim fun q l =>
    (g.mono l.le).trans (e q ▸ w.mono n fun _ i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (low i))
  refine ⟨_, k.ennreal_toReal, fun s => ?_⟩
  obtain z | z := lt_or_ge s 0
  · rw [g.bot z, w.map_apply measurableSet_Iic, ← w.empty]; congr; exact eq_empty_of_forall_notMem fun _ l => z.not_ge (ENNReal.toReal_nonneg.trans l)
  refine le_antisymm (ge_of_tendsto (g.right s) (eventually_nhdsWithin_of_forall fun t l => ?_))
    (ge_of_tendsto (tendsto_right _ s) (eventually_nhdsWithin_of_forall fun t (l : s < t) => ?_)) <;> rw [w.map_apply measurableSet_Iic]
  · have : Nonempty {q : ℚ // q < t} := (exists_rat_lt t).elim fun q h => ⟨q, h⟩
    obtain ⟨q, onto⟩ := exists_surjective_nat {q : ℚ // q < t}
    have a N : MeasurableSet (⋃ i < N, V (q i)) := .biUnion (to_countable _) fun _ _ => m _
    have b := MeasurableSet.iUnion fun i => m (q i)
    rw [← inf_top_eq (w _), ← fin, ← w.inter (k.ennreal_toReal measurableSet_Iic) n]
    refine (w.mono b fun x i => ?_).trans (le_of_tendsto' (w.tendsto a b fun x => ?_) fun N => ?_)
    · obtain ⟨r, u⟩ := iInf_lt_iff.1 ((ENNReal.lt_ofReal_iff_toReal_lt i.2).2 (i.1.trans_lt l))
      split_ifs at u with j
      · exact (onto ⟨r, (ENNReal.ofReal_lt_ofReal_iff'.1 u).1⟩).elim fun i e => mem_iUnion_of_mem i (e ▸ j)
      · simp at u
    · by_cases j : ∃ i, x ∈ V (q i)
      · exact j.elim fun i j => (eventually_gt_atTop i).mono (by simp; grind)
      · simp_all
    · induction N with
      | zero => simp
      | succ N ih => rw [biUnion_lt_succ, w.union (a N) (m _), e]; exact sup_le ih (g.mono (q N).2.le)
  · obtain ⟨q, a, b⟩ := exists_rat_btwn l
    exact (g.mono a.le).trans (e q ▸ w.mono (k.ennreal_toReal measurableSet_Iic) fun _ i => (ENNReal.toReal_le_of_le_ofReal (z.trans a.le) (low i)).trans b.le)

theorem exists_label [Complete L] (closed : IsClosed {a | P a}) (split : Split P G) : ∃ η : Label L ℝ, (∀ B, P (η B)) ∧ ∀ s, η (Iic s) = G s := by
  choose c p i using split
  choose b e using fun q : ℚ => Label.exists_of_finite (fun b => bif b then G q else c q) (by simpa using (i q).sup_eq_top)
    (by simp [← rk_sup_add_inf, (i q).sup_eq_top, (i q).inf_eq_bot])
  have cases (B : Set Bool) : B = ∅ ∨ B = {true} ∨ B = {false} ∨ B = univ := by simp [Set.ext_iff]; tauto
  have mem q B : P (b q B) := by obtain rfl | rfl | rfl | rfl := cases B <;> simp [e, p, g.mem, g.lat.bot, g.lat.top, -Bool.univ_eq]
  obtain ⟨w, j⟩ := Label.exists_bits b fun q r C => (b q).inv_iff.2 fun B _ => by
    have := g.central (p q) (i q) (mem r C)
    obtain rfl | rfl | rfl | rfl := cases B <;> simp [e, -Bool.univ_eq, this, (sup_comm ..).trans this]
  obtain ⟨f, m, k⟩ := g.exists_function w (fun q => (· q) ⁻¹' {true}) (fun q => measurable_pi_apply q trivial) fun q => by
    rw [← w.map_apply (m := measurable_pi_apply q) trivial, j, e]; rfl
  have all := w.induction₂ w Label.pi_generate (fun a _ => P a) (closed.preimage continuous_fst) g.lat.bot g.lat.top g.lat.sup g.lat.inf <| by
    rintro _ ⟨q, V, m, rfl⟩; simpa only [← j, w.map_apply m, w.map_apply m.compl, preimage_compl] using And.intro (mem q V) (mem q Vᶜ)
  exact ⟨_, forall_events g.lat closed (by simp [all]), k⟩

theorem integral_eq (zero : h ⊥ = 0) (lsc : ∀ a, P a → ∀ C, (∀ t, h (a ⊓ G t) ≤ C) → h a ≤ C) {w : Label L T} (p : ∀ B, P (w B)) {f : T → ℝ} (m : Measurable f)
    (e : ∀ s, w (f ⁻¹' Iic s) = G s) : 0 ≤ᵐ[w.law] f ∧ Integrable f w.law ∧ ∀ B, MeasurableSet B → h (w B) = ∫ x in B, f x ∂w.law := by
  have k s := m (measurableSet_Iic (a := s))
  have null {s} (l : s < 0) : w.law (f ⁻¹' Iic s) = 0 := (w.eq_bot_iff (k s)).1 ((e s).trans (g.bot l))
  have pos : 0 ≤ᵐ[w.law] f := (ae_const_le_iff_forall_lt_measure_zero f 0).2 fun _ => null
  have int s : IntegrableOn f (f ⁻¹' Iic s) w.law := Integrable.of_mem_Icc 0 s m.aemeasurable ((ae_restrict_of_ae pos).and (ae_restrict_mem (k s)))
  have key {B} (b : MeasurableSet B) s : h (w B ⊓ G s) = ∫ x in B ∩ f ⁻¹' Iic s, f x ∂w.law := by
    let F s := ∫ x in B ∩ f ⁻¹' Iic s, f x ∂w.law
    have step {t s} (l : t ≤ s) : t * (rk (w B ⊓ G s) - rk (w B ⊓ G t)) ≤ F s - F t ∧ F s - F t ≤ s * (rk (w B ⊓ G s) - rk (w B ⊓ G t)) := by
      have u : B ∩ f ⁻¹' Iic t ⊆ B ∩ f ⁻¹' Iic s := by gcongr
      have i := (int s).mono_set (inter_subset_right (s := B))
      simp only [← e, ← w.inter b (k _), w.rk_eq (b.inter (k _)), F]
      rw [← measureReal_sdiff u (b.inter (k t)), ← setIntegral_sdiff (b.inter (k t)) i u, mul_comm t, mul_comm s, ← smul_eq_mul, ← smul_eq_mul, ← setIntegral_const,
        ← setIntegral_const]
      exact ⟨setIntegral_mono_on (by simp) (i.mono_set sdiff_subset) ((b.inter (k s)).diff (b.inter (k t))) (by grind),
        setIntegral_mono_on (i.mono_set sdiff_subset) (by simp) ((b.inter (k s)).diff (b.inter (k t))) fun _ h => h.1.2⟩
    have n : min s (-1) < 0 := by simp
    have z : F (min s (-1)) = 0 := setIntegral_measure_zero _ (measure_mono_null inter_subset_right (null n))
    have u := HarderNarasimhanLattice.le_of_increments (f := fun t => h (w B ⊓ G t) - F t) (m := fun t => rk (w B ⊓ G t)) (min_le_left s (-1))
      fun _ _ _ l _ => by linarith [(step l).1, (g.step (p B) l).2]
    have v := HarderNarasimhanLattice.le_of_increments (f := fun t => F t - h (w B ⊓ G t)) (m := fun t => rk (w B ⊓ G t)) (min_le_left s (-1))
      fun _ _ _ l _ => by linarith [(step l).2, (g.step (p B) l).1]
    simp only [z, g.bot n, inf_bot_eq, zero] at u v; change _ = F s; linarith
  have cover μ : AECover μ atTop fun s => f ⁻¹' Iic s := ⟨.of_forall fun x => eventually_ge_atTop (f x), k⟩
  have le B t := g.le (g.lat.inf (p B) (g.mem t)) (p B) inf_le_left
  have i := (cover w.law).integrable_of_integral_bounded_of_nonneg_ae _ int pos (.of_forall fun s => by simpa only [key .univ, univ_inter] using le univ s)
  refine ⟨pos, i, fun B b => le_antisymm (lsc _ (p B) _ fun t => ?_) (le_of_tendsto' ((cover _).integral_tendsto_of_countably_generated i.restrict) fun t => ?_)⟩
  · exact key b t ▸ setIntegral_mono_set i.restrict (ae_restrict_of_ae pos) inter_subset_left.eventuallyLE
  · rw [Measure.restrict_restrict (k t), inter_comm, ← key b]; exact le B t

end GaussianFoundations.Points.Construction.Scale
