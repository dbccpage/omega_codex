import Gln.GaussianModel.Foundations.Galois.Label.DirectIntegral
import Gln.GaussianModel.Foundations.Galois.ConstantFieldAxioms

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory Filter Topology Set
variable {L Ω Ω' : Lin} {ι : Type} [Finite ι] {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] {S : Set Site} {s : ℝ}

theorem prod_generate : (inferInstance : MeasurableSpace (T × U)) =
    .generateFrom (preimage Prod.fst '' {V | MeasurableSet V} ∪ preimage Prod.snd '' {V | MeasurableSet V}) := by
  rw [← MeasurableSpace.generateFrom_sup_generateFrom, ← MeasurableSpace.comap_generateFrom, ← MeasurableSpace.comap_generateFrom,
    MeasurableSpace.generateFrom_measurableSet, MeasurableSpace.generateFrom_measurableSet]; rfl

theorem exists_threshold (s : ℝ) :
    ∃ k : ℕ → ℕ, ∀ p, 0 ≤ p → p ≤ 1 → Tendsto (fun m => binTail p m (k m)) atTop (𝓝 (if s < p then 1 else 0)) := by
  obtain n | n := lt_or_ge s 0
  · exact ⟨0, fun p h _ => by simp [n.trans_le h]⟩
  have r : Tendsto (fun m : ℕ => √m) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun m => ⌈(s + (√√m)⁻¹) * m⌉₊, fun p h0 h1 => ?_⟩
  split_ifs with l
  · obtain ⟨t, l, l'⟩ := exists_between l
    refine tendsto_binTail_one h0 h1 l' ?_
    filter_upwards [(Real.tendsto_sqrt_atTop.comp r).inv_tendsto_atTop.eventually_le_const (sub_pos.2 l)] with m h
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by gcongr; exact le_sub_iff_add_le'.1 h)
  · refine squeeze_zero (fun _ => binTail_nonneg h0 h1 ..) (fun m => ?_) (Real.tendsto_exp_neg_atTop_nhds_zero.comp r)
    refine (binTail_hoeffding h0 h1 (ε := (√√m)⁻¹) (by positivity) (le_trans (by gcongr; exact not_lt.1 l) (Nat.le_ceil _))).trans ?_
    rw [inv_pow, Real.sq_sqrt (by positivity), mul_assoc, inv_mul_eq_div, Real.div_sqrt]
    exact Real.exp_le_exp.2 (by linarith [Real.sqrt_nonneg m])

namespace Label

section
variable [Ranked L] {w w' : Label L (T × U)}

theorem in_of_coordinates {P : Class L} (c : P.Closed) (h : (w.map Prod.fst).In P) (k : (w.map Prod.snd).In P) : w.In P := by
  refine w.in_of_generators prod_generate c ?_
  rintro _ (⟨V, m : MeasurableSet V, rfl⟩ | ⟨V, m : MeasurableSet V, rfl⟩)
  exacts [by simpa [m] using And.intro (h V) (h Vᶜ), by simpa [m] using And.intro (k V) (k Vᶜ)]

theorem ext_prod (h : w.map Prod.fst = w'.map Prod.fst) (k : w.map Prod.snd = w'.map Prod.snd) : w = w' := by
  refine ext_of_generators prod_generate ?_
  rw [Label.ext_iff] at h k
  rintro _ (⟨V, m : MeasurableSet V, rfl⟩ | ⟨V, m : MeasurableSet V, rfl⟩)
  exacts [by simpa [m] using And.intro (h V) (h Vᶜ), by simpa [m] using And.intro (k V) (k Vᶜ)]

theorem stronglyMeasurable_section (v : Label L U) {W : Set (T × U)} (h : MeasurableSet W) : StronglyMeasurable fun t => v (Prod.mk t ⁻¹' W) := by
  classical
  let P (W : Set (T × U)) := StronglyMeasurable fun t => v (Prod.mk t ⁻¹' W)
  have m {W : Set (T × U)} (h : MeasurableSet W) t : MeasurableSet (Prod.mk t ⁻¹' W) := measurable_prodMk_left h
  have a {V} (h : MeasurableSet V) : P (Prod.fst ⁻¹' V) := by
    have : StronglyMeasurable fun t => if t ∈ V then v univ else v ∅ := .ite h stronglyMeasurable_const stronglyMeasurable_const
    unfold P; convert this using 2
    split_ifs with e <;> simp [preimage, e]
  have b V : P (Prod.snd ⁻¹' V) := stronglyMeasurable_const (b := v V)
  refine (measurable_induction (P := fun W => P W ∧ P Wᶜ) prod_generate ?_ ⟨b ∅, b ∅ᶜ⟩ (fun _ _ q => by simpa using q.symm)
    (fun W W' h h' q q' => ?_) (fun W V k h e q => ?_) h).1
  · rintro _ (⟨V, h, rfl⟩ | ⟨V, h, rfl⟩)
    exacts [⟨a h, a (.compl h)⟩, ⟨b V, b Vᶜ⟩]
  · simpa only [P, compl_union, preimage_union, preimage_inter, v.union (m h _) (m h' _), v.inter (m h.compl _) (m h'.compl _)]
      using! And.intro (q.1.sup q'.1) (q.2.inf q'.2)
  · exact ⟨stronglyMeasurable_of_tendsto atTop (fun n => (q n).1) (tendsto_pi_nhds.2 fun t => v.tendsto (fun n => m (k n) t) (m h t) fun _ => e _),
      stronglyMeasurable_of_tendsto atTop (fun n => (q n).2) (tendsto_pi_nhds.2 fun t => v.tendsto_compl (fun n => m (k n) t) (m h t) fun _ => e _)⟩

end

variable [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω']

section
variable (u : Label L T) (v : Label L U) (i : ∀ V V', Indep (u V) (v V'))

def prod : Label L (T × U) :=
  have k {W : Set (T × U)} (h : MeasurableSet W) : u.HasIntegral (fun t => v (Prod.mk t ⁻¹' W)) _ :=
    ⟨⟨v.stronglyMeasurable_section h, fun _ _ => (i ..).symm⟩, rfl⟩
  { event W := open Classical in if MeasurableSet W then u.integral fun t => v (Prod.mk t ⁻¹' W) else ⊥
    law := u.law.prod v.law
    prob := inferInstance
    union h h' := by
      simpa [h, h'] using (k (h.union h')).unique ((k h).sup (k h')) fun t => v.union (measurable_prodMk_left h) (measurable_prodMk_left h')
    rk_eq h := by
      simp only [h, ite_true, (k h).rk_eq, v.rk_eq (measurable_prodMk_left h), Measure.real, Measure.prod_apply h]
      exact integral_toReal (measurable_measure_prodMk_left h).aemeasurable (by simp)
    junk h := by simp [h] }

@[simp] theorem law_prod : (u.prod v i).law = u.law.prod v.law := rfl

theorem hasIntegral_prod {W} (h : MeasurableSet W) : u.HasIntegral (fun t => v (Prod.mk t ⁻¹' W)) (u.prod v i W) :=
  ⟨⟨v.stronglyMeasurable_section h, fun _ _ => (i ..).symm⟩, by simp [prod, h]⟩

@[simp] theorem prod_fst {m} : (u.prod v i).map Prod.fst m = u := ext fun V h => by
  classical
  simpa [h] using (u.hasIntegral_prod v i (m h)).unique (u.hasIntegral_event h) fun t => by split_ifs with e <;> simp [preimage, e]

@[simp] theorem prod_snd {m} : (u.prod v i).map Prod.snd m = v := ext fun V h => by
  simpa [h] using (u.hasIntegral_prod v i (m h)).unique (hasIntegral_const (X := v V) fun _ => (i ..).symm) fun _ => rfl

variable {u v} in
theorem In.prod {P : Class L} (h : u.In P) (k : v.In P) (c : P.Closed) : (u.prod v i).In P := in_of_coordinates c (by simpa) (by simpa)

end

variable {u : Label Ω T} {u' : Label Ω' U}

theorem HasIntegral.tendsto_sorted {A : T → Ω.Sub Unit} {X R} {g : ℕ → Equiv.Perm Site} (h : u.HasIntegral A X) (c : Copies S R g)
    (o : u.In (On S)) (a : ∀ t, On R (A t)) (s : ℝ) :
    Tendsto (fun m => sorted (fun i => perm (g i) X) m ((exists_threshold s).choose m)) atTop (𝓝 (u {t | s < rk (A t)})) := by
  have e := u.hasIntegral_event (ι := Unit) (measurableSet_lt (measurable_const (a := s)) (continuous_rk.comp_stronglyMeasurable h.measurable).measurable)
  rw [pow_unit] at e
  refine e.tendsto (fun m => .sorted (A := fun t i => perm (g i) (A t)) (fun i => o.fixed (c.fix i) ▸ h.copy (g i)) ..) fun t => ?_
  have l := (exists_threshold s).choose_spec _ (rk_nonneg (A t)) (rk_le_one _)
  rw [tendsto_iff_dist_tendsto_zero]
  split_ifs at l with q
  · simpa [q, dist_of_le, c.rk_sorted (a t)] using l.const_sub 1
  · simpa [q, c.rk_sorted (a t)] using l

theorem exists_event (p : (⊤ : SubField L).HasPackings) (σ : SitedFieldEmbedding L Ω) (τ : SitedFieldEmbedding L Ω') {X : L.Sub ι} {A A'} (h : u.HasIntegral A (σ X))
    (h' : u'.HasIntegral A' (τ X)) (cS : S.Countable) (o : u.In (On S)) (o' : u'.In (On S)) (a : ∀ t, On Sᶜ (A t)) (a' : ∀ t, On Sᶜ (A' t))
    (s : ℝ) : ∃ E, σ E = u {t | s < rk (A t)} ∧ τ E = u' {t | s < rk (A' t)} := by
  cases isEmpty_or_nonempty ι
  · have z {N : Lin} [Ranked N] (X : N.Sub ι) : rk X = 0 := (rk_nonneg X).antisymm' (by simpa using rk_le_card X)
    by_cases n : s < 0
    exacts [⟨⊤, by simp [z, n]⟩, ⟨⊥, by simp [z, n]⟩]
  obtain ⟨R, cR, r⟩ := exists_on_of_separable h.measurable.isSeparable_range
  obtain ⟨R', cR', r'⟩ := exists_on_of_separable h'.measurable.isSeparable_range
  obtain ⟨Φ, q, f⟩ : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ On (S ∪ R ∪ R')ᶜ Φ :=
    let ⟨Φ, q, _⟩ := p ι; let ⟨g, f⟩ := exists_on_compl ((cS.union cR).union cR') Φ; ⟨_, q.perm g, f⟩
  obtain ⟨F, cF, f'⟩ := GaussianFoundations.exists_on Φ
  obtain ⟨g, c, -⟩ := exists_copies ℕ cS (((cR.union cR').union cF).mono (inter_subset_right (s := Sᶜ))) cS (by grind)
  have key {N : Lin} [Tensor N] [Complete N] (σ : SitedFieldEmbedding L N) {B : N.Sub ι} (b : On Sᶜ B) (b' : On (R ∪ R') B) :
      On (Sᶜ ∩ (R ∪ R' ∪ F)) (pack (σ Φ) B) ∧ (s / Nat.card ι < rk (pack (σ Φ) B) ↔ s < rk B) := by
    refine ⟨(On _).pack (σ.on (On.mono (On.inter f f') (by grind))) (On.inter b (On.inl b')), ?_⟩
    rw [(q.hom σ.toHom).rk_pack (On.indep b' (σ.on f) (by grind)), div_lt_div_iff_of_pos_right (by simp)]
  have k t := key σ (a t) (On.inl (r _ ⟨t, rfl⟩))
  have k' t := key τ (a' t) (On.inr (r' _ ⟨t, rfl⟩))
  have fS : On Sᶜ Φ := On.mono f (by grind)
  have l := HasIntegral.tendsto_sorted (A := fun t => pack (σ Φ) (A t)) (X := pack (σ Φ) (σ X))
    (((hasIntegral_on o (σ.on fS)).inf (h.comap _)).map _) c o (fun t => (k t).1) (s / Nat.card ι)
  have l' := HasIntegral.tendsto_sorted (A := fun t => pack (τ Φ) (A' t)) (X := pack (τ Φ) (τ X))
    (((hasIntegral_on o' (τ.on fS)).inf (h'.comap _)).map _) c o' (fun t => (k' t).1) (s / Nat.card ι)
  simp only [(k _).2, (k' _).2] at l l'
  simp only [← Hom.map_pack, ← SitedFieldEmbedding.map_perm, ← Hom.map_sorted] at l l'
  obtain ⟨E, e⟩ := σ.range_apply.1 (σ.range.closed.of_tendsto l (.of_forall fun _ => σ.range_self _))
  rw [← e] at l
  exact ⟨E, e, tendsto_nhds_unique ((τ.continuous.tendsto E).comp (σ.isometry.tendsto_nhds_iff.2 l)) l'⟩

theorem HasIntegral.event_mem {F : SubField Ω} {A : T → Ω.Sub ι} {X} (h : u.HasIntegral A X) (p : F.HasPackings) (x : F X) (cS : S.Countable)
    (o : u.In (On S)) (a : ∀ t, On Sᶜ (A t)) (s : ℝ) : F (u {t | s < rk (A t)}) := by
  obtain ⟨X, rfl⟩ := F.exists_incl x
  obtain ⟨E, e, -⟩ := exists_event (.of_image F.incl (p.mono F.range_incl.ge)) F.incl F.incl h h cS o o a a s
  exact e ▸ F.incl_mem E

end Label
end GaussianFoundations.Galois
