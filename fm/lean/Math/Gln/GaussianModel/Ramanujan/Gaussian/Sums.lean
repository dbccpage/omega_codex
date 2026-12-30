import Gln.GaussianModel.Foundations.Flag.Main
import Gln.GaussianModel.Foundations.Sites.Independence
import Mathlib.MeasureTheory.Group.Convolution

noncomputable section

namespace RamanujanBound.Gauss
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Filter Topology

theorem integral_le_of_strips {T : Type*} [MeasurableSpace T] {μ : Measure T} {φ g : T → ℝ} (m : Measurable φ) (i : Integrable g μ)
    {δ C : ℝ} (pos : 0 < δ) (r : ℝ → ℝ) (b : ∀ a c, r a - r c ≤ C) (h : ∀ a, ∫ x in φ ⁻¹' Ico a (a + δ), g x ∂μ ≤ r a - r (a + δ)) :
    ∫ x, g x ∂μ ≤ C := by
  have k a (n : ℕ) : ∫ x in φ ⁻¹' Ico a (a + n * δ), g x ∂μ ≤ r a - r (a + n * δ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, ← Ico_union_Ico_eq_Ico (b := a + n * δ) (le_add_of_nonneg_right (by positivity)) (by linarith),
        preimage_union, setIntegral_union (Ico_disjoint_Ico_same.preimage _) (m measurableSet_Ico) i.integrableOn i.integrableOn]
      linarith [h (a + n * δ)]
  have t := tendsto_setIntegral_of_monotone (s := fun n : ℕ => φ ⁻¹' Ico (-(n * δ)) (n * δ)) (fun _ => m measurableSet_Ico)
    (fun _ _ _ => preimage_mono (by gcongr)) i.integrableOn
  rw [iUnion_eq_univ_iff.2 fun x => ?_, setIntegral_univ] at t
  · refine le_of_tendsto' t fun n => le_trans ?_ ((k (-(n * δ)) (n + n)).trans (b ..))
    simp [add_mul]
  · obtain ⟨n, h⟩ := exists_nat_gt (|φ x| / δ)
    rw [div_lt_iff₀ pos, abs_lt] at h; exact ⟨n, h.1.le, h.2⟩

variable {L : Lin} [Tensor L] {S T : Set Site} {y z y' z' : GaussianFoundations.Flag (L.Sub Unit)}

theorem integral_rk_le (d : Disjoint S T) (oy : y.In (On T ·)) (oz : z.In (On T ·)) {A : ℝ × ℝ → L.Sub Unit} (o : ∀ p, On S (A p))
    (mono : Monotone A) (i : Integrable (fun p => rk (A p)) (joint y z)) {δ : ℝ} (pos : 0 < δ) {X : L.Sub Unit}
    (h : ∀ a c, A (a + δ, c + δ) ⊓ (y a ⊓ z c) ≤ X) : ∫ p, rk (A p) ∂joint y z ≤ rk X := by
  refine integral_le_of_strips measurable_fst i pos (fun a => rk (X ⊓ y a))
    (fun a c => by linarith [rk_nonneg (X ⊓ y c), rk_mono (inf_le_left : X ⊓ y a ≤ X)]) fun a => ?_
  have ya : y (a + δ) ≤ y a := y.step_le (by linarith)
  let B c := y a ⊓ z c ⊔ y (a + δ)
  have oB c : On T (B c) := (On T).sup ((On T).inf (oy _) (oz _)) (oy _)
  have rB c : rk (B c) = rk (y a ⊓ z c) + rk (y (a + δ)) - rk (y (a + δ) ⊓ z c) := by
    have := rk_sup_add_inf (y a ⊓ z c) (y (a + δ))
    rw [inf_right_comm, inf_eq_right.2 ya] at this; linarith
  refine integral_le_of_strips measurable_snd i.restrict pos (fun c => rk (X ⊓ B c))
    (fun _ _ => sub_le_sub (by gcongr; exact sup_le inf_le_left ya) (by gcongr; exact le_sup_right)) fun c => ?_
  have l : B (c + δ) ≤ B c := sup_le_sup_right (inf_le_inf_left _ (z.step_le (by linarith))) _
  have strip c : (joint y z).real (Ico a (a + δ) ×ˢ Ici c) = rk (y a ⊓ z c) - rk (y (a + δ) ⊓ z c) := by
    rw [← joint_quadrant, ← joint_quadrant, ← measureReal_sdiff (prod_mono_left (Ici_subset_Ici.2 (by linarith))) (by measurability)]
    congr 1; ext; simp only [mem_prod, mem_Ico, mem_Ici, Set.mem_sdiff]; grind
  have box : (joint y z).real (Ico a (a + δ) ×ˢ Ico c (c + δ)) = rk (B c) - rk (B (c + δ)) := by
    have := measureReal_sdiff (μ := joint y z) (prod_mono_right (s := Ico a (a + δ)) (Ici_subset_Ici.2 (show c ≤ c + δ by linarith))) (by measurability)
    rw [strip, strip] at this; rw [rB, rB]
    convert this using 1
    · congr 1; ext; simp only [mem_prod, mem_Ico, mem_Ici, Set.mem_sdiff]; grind
    · ring
  rw [Measure.restrict_restrict (measurable_snd measurableSet_Ico), inter_comm, ← Set.prod_eq]
  refine (setIntegral_mono_on i.integrableOn (integrable_const (rk (A (a + δ, c + δ)))) (by measurability)
    fun p h => rk_mono (mono ⟨h.1.2.le, h.2.2.le⟩)).trans ?_
  have k : A (a + δ, c + δ) ⊓ B c ≤ X ⊓ B c ⊔ B (c + δ) := by
    rw [(On.indep (o _) ((On T).inf (oy a) (oz c)) d).inf_sup (On.indep (o _) (oy _) d)]
    exact sup_le_sup (le_inf (h a c) (inf_le_right.trans le_sup_left)) (inf_le_right.trans le_sup_right)
  have e : exc (A (a + δ, c + δ) ⊓ B c) (B (c + δ)) ≤ exc (X ⊓ B c) (B (c + δ)) := sub_le_sub_right (rk_mono (sup_le k le_sup_right)) _
  simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 l, (On.indep (o _) (oB _) d).rk_inf] at e
  rw [setIntegral_const, box, smul_eq_mul]; linarith

theorem conv_real {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {E : Set (ℝ × ℝ)} (m : MeasurableSet E) :
    Integrable (fun q => μ.real {p | p + q ∈ E}) ν ∧ (μ ∗ ν).real E = ∫ q, μ.real {p | p + q ∈ E} ∂ν := by
  have k : MeasurableSet ((fun x : _ × _ => x.1 + x.2) ⁻¹' E) := measurable_add m
  have i : Integrable (((fun x : _ × _ => x.1 + x.2) ⁻¹' E).indicator (1 : (ℝ × ℝ) × ℝ × ℝ → ℝ)) (μ.prod ν) := (integrable_const _).indicator k
  have e q : ∫ p, ((fun x : _ × _ => x.1 + x.2) ⁻¹' E).indicator (1 : (ℝ × ℝ) × ℝ × ℝ → ℝ) (p, q) ∂μ = μ.real {p | p + q ∈ E} :=
    integral_indicator_one (measurable_add_const q m)
  simp only [← e]
  exact ⟨i.integral_prod_right, by rw [← integral_prod_symm _ i, integral_indicator_one k, Measure.conv, map_measureReal_apply measurable_add m]⟩

variable [Complete L]

theorem joint_add_add (d : Disjoint S T) (oy : y.In (On S ·)) (oz : z.In (On S ·)) (oy' : y'.In (On T ·)) (oz' : z'.In (On T ·)) :
    joint (y + y') (z + z') = joint y z ∗ joint y' z' := by
  refine joint_eq _ _ fun s t => ?_
  have m1 s : MeasurableSet {p : ℝ × ℝ | s ≤ p.1} := measurable_fst measurableSet_Ici
  have m2 s : MeasurableSet {p : ℝ × ℝ | s ≤ p.2} := measurable_snd measurableSet_Ici
  have lim (w : GaussianFoundations.Flag (L.Sub Unit)) s : Tendsto (fun δ => w (s - δ)) (𝓝[>] 0) (𝓝 (w s)) :=
    (w.tendsto_lt s).comp (tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_left s).tendsto' 0 s (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall (by simp)⟩)
  have meet : (joint y z ∗ joint y' z').real ({p | s ≤ p.1} ∩ {p | t ≤ p.2}) ≤ rk ((y + y') s ⊓ (z + z') t) := by
    have e := conv_real (μ := joint y z) (ν := joint y' z') ((m1 s).inter (m2 t))
    simp only [mem_inter_iff, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, ← sub_le_iff_le_add, joint_and] at e
    refine ge_of_tendsto (tendsto_rk ((lim _ s).inf_nhds (lim _ t))) (eventually_nhdsWithin_of_forall fun δ pos => e.2.trans_le ?_)
    refine integral_rk_le d oy' oz' (fun _ => (On S).inf (oy _) (oz _)) (fun _ _ ⟨_, _⟩ => by dsimp only; gcongr) e.1 pos fun a c => ?_
    rw [inf_inf_inf_comm]; exact inf_le_inf (inf_le_add _ _ (by simp; linarith)) (inf_le_add _ _ (by simp; linarith))
  have join : (joint y z ∗ joint y' z').real ({p | s ≤ p.1} ∪ {p | t ≤ p.2}) ≤ rk ((y + y') s ⊔ (z + z') t) := by
    have e := conv_real (μ := joint y z) (ν := joint y' z') ((m1 s).union (m2 t))
    simp only [mem_union, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, ← sub_le_iff_le_add, joint_or] at e
    refine ge_of_tendsto (tendsto_rk ((lim _ s).sup_nhds (lim _ t))) (eventually_nhdsWithin_of_forall fun δ pos => e.2.trans_le ?_)
    refine integral_rk_le d oy' oz' (fun _ => (On S).sup (oy _) (oz _)) (fun _ _ ⟨_, _⟩ => by dsimp only; gcongr) e.1 pos fun a c => ?_
    have o := (On T).inf (oy' a) (oz' c)
    rw [(On.indep (oy _) o d).sup_inf (On.indep (oz _) o d)]
    exact sup_le_sup ((inf_le_inf_left _ inf_le_left).trans (inf_le_add _ _ (by simp; linarith)))
      ((inf_le_inf_left _ inf_le_right).trans (inf_le_add _ _ (by simp; linarith)))
  have law {y y' : GaussianFoundations.Flag (L.Sub Unit)} (o : y.In (On S ·)) (o' : y'.In (On T ·)) : (y + y').law = y.law ∗ y'.law := by
    rw [law_add, joint_eq_prod fun s t => (On.indep (o s) (o' t) d).rk_inf]; rfl
  have e1 : (joint y z ∗ joint y' z').real {p | s ≤ p.1} = rk ((y + y') s) := by
    rw [← law_Ici, law oy oy', ← joint_fst y z, ← joint_fst y' z']
    exact (map_measureReal_apply measurable_fst measurableSet_Ici).symm.trans
      (congrArg (Measure.real · (Ici s)) (Measure.map_conv_addMonoidHom (.fst ℝ ℝ) measurable_fst))
  have e2 : (joint y z ∗ joint y' z').real {p | t ≤ p.2} = rk ((z + z') t) := by
    rw [← law_Ici, law oz oz', ← joint_snd y z, ← joint_snd y' z']
    exact (map_measureReal_apply measurable_snd measurableSet_Ici).symm.trans
      (congrArg (Measure.real · (Ici t)) (Measure.map_conv_addMonoidHom (.snd ℝ ℝ) measurable_snd))
  refine meet.antisymm ?_
  linarith [rk_sup_add_inf ((y + y') s) ((z + z') t), measureReal_union_add_inter (μ := joint y z ∗ joint y' z') (s := {p | s ≤ p.1}) (m2 t)]

end RamanujanBound.Gauss
