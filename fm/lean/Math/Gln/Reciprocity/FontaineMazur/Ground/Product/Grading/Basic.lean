import Gln.Reciprocity.FontaineMazur.Ground.Product.Grading.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal ENNReal RealInnerProductSpace
open scoped symmDiff

namespace FontaineMazurTheory.Grading

variable {L M Ω Ω' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice M] [MeasurableSpace Ω]
  [MeasurableSpace Ω'] {μ ν : Measure Ω} {μ' : Measure Ω'} (γ : Grading L μ) {A B : Set Ω} {S T : L}

include γ in
theorem isFiniteMeasure : IsFiniteMeasure μ := ⟨by simp [γ.measure_eq .univ]⟩

theorem val_eq (hA : MeasurableSet A) : val (γ A) = μ.real A := by
  simp [Measure.real, γ.measure_eq hA, val_nonneg]

@[simp] theorem map_empty : γ ∅ = ⊥ := eq_bot_of_val_nonpos (by simp [γ.val_eq])

theorem mono (hA : MeasurableSet A) (hB : MeasurableSet B) (le : A ⊆ B) : γ A ≤ γ B := by
  rw [← inf_eq_left, ← γ.map_inter hA hB, inter_eq_left.2 le]

theorem map_union (hA : MeasurableSet A) (hB : MeasurableSet B) : γ (A ∪ B) = γ A ⊔ γ B := by
  have := γ.isFiniteMeasure
  refine (eq_of_le_of_val_le
    (sup_le (γ.mono hA (hA.union hB) subset_union_left) (γ.mono hB (hA.union hB) subset_union_right)) ?_).symm
  have e := val_sup_add_val_inf (γ A) (γ B)
  rw [← γ.map_inter hA hB, γ.val_eq hA, γ.val_eq hB, γ.val_eq (hA.inter hB), ← measureReal_union_add_inter hB] at e
  linarith [γ.val_eq (hA.union hB)]

protected theorem disjoint (hA : MeasurableSet A) (hB : MeasurableSet B) (h : Disjoint A B) : Disjoint (γ A) (γ B) := by
  rw [disjoint_iff, ← γ.map_inter hA hB, h.inter_eq, map_empty]

protected theorem isCompl (hA : MeasurableSet A) : IsCompl (γ A) (γ Aᶜ) :=
  ⟨γ.disjoint hA hA.compl disjoint_compl_right, by simp [codisjoint_iff, ← γ.map_union hA hA.compl]⟩

def jointLaw : JointLaw L μ where
  Rel S A := MeasurableSet A ∧ γ A = S
  measurableSet h := h.1
  measure_eq h := h.2 ▸ γ.measure_eq h.1
  bot := by simp
  top := by simp
  sup h h' := ⟨h.1.union h'.1, by rw [γ.map_union h.1 h'.1, h.2, h'.2]⟩
  inf h h' := ⟨h.1.inter h'.1, by rw [γ.map_inter h.1 h'.1, h.2, h'.2]⟩

theorem event (hA : MeasurableSet A) : γ.jointLaw.Event (γ A) A := .of_rel ⟨hA, rfl⟩

theorem eq_of_event (h : γ.jointLaw.Event S A) : γ A = S := (γ.event h.1).unique h

theorem relVal_eq (hA : MeasurableSet A) (hB : MeasurableSet B) : relVal (γ A) (γ B) = μ.real (A \ B) :=
  (γ.event hA).relVal_eq (γ.event hB)

theorem dist_eq (hA : MeasurableSet A) (hB : MeasurableSet B) : dist (γ A) (γ B) = μ.real (A ∆ B) :=
  (γ.event hA).dist_eq (γ.event hB)

theorem le_iff (hA : MeasurableSet A) (hB : MeasurableSet B) : γ A ≤ γ B ↔ A ≤ᵐ[μ] B :=
  (γ.event hA).le_iff (γ.event hB)

theorem congr_ae (hA : MeasurableSet A) (hB : MeasurableSet B) (e : A =ᵐ[μ] B) : γ A = γ B :=
  γ.eq_of_event ((γ.event hB).congr hA e.symm)

theorem map_iUnion {ι : Sort*} [Countable ι] {A : ι → Set Ω} (h : ∀ i, MeasurableSet (A i)) :
    γ (⋃ i, A i) = ⨆ i, γ (A i) := γ.eq_of_event (.iSup fun i => γ.event (h i))

theorem map_iInter {ι : Sort*} [Countable ι] {A : ι → Set Ω} (h : ∀ i, MeasurableSet (A i)) :
    γ (⋂ i, A i) = ⨅ i, γ (A i) := γ.eq_of_event (.iInf fun i => γ.event (h i))

theorem map_biUnion {ι : Type*} {s : Finset ι} {A : ι → Set Ω} (h : ∀ i ∈ s, MeasurableSet (A i)) :
    γ (⋃ i ∈ s, A i) = s.sup fun i => γ (A i) := γ.eq_of_event (.finsetSup fun i hi => γ.event (h i hi))

@[simps] def ofDisjoint (f : Set Ω → L) (measure_eq : ∀ {A}, MeasurableSet A → μ A = .ofReal (val (f A)))
    (top : f univ = ⊤) (mono : ∀ {A B}, MeasurableSet A → MeasurableSet B → A ⊆ B → f A ≤ f B)
    (disjoint : ∀ {A}, MeasurableSet A → Disjoint (f A) (f Aᶜ)) : Grading L μ where
  toFun := f
  measure_eq := measure_eq
  map_univ := top
  map_inter {A B} hA hB := by
    have : IsFiniteMeasure μ := ⟨by simp [measure_eq .univ]⟩
    have e {A} (h : MeasurableSet A) : val (f A) = μ.real A := by simp [Measure.real, measure_eq h, val_nonneg]
    refine eq_of_le_of_val_le
      (le_inf (mono (hA.inter hB) hA inter_subset_left) (mono (hA.inter hB) hB inter_subset_right)) ?_
    have h := val_sup_add_val_inf (f A ⊓ f B) (f (A \ B))
    rw [((disjoint hB).mono inf_le_right (mono (hA.diff hB) hB.compl fun _ h => h.2)).eq_bot, val_bot] at h
    linarith [val_mono (sup_le (inf_le_left (b := f B)) (mono (hA.diff hB) hA fun _ h => h.1)), e hA,
      e (hA.diff hB), e (hA.inter hB), measureReal_inter_add_sdiff (μ := μ) (s := A) hB]

@[simps] def push {f : Ω → Ω'} (hf : MeasurePreserving f μ μ') : Grading L μ' where
  toFun B := γ (f ⁻¹' B)
  measure_eq hB := (hf.measure_preimage hB.nullMeasurableSet).symm.trans (γ.measure_eq (hf.1 hB))
  map_univ := γ.map_univ
  map_inter hA hB := γ.map_inter (hf.1 hA) (hf.1 hB)

@[simps] def read (f : BoundedLatticeHom L M) (h : ∀ S, val (f S) = val S := by simp) : Grading M μ where
  toFun A := f (γ A)
  measure_eq hA := by rw [h, γ.measure_eq hA]
  map_univ := by simp
  map_inter hA hB := by simp [γ.map_inter hA hB]

theorem val_inf_sup_inf (hA : MeasurableSet A) (hB : MeasurableSet B) (h : Disjoint A B) (S T : L) :
    val (S ⊓ γ A ⊔ T ⊓ γ B) = val (S ⊓ γ A) + val (T ⊓ γ B) := by
  rw [← val_sup_add_val_inf, ((γ.disjoint hA hB h).mono (inf_le_right (a := S)) inf_le_right).eq_bot, val_bot, add_zero]

theorem val_inf_add_val_inf_le (hA : MeasurableSet A) (S : L) : val (S ⊓ γ A) + val (S ⊓ γ Aᶜ) ≤ val S :=
  γ.val_inf_sup_inf hA hA.compl disjoint_compl_right S S ▸ val_mono (sup_le inf_le_left inf_le_left)

theorem splits_iff_val : γ.Splits S ↔ ∀ ⦃A⦄, MeasurableSet A → val S ≤ val (S ⊓ γ A) + val (S ⊓ γ Aᶜ) :=
  forall₂_congr fun _ hA => γ.val_inf_sup_inf hA hA.compl disjoint_compl_right S S ▸
    ⟨fun h => val_mono h, fun h => (eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) h).ge⟩

theorem splits_of_distributes (h : ∀ ⦃A⦄, MeasurableSet A → Distributes S (γ A) (γ Aᶜ)) : γ.Splits S :=
  fun _ hA => by rw [← (h hA).inf_sup, (γ.isCompl hA).sup_eq_top, inf_top_eq]

theorem splits_self (hB : MeasurableSet B) : γ.Splits (γ B) := fun A hA =>
  (γ.event hB).le (((γ.event hB).inf (γ.event hA)).sup ((γ.event hB).inf (γ.event hA.compl))) (by simp)

@[simp] theorem splits_bot : γ.Splits ⊥ := fun _ _ => bot_le

@[simp] theorem splits_top : γ.Splits ⊤ := γ.map_univ ▸ γ.splits_self .univ

theorem isClosed_splits : IsClosed {S | γ.Splits S} := by
  simp only [Splits, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

variable {γ}

namespace Splits

theorem val_add (h : γ.Splits S) (hA : MeasurableSet A) : val (S ⊓ γ A) + val (S ⊓ γ Aᶜ) = val S :=
  (γ.val_inf_add_val_inf_le hA S).antisymm (γ.splits_iff_val.1 h hA)

theorem inf_sup_inf (h : γ.Splits S) (hA : MeasurableSet A) : S ⊓ γ A ⊔ S ⊓ γ Aᶜ = S :=
  (sup_le inf_le_left inf_le_left).antisymm (h hA)

private theorem sup_inf_distributes (hS : γ.Splits S) (hT : γ.Splits T) :
    γ.Splits (S ⊔ T) ∧ γ.Splits (S ⊓ T) ∧ ∀ ⦃A⦄, MeasurableSet A → Distributes (γ A) S T := by
  simp only [splits_iff_val, distributes_iff_val, ← forall_and]
  intro A hA
  have h₁ := val_inf_supermodular (γ A) S T
  have h₂ := val_inf_supermodular (γ Aᶜ) S T
  simp only [inf_comm (γ _)] at h₁ h₂ ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hS.val_add hA, hT.val_add hA, γ.val_inf_add_val_inf_le hA (S ⊔ T),
    γ.val_inf_add_val_inf_le hA (S ⊓ T), val_sup_add_val_inf S T]

theorem sup (hS : γ.Splits S) (hT : γ.Splits T) : γ.Splits (S ⊔ T) := (hS.sup_inf_distributes hT).1

theorem inf (hS : γ.Splits S) (hT : γ.Splits T) : γ.Splits (S ⊓ T) := (hS.sup_inf_distributes hT).2.1

theorem distributes (hS : γ.Splits S) (hT : γ.Splits T) (hA : MeasurableSet A) : Distributes (γ A) S T :=
  (hS.sup_inf_distributes hT).2.2 hA

protected theorem iSup {ι : Sort*} {S : ι → L} (h : ∀ i, γ.Splits (S i)) : γ.Splits (⨆ i, S i) :=
  SupClosed.iSup_mem_of_isClosed (K := {S | γ.Splits S}) (fun _ h _ => sup h) γ.isClosed_splits γ.splits_bot h

protected theorem iInf {ι : Sort*} {S : ι → L} (h : ∀ i, γ.Splits (S i)) : γ.Splits (⨅ i, S i) :=
  InfClosed.iInf_mem_of_isClosed (K := {S | γ.Splits S}) (fun _ h _ => inf h) γ.isClosed_splits γ.splits_top h

theorem sup_inf (hS : γ.Splits S) (hT : γ.Splits T) (hA : MeasurableSet A) :
    (S ⊔ T) ⊓ γ A = S ⊓ γ A ⊔ T ⊓ γ A := by simpa only [inf_comm] using (hS.distributes hT hA).inf_sup

theorem inf_union (h : γ.Splits S) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    S ⊓ γ (A ∪ B) = S ⊓ γ A ⊔ S ⊓ γ B := by
  rw [γ.map_union hA hB, (h.distributes (γ.splits_self hB) hA).swap.inf_sup]

theorem val_inf_union (h : γ.Splits S) (hA : MeasurableSet A) (hB : MeasurableSet B) (d : Disjoint A B) :
    val (S ⊓ γ (A ∪ B)) = val (S ⊓ γ A) + val (S ⊓ γ B) := by
  rw [h.inf_union hA hB, γ.val_inf_sup_inf hA hB d]

theorem val_inf_biUnion (h : γ.Splits S) {ι : Type*} {s : Finset ι} {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (d : Pairwise fun i j => Disjoint (A i) (A j)) :
    val (S ⊓ γ (⋃ i ∈ s, A i)) = ∑ i ∈ s, val (S ⊓ γ (A i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [val_bot]
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, ← ih, h.val_inf_union (hA i)
      (s.measurableSet_biUnion fun i _ => hA i) (disjoint_iUnion₂_right.2 fun j hj => d (by grind))]

theorem hasSum_val_inf (h : γ.Splits S) {ι : Type*} [Countable ι] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (d : Pairwise fun i j => Disjoint (A i) (A j)) :
    HasSum (fun i => val (S ⊓ γ (A i))) (val (S ⊓ γ (⋃ i, A i))) := by
  rw [γ.map_iUnion hA, iSup_eq_iSup_finset]
  refine (((lipschitzWith_val_inf S).continuous.tendsto _).comp
    (tendsto_atTop_iSup fun _ _ h => biSup_mono h)).congr fun s => ?_
  rw [← h.val_inf_biUnion hA d, γ.map_biUnion fun i _ => hA i, Finset.sup_eq_iSup]; rfl

theorem exists_density (h : γ.Splits S) : ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, f ω ∈ Icc 0 1) ∧
    ∀ ⦃A⦄, MeasurableSet A → val (S ⊓ γ A) = ∫ ω in A, f ω ∂μ := by
  have := γ.isFiniteMeasure
  let ν : Measure Ω := .ofMeasurable (fun A _ => .ofReal (val (S ⊓ γ A))) (by simp [val_bot]) fun A hA d => by
    rw [← (h.hasSum_val_inf hA d).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => val_nonneg _) (h.hasSum_val_inf hA d).summable]
  have e {A} (hA : MeasurableSet A) : ν A = .ofReal (val (S ⊓ γ A)) := Measure.ofMeasurable_apply A hA
  have le : ν ≤ μ := Measure.le_iff.2 fun A hA => by
    rw [e hA, γ.measure_eq hA]; exact ENNReal.ofReal_le_ofReal (val_mono inf_le_right)
  have := isFiniteMeasure_of_le μ le
  refine ⟨fun ω => min (ν.rnDeriv μ ω).toReal 1, by fun_prop, by simp, fun A hA => ?_⟩
  rw [← ENNReal.toReal_ofReal (val_nonneg _), ← e hA, ← Measure.real,
    ← Measure.setIntegral_toReal_rnDeriv le.absolutelyContinuous]
  exact setIntegral_congr_ae hA ((Measure.rnDeriv_le_one_of_le le).mono fun ω h _ =>
    (min_eq_left (ENNReal.toReal_mono ENNReal.one_ne_top h)).symm)

theorem push (h : γ.Splits S) {f : Ω → Ω'} (hf : MeasurePreserving f μ μ') : (γ.push hf).Splits S :=
  fun _ hB => h (hf.1 hB)

theorem read (h : γ.Splits S) (f : BoundedLatticeHom L M) (hf : ∀ S, val (f S) = val S) :
    (γ.read f hf).Splits (f S) := fun _ hA => by simpa using OrderHomClass.mono f (h hA)

end Splits

theorem commute_self (γ : Grading L μ) : γ.Commute γ := fun _ => γ.splits_self

theorem Commute.symm {γ' : Grading L μ'} (h : γ.Commute γ') : γ'.Commute γ := fun _ hA =>
  γ'.splits_of_distributes fun _ hB => (h hB).distributes (h hB.compl) hA

theorem splits_right {Λ : DepthSpace} {E F P : Bundle Λ} (t : Tensor E F P) {γ : Grading P.Sub μ}
    (h : ∀ ⦃A⦄, MeasurableSet A → γ A ∈ range t.left) (T : F.Sub) : γ.Splits (t.right T) :=
  γ.splits_of_distributes fun _ hA => by
    obtain ⟨S, e⟩ := h hA
    obtain ⟨S', e'⟩ := h hA.compl
    exact e ▸ e' ▸ t.distributes_right ..

theorem splits_of_on {Λ : DepthSpace} {G : Ground Λ} {ι : Type*} [Countable ι] {s : Set ι} {γ : Grading G.Sub μ}
    (h : ∀ ⦃A⦄, MeasurableSet A → G.IsSupportedOnFactors s (γ A)) {T : G.Sub} (hT : G.IsSupportedOnFactors sᶜ T) : γ.Splits T :=
  hT.right ▸ splits_right (G.split s) (fun _ hA => ⟨_, (h hA).left⟩) T

end FontaineMazurTheory.Grading
