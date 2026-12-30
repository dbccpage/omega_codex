import Gln.Reciprocity.FontaineMazur.Ground.Product.Grading.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.LatticeJointLawsExist

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal ENNReal RealInnerProductSpace

namespace FontaineMazurTheory

variable {L Ω Ω' : Type*} [CompleteMetricLattice L] [m : MeasurableSpace Ω] [m' : MeasurableSpace Ω']
  {μ ν : Measure Ω} {μ' : Measure Ω'} {C : Set (Set Ω)} {S : L}

theorem induction_on_generators (gen : m = .generateFrom C) {p : Set Ω → Prop} (base : ∀ A ∈ C, p A ∧ p Aᶜ)
    (union : ∀ (ι : Type) [Countable ι] (A : ι → Set Ω), (∀ i, MeasurableSet (A i)) → (∀ i, p (A i)) → p (⋃ i, A i))
    (inter : ∀ (ι : Type) [Countable ι] (A : ι → Set Ω), (∀ i, MeasurableSet (A i)) → (∀ i, p (A i)) → p (⋂ i, A i))
    ⦃A⦄ (hA : MeasurableSet A) : p A := by
  subst gen
  refine (MeasurableSpace.generateFrom_induction C (fun A _ => p A ∧ p Aᶜ) (fun A h _ => base A h) ⟨?_, ?_⟩
    (fun A _ h => by simpa using h.symm) (fun A hA h => ⟨union _ A hA fun i => (h i).1, ?_⟩) A hA).1
  · simpa using union Empty (fun _ => ∅) (by simp) (by simp)
  · simpa using inter Empty (fun _ => ∅) (by simp) (by simp)
  · exact compl_iUnion A ▸ inter _ _ (fun i => (hA i).compl) fun i => (h i).2

def coordinateSets {ι : Type*} (X : ι → Type*) [∀ i, MeasurableSpace (X i)] : Set (Set (∀ i, X i)) :=
  {B | ∃ i A, MeasurableSet A ∧ (· i) ⁻¹' A = B}

theorem pi_eq_generateFrom_coordinateSets {ι : Type*} (X : ι → Type*) [∀ i, MeasurableSpace (X i)] :
    MeasurableSpace.pi = .generateFrom (coordinateSets X) := MeasurableSpace.pi_eq_generateFrom_projections

namespace Grading

variable (γ : Grading L μ)

theorem mem_of_generateFrom (gen : m = .generateFrom C) {K : Set L} (closed : IsClosed K) (bot : ⊥ ∈ K) (top : ⊤ ∈ K)
    (sup : SupClosed K) (inf : InfClosed K) (h : ∀ A ∈ C, γ A ∈ K ∧ γ Aᶜ ∈ K) ⦃A⦄ (hA : MeasurableSet A) : γ A ∈ K :=
  induction_on_generators (p := (γ · ∈ K)) gen h
    (fun _ _ _ hA h => γ.map_iUnion hA ▸ sup.iSup_mem_of_isClosed closed bot h)
    (fun _ _ _ hA h => γ.map_iInter hA ▸ inf.iInf_mem_of_isClosed closed top h) hA

theorem eq_of_generateFrom (gen : m = .generateFrom C) (γ' : Grading L ν) (h : ∀ A ∈ C, γ A = γ' A ∧ γ Aᶜ = γ' Aᶜ)
    ⦃A⦄ (hA : MeasurableSet A) : γ A = γ' A :=
  induction_on_generators (p := fun A => γ A = γ' A) gen h (fun _ _ _ hA h => by simp only [map_iUnion _ hA, h])
    (fun _ _ _ hA h => by simp only [map_iInter _ hA, h]) hA

theorem splits_of_generateFrom (gen : m = .generateFrom C) (h : ∀ A ∈ C, S ≤ S ⊓ γ A ⊔ S ⊓ γ Aᶜ) : γ.Splits S := by
  let p (A) := val S ≤ val (S ⊓ γ A) + val (S ⊓ γ Aᶜ)
  have compl {A} (h : p A) : p Aᶜ := by simpa [p, add_comm] using h
  have two {A B} (hA : MeasurableSet A) (hB : MeasurableSet B) (a : p A) (b : p B) : p (A ∪ B) := by
    have := γ.val_inf_add_val_inf_le (hA.inter hB) S
    simp only [p, compl_union, compl_inter, γ.map_union, γ.map_inter, hA, hB, hA.compl, hB.compl] at a b this ⊢
    linarith [val_inf_supermodular S (γ A) (γ B), val_inf_supermodular S (γ Aᶜ) (γ Bᶜ)]
  have union (ι : Type) [Countable ι] (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (h : ∀ i, p (A i)) :
      p (⋃ i, A i) := by
    classical
    have meas (s : Finset ι) := s.measurableSet_biUnion fun i _ => hA i
    have mono : Monotone fun s : Finset ι => ⋃ i ∈ s, A i := fun _ _ h => biUnion_subset_biUnion_left h
    have fin (s : Finset ι) : p (⋃ i ∈ s, A i) := by
      induction s using Finset.induction with
      | empty => simp [p, val_bot]
      | insert i s _ ih => simpa using two (hA i) (meas s) (h i) ih
    have cont := (lipschitzWith_val_inf S).continuous.tendsto
    change _ ≤ _
    rw [iUnion_eq_iUnion_finset, compl_iUnion, γ.map_iUnion meas, γ.map_iInter fun s => (meas s).compl]
    exact ge_of_tendsto' (((cont _).comp (tendsto_atTop_iSup fun s t h => γ.mono (meas s) (meas t) (mono h))).add
      ((cont _).comp (tendsto_atTop_iInf fun s t h =>
        γ.mono (meas t).compl (meas s).compl (compl_subset_compl.2 (mono h))))) fin
  have base (A) (hA : A ∈ C) : p A := (val_mono (h A hA)).trans (val_sup_le ..)
  exact γ.splits_iff_val.2 <| induction_on_generators (p := p) gen (fun A hA => ⟨base A hA, compl (base A hA)⟩) union
    fun ι _ A hA h => by simpa using compl (union ι _ (fun i => (hA i).compl) fun i => compl (h i))

end Grading

namespace JointLaw

theorem exists_grading (J : JointLaw L μ') {X : Ω' → Ω} (hX : MeasurePreserving X μ' μ) (gen : m = .generateFrom C)
    (h : ∀ A ∈ C, (∃ S, J.Event S (X ⁻¹' A)) ∧ ∃ S, J.Event S (X ⁻¹' Aᶜ)) :
    ∃ γ : Grading L μ, ∀ ⦃A⦄, MeasurableSet A → J.Event (γ A) (X ⁻¹' A) := by
  choose! f hf using induction_on_generators (p := fun A => ∃ S, J.Event S (X ⁻¹' A)) gen h
    (fun _ _ _ _ h => by rw [preimage_iUnion]; exact ⟨_, .iSup fun i => (h i).choose_spec⟩)
    (fun _ _ _ _ h => by rw [preimage_iInter]; exact ⟨_, .iInf fun i => (h i).choose_spec⟩)
  exact ⟨⟨f, fun hA => (hX.measure_preimage hA.nullMeasurableSet).symm.trans (hf hA).measure_eq, (hf .univ).unique .top,
    fun hA hB => (hf (hA.inter hB)).unique ((hf hA).inf (hf hB))⟩, hf⟩

theorem exists_variable [StandardBorelSpace Ω] [Nonempty Ω] (J : JointLaw L μ') (γ : Grading L μ)
    (h : ∀ A, MeasurableSet A → ∃ B, J.Event (γ A) B) :
    ∃ X : Ω' → Ω, Measurable X ∧ ∀ ⦃A⦄, MeasurableSet A → J.Event (γ A) (X ⁻¹' A) := by
  classical
  have compl {A B} (hA : MeasurableSet A) (e : J.Event (γ A) B) : J.Event (γ Aᶜ) Bᶜ := by
    obtain ⟨B', e'⟩ := h _ hA.compl
    refine e'.congr e.1.compl (eventuallyEq_set.2 ?_)
    filter_upwards [((e.inf e').le_iff .bot).1 (γ.isCompl hA).1.le_bot,
      (Event.top.le_iff (e.sup e')).1 (γ.isCompl hA).2.top_le] with ω a b
    exact ⟨fun h h' => a ⟨h', h⟩, Or.resolve_left (b trivial)⟩
  obtain ⟨f, hf, inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Ω
  have emb := hf.measurableEmbedding inj
  have bit (n) : MeasurableSet {ω | f ω n = true} := hf.eval (.singleton true)
  choose B hB using fun n => h _ (bit n)
  let Y (ω n) : Bool := decide (ω ∈ B n)
  have one (n) (s : Set Bool) : J.Event (γ {ω | f ω n ∈ s}) {ω | Y ω n ∈ s} := by
    have e (b) : b ∈ s ↔ (b = true ∧ true ∈ s) ∨ (¬b = true ∧ false ∈ s) := by cases b <;> simp
    simp only [e (f _ _), e (Y _ _)]
    by_cases a : true ∈ s <;> by_cases b : false ∈ s <;>
      simp only [a, b, Y, decide_eq_true_eq, and_true, and_false, or_false, false_or, em]
    exacts [by simpa using Event.top, hB n, compl (bit n) (hB n), by simpa using Event.bot]
  have all := induction_on_generators (p := fun A => J.Event (γ (f ⁻¹' A)) (Y ⁻¹' A))
    (pi_eq_generateFrom_coordinateSets _) (by rintro _ ⟨n, s, -, rfl⟩; exact ⟨one n s, one n sᶜ⟩)
    (fun _ _ _ hA h => by simpa only [preimage_iUnion, γ.map_iUnion fun i => hf (hA i)] using Event.iSup h)
    (fun _ _ _ hA h => by simpa only [preimage_iInter, γ.map_iInter fun i => hf (hA i)] using Event.iInf h)
  refine ⟨emb.invFun ∘ Y, emb.measurable_invFun.comp fun _ hA => (all hA).1, fun A hA => ?_⟩
  have := all (emb.measurable_invFun hA)
  rwa [emb.leftInverse_invFun.preimage_preimage] at this

end JointLaw

theorem exists_isDistributive_centre (K : Sublattice L) : ∃ D : Sublattice L, D.IsDistributive ∧
    ∀ X ∈ K, (∀ S ∈ K, ∀ T ∈ K, Distributes X S T) → X ∈ D := by
  have inf {X Y S T} (hX : ∀ S ∈ K, ∀ T ∈ K, Distributes X S T) (mem : Y ∈ K) (hY : Distributes Y S T) (hS : S ∈ K)
      (hT : T ∈ K) : Distributes (X ⊓ Y) S T := by
    rw [distributes_iff, inf_assoc, hY.inf_sup, (hX _ (K.inf_mem mem hS) _ (K.inf_mem mem hT)).inf_sup, inf_assoc, inf_assoc]
  refine ⟨⟨{X ∈ K | ∀ S ∈ K, ∀ T ∈ K, Distributes X S T}, fun X hX Y hY => ⟨K.sup_mem hX.1 hY.1, fun S hS T hT => ?_⟩,
    fun X hX Y hY => ⟨K.inf_mem hX.1 hY.1, fun S hS T hT => inf hX.2 hY.1 (hY.2 S hS T hT) hS hT⟩⟩,
    fun X hX S hS T hT => (hX.2 S hS.1 T hT.1).inf_sup, fun _ => And.intro⟩
  have e {U} (h : U ∈ K) : (X ⊔ Y) ⊓ U = X ⊓ U ⊔ Y ⊓ U := by
    simpa only [inf_comm] using (hX.2 U h Y hY.1).swap.inf_sup
  rw [distributes_iff, e hS, e hT, e (K.sup_mem hS hT), (hX.2 S hS T hT).inf_sup, (hY.2 S hS T hT).inf_sup,
    sup_sup_sup_comm]

namespace Grading

theorem exists_joint {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    [∀ i, Nonempty (X i)] {μ : ∀ i, Measure (X i)} (γ : ∀ i, Grading L (μ i)) (h : ∀ i j, (γ i).Commute (γ j)) :
    ∃ (ν : Measure (∀ i, X i)) (Γ : Grading L ν), (∀ i ⦃A⦄, MeasurableSet A → Γ ((· i) ⁻¹' A) = γ i A) ∧
      ∀ S, (∀ i, (γ i).Splits S) → Γ.Splits S := by
  obtain ⟨D, distrib, mem⟩ := exists_isDistributive_centre
    ⟨{S | ∀ i, (γ i).Splits S}, fun _ a _ b i => (a i).sup (b i), fun _ a _ b i => (a i).inf (b i)⟩
  obtain ⟨Ω, _, ν, J, hJ⟩ := exists_jointLaw_of_isDistributive distrib
    (mem _ (fun _ => splits_bot _) (by simp [distributes_iff])) (mem _ (fun _ => splits_top _) (by simp [distributes_iff]))
  choose Y meas hY using fun i => J.exists_variable (γ i) fun A hA =>
    hJ _ (mem _ (fun j => h j i hA) fun S hS T hT => (hS i).distributes (hT i) hA)
  obtain ⟨Γ, hΓ⟩ := J.exists_grading (X := fun ω i => Y i ω) ((measurable_pi_iff.2 meas).measurePreserving ν)
    (pi_eq_generateFrom_coordinateSets X) (by rintro _ ⟨i, A, hA, rfl⟩; exact ⟨⟨_, hY i hA⟩, _, hY i hA.compl⟩)
  have e (i) ⦃A⦄ (hA : MeasurableSet A) : Γ ((· i) ⁻¹' A) = γ i A := (hΓ (measurable_pi_apply i hA)).unique (hY i hA)
  refine ⟨_, Γ, e, fun S hS => Γ.splits_of_generateFrom (pi_eq_generateFrom_coordinateSets X) ?_⟩
  rintro _ ⟨i, A, hA, rfl⟩
  rw [← preimage_compl, e i hA, e i hA.compl]
  exact hS i hA

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Ω'] [Nonempty Ω'] {γ : Grading L μ} {γ' : Grading L μ'}

theorem Commute.exists_joint (h : γ.Commute γ') : ∃ (ν : Measure (Ω × Ω')) (Γ : Grading L ν),
    (∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → Γ (A ×ˢ B) = γ A ⊓ γ' B) ∧
      ∀ S, γ.Splits S → γ'.Splits S → Γ.Splits S := by
  have f := ((measurable_prodMk_right (α := Ω) (y := Classical.arbitrary Ω')).measurePreserving μ)
  have g := ((measurable_prodMk_left (β := Ω') (x := Classical.arbitrary Ω)).measurePreserving μ')
  have c : (γ.push f).Commute (γ'.push g) := fun _ hB => (h (g.1 hB)).push f
  obtain ⟨ν, Γ, e, splits⟩ := Grading.exists_joint (L := L) (X := fun _ : Bool => Ω × Ω')
    (μ := Bool.rec (μ.map (·, Classical.arbitrary Ω')) (μ'.map (Prod.mk (Classical.arbitrary Ω))))
    (Bool.rec (γ.push f) (γ'.push g)) (Bool.rec (Bool.rec (commute_self _) c) (Bool.rec c.symm (commute_self _)))
  have p : Measurable fun v : Bool → Ω × Ω' => ((v false).1, (v true).2) := by fun_prop
  refine ⟨_, Γ.push (p.measurePreserving ν), fun A B hA hB => ?_,
    fun S a b => (splits S (Bool.rec (a.push f) (b.push g))).push _⟩
  exact (Γ.map_inter (p.fst hA) (p.snd hB)).trans
    (congrArg₂ (· ⊓ ·) (e false (measurable_fst hA)) (e true (measurable_snd hB)))

theorem exists_prod (h : ∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → val (γ A ⊓ γ' B) = val (γ A) * val (γ' B)) :
    ∃ Γ : Grading L (μ.prod μ'), (∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → Γ (A ×ˢ B) = γ A ⊓ γ' B) ∧
      ∀ S, γ.Splits S → γ'.Splits S → Γ.Splits S := by
  have := γ.isFiniteMeasure
  have := γ'.isFiniteMeasure
  have c : γ.Commute γ' := fun B hB => γ.splits_iff_val.2 fun A hA => by
    have e := γ.splits_top.val_add hA
    simp only [top_inf_eq] at e
    simpa only [inf_comm (γ' B), h hA hB, h hA.compl hB, ← add_mul, e, γ.map_univ, top_inf_eq] using (h .univ hB).le
  obtain ⟨ν, Γ, e, splits⟩ := c.exists_joint
  obtain rfl : μ.prod μ' = ν := Measure.prod_eq fun A B hA hB => by
    rw [Γ.measure_eq (hA.prod hB), e hA hB, h hA hB, ENNReal.ofReal_mul (val_nonneg _), γ.measure_eq hA, γ'.measure_eq hB]
  exact ⟨Γ, e, splits⟩

end Grading

theorem exists_grading_of_isOpposite {x y : RealFiltration L} (h : IsOpposite x y) :
    ∃ γ : Grading L x.law, (∀ a, γ (Ici a) = x.step a) ∧ (∀ a, γ (Iic a) = y.step (-a)) ∧
      ∀ S, EuclideanCone.Splits x y (.indicator S) → γ.Splits S := by
  obtain ⟨Ω, _, μ, J, X, Y, hx, hy⟩ := exists_jointLaw x y
  have low (a) : J.Event (y.step (-a)) (X ⁻¹' Iic a) := ((hx.of_isOpposite hy h).step (-a)).of_iff (by simp)
  have gen := borel_eq_generateFrom_Ici ℝ
  obtain ⟨γ, hγ⟩ := J.exists_grading ⟨hx.measurable, hx.law_eq.symm⟩ gen (by
    rintro _ ⟨a, rfl⟩
    refine ⟨⟨_, hx.step a⟩, _, (JointLaw.Event.iSup fun q : {q : ℚ // q < a} => low q.1).of_iff fun ω => ?_⟩
    rw [mem_iUnion, compl_Ici]
    exact ⟨fun ⟨q, le⟩ => lt_of_le_of_lt (a := X ω) le q.2, fun lt =>
      (exists_rat_btwn (x := X ω) lt).elim fun q h => ⟨⟨q, h.2⟩, h.1.le⟩⟩)
  have up (a) : γ (Ici a) = x.step a := (hγ measurableSet_Ici).unique (hx.step a)
  have down (a) := (hγ measurableSet_Iic).unique (low a)
  refine ⟨γ, up, down, fun S hS => γ.splits_of_generateFrom gen ?_⟩
  rintro _ ⟨a, rfl⟩
  have := RealFiltration.Splitting.Splits.step_le_inf_sup_inf (n := ⟨x, y, h⟩) hS 1 a
  simp only [RealFiltration.step_indicator, zero_lt_one.not_ge, le_refl, if_true, if_false, ← up] at this
  refine this.trans (sup_le_sup_left (inf_le_inf_left _ (iSup₂_le fun b lt => ?_)) _)
  simpa [down] using γ.mono (measurableSet_Iic (a := -b)) measurableSet_Iio (Iic_subset_Iio.2 (neg_lt.1 lt))

end FontaineMazurTheory
