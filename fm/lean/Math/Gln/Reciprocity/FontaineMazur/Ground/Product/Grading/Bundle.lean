import Gln.Reciprocity.FontaineMazur.Ground.Product.Grading.JointGrading
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal ENNReal RealInnerProductSpace

namespace FontaineMazurTheory.Grading

variable {L Ω : Type*} [CompleteMetricLattice L] [m : MeasurableSpace Ω] {μ : Measure Ω} {C : Set (Set Ω)}

unseal RealFiltration.instConeAdd in
theorem splits_step_coneAdd {γ : Grading L μ} {x y : RealFiltration L} (hx : ∀ a, γ.Splits (x.step a))
    (hy : ∀ a, γ.Splits (y.step a)) (c : ℝ) : γ.Splits ((x ∔ y).step c) :=
  Splits.iInf fun a => (hx a).sup (hy (c - a))

theorem exists_var (γ : Grading L μ) {f : Ω → ℝ} (hf : Measurable f) {R : ℝ} (bound : ∀ ω, |f ω| ≤ R) :
    ∃ x, γ.jointLaw.Var x f ∧ ∀ a, x.step a = γ {ω | a ≤ f ω} := by
  have meas (a) : MeasurableSet {ω | a ≤ f ω} := hf measurableSet_Ici
  have anti : Antitone fun a => γ {ω | a ≤ f ω} := fun a b h => γ.mono (meas b) (meas a) fun _ => h.trans
  refine ⟨⟨_, anti, fun a => ?_, anti.integrable_mul_of_abs_le (integrable_zero ..) ?_⟩,
    ⟨fun a => γ.event (meas a)⟩, fun _ => rfl⟩
  · refine le_trans (le_iInf fun q : {q : ℚ // q < a} => iInf₂_le (q.1 : ℝ) q.2)
      ((JointLaw.Event.iInf fun q : {q : ℚ // q < a} => γ.event (meas q.1)).le (γ.event (meas a)) fun ω h => ?_)
    exact le_of_forall_rat_lt_imp_le (y := f ω) fun q lt => mem_iInter.1 h ⟨q, lt⟩
  · refine eventually_sup.2 ⟨?_, ?_⟩
    · filter_upwards [eventually_le_atBot 0, eventually_le_atBot (-R)] with a h h'
      simp [layerCakeIntegrand, h, fun ω => h'.trans (abs_le.1 (bound ω)).1]
    · filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop R] with a h h'
      simp [layerCakeIntegrand, h.not_ge, fun ω => ((abs_le.1 (bound ω)).2.trans_lt h').not_ge]

section Generators

variable {Ω' ι : Type*} [MeasurableSpace Ω'] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

theorem prod_eq_generateFrom_sides : (inferInstance : MeasurableSpace (Ω × Ω')) =
    .generateFrom (preimage Prod.fst '' {A | MeasurableSet A} ∪ preimage Prod.snd '' {B | MeasurableSet B}) := by
  rw [← MeasurableSpace.generateFrom_sup_generateFrom, ← MeasurableSpace.comap_generateFrom,
    ← MeasurableSpace.comap_generateFrom]
  simp only [MeasurableSpace.generateFrom_measurableSet]; rfl

theorem eq_of_Iic {μ ν : Measure ℝ} (γ : Grading L μ) (γ' : Grading L ν)
    (h : ∀ a, γ (Iic a) = γ' (Iic a) ∧ γ (Ioi a) = γ' (Ioi a)) ⦃A⦄ (hA : MeasurableSet A) : γ A = γ' A :=
  γ.eq_of_generateFrom (borel_eq_generateFrom_Iic ℝ) γ' (by simpa using h) hA

theorem eq_of_coordinates {μ ν : Measure (∀ i, X i)} (γ : Grading L μ) (γ' : Grading L ν)
    (h : ∀ i ⦃A⦄, MeasurableSet A → γ ((· i) ⁻¹' A) = γ' ((· i) ⁻¹' A)) ⦃A⦄ (hA : MeasurableSet A) : γ A = γ' A :=
  γ.eq_of_generateFrom (pi_eq_generateFrom_coordinateSets X) γ'
    (by rintro _ ⟨i, A, hA, rfl⟩; exact ⟨h i hA, h i hA.compl⟩) hA

theorem eq_of_sides {μ ν : Measure (Ω × Ω')} (γ : Grading L μ) (γ' : Grading L ν)
    (fst : ∀ ⦃A⦄, MeasurableSet A → γ (Prod.fst ⁻¹' A) = γ' (Prod.fst ⁻¹' A))
    (snd : ∀ ⦃B⦄, MeasurableSet B → γ (Prod.snd ⁻¹' B) = γ' (Prod.snd ⁻¹' B)) ⦃A⦄ (hA : MeasurableSet A) : γ A = γ' A :=
  γ.eq_of_generateFrom prod_eq_generateFrom_sides γ'
    (by rintro _ (⟨A, h, rfl⟩ | ⟨A, h, rfl⟩); exacts [⟨fst h, fst (.compl h)⟩, ⟨snd h, snd (.compl h)⟩]) hA

theorem measure_eq_of_eq {ν : Measure Ω} (γ : Grading L μ) (γ' : Grading L ν)
    (h : ∀ ⦃A⦄, MeasurableSet A → γ A = γ' A) : μ = ν :=
  Measure.ext fun _ hA => by rw [γ.measure_eq hA, γ'.measure_eq hA, h hA]

variable {K : Set L} (closed : IsClosed K) (bot : ⊥ ∈ K) (top : ⊤ ∈ K) (sup : SupClosed K) (inf : InfClosed K)
include closed bot top sup inf

theorem mem_of_Iic {μ : Measure ℝ} (γ : Grading L μ) (h : ∀ a, γ (Iic a) ∈ K ∧ γ (Ioi a) ∈ K) ⦃A⦄
    (hA : MeasurableSet A) : γ A ∈ K :=
  γ.mem_of_generateFrom (borel_eq_generateFrom_Iic ℝ) closed bot top sup inf (by simpa using h) hA

theorem mem_of_coordinates {μ : Measure (∀ i, X i)} (γ : Grading L μ)
    (h : ∀ i ⦃A⦄, MeasurableSet A → γ ((· i) ⁻¹' A) ∈ K) ⦃A⦄ (hA : MeasurableSet A) : γ A ∈ K :=
  γ.mem_of_generateFrom (pi_eq_generateFrom_coordinateSets X) closed bot top sup inf
    (by rintro _ ⟨i, A, hA, rfl⟩; exact ⟨h i hA, h i hA.compl⟩) hA

theorem mem_of_sides {μ : Measure (Ω × Ω')} (γ : Grading L μ) (fst : ∀ ⦃A⦄, MeasurableSet A → γ (Prod.fst ⁻¹' A) ∈ K)
    (snd : ∀ ⦃B⦄, MeasurableSet B → γ (Prod.snd ⁻¹' B) ∈ K) ⦃A⦄ (hA : MeasurableSet A) : γ A ∈ K :=
  γ.mem_of_generateFrom prod_eq_generateFrom_sides closed bot top sup inf
    (by rintro _ (⟨A, h, rfl⟩ | ⟨A, h, rfl⟩); exacts [⟨fst h, fst (.compl h)⟩, ⟨snd h, snd (.compl h)⟩]) hA

end Generators

variable {Λ : DepthSpace}

theorem exists_tensor {E F P : Bundle Λ} (t : Tensor E F P) {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Ω'] [Nonempty Ω'] (γ : Grading E.Sub μ)
    (γ' : Grading F.Sub μ') (hE : E.dim = 1 := by simp) (hF : F.dim = 1 := by simp) :
    ∃ Γ : Grading P.Sub (μ.prod μ'), (∀ ⦃A⦄, MeasurableSet A → Γ (Prod.fst ⁻¹' A) = t.left (γ A)) ∧
      (∀ ⦃B⦄, MeasurableSet B → Γ (Prod.snd ⁻¹' B) = t.right (γ' B)) ∧
      ∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → Γ (A ×ˢ B) = t.left (γ A) ⊓ t.right (γ' B) := by
  obtain ⟨Γ, e, -⟩ := exists_prod (γ := γ.read t.left (by simp [hF])) (γ' := γ'.read t.right (by simp [hE]))
    (by simp [hE, hF])
  exact ⟨Γ, fun A hA => by simpa [prod_univ] using e hA .univ, fun B hB => by simpa [univ_prod] using e .univ hB, e⟩

theorem degGE_of_generateFrom {E : Bundle Λ} [E.IsNeutral] (γ : Grading E.Sub μ) (gen : m = .generateFrom C)
    (h : ∀ A ∈ C, (γ A).DegGE 0 ∧ (γ Aᶜ).DegGE 0) ⦃A⦄ (hA : MeasurableSet A) : (γ A).DegGE 0 := by
  have key {S T : E.Sub} (hS : S.DegGE 0) (hT : T.DegGE 0) : (S ⊔ T).DegGE 0 ∧ (S ⊓ T).DegGE 0 := by
    have := liouville hS.1 hT.1 le_rfl
    rw [contact_zero] at this
    refine ⟨⟨hS.1.sup hT.1, ?_⟩, hS.1.inf hT.1, ?_⟩ <;>
      linarith [hS.2, hT.2, Bundle.IsNeutral.deg_nonpos (hS.1.sup hT.1), Bundle.IsNeutral.deg_nonpos (hS.1.inf hT.1)]
  exact γ.mem_of_generateFrom gen (E.isClosed_degGE 0) ⟨.bot, by simp⟩ ⟨.top, by simp⟩
    (fun _ a _ b => (key a b).1) (fun _ a _ b => (key a b).2) h hA

theorem on_of_generateFrom {G : Ground Λ} {ι : Type*} [Countable ι] {s : Set ι} (γ : Grading G.Sub μ)
    (gen : m = .generateFrom C) (h : ∀ A ∈ C, G.IsSupportedOnFactors s (γ A) ∧ G.IsSupportedOnFactors s (γ Aᶜ)) ⦃A⦄ (hA : MeasurableSet A) : G.IsSupportedOnFactors s (γ A) :=
  fun f hf => (γ.read (G.rename f).sub).eq_of_generateFrom gen γ (fun A m => ⟨(h A m).1 f hf, (h A m).2 f hf⟩) hA

end FontaineMazurTheory.Grading
