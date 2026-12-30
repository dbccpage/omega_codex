import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Branches.CompactSpaceLemmas
import Gln.Reciprocity.FontaineMazur.Ground.Product.Grading.Bundle
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy.Branches

theorem relVal_sup_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a b c : L) : relVal (a ⊔ b) c ≤ relVal a c + relVal b c := by
  have := relVal_inf_add_relVal_sup_le a c b c
  rw [sup_idem] at this
  linarith [relVal_nonneg (a ⊓ b) (c ⊓ c)]

theorem relVal_le_dist' {L : Type*} [Lattice L] [MetricLattice L] (a b : L) : relVal a b ≤ dist a b := by
  linarith [dist_eq_relVal_add_relVal a b, relVal_nonneg b a]

@[fun_prop] theorem continuous_relVal_comp {L Y : Type*} [Lattice L] [MetricLattice L] [TopologicalSpace Y] {f g : Y → L}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y => relVal (f y) (g y) := continuous_relVal.comp (hf.prodMk hg)

variable {Λ : DepthSpace} {G : Ground Λ} {ι : Type*} [Countable ι] {s : Set ι} {S T T' W W' : G.Sub}

theorem val_top_ground : val (⊤ : G.Sub) = 1 := G.dim_eq

theorem val_le_one' (S : G.Sub) : val S ≤ 1 := (val_mono le_top).trans_eq val_top_ground

theorem relVal_top_left (S : G.Sub) : relVal ⊤ S = 1 - val S := by rw [relVal_of_ge le_top, val_top_ground]

theorem relVal_bot_right (S : G.Sub) : relVal S ⊥ = val S := by simp [relVal_of_ge bot_le, CompleteMetricLattice.val_bot]

theorem relVal_inf_inf_of_on (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors sᶜ T) (hT' : G.IsSupportedOnFactors sᶜ T') : relVal (S ⊓ T) (S ⊓ T') = val S * relVal T T' := by
  rw [relVal, ← inf_inf_distrib_left, hS.val_inf hT, hS.val_inf (hT.inf hT'), relVal, mul_sub]

theorem dist_inf_inf_of_on (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors sᶜ T) (hT' : G.IsSupportedOnFactors sᶜ T') : dist (S ⊓ T) (S ⊓ T') = val S * dist T T' := by
  simp only [dist_eq_relVal_add_relVal, relVal_inf_inf_of_on hS hT hT', relVal_inf_inf_of_on hS hT' hT, mul_add]

theorem relVal_sup_sup_of_on (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors sᶜ T) (hT' : G.IsSupportedOnFactors sᶜ T') :
    relVal (S ⊔ T) (S ⊔ T') = (1 - val S) * relVal T T' := by
  rw [relVal_eq_val_sup_sub, ← sup_sup_distrib_left, hS.val_sup hT', hS.val_sup (hT.sup hT'), relVal_eq_val_sup_sub]; ring

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {ζ : Grading G.Sub μ} {w w' : X → G.Sub} {Ω : Set X}

structure IsIntegral (s : Set ι) (ζ : Grading G.Sub μ) (W : G.Sub) (w : X → G.Sub) : Prop where
  grading_on : ∀ Ω, G.IsSupportedOnFactors s (ζ Ω)
  on : ∀ x, G.IsSupportedOnFactors sᶜ (w x)
  continuous : Continuous w
  bound : ∃ C : ℝ, ∀ {Ω x r}, MeasurableSet Ω → 0 ≤ r → Ω ⊆ Metric.closedBall x r →
    relVal (ζ Ω ⊓ w x) W ≤ C * r * μ.real Ω ∧ relVal W (ζ Ωᶜ ⊔ w x) ≤ C * r * μ.real Ω

namespace IsIntegral

theorem const (hζ : ∀ Ω, G.IsSupportedOnFactors s (ζ Ω)) (h : G.IsSupportedOnFactors sᶜ T) : IsIntegral s ζ T fun _ => T :=
  ⟨hζ, fun _ => h, continuous_const, 0, fun _ _ _ => by simp [relVal_nonpos_iff]⟩

theorem sup_and_inf (h : IsIntegral s ζ W w) (h' : IsIntegral s ζ W' w') :
    IsIntegral s ζ (W ⊔ W') (fun x => w x ⊔ w' x) ∧ IsIntegral s ζ (W ⊓ W') fun x => w x ⊓ w' x := by
  obtain ⟨C, b⟩ := h.bound
  obtain ⟨C', b'⟩ := h'.bound
  have key (a b a' b' : G.Sub) : relVal (a ⊔ a') (b ⊔ b') ≤ relVal a b + relVal a' b' ∧
      relVal (a ⊓ a') (b ⊓ b') ≤ relVal a b + relVal a' b' := by
    constructor <;>
      linarith [relVal_inf_add_relVal_sup_le a b a' b', relVal_nonneg (a ⊓ a') (b ⊓ b'), relVal_nonneg (a ⊔ a') (b ⊔ b')]
  have d (Ω x) := (h.grading_on Ω).distributes (h.on x) (h'.on x)
  refine ⟨⟨h.1, fun x => (h.on x).sup (h'.on x), h.3.sup h'.3, C + C', fun {Ω x r} m n sub => ?_⟩,
    ⟨h.1, fun x => (h.on x).inf (h'.on x), h.3.inf h'.3, C + C', fun {Ω x r} m n sub => ?_⟩⟩ <;>
    obtain ⟨_, _⟩ := b m n sub <;> obtain ⟨_, _⟩ := b' m n sub
  · rw [(d Ω x).inf_sup, sup_sup_distrib_left (ζ Ωᶜ)]
    constructor <;> refine (key ..).1.trans ?_ <;> linarith
  · rw [(d Ωᶜ x).sup_inf, inf_inf_distrib_left (ζ Ω)]
    constructor <;> refine (key ..).2.trans ?_ <;> linarith

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

theorem relVal_inf_le (h : IsIntegral s ζ W w) (hT : G.IsSupportedOnFactors sᶜ T) (hΩ : MeasurableSet Ω) :
    relVal (ζ Ω ⊓ T) W ≤ ∫ x in Ω, relVal T (w x) ∂μ := by
  obtain ⟨C, b⟩ := h.bound
  refine le_setIntegral_of_local (m := fun Ω => relVal (ζ Ω ⊓ T) W) (C := C) (continuous_relVal_comp continuous_const h.3)
    (by simp [relVal_nonpos_iff]) (fun {A B} hA hB _ => ?_) (fun {A x r} m n sub => ?_) hΩ
  · simp only [inf_comm _ T]
    rw [(Grading.splits_of_on (fun _ _ => h.1 _) hT).inf_union hA hB]
    exact relVal_sup_le_add ..
  · have := relVal_triangle (ζ A ⊓ T) (ζ A ⊓ w x) W
    rw [relVal_inf_inf_of_on (h.1 A) hT (h.on x), ζ.val_eq m] at this
    linarith [(b m n sub).1]

theorem relVal_sup_le (h : IsIntegral s ζ W w) (hT : G.IsSupportedOnFactors sᶜ T) (hΩ : MeasurableSet Ω) :
    relVal W (ζ Ωᶜ ⊔ T) ≤ ∫ x in Ω, relVal (w x) T ∂μ := by
  obtain ⟨C, b⟩ := h.bound
  refine le_setIntegral_of_local (m := fun Ω => relVal W (ζ Ωᶜ ⊔ T)) (C := C) (continuous_relVal_comp h.3 continuous_const)
    (by simp [relVal_nonpos_iff]) (fun {A B} hA hB _ => ?_) (fun {A x r} m n sub => ?_) hΩ
  · simp only [sup_comm _ T]
    rw [compl_union, ζ.map_inter hA.compl hB.compl, (hT.distributes (by simpa using h.1 _) (by simpa using h.1 _)).sup_inf]
    exact MetricLattice.relVal_inf_le ..
  · have := relVal_triangle W (ζ Aᶜ ⊔ w x) (ζ Aᶜ ⊔ T)
    rw [relVal_sup_sup_of_on (h.1 _) (h.on x) hT, ζ.val_eq m.compl, probReal_compl_eq_one_sub m] at this
    linarith [(b m n sub).2]

theorem relVal_inf_le_of_forall {ε : ℝ} (h : IsIntegral s ζ W w) (hT : G.IsSupportedOnFactors sᶜ T) (hΩ : MeasurableSet Ω) (nonneg : 0 ≤ ε)
    (le : ∀ x ∈ Ω, relVal T (w x) ≤ ε) : relVal (ζ Ω ⊓ T) W ≤ ε :=
  (h.relVal_inf_le hT hΩ).trans ((setIntegral_le (continuous_relVal_comp continuous_const h.3) hΩ le).trans
    (mul_le_of_le_one_right nonneg measureReal_le_one))

theorem relVal_sup_le_of_forall {ε : ℝ} (h : IsIntegral s ζ W w) (hT : G.IsSupportedOnFactors sᶜ T) (hΩ : MeasurableSet Ω) (nonneg : 0 ≤ ε)
    (le : ∀ x ∈ Ω, relVal (w x) T ≤ ε) : relVal W (ζ Ωᶜ ⊔ T) ≤ ε :=
  (h.relVal_sup_le hT hΩ).trans ((setIntegral_le (continuous_relVal_comp h.3 continuous_const) hΩ le).trans
    (mul_le_of_le_one_right nonneg measureReal_le_one))

theorem relVal_event_le {ε : ℝ} (h : IsIntegral s ζ W w) (hΩ : MeasurableSet Ω) (nonneg : 0 ≤ ε)
    (le : ∀ x ∈ Ω, 1 - val (w x) ≤ ε) : relVal (ζ Ω) W ≤ ε := by
  simpa using h.relVal_inf_le_of_forall Ground.on_top hΩ nonneg (by simpa only [relVal_top_left] using le)

theorem relVal_compl_le {ε : ℝ} (h : IsIntegral s ζ W w) (hΩ : MeasurableSet Ω) (nonneg : 0 ≤ ε)
    (le : ∀ x ∈ Ω, val (w x) ≤ ε) : relVal W (ζ Ωᶜ) ≤ ε := by
  simpa using h.relVal_sup_le_of_forall Ground.on_bot hΩ nonneg (by simpa only [relVal_bot_right] using le)

theorem val_eq (h : IsIntegral s ζ W w) : val W = ∫ x, val (w x) ∂μ := by
  have a := h.relVal_inf_le Ground.on_top .univ
  have b := h.relVal_sup_le Ground.on_bot .univ
  simp only [Grading.map_univ, inf_idem, relVal_top_left, Measure.restrict_univ, compl_univ, Grading.map_empty, sup_idem,
    relVal_bot_right] at a b
  rw [integral_sub (integrable_const _) (integrable_of_continuous (f := fun x => val (w x)) (continuous_val.comp h.3))] at a
  simp only [integral_const, probReal_univ, one_smul] at a
  linarith

end IsIntegral

end FontaineMazurTheory.Monodromy.Branches
