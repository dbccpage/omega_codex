import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.FermatCongruence
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.PartitionOfUnity

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ} {d ε η θ : ℝ} {S : (Pt K → ℝ) → E.Sub} {L D F f ψ : Pt K → ℝ}

def _root_.FontaineMazurTheory.Scales.Specialises (X : Scales ℕ) [X.IsFar] (V : Places P law) (Y : (X.farBundle W).Sub) (y : Pt K)
    (Z : W.Sub) (η : ℝ) : Prop :=
  ∀ θ > (0 : ℝ), ∃ δ, 0 < δ ∧ δ ≤ X.ballDepth V y θ ∧ lengthMod δ Y (X.old Z) ≤ (η + θ) * size δ

section

variable {X : Scales ℕ} [X.IsFar] {Y : (X.farBundle W).Sub}

theorem _root_.FontaineMazurTheory.Scales.IsRational.specialises [law.Along X] {Z : Pt K → W.Sub} (h : X.IsRational V Y Z) (y : Pt K) :
    X.Specialises V Y y (Z y) 0 := fun θ pos => by
  obtain ⟨r, hr, near⟩ := h θ pos
  have min := lt_min pos hr
  refine ⟨_, X.ballDepth_pos V y min, X.ballDepth_mono V y min.le (min_le_left ..), ?_⟩
  have := near y _ (X.ballDepth_pos V y min).le (X.ballDepth_mono V y min.le (min_le_right ..))
  rw [dist_red] at this
  rw [zero_add]
  exact le_of_add_le_of_nonneg_left this (lengthMod_nonneg ..)

theorem _root_.FontaineMazurTheory.Scales.Specialises.of_near {y : Pt K} {Z Z' : W.Sub} {Y'} {η' : ℝ} (h : X.Specialises V Y y Z η)
    (le : η + relVal Y' Y + relVal Z Z' ≤ η') : X.Specialises V Y' y Z' η' := fun θ pos => by
  obtain ⟨δ, hδ, ball, len⟩ := h θ pos
  refine ⟨δ, hδ, ball, (lengthMod_le_add hδ.le _ _ Y (X.old Z)).trans ?_⟩
  rw [Scales.BundleLimit.relVal_constLimit]
  nlinarith [size_pos hδ]

theorem _root_.FontaineMazurTheory.Scales.size_mul_relVal_le (X : Scales ℕ) [X.IsFar] {δ : X.farDepths Λ} (hδ : 0 ≤ δ) (U A B : E.Sub)
    (N : (X.farBundle E).Sub) :
    size δ * relVal (U ⊓ A) B ≤ size δ * relVal (X.old U) N + lengthMod δ (X.old A ⊓ N) (X.old B) := by
  rw [← (X.farLimit E).lengthMod_constLimit _ _ hδ, InfHomClass.map_inf]
  refine (lengthMod_triangle δ _ (X.old A ⊓ N) _).trans (add_le_add ((lengthMod_le hδ _ _).trans ?_) le_rfl)
  rw [inf_comm _ N, relVal_inf_eq_of_le inf_le_right]
  exact mul_le_mul_of_nonneg_left (relVal_mono inf_le_left le_rfl) (size_nonneg hδ)

end

namespace IsWeakCurve

variable (h : IsWeakCurve V d S) (X : Scales ℕ) [X.IsFar] [law.Along X]
include h

theorem relVal_le_far (hψ : IsBump ψ) (hL : IsDivisor L) (y : Pt K) (U : E.Sub) :
    relVal (U ⊓ S L) (S (L + Cover.left y ψ)) ≤ relVal (X.old U) (X.farSections S ψ) := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨θ, near, hθ⟩ := ((h.eventually_lengthMod_inf_farSections_le X hψ pos).and self_mem_nhdsWithin).exists
  have hδ := X.ballDepth_pos V y hθ
  refine le_of_mul_le_mul_left ((X.size_mul_relVal_le hδ.le _ _ _ (X.farSections S ψ)).trans ?_) (size_pos hδ)
  linarith [near L hL y _ hδ.le le_rfl]

theorem relVal_le_far_of_specialises (t : Tensor E W T) (hψ : IsBump ψ) (hL : IsDivisor L) {y : Pt K} {Y} {Z : W.Sub}
    (hY : X.Specialises V Y y Z η) (U : T.Sub) :
    relVal (U ⊓ t.left (S L)) (t.left (S (L + Cover.left y ψ)) ⊔ t.right Z) ≤
      relVal (X.old U) ((X.farTensor t).left (X.farSections S ψ) ⊔ (X.farTensor t).right Y) + η * (deg ψ / d) := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨κ, hκ, small⟩ := exists_pos_mul_lt pos (W.dim + deg ψ / d)
  obtain ⟨θ, near, hθ, lt⟩ := ((h.eventually_lengthMod_inf_farSections_le X hψ hκ).and (Ioo_mem_nhdsGT hκ)).exists
  obtain ⟨δ, hδ, ball, len⟩ := hY θ hθ
  have hs := size_pos hδ
  refine le_of_mul_le_mul_left ((X.size_mul_relVal_le hδ.le _ _ _
    ((X.farTensor t).left (X.farSections S ψ) ⊔ (X.farTensor t).right Y)).trans ?_) hs
  rw [SupHomClass.map_sup, X.farSubspace_left, X.farSubspace_left, X.farSubspace_right, Tensor.left_inf_sup]
  set t' := X.farTensor t
  set A := X.old (S (L + Cover.left y ψ))
  have zero : contact δ (t'.left (X.old (S L) ⊓ X.farSections S ψ)) (t'.left (X.old (S L)) ⊓ t'.right Y) = 0 := by
    rw [contact_eq_zero_iff_sup hδ.le, t'.red_subquotientTensor hδ.le inf_le_left, t'.red_inf hδ.le]
  have a : lengthMod δ (t'.left (X.old (S L) ⊓ X.farSections S ψ)) (t'.left A ⊔ t'.right (X.old Z)) ≤ W.dim * (κ * size δ) := by
    refine (lengthMod_mono le_rfl le_rfl le_sup_left).trans ?_
    rw [t'.lengthMod_left, X.dim_farBundle]
    exact mul_le_mul_of_nonneg_left (near L hL y δ hδ.le ball) W.dim_nonneg
  have z : relVal (X.old (S L)) A ≤ deg ψ / d := by
    rw [Scales.BundleLimit.relVal_constLimit, le_div_iff₀' h.pos]
    simpa using h.relVal_add_le hL (hψ.isDivisor.left y)
  have b := (t'.lengthMod_inf_sup_le hδ.le (X.old (S L)) A Y (X.old Z)).trans
    (mul_le_mul z (len.trans (show _ ≤ (η + κ) * size δ by gcongr)) (lengthMod_nonneg ..) ((relVal_nonneg ..).trans z))
  have := (lengthMod_sup_le hδ.le _ _ _).trans (add_le_add (add_le_add a b) zero.le)
  linarith [mul_lt_mul_of_pos_left small hs]

theorem eventually_relVal_le_mul_far (hD : IsDivisor D) (pos : 0 < ε) : ∀ᶠ ψ in thin K, ∀ L, IsDivisor L → ∀ U : E.Sub,
    relVal (U ⊓ S L) (S (L + D)) ≤ deg D / deg ψ * relVal (X.old U) (X.farSections S ψ) + ε := by
  have hκ : 0 < d * ε / 3 := by have := h.pos; positivity
  obtain ⟨F, hF, near⟩ := hD.exists_test_near hκ
  have hF := hF.isBump
  filter_upwards [thin_isBump, thin_deg_pos, hF.thin_stack hκ] with ψ hψ posψ ⟨n, x, le, lower, upper, _⟩ L hL U
  set ρ := relVal (X.old U) (X.farSections S ψ)
  have div (n) : IsDivisor (∑ i ∈ .range n, Cover.left (x i) ψ) := .sum fun i _ => hψ.isDivisor.left _
  have chain (n : ℕ) : val (U ⊓ S L) - val (U ⊓ S (L + ∑ i ∈ .range n, Cover.left (x i) ψ)) ≤ n * ρ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := h.relVal_le_far X hψ (hL.add (div n)) (x n) U
      rw [relVal, inf_assoc, inf_eq_right.2 (h.add_le_left (hL.add (div n)) (hψ.isDivisor.left _))] at this
      rw [Finset.sum_range_succ, ← add_assoc]; push_cast; linarith
  have a := h.dist_le_of_le (hL.add (div n)) (hL.add hF.isDivisor) (add_le_add le_rfl le)
  rw [hL.deg_add (div n), hL.deg_add hF.isDivisor, deg_sum fun i _ => (hψ.left _).integrable] at a
  simp only [deg_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
  have b := h.dist_le (hL.add hD) (hL.add hF.isDivisor)
  simp only [Pi.add_apply, add_sub_add_left_eq_sub] at b
  have c := (lipschitzWith_val_inf U).le_add_mul (S (L + ∑ i ∈ .range n, Cover.left (x i) ψ)) (S (L + D))
  rw [NNReal.coe_one, one_mul] at c
  have tri := dist_triangle_right (S (L + ∑ i ∈ .range n, Cover.left (x i) ψ)) (S (L + D)) (S (L + F))
  have count : n * ρ ≤ deg D / deg ψ * ρ + ε / 3 := by
    have e := (abs_le.1 (abs_deg_sub_le hD.2 hF.integrable)).1
    have z : d * ρ ≤ deg ψ := (le_div_iff₀' h.pos).1 (h.relVal_farSections_le X hψ.isDivisor _)
    have := mul_le_mul_of_nonneg_right (show n * deg ψ ≤ deg D + d * ε / 3 by linarith) (relVal_nonneg .. : 0 ≤ ρ)
    rw [← sub_le_iff_le_add, div_mul_eq_mul_div, le_div_iff₀ posψ]
    nlinarith
  have : dist (S (L + ∑ i ∈ .range n, Cover.left (x i) ψ)) (S (L + F)) + dist (S (L + D)) (S (L + F)) ≤ 2 * ε / 3 :=
    le_of_mul_le_mul_left (by linarith) h.pos
  rw [relVal, inf_assoc, inf_eq_right.2 (h.add_le_left hL hD)]
  linarith [chain n]

end IsWeakCurve

end FontaineMazurTheory.Cover
