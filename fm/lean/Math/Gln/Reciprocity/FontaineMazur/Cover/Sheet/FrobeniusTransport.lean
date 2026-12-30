import Gln.Reciprocity.FontaineMazur.Cover.Sheet.SpanningReductions
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.RelativePosition
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Fermat
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

open Bundle

section Spans

variable {ι : Type*} {s : Finset ι} {δ : Λ} {η : ℝ} {U : ι → W.Sub}

private theorem relVal_sup_le_add (X Y Z : E.Lat) : relVal (X ⊔ Y) Z ≤ relVal X Z + relVal Y Z := by
  have := relVal_inf_add_relVal_sup_le X Z Y Z
  rw [sup_idem] at this
  linarith [relVal_nonneg (X ⊓ Y) (Z ⊓ Z)]

theorem SpansMod.subadditive_le (h : SpansMod δ s U η) (nonneg : 0 ≤ δ) (f : W.Lat → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (bot : f (-δ +ᵥ W.o) ≤ 0) (sub : ∀ Y ∈ Icc (-δ +ᵥ W.o) W.o, ∀ Z ∈ Icc (-δ +ᵥ W.o) W.o, f (Y ⊔ Z) ≤ f Y + f Z)
    (top : ∀ Y ∈ Icc (-δ +ᵥ W.o) W.o, f W.o ≤ f Y + c * relVal W.o Y) :
    f W.o ≤ ∑ i ∈ s, f ((U i).red δ) + c * η := by
  have key (s : Finset ι) : ∃ Y ∈ Icc (-δ +ᵥ W.o) W.o, (∀ i ∈ s, (U i).red δ ≤ Y) ∧ f Y ≤ ∑ i ∈ s, f ((U i).red δ) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨-δ +ᵥ W.o, by simpa using Sub.red_mem_Icc nonneg (⊥ : W.Sub), by simp, by simpa⟩
    | cons i s hi ih =>
      obtain ⟨Y, hY, le, sum⟩ := ih
      have mem := Sub.red_mem_Icc nonneg (U i)
      refine ⟨(U i).red δ ⊔ Y, ⟨le_sup_of_le_right hY.1, sup_le mem.2 hY.2⟩,
        (Finset.forall_mem_cons _ _).2 ⟨le_sup_left, fun j hj => le_sup_of_le_right (le j hj)⟩, ?_⟩
      rw [Finset.sum_cons]
      linarith [sub _ mem _ hY]
  obtain ⟨Y, hY, le, sum⟩ := key s
  linarith [top Y hY, mul_le_mul_of_nonneg_left (h Y hY.1 le) hc]

theorem SpansMod.lengthMod_subset_le (h : SpansMod δ s U η) (nonneg : 0 ≤ δ) {B : Finset ι} (sub : B ⊆ s) (X : W.Sub) :
    lengthMod δ (B.sup U) X ≤ ∑ i ∈ B, lengthMod δ (U i) X + (η + size δ * (∑ i ∈ s, val (U i) - W.dim)) := by
  classical
  set Y := (B.sup U).red δ ⊓ X.red δ
  have ge : -δ +ᵥ W.o ≤ Y := le_inf (Sub.le_red ..) (Sub.le_red ..)
  have key := h.subadditive_le nonneg (relVal · Y) zero_le_one (relVal_nonpos_iff.2 ge)
    (fun _ _ _ _ => relVal_sup_le_add ..) fun Z _ => by linarith [relVal_triangle W.o Z Y]
  rw [← Finset.sum_sdiff sub] at key ⊢
  rw [relVal_of_ge (inf_le_right.trans (X.red_le_o nonneg)), val_o] at key
  have inside : ∑ i ∈ B, relVal ((U i).red δ) Y = ∑ i ∈ B, lengthMod δ (U i) X := Finset.sum_congr rfl fun i hi => by
    rw [show Y = _ from inf_comm .., relVal_inf_eq_of_le (Sub.red_mono (Finset.le_sup hi) δ)]; rfl
  have outside : ∑ i ∈ s \ B, relVal ((U i).red δ) Y ≤ size δ * ∑ i ∈ s \ B, val (U i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (relVal_mono le_rfl ge).trans ?_
    simpa [lengthMod] using (lengthMod_of_ge nonneg (bot_le (a := U i))).le
  have dim : val (B.sup U) ≤ ∑ i ∈ B, val (U i) := by simpa [relVal] using relVal_finset_sup_le_sum B U ⊥
  change val ((B.sup U).red δ) - val Y ≤ _
  rw [Sub.val_red nonneg]
  linarith [mul_le_mul_of_nonneg_left dim (size_nonneg nonneg)]

theorem SpansMod.relVal_left_le (h : SpansMod δ s U η) (nonneg : 0 ≤ δ) (t : Tensor E W T) {R S : E.Sub} (le : R ≤ S)
    {Y : T.Lat} (hY : (t.left R).red δ ≤ Y) :
    relVal ((t.left S).red δ) Y ≤ ∑ i ∈ s, relVal ((t.left S ⊓ t.right (U i)).red δ) Y + (val S - val R) * η := by
  have key := h.subadditive_le nonneg (fun Z => relVal ((t.left S).red δ ⊓ t.lat E.o Z) Y) (sub_nonneg.2 (val_mono le))
    (relVal_nonpos_iff.2 (inf_le_right.trans (by simpa using (Sub.le_red ..).trans hY)))
    (fun Z hZ Z' hZ' => by rw [t.lat_sup, (t.distributes_red hZ hZ' S).inf_sup]; exact relVal_sup_le_add ..)
    fun Z hZ => by
      have a := t.relVal_red_inf_lat (δ := δ) (Z := W.o) ⟨hZ.1.trans hZ.2, le_rfl⟩ hZ le
      rw [← relVal_inf_eq_of_le (c := (t.left S).red δ) inf_le_left,
        sup_inf_assoc_of_le _ (Sub.red_mono (t.left_mono le) δ)] at a
      have b := relVal_triangle ((t.left S).red δ ⊓ t.lat E.o W.o) ((t.left R).red δ ⊔ t.lat E.o Z ⊓ (t.left S).red δ) Y
      rw [a, sup_comm, relVal_sup_eq_of_le hY, inf_comm (t.lat E.o Z)] at b
      linarith
  simpa only [t.lat_o, inf_eq_left.2 (Sub.red_le_o nonneg _), t.red_inf nonneg, t.red_right] using key

end Spans

variable {r ε h ρ ϱ : ℝ} {N : Net K r} {p : ℕ} {M : ℝ → K → W.Sub} {A : Set K} {g κ : K}

def marksNear (N : Net K r) (m : K → W.Sub) (κ : K) (σ : ℝ) : W.Sub := {β ∈ N.points | dist β κ ≤ σ}.sup m

theorem marksNear_le (m : K → W.Sub) {κ' : K} {σ σ' : ℝ} (le : σ + dist κ κ' ≤ σ') :
    marksNear N m κ σ ≤ marksNear N m κ' σ' :=
  Finset.sup_mono (Finset.monotone_filter_right _ fun β _ hβ => by linarith [dist_triangle β κ κ'])

variable (hM : IsMarks V univ N ε p h M) (good : law.Good p) (hA : MeasurableSet A)
include hM good hA

theorem spansMod_above (pos : 0 < ϱ) (v : ℝ) : SpansMod (ϱ • V.above p A) N.points (M v) (ε * (ϱ * log p)) :=
  SpansMod.of_depth_le (δ := ϱ • P p) (fun Y _ => hM.separated p good le_rfl v trivial ϱ pos Y)
    (smul_nonneg pos.le (V.above_nonneg p hA)) (smul_le_smul_of_nonneg_left (V.above_le p hA) pos.le)

theorem lengthMod_marksNear_le (hε : 0 ≤ ε) (near : A ⊆ Metric.ball g ρ) (pos : 0 < ϱ) {v : ℝ} (le : ϱ ≤ exp v)
    (hκ : κ ∈ N.points) : lengthMod (ϱ • V.above p A) (M v κ) (marksNear N (M (v + log p)) (g * κ) (ρ + 5 * r)) ≤
      N.points.card * (ε * (ϱ * log p)) := by
  classical
  have cell (γ) : MeasurableSet (N.cell γ) := N.measurable_round (measurableSet_singleton γ)
  have int {B : Set K} (hB : MeasurableSet B) : Integrable (B.indicator (1 : K → ℝ)) (law.weighted p) :=
    (integrable_const 1).indicator hB
  have sum : V.above p A = ∑ γ ∈ N.points, V.above p (A ∩ N.cell γ) := by
    unfold Places.above
    rw [← (V.chart p).map_sum fun γ _ => int (hA.inter (cell γ))]
    congr 1; ext x
    by_cases hx : x ∈ A <;> simp [indicator_apply, Net.cell, hx, N.round_mem, -Finset.sum_boole]
  have apart : Depth.Apart N.points fun γ => V.above p (A ∩ N.cell γ) :=
    (V.chart p).apart (fun γ _ => int (hA.inter (cell γ))) (fun _ _ => indicator_nonneg (by simp))
      fun γ _ γ' _ ne x => by simp [Net.cell]; grind
  rw [sum, Finset.smul_sum, lengthMod_sum (apart.smul fun _ _ => pos.le), ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun γ hγ => ?_
  obtain e | ⟨x, hx, rfl : N.round x = γ⟩ := (A ∩ N.cell γ).eq_empty_or_nonempty
  · simp [e, Places.above]; positivity
  have a := hM.frobenius p good (.inl le_rfl) v trivial _ hγ κ hκ
  have b := mul_lengthMod_smul_le (V.above_nonneg p (cell (N.round x))) pos.le le (M v κ)
    (marksNear N (M (v + log p)) (N.round x * κ) (4 * r))
  refine le_trans (lengthMod_mono (η := ϱ • V.above p (N.cell (N.round x))) ?_ le_rfl
    (marksNear_le (κ := N.round x * κ) (σ := 4 * r) _ ?_)) (le_of_mul_le_mul_left (b.trans ?_) (exp_pos v))
  · exact smul_le_smul_of_nonneg_left ((V.chart p).mono (int (hA.inter (cell _))) (int (cell _))
      (indicator_le_indicator_of_subset inter_subset_right (by simp [Pi.le_def]))) pos.le
  · rw [dist_mul_right]
    linarith [dist_triangle (N.round x) x g, N.dist_le x, Metric.mem_ball.1 (near hx)]
  · exact (mul_le_mul_of_nonneg_left a pos.le).trans_eq (by ring)

theorem lengthMod_marksNear_pow_le [IsSpace W] (hε : 0 ≤ ε) (near : A ⊆ Metric.ball g ρ) (pos : 0 < ϱ) {v : ℝ}
    (le : ϱ ≤ exp v) (hκ : κ ∈ N.points) (i : ℕ) :
    lengthMod (ϱ • V.above p A) (M v κ) (marksNear N (M (v + i * log p)) (g ^ i * κ) (i * (ρ + 5 * r))) ≤
      i * (N.points.card ^ 2 + N.points.card + 1) * (ε * (ϱ * log p)) := by
  have nonneg := smul_nonneg pos.le (V.above_nonneg p hA)
  induction i with
  | zero =>
    have : M v κ ≤ marksNear N (M v) κ 0 := Finset.le_sup (by simpa)
    simp [lengthMod_of_le this]
  | succ i ih =>
    set X := marksNear N (M (v + (i + 1 : ℕ) * log p)) (g ^ (i + 1) * κ) ((i + 1 : ℕ) * (ρ + 5 * r))
    set B := {β ∈ N.points | dist β (g ^ i * κ) ≤ i * (ρ + 5 * r)}
    have a := (spansMod_above hM good hA pos (v + i * log p)).lengthMod_subset_le nonneg (B := B) (Finset.filter_subset ..) X
    have b : ∑ β ∈ B, lengthMod (ϱ • V.above p A) (M (v + i * log p) β) X ≤
        B.card • (N.points.card * (ε * (ϱ * log p))) := Finset.sum_le_card_nsmul _ _ _ fun β hβ => by
      rw [Finset.mem_filter] at hβ
      refine le_trans (lengthMod_mono le_rfl le_rfl ?_) (lengthMod_marksNear_le hM good hA hε near pos
        (le.trans (exp_le_exp.2 (le_add_of_nonneg_right (by positivity)))) hβ.1)
      rw [show v + i * log p + log p = v + (i + 1 : ℕ) * log p by push_cast; ring]
      refine marksNear_le _ ?_
      rw [pow_succ', mul_assoc, dist_mul_left]; push_cast; linarith [hβ.2]
    have b := b.trans (nsmul_le_nsmul_left (by positivity) (Finset.card_filter_le ..))
    have c : ∑ β ∈ N.points, val (M (v + i * log p) β) - W.dim ≤ N.points.card * ε := by
      have one : ∑ β ∈ N.points, volume.real (N.cell β) = 1 := by simpa [Net.weight] using N.sum_weight_mul fun _ => 1
      have := Finset.sum_le_sum (hM.val_le (v + i * log p) trivial)
      rw [Finset.sum_add_distrib, one, Finset.sum_const, nsmul_eq_mul] at this
      rw [IsSpace.dim_eq]; linarith
    have d : size (ϱ • V.above p A) ≤ ϱ * log p := by
      rw [size_smul, ← P.size_eq good.1]; gcongr; exact V.above_le p hA
    have c := mul_le_mul_of_nonneg d c (size_nonneg nonneg) (by positivity)
    have := lengthMod_triangle (ϱ • V.above p A) (M v κ) (B.sup (M (v + i * log p))) X
    rw [nsmul_eq_mul] at b
    unfold marksNear at ih
    push_cast
    linarith

end FontaineMazurTheory.Cover.Sheet
