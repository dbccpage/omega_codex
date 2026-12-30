import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.AsymptoticGradings
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.NearlyIndependentSums

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Overlap

variable {Λ : DepthSpace} {κ : Type*} {s : Finset κ} {δ δ' : Λ}

section Bundle

variable {E E' W : Bundle Λ} {Z Z' : κ → E.Sub}

def overlap (s : Finset κ) (Z : κ → E.Sub) : ℝ := ∑ k ∈ s, val (Z k) - val (s.sup Z)

def overlapMod (δ : Λ) (s : Finset κ) (Z : κ → E.Sub) : ℝ := size δ * ∑ k ∈ s, val (Z k) - spanMod δ s Z

theorem overlap_nonneg : 0 ≤ overlap s Z := sub_nonneg.2 (Overlap.val_le s Z)

theorem mul_overlap_le (hδ : 0 ≤ δ) : size δ * overlap s Z ≤ overlapMod δ s Z := by
  unfold overlap overlapMod; linarith [spanMod_le hδ s Z]

theorem overlapMod_nonneg (hδ : 0 ≤ δ) : 0 ≤ overlapMod δ s Z :=
  (mul_nonneg (size_nonneg hδ) overlap_nonneg).trans (mul_overlap_le hδ)

theorem overlap_map (e : Embedding E E') : overlap s (fun k => e.sub (Z k)) = overlap s Z := by
  simp only [overlap, ← e.val_sub (s.sup Z), map_finset_sup, e.val_sub, Function.comp_def]

theorem overlapMod_map (e : Embedding E E') : overlapMod δ s (fun k => e.sub (Z k)) = overlapMod δ s Z := by
  have : redSum δ s (fun k => e.sub (Z k)) = e.lat (redSum δ s Z) := by
    simp [redSum, map_supOver e.lat (map_sup e.lat), e.red_sub]
  simp only [overlapMod, spanMod, this, e.val_sub, e.val_lat, e.dim_eq]

theorem overlapMod_le [DecidableEq κ] (hδ : 0 ≤ δ) (s : Finset κ) (Z Z' : κ → E.Sub) :
    overlapMod δ s Z ≤
      ∑ k ∈ s, (contact δ (Z k) (Z' k) + size δ * (val (Z k ⊓ Z' k) + relVal ((s.erase k).sup Z) (Z' k))) := by
  have size := size_nonneg hδ
  induction s using Finset.cons_induction with
  | empty => simp [overlapMod, spanMod, redSum]
  | cons k s hk ih =>
    have step : overlapMod δ (s.cons k hk) Z ≤ overlapMod δ s Z +
        (contact δ (Z k) (Z' k) + FontaineMazurTheory.size δ * (val (Z k ⊓ Z' k) + relVal (s.sup Z) (Z' k))) := by
      have h₁ : lengthMod δ (Z k) (s.sup Z) ≤ relVal ((Z k).red δ) (redSum δ s Z) := relVal_mono le_rfl (redSum_le δ s Z)
      have h₂ := lengthMod_triangle δ (Z k) (s.sup Z) (Z' k)
      have h₃ := FontaineMazurTheory.lengthMod_le hδ (s.sup Z) (Z' k)
      have h₄ : redSum δ (s.cons k hk) Z = (Z k).red δ ⊔ redSum δ s Z := supOver_cons hk
      rw [relVal_eq_val_sup_sub] at h₁
      rw [lengthMod_eq δ (Z k) (Z' k), relVal] at h₂
      simp only [overlapMod, spanMod, h₄, Finset.sum_cons]
      linarith
    rw [Finset.sum_cons, Finset.erase_cons, add_comm]
    refine step.trans (add_le_add (ih.trans (Finset.sum_le_sum fun j _ => ?_)) le_rfl)
    gcongr _ + _ * (_ + ?_)
    exact relVal_mono (Finset.sup_mono (Finset.erase_subset_erase _ (Finset.subset_cons hk))) le_rfl

theorem le_lengthMod_inf_sup (t : Tensor E E' W) (hδ : 0 ≤ δ) (S S' : E.Sub) (T T' : E'.Sub) :
    relVal S S' * lengthMod δ T T' ≤
      lengthMod δ (t.left S ⊓ t.right T) (t.left S' ⊔ t.right T') + val T * contact δ S S' := by
  have h := lengthMod_sup_le hδ (t.left S ⊓ t.right T) (t.left S' ⊓ t.right T) (t.left S' ⊔ t.right T')
  have l : lengthMod δ (t.left S ⊓ t.right T) (t.left S' ⊓ t.right T) = val T * lengthMod δ S S' := by
    simpa [inf_comm] using t.swap.lengthMod_inf_inf (S := T) (T := S) (T' := S') hδ
  have r : relVal (t.left S ⊓ t.right T) (t.left S' ⊓ t.right T) = relVal S S' * val T := by
    rw [relVal_inf_eq_of_le inf_le_right, t.relVal_inf_left]
  rw [← t.left_sup_inf_right, t.lengthMod_inf_sup_of_le hδ le_sup_right, ← relVal_eq_val_sup_sub,
    lengthMod_of_le (S := t.left S' ⊓ t.right T) (inf_le_left.trans le_sup_left)] at h
  rw [lengthMod_eq δ S S', lengthMod_eq δ _ (t.left S' ⊓ t.right T), r] at l
  linarith

end Bundle

variable {G : Ground Λ} (s) (Z Z' y y' : κ → G.Sub)

def dirSum : G.Sub := s.sup fun k => G.tensor.left (Z k) ⊓ G.tensor.right (y k)

theorem directIntegral_eq {X : Type} [MeasurableSpace X] (Z : Set X → ℝ → G.Sub) (r : SimpleFunc X X) (y : X → ℝ → G.Sub) (u : ℝ) :
    directIntegral Z r y u = dirSum r.range (fun x => Z (r ⁻¹' {x}) u) (y · u) := rfl

theorem val_le_one' (S : G.Sub) : val S ≤ 1 := by simpa using val_mono (le_top : S ≤ ⊤)

theorem le_dirSum {s : Finset κ} {k : κ} (h : k ∈ s) (Z y : κ → G.Sub) :
    G.tensor.left (Z k) ⊓ G.tensor.right (y k) ≤ dirSum s Z y :=
  Finset.le_sup (f := fun k => G.tensor.left (Z k) ⊓ G.tensor.right (y k)) h

theorem dirSum_const (S : G.Sub) : dirSum s Z (fun _ => S) = G.tensor.left (s.sup Z) ⊓ G.tensor.right S :=
  (G.tensor.left_finsetSup_inf_right ..).symm

theorem dirSum_sup : dirSum s Z (fun k => y k ⊔ y' k) = dirSum s Z y ⊔ dirSum s Z y' := by
  simp only [dirSum, G.tensor.left_inf_right_sup]; exact Finset.sup_sup

theorem val_dirSum_le : val (dirSum s Z y) ≤ ∑ k ∈ s, val (Z k) * val (y k) := by
  simpa only [dirSum, G.tensor.val_inf] using Overlap.val_le s fun k => G.tensor.left (Z k) ⊓ G.tensor.right (y k)

theorem le_val_dirSum : ∑ k ∈ s, val (Z k) * val (y k) - overlap s Z ≤ val (dirSum s Z y) := by
  have : overlap s (fun k => G.tensor.left (Z k) ⊓ G.tensor.right (y k)) ≤ overlap s Z := by
    rw [← overlap_map (Z := Z) (G.rename IndexRelabelling.even), ← G.left_eq]; exact Overlap.mono fun _ _ => inf_le_left
  rw [overlap] at this
  simp only [G.tensor.val_inf] at this
  unfold dirSum; linarith

theorem relVal_dirSum_le :
    relVal (dirSum s Z y) (dirSum s Z' y') ≤ ∑ k ∈ s, (relVal (Z k) (Z' k) * val (y k) + val (Z k) * relVal (y k) (y' k)) :=
  (Overlap.relVal_le ..).trans (Finset.sum_le_sum fun _ _ => G.tensor.relVal_inf_inf_le ..)

theorem relVal_dirSum_le_sum : relVal (dirSum s Z y) (dirSum s Z y') ≤ ∑ k ∈ s, val (Z k) * relVal (y k) (y' k) := by
  simpa [relVal_eq_zero_iff.2 le_rfl] using relVal_dirSum_le s Z Z y y'

theorem le_relVal_dirSum : ∑ k ∈ s, val (Z k) * relVal (y k) (y' k) - overlap s Z ≤ relVal (dirSum s Z y) (dirSum s Z y') := by
  simp only [relVal_eq_val_sup_sub, mul_sub, Finset.sum_sub_distrib, ← dirSum_sup]
  linarith [le_val_dirSum s Z fun k => y k ⊔ y' k, val_dirSum_le s Z y']

theorem lengthMod_dirSum_le (hδ : 0 ≤ δ) : lengthMod δ (dirSum s Z y) (dirSum s Z' y') ≤
    ∑ k ∈ s, (val (y k) * lengthMod δ (Z k) (Z' k) + val (Z k) * lengthMod δ (y k) (y' k)) + overlapMod δ s Z := by
  refine (Overlap.lengthMod_le hδ ..).trans (add_le_add (Finset.sum_le_sum fun _ _ => G.tensor.lengthMod_inf_inf_le hδ ..) ?_)
  rw [← overlapMod_map (Z := Z) (G.rename IndexRelabelling.even), ← G.left_eq]
  refine le_trans ?_ (spanMod_mono (S := fun k => G.tensor.left (Z k) ⊓ G.tensor.right (y k)) hδ fun _ _ => inf_le_left)
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (Overlap.val_le ..) (size_nonneg hδ)) _

theorem le_lengthMod_dirSum (hδ : 0 ≤ δ) :
    ∑ k ∈ s, val (Z k) * lengthMod δ (y k) (y' k) - overlapMod δ s Z ≤ lengthMod δ (dirSum s Z y) (dirSum s Z y') := by
  rw [← overlapMod_map (Z := Z) (G.rename IndexRelabelling.even), ← G.left_eq]
  simp only [← G.tensor.lengthMod_inf_inf hδ]
  exact Overlap.le_lengthMod hδ (fun _ _ => inf_le_left) fun _ _ => inf_le_left

variable {ι X κ' : Type} [MeasurableSpace X] {𝔪 : Measure X} [IsProbabilityMeasure 𝔪] {F : Filter ι} {Z : ι → Set X → G.Sub}
  {Ω : Set X} {ω b ε : ℝ} {y : ι → κ → G.Sub} {S : ι → G.Sub} {s} {A : κ → Set X}

theorem sum_measureReal_inter_fibre (r : SimpleFunc X κ) (m : MeasurableSet Ω) :
    ∑ k ∈ r.range, 𝔪.real (Ω ∩ r ⁻¹' {k}) = 𝔪.real Ω := by
  rw [← measureReal_biUnion_finset ((pairwiseDisjoint_fiber r _).mono fun _ => inter_subset_right)
    fun _ _ => m.inter (r.measurableSet_fiber _)]
  congr 1; ext x; simp

theorem sum_measureReal_fibre (r : SimpleFunc X κ) : ∑ k ∈ r.range, 𝔪.real (r ⁻¹' {k}) = 1 := by
  simpa using sum_measureReal_inter_fibre (𝔪 := 𝔪) r .univ

theorem eventually_sum_le {f : κ → ι → ℝ} {a : κ → ℝ} (h : ∀ k ∈ s, ∀ b > a k, ∀ᶠ i in F, f k i ≤ b) (lt : ∑ k ∈ s, a k < b) :
    ∀ᶠ i in F, ∑ k ∈ s, f k i ≤ b := by
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) s.card
  filter_upwards [(eventually_all_finset s).2 fun k hk => h k hk _ (lt_add_of_pos_right _ pos)] with i hi
  have := Finset.sum_le_sum hi
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
  linarith

namespace AsympGrading

variable (h : AsympGrading F 𝔪 Z)
include h

theorem eventually_sum_mul_le (r : SimpleFunc X κ) (m : MeasurableSet Ω) {f : ι → κ → ℝ} (le_one : ∀ i k, f i k ≤ 1)
    (le : ∀ x ∈ Ω, ∀ᶠ i in F, f i (r x) ≤ ω) (lt : ω * 𝔪.real Ω < b) :
    ∀ᶠ i in F, ∑ k ∈ r.range, val (Z i (Ω ∩ r ⁻¹' {k})) * f i k ≤ b := by
  refine eventually_sum_le (a := fun k => 𝔪.real (Ω ∩ r ⁻¹' {k}) * ω) (fun k _ b lt => ?_)
    (by rwa [← Finset.sum_mul, sum_measureReal_inter_fibre r m, mul_comm])
  have lim := h.tendsto_val (m.inter (r.measurableSet_fiber k))
  rcases (Ω ∩ r ⁻¹' {k}).eq_empty_or_nonempty with e | ⟨x, hx, rfl⟩
  · filter_upwards [lim.eventually_le_const (show _ < b by simpa [e] using lt)] with i hi
    exact (mul_le_of_le_one_right (CompleteMetricLattice.val_nonneg _) (le_one ..)).trans hi
  · filter_upwards [(lim.mul_const ω).eventually_le_const lt, le x hx] with i hi le
    exact (mul_le_mul_of_nonneg_left le (CompleteMetricLattice.val_nonneg _)).trans hi

omit h [IsProbabilityMeasure 𝔪] in
theorem _root_.FontaineMazurTheory.Monodromy.relVal_le_one' (S T : G.Sub) : relVal S T ≤ 1 := by
  unfold relVal; linarith [val_le_one' S, CompleteMetricLattice.val_nonneg (S ⊓ T)]

theorem eventually_relVal_dirSum_right (r : SimpleFunc X κ) (m : MeasurableSet Ω)
    (le : ∀ x ∈ Ω, ∀ᶠ i in F, relVal (S i) (y i (r x)) ≤ ω) (lt : ω * 𝔪.real Ω < b) :
    ∀ᶠ i in F, relVal (G.tensor.left (Z i Ω) ⊓ G.tensor.right (S i)) (dirSum r.range (fun k => Z i (r ⁻¹' {k})) (y i)) ≤ b := by
  obtain ⟨c, lt, lt'⟩ := exists_between lt
  have mk (k) := m.inter (r.measurableSet_fiber k)
  have h₁ : AsympLE F (fun i => G.tensor.left (Z i Ω) ⊓ G.tensor.right (S i))
      fun i => dirSum r.range (fun k => Z i (Ω ∩ r ⁻¹' {k})) fun _ => S i := by
    simp only [dirSum_const]
    exact ((h.le_finsetSup m (fun k _ => mk k) fun x hx => mem_biUnion (r.mem_range_self x) ⟨hx, rfl⟩).map _).inf .rfl
  have h₂ : AsympLE F (fun i => dirSum r.range (fun k => Z i (Ω ∩ r ⁻¹' {k})) (y i))
      fun i => dirSum r.range (fun k => Z i (r ⁻¹' {k})) (y i) :=
    .finsetSup fun k _ => ((h.mono (mk k) (r.measurableSet_fiber k) inter_subset_right).map _).inf .rfl
  have pos := half_pos (sub_pos.2 lt')
  filter_upwards [h₁.eventually_le pos, h₂.eventually_le pos,
    h.eventually_sum_mul_le r m (f := fun i k => relVal (S i) (y i k)) (fun _ _ => relVal_le_one' ..) le lt] with i h₁ h₂ h₃
  refine ((relVal_triangle ..).trans (add_le_add h₁ ((relVal_triangle ..).trans
    (add_le_add ((relVal_dirSum_le_sum ..).trans h₃) h₂)))).trans (by linarith)

theorem eventually_relVal_dirSum_left (r : SimpleFunc X κ) (m : MeasurableSet Ω)
    (le : ∀ x ∈ Ω, ∀ᶠ i in F, relVal (y i (r x)) (S i) ≤ ω) (lt : ω * 𝔪.real Ω < b) :
    ∀ᶠ i in F, relVal (dirSum r.range (fun k => Z i (r ⁻¹' {k})) (y i)) (G.tensor.left (Z i Ωᶜ) ⊔ G.tensor.right (S i)) ≤ b := by
  obtain ⟨c, lt, lt'⟩ := exists_between lt
  have lim : Tendsto (fun i => ∑ k ∈ r.range, |relVal (Z i (r ⁻¹' {k})) (Z i Ωᶜ) - val (Z i (Ω ∩ r ⁻¹' {k}))|) F (𝓝 0) := by
    simpa [inter_comm] using tendsto_finset_sum r.range fun k _ =>
      ((h.tendsto_relVal (r.measurableSet_fiber k) m.compl).sub (h.tendsto_val (m.inter (r.measurableSet_fiber k)))).abs
  filter_upwards [lim.eventually_le_const (sub_pos.2 lt'),
    h.eventually_sum_mul_le r m (f := fun i k => relVal (y i k) (S i)) (fun _ _ => relVal_le_one' ..) le lt] with i h₁ h₂
  refine (relVal_finset_sup_le_sum ..).trans (le_trans ?_ ((add_le_add h₁ h₂).trans_eq (sub_add_cancel ..)))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [G.tensor.relVal_inf_sup, ← sub_le_iff_le_add, ← sub_mul]
  exact (mul_le_mul (le_abs_self _) (relVal_le_one' ..) (relVal_nonneg ..) (abs_nonneg _)).trans_eq (mul_one _)

theorem eventually_relVal_dirSum (r : SimpleFunc X κ) (r' : SimpleFunc X κ') {y' : ι → κ' → G.Sub}
    (le : ∀ x, ∀ᶠ i in F, relVal (y i (r x)) (y' i (r' x)) ≤ ω) (lt : ω < b) :
    ∀ᶠ i in F, relVal (dirSum r.range (fun k => Z i (r ⁻¹' {k})) (y i))
      (dirSum r'.range (fun k => Z i (r' ⁻¹' {k})) (y' i)) ≤ b := by
  refine (eventually_sum_le (s := r.range) (b := b) (fun k _ _ lt => h.eventually_relVal_dirSum_right (S := (y · k)) (y := y')
    (ω := ω) r' (r.measurableSet_fiber k) (fun x (hx : r x = k) => hx ▸ le x) lt) ?_).mono fun i =>
    (relVal_finset_sup_le_sum ..).trans
  rwa [← Finset.mul_sum, sum_measureReal_fibre, mul_one]

theorem tendsto_val_dirSum_sub (m : ∀ k ∈ s, MeasurableSet (A k)) (disj : (s : Set κ).PairwiseDisjoint A) (y : ι → κ → G.Sub) :
    Tendsto (fun i => val (dirSum s (fun k => Z i (A k)) (y i)) - ∑ k ∈ s, 𝔪.real (A k) * val (y i k)) F (𝓝 0) := by
  have h₁ : Tendsto (fun i => ∑ k ∈ s, val (Z i (A k)) * val (y i k) - val (dirSum s (fun k => Z i (A k)) (y i))) F (𝓝 0) :=
    squeeze_zero (fun _ => sub_nonneg.2 (val_dirSum_le ..)) (fun _ => sub_le_comm.1 (le_val_dirSum ..)) (h.tendsto_overlap m disj)
  have h₂ (k) (hk : k ∈ s) : Tendsto (fun i => (val (Z i (A k)) - 𝔪.real (A k)) * val (y i k)) F (𝓝 0) :=
    (tendsto_sub_nhds_zero_iff.2 (h.tendsto_val (m k hk))).zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨1, fun i => by
      simpa [abs_of_nonneg (CompleteMetricLattice.val_nonneg _)] using val_le_one' (y i k)⟩)
  simpa [sub_mul] using (tendsto_finset_sum s h₂).sub h₁

theorem eventually_overlapMod_le (m : ∀ k ∈ s, MeasurableSet (A k)) (disj : (s : Set κ).PairwiseDisjoint A) (pos : 0 < ε) :
    ∀ᶠ i in F, ∀ δ : Λ, 0 ≤ δ →
      overlapMod δ s (fun k => Z i (A k)) ≤ ∑ k ∈ s, contact δ (Z i (A k)) (Z i (A k)ᶜ) + size δ * ε := by
  classical
  have lim := tendsto_finset_sum s fun k hk => (h.tendsto_val_inf (m k hk) (m k hk).compl).add
    (AsympLE.finsetSup_le (s := s.erase k) fun j hj => h.mono (m j (Finset.mem_of_mem_erase hj)) (m k hk).compl
      (disj (Finset.mem_of_mem_erase hj) hk (Finset.ne_of_mem_erase hj)).subset_compl_right)
  filter_upwards [lim.eventually_le_const (show _ < ε by simpa)] with i hi δ hδ
  refine (overlapMod_le hδ s _ fun k => Z i (A k)ᶜ).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (size_nonneg hδ))

end AsympGrading

end FontaineMazurTheory.Monodromy
