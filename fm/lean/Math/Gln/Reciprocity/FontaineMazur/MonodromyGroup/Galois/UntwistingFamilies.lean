import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Galois.Marks
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Galois.Coefficients

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Galois

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [SheetGroup Γ]
  {law : Cover.FrobeniusLaw Γ} {W : Cover.Places P law} {p n : ℕ} {ε e h u : ℝ} {δ : Λ}

open CompleteMetricLattice

variable {Q : Set ℕ} {M S : Γ → ℝ → G.Sub} {κ : Type*}

theorem gap_dirSum_le (hδ : 0 ≤ δ) (s : Finset κ) (Z Z' y y' : κ → G.Sub) : gap δ (dirSum s Z y) (dirSum s Z' y') ≤
    2 * ∑ k ∈ s, (gap δ (Z k) (Z' k) + val (Z k) * gap δ (y k) (y' k)) + 3 * overlapMod δ s Z := by
  have each (k) (_ : k ∈ s) : 2 * (val (y k) * lengthMod δ (Z k) (Z' k) + val (Z k) * lengthMod δ (y k) (y' k)) -
      size δ * (val (Z k) * val (y k) - val (Z' k) * val (y' k)) ≤ 2 * (gap δ (Z k) (Z' k) + val (Z k) * gap δ (y k) (y' k)) := by
    simp only [gap]
    linarith [mul_le_of_le_one_left (lengthMod_nonneg δ (Z k) (Z' k)) (val_le_one' (y k)), lengthMod_nonneg δ (Z' k) (Z k),
      mul_le_mul (le_lengthMod hδ (Z' k) (Z k)) (val_le_one' (y' k)) (val_nonneg _) (lengthMod_nonneg ..),
      mul_le_mul_of_nonneg_left (le_lengthMod hδ (y' k) (y k)) (val_nonneg (Z k)),
      mul_nonneg (val_nonneg (Z k)) (lengthMod_nonneg δ (y' k) (y k))]
  have sum := Finset.sum_le_sum each
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at sum
  rw [gap]
  linarith [lengthMod_dirSum_le s Z Z' y y' hδ, lengthMod_sub_lengthMod hδ (dirSum s Z y) (dirSum s Z' y'),
    mul_le_mul_of_nonneg_left (add_le_add (val_dirSum_le s Z' y') (le_val_dirSum s Z y)) (size_nonneg hδ),
    mul_overlap_le (s := s) (Z := Z) hδ]

theorem overlapMod_le_of_degGE (hδ : 0 ≤ δ) {s : Finset κ} {Z : κ → G.Sub} (height : ∀ k ∈ s, (Z k).DegGE (-h))
    (le : overlap s Z ≤ e) : overlapMod δ s Z ≤ s.card * (s.card * h + size δ * e) := by
  classical
  rw [← nsmul_eq_mul]
  refine (overlapMod_le hδ s Z fun k => (s.erase k).sup Z).trans (Finset.sum_le_card_nsmul _ _ _ fun k hk => add_le_add ?_ ?_)
  · refine (contact_le_of_degGE hδ (height k hk) (Overlap.degGE fun j hj => height j (Finset.mem_of_mem_erase hj))).trans_eq ?_
    rw [Finset.add_sum_erase s (fun _ => -h) hk]
    simp
  · rw [relVal_eq_zero_iff.2 le_rfl, add_zero]
    exact mul_le_mul_of_nonneg_left ((val_inf_erase_le hk Z).trans le) (size_nonneg hδ)

theorem degGE_dirSum {s : Finset κ} {Z y : κ → G.Sub} (hZ : ∀ k ∈ s, (Z k).DegGE (-h)) (hy : ∀ k ∈ s, (y k).DegGE (-e)) :
    (dirSum s Z y).DegGE (-(s.card * (h + e))) := by
  rw [← mul_neg, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Overlap.degGE fun k hk => ?_
  obtain ⟨T, d, deg⟩ := ((NearHeight.of_degGE (hZ k hk) le_rfl).map (G.rename IndexRelabelling.even)).inf
    ((NearHeight.of_degGE (hy k hk) le_rfl).map (G.rename IndexRelabelling.odd))
  rwa [G.left_eq, G.right_eq, ← dist_le_zero.1 (d.trans_eq (add_zero _))]

theorem IsTwisted.invariant_dirSum (hS : IsTwisted W Q ε S) (marks : IsFiniteMarks W (Ici 0) e n h M) (pos : 0 < ε)
    (small : Fintype.card Γ * e ≤ ε) (le_one : e ≤ 1) :
    Invariant P atTop Q (12 * ε) fun u => dirSum Finset.univ (M · u) (S · u) := by
  have total {u : ℝ} (hu : 0 ≤ u) : Fintype.card Γ * e + (∑ γ, val (M γ u)) * ε ≤ 3 * ε := by
    have a := marks.overlap_le u hu
    rw [overlap] at a
    linarith [mul_le_mul_of_nonneg_right (show ∑ γ, val (M γ u) ≤ 2 by linarith [val_le_one' (Finset.univ.sup (M · u))]) pos.le]
  have near {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {y y' : Γ → G.Sub} (hM : ∀ γ, dist (M γ u) (M γ v) ≤ e)
      (hy : ∀ γ, dist (y γ) (y' γ) ≤ ε) : dist (dirSum .univ (M · u) y) (dirSum .univ (M · v) y') ≤ 12 * ε := by
    have a := (relVal_dirSum_le_of_dist (s := .univ) (fun γ _ => hM γ) fun γ _ => hy γ).trans (total hu)
    have b := (relVal_dirSum_le_of_dist (s := .univ) (fun γ _ => (dist_comm ..).trans_le (hM γ))
      fun γ _ => (dist_comm ..).trans_le (hy γ)).trans (total hv)
    rw [dist_eq_relVal_add_relVal]
    linarith
  obtain ⟨θ, (hθ : 0 < θ), tame, gapS, gapM⟩ := (eventually_mem_nhdsWithin.and ((eventually_all.2 fun γ =>
    (hS.tame γ).eventually.and (marks.isTwisted.tame γ).eventually).and (hS.eventually.and marks.isTwisted.eventually))).exists
  refine invariant_of_gap (law := law) (.of_bounds (k := Fintype.card Γ * (h + θ⁻¹)) (N := 0) hθ hθ ?_) hθ ?_
  · filter_upwards [eventually_all.2 fun γ => (tame γ).1, eventually_all.2 fun γ => (tame γ).2, eventually_ge_atTop 0] with u a b hu
    choose T d deg using fun γ => (a γ).height
    refine ⟨fun v hv => near hu (hu.trans hv.1) (fun γ => (b γ).dist_le v hv) fun γ => (a γ).dist_le v hv, ?_, by simp⟩
    exact .mono ⟨_, near hu hu (fun γ => by simpa using marks.nonneg hu) d,
      degGE_dirSum (fun γ _ => marks.degGE u hu γ) fun γ _ => deg γ⟩ le_rfl (le_of_eq (by rw [Finset.card_univ]; ring))
  filter_upwards [gapS, gapM, eventually_le_mul_log (mul_pos pos hθ) (Fintype.card Γ ^ 3 * h)] with p gapS gapM large mem good u hu
  have lp := log_prime_pos good.1
  have apart := (apart_places W p).smul (f := fun _ => θ * exp u) fun _ _ => by positivity
  have move (g : Γ) (Z y : Γ → G.Sub) : dirSum .univ (fun γ => Z (g * γ)) (fun γ => y (g * γ)) = dirSum .univ Z y := by
    simp only [dirSum, Finset.sup_univ_eq_iSup]
    exact (Equiv.mulLeft g).iSup_congr fun _ => rfl
  rw [← sum_places W good, Finset.smul_sum, gap, lengthMod_sum apart, lengthMod_sum apart, ← Finset.sum_add_distrib]
  have a := Finset.sum_le_sum fun g hg => gap_dirSum_le (apart.1 g hg) .univ (M · u) (fun γ => M (g * γ) (u + log p)) (S · u)
    fun γ => S (g * γ) (u + log p)
  simp only [move _ (M · (u + log p)) (S · (u + log p))] at a
  refine a.trans ?_
  have b := Finset.sum_le_sum fun g hg => overlapMod_le_of_degGE (apart.1 g hg) (fun γ _ => marks.degGE u hu γ) (marks.overlap_le u hu)
  have c := Finset.sum_le_sum (s := .univ) fun γ _ => add_le_add (gapM trivial good γ u hu)
    (mul_le_mul_of_nonneg_left (gapS mem good γ u hu) (val_nonneg (M γ u)))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_size_places W good, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at b c ⊢
  have nonneg : 0 ≤ θ * exp u * log p := by positivity
  linarith [mul_le_mul_of_nonneg_right (total hu) nonneg, mul_le_mul_of_nonneg_right small nonneg,
    mul_le_mul_of_nonneg_right large (exp_pos u).le]

theorem exists_dist_near [IsThick 𝓠] {A B : ℝ → G.Sub} (hA : Algebraic P atTop 𝓠 A) (hB : Invariant P atTop Q ε B) (mem : Q ∈ 𝓠)
    (pos : 0 < ε) : ∃ a, ∀ᶠ u in atTop, |dist (A u) (B u) - a| ≤ 88 * ε := by
  obtain ⟨Q', mem', hA⟩ := hA ε pos
  obtain ⟨s, hs, share⟩ := IsThick.exists_share _ (inter_mem mem' mem)
  obtain ⟨sup, inf⟩ := (hA.mono inter_subset_left le_rfl).sup_inf (hB.mono inter_subset_right le_rfl) pos share hs
  obtain ⟨a, sup⟩ := sup.exists_val share hs
  obtain ⟨b, inf⟩ := inf.exists_val share hs
  refine ⟨a - b, (sup.and inf).mono fun u h => ?_⟩
  rw [MetricLattice.dist_eq, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith [h.1, h.2])

theorem exists_algebraic_of_isTwisted [IsThick 𝓠] {Γ : ℕ → Type} [∀ n, Group (Γ n)] [∀ n, Fintype (Γ n)] [∀ n, SheetGroup (Γ n)]
    {law : ∀ n, Cover.FrobeniusLaw (Γ n)} {W : ∀ n, Cover.Places P (law n)} {S : ∀ n, Γ n → ℝ → G.Sub} (base : G.HasBaseCurve P)
    (marks : ∀ n, G.HasMarks (W n) (Ici 0)) (split : ∀ n, ∀ᶠ p in 𝓠, (law n).measure p {1}ᶜ = 0)
    (fine : ∀ ε > (0 : ℝ), ∃ Q ∈ 𝓠, ∀ᶠ n in atTop, IsTwisted (W n) Q ε (S n)) (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∃ γ, ∃ B : ℝ → G.Sub, Algebraic P atTop 𝓠 B ∧ ∀ᶠ u in atTop, dist (B u) (G.tensor.left (S n γ u)) ≤ 566 * ε := by
  obtain ⟨e, he, late⟩ : ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ ∀ η > (0 : ℝ), ∀ᶠ n in atTop, Fintype.card (Γ n) * e n ≤ η :=
    ⟨fun n => 1 / (n + 1) / Fintype.card (Γ n), fun n => by positivity, fun η pos =>
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pos).mono fun n h => by rwa [mul_div_cancel₀ _ (by positivity)]⟩
  have le (n) : e n ≤ Fintype.card (Γ n) * e n := le_mul_of_one_le_left (he n).le (one_le_card _)
  choose r N e' h M small nonneg bound marks near using fun n => exists_marks base (marks n) (split n) (he n) 0
  replace marks n := isFiniteMarks (small n) (marks n) (isUpperSet_Ici _) (nonneg n) (bound n)
  have sum : Fine P atTop 𝓠 atTop fun n u => dirSum .univ (M n u) (S n · u) := fun η pos =>
    (fine (η / 12) (by positivity)).imp fun Q h => ⟨h.1, by
      filter_upwards [h.2, late (η / 12) (by positivity), late 1 one_pos] with n h a b
      exact (h.invariant_dirSum (marks n) (by positivity) a ((le n).trans b)).mono le_rfl (by linarith)⟩
  obtain ⟨Q, mem, twisted⟩ := fine ε pos
  filter_upwards [twisted, late ε pos, sum.exists_algebraic base pos] with n twisted late ⟨B, hB, close⟩
  obtain ⟨C, hC, mean⟩ := exists_coefficients (he n) hB (near n) .univ
  choose a const using fun γ => exists_dist_near (hC γ) (twisted.invariant γ).left (inter_mem mem (split n)) pos
  obtain ⟨u, hu, close, mean, here⟩ := ((eventually_ge_atTop 0).and (close.and (mean.and (eventually_all.2 const)))).exists
  obtain ⟨γ, best⟩ := Finite.exists_min fun γ => dist (C γ u) (G.tensor.left (S n γ u))
  have each := Finset.sum_le_sum (s := .univ) fun g _ =>
    mul_le_mul (show (Fintype.card (Γ n) : ℝ)⁻¹ - e n ≤ val (M n u g) by linarith [(abs_le.1 ((marks n).abs_val u hu g)).1]) (best g)
      dist_nonneg (val_nonneg _)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_sub, mul_inv_cancel₀ (by positivity)] at each
  have mean := mean (S n · u)
  rw [Finset.card_univ] at mean
  refine ⟨γ, C γ, hC γ, (const γ).mono fun v there => ?_⟩
  linarith [(abs_le.1 there).2, (abs_le.1 (here γ)).1, (marks n).overlap_le u hu, le n,
    mul_le_mul late (dist_le_one (C γ u) (G.tensor.left (S n γ u))) dist_nonneg pos.le]

end Galois

end FontaineMazurTheory.Monodromy
