import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.GeneralSection
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Koszul

noncomputable section

namespace SteinbergForms.Cube

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {Ω : Lin} {I ι : Type} [Fintype I] [Fintype ι] {A B : Finset I → Ω.Sub Unit} {j k : ℕ}

def pick (A : Finset I → Ω.Sub Unit) (j k : ℕ) : Ω.Sub (Finset I) := sum fun s => if #s + j = k then A s else ⊥

theorem mem_pick {v} : v ∈ pick A j k ↔ v ∈ sum A ∧ ∀ s, #s + j ≠ k → v s = 0 := by
  simp only [pick, mem_sum, ← forall_and]
  refine forall_congr' fun s => ?_
  split <;> simp +contextual [*, funext_iff]

theorem pick_inf : pick A j k ⊓ sum B = pick (fun s => A s ⊓ B s) j k := by ext; simp [mem_pick, forall_and, and_right_comm]

variable [LinearOrder I]

omit [Fintype I] in
theorem d_app (v : Finset I → Ω.M) : (d I).app v = SteinbergRankThree.Lam.kos (R := ℤ) 1 v := by rw [d, Mat.of_app]; rfl

omit [Fintype I] in
theorem d_d (v : Finset I → Ω.M) : (d I).app ((d I).app v) = 0 := by rw [d_app, d_app, SteinbergRankThree.Lam.kos_kos (by simp)]

omit [Fintype I] in
theorem d_congr {v w : Finset I → Ω.M} {s} (h : ∀ t, #t + 1 = #s → v t = w t) : (d I).app v s = (d I).app w s := by
  simp only [d, Mat.of_app]; exact sum_congr rfl fun c m => by rw [h _ (card_erase_add_one m)]

theorem d_mem (h : Monotone A) {v} (m : v ∈ sum A) : (d I).app v ∈ sum A := mem_sum.2 fun s => by
  convert _root_.sum_mem (t := s) fun c _ => zsmul_mem (h (erase_subset c s) (mem_sum.1 m _)) ((-1) ^ #(s.filter (· < c))) using 1
  ext; simp [d]

theorem d_mem_pick (h : Monotone A) {v} (m : v ∈ pick A 1 k) : (d I).app v ∈ pick A 0 k := mem_pick.2
  ⟨d_mem h (mem_pick.1 m).1, fun s n => (d_congr (w := 0) fun t e => (mem_pick.1 m).2 t (e ▸ n)).trans (by simp)⟩

variable [Tensor Ω]

@[simp] theorem rk_sum (A : ι → Ω.Sub Unit) : rk (sum A) = ∑ a, rk (A a) := by
  rw [← rk_pi, ← rk_reindex (Equiv.prodPUnit ι)]; congr 1; ext; simp

def cycles (A B : Finset I → Ω.Sub Unit) (j k : ℕ) : Ω.Sub (Finset I) := pick A j k ⊓ (sum B).comap (d I)

theorem coh_nonneg (A B : Finset I → Ω.Sub Unit) (k) : 0 ≤ coh A B k := exc_nonneg ..

theorem cycles_inf (a : Monotone A) (j k) : cycles A (fun s => A s ⊓ B s) j k = cycles A B j k := by
  rw [cycles, cycles, ← sum_inf, Lin.Sub.comap_inf, ← inf_assoc, inf_of_le_left (b := (sum A).comap (d I)) fun _ m => d_mem a (mem_pick.1 m).1]

theorem coh_inf (a : Monotone A) (k) : coh A (fun s => A s ⊓ B s) k = coh A B k := by
  have l : part A k ≤ sum A := fun _ m => (mem_pick (j := 0) |>.1 m).1
  have c : sum A ≤ (sum A).comap (d I) := fun _ => d_mem a
  rw [coh, coh, ← sum_inf, Lin.Sub.comap_inf, ← inf_assoc, inf_of_le_left (l.trans c), inf_sup_assoc_of_le _ (map_le_iff.2 c), excess_eq_rank_sub_rank_inf₂, ← inf_assoc,
    inf_of_le_left (inf_le_of_left_le l), excess_eq_rank_sub_rank_inf₂]

theorem coh_eq (a : Monotone A) (b : Monotone B) (k) :
    coh A B k = rk (cycles A B 0 k) + rk (cycles A B 1 k) - rk (pick A 0 k ⊓ sum B) - rk (pick A 1 k) := by
  have le : (pick A 1 k).map (d I) ≤ pick A 0 k := map_le_iff.2 fun _ => d_mem_pick a
  have e : cycles A B 0 k ⊓ (sum B ⊔ (sum A).map (d I)) = pick A 0 k ⊓ sum B ⊔ (pick A 1 k).map (d I) := by
    refine le_antisymm (fun v ⟨⟨m, _⟩, n⟩ => ?_) (sup_le (fun v m => ⟨⟨m.1, d_mem b m.2⟩, le_sup_left (a := sum B) m.2⟩) <|
      le_inf (le_inf le (map_le_iff.2 fun v _ => by simp [d_d])) (le_sup_of_le_right (Lin.Sub.map_mono _ fun _ m => (mem_pick.1 m).1)))
    obtain ⟨y, hy, _, ⟨x, hx, rfl⟩, e⟩ := Lin.Sub.mem_sup.1 n
    let z (s : Finset I) := if #s + 1 = k then x s else 0
    have hz : z ∈ pick A 1 k := mem_sum.2 fun s => by simp only [z]; split; exacts [mem_sum.1 hx s, by simp [funext_iff]]
    have t := sub_mem (H := pick A 0 k) m (d_mem_pick a hz)
    refine Lin.Sub.mem_sup.2 ⟨_, ⟨t, mem_sum.2 fun s => ?_⟩, _, ⟨z, hz, rfl⟩, sub_add_cancel ..⟩
    by_cases h : #s = k
    · rw [← e, Pi.sub_apply, d_congr (v := z) (w := x) fun t e => by simp [z, e, h]]; simpa using mem_sum.1 hy s
    · simp [(mem_pick.1 t).2 s h]
  have s := rk_sup_add_inf (pick A 0 k ⊓ sum B) ((pick A 1 k).map (d I))
  rw [← e, inf_right_comm (pick A 0 k), inf_of_le_right le] at s
  change exc (cycles A B 0 k) _ = _
  rw [excess_eq_rank_sub_rank_inf₂, cycles.eq_1 _ _ 1, Scalar.rk_inf_comap (pick A 1 k)]; linarith [rk_exact (d I) (pick A 1 k)]

theorem coh_zero (a : Monotone A) (b : Monotone B) : coh A B 0 = exc (A ∅ ⊓ univ.inf fun i => B {i}) (B ∅) := by
  have z : pick A 1 0 = ⊥ := rk_eq_zero.1 (by simp [pick, rk_bot])
  have r : rk (cycles A B 0 0) = rk (pick (fun s => A s ⊓ univ.inf fun i => B {i}) 0 0) := by
    congr 1; ext v
    simp only [cycles, ← pick_inf, Lin.Sub.mem_inf]
    refine and_congr_right fun m => ?_
    have z := (mem_pick.1 m).2
    simp only [Lin.Sub.mem_comap, mem_sum, mem_finsetInf]
    refine ⟨fun h s i _ => ?_, fun h s => ?_⟩
    · obtain rfl | n := eq_or_ne s ∅
      exacts [by simpa [d_app] using h {i}, by simp [z s (by simpa)]]
    by_cases e : #s = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.1 e; simpa [d_app] using h ∅ i
    · rw [d_congr (w := 0) fun t _ => z t (by omega)]; simp
  rw [coh_eq a b, r, cycles, z, pick_inf, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (Finset.le_inf fun i _ => b (empty_subset {i}))]
  simp [pick, apply_ite rk, rk_bot]

theorem sum_coh (a : Monotone A) (b : Monotone B) :
    ∑ k ∈ range (Fintype.card I + 1), (-1) ^ k * coh A B k = ∑ s, (-1) ^ #s * exc (A s) (B s) := by
  let r (k) : ℝ := (-1) ^ k * (rk (pick A 1 k) - rk (cycles A B 1 k))
  have e (k) : (-1) ^ k * coh A B k = ∑ s with #s = k, (-1) ^ #s * exc (A s) (B s) + (r (k + 1) - r k) := by
    have s : pick A 1 (k + 1) = pick A 0 k := by simp [pick]
    have t : ∑ s with #s = k, (-1) ^ #s * exc (A s) (B s) = (-1) ^ k * (rk (pick A 0 k) - rk (pick A 0 k ⊓ sum B)) := by
      simp only [pick_inf]; simp only [pick, rk_sum, ← sum_sub_distrib, mul_sum, sum_filter, add_zero]
      exact sum_congr rfl fun s _ => by split <;> simp [*, excess_eq_rank_sub_rank_inf₂]
    simp only [coh_eq a b, r, cycles, s, t]; ring
  have z : pick A 1 0 = ⊥ := rk_eq_zero.1 (by simp [pick, rk_bot])
  have t : cycles A B 1 (Fintype.card I + 1) = pick A 1 _ := inf_of_le_left fun v m => mem_sum.2 fun s => by
    rw [d_congr (w := 0) fun t e => (mem_pick.1 m).2 t (by have := s.card_le_univ; omega)]; simp
  simp only [e, sum_add_distrib, sum_range_sub]
  rw [sum_fiberwise_of_maps_to fun s _ => mem_range_succ_iff.2 s.card_le_univ]; simp only [r, t]; simp [cycles, z]

theorem coh_top (A B : Finset I → Ω.Sub Unit) : exc (A univ) (B univ ⊔ univ.sup fun i => A {i}ᶜ) ≤ coh A B (Fintype.card I) := by
  refine le_trans (excess_mono₃ (fun v m => ?_) ?_) (excess_map_le₃ (.pull fun _ : Unit => univ) ..)
  refine ⟨fun s => if s = univ then v () else 0, ⟨mem_sum.2 fun s => ?_, mem_sum.2 fun s => ?_⟩, by simp⟩
  · simp only [card_eq_iff_eq_univ]; split <;> simp [*]
  · rw [d_congr (w := 0) fun t e => by have := s.card_le_univ; exact ite_eq_right (by rintro rfl; simp at e; omega)]; simp
  refine map_le_iff.2 (sup_le (fun v m => le_sup_left (a := B univ) (by simpa using mem_sum.1 m univ)) <|
    map_le_iff.2 fun v m => le_sup_right (a := B univ) ?_)
  convert _root_.sum_mem (t := univ) fun c h => zsmul_mem (le_sup (f := fun i => A {i}ᶜ) h (mem_sum.1 m {c}ᶜ)) ((-1) ^ #(univ.filter (· < c))) using 1
  ext; simp [d, compl_singleton, -sum_erase_eq_sub]

end SteinbergForms.Cube
