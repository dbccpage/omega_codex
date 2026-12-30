import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Shuffle
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.SortedFlagStacks

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Maass Maass.HardSubspace₂.Permutations Finset Equiv

variable {Λ Λ' G : Type*} [Lattice Λ] [BoundedOrder Λ] [Lattice Λ'] [BoundedOrder Λ'] [CommGroup G] {I : Type} [DecidableEq I] (T : ℕ)

theorem hom_sorted (φ : BoundedLatticeHom Λ Λ') (F) : ∀ j r, φ (sorted F j r) = sorted (fun t => φ (F t)) j r
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | j + 1, r + 1 => by simp [sorted_succ, hom_sorted φ F j]

section
variable [RankLattice Λ] (ρ : G →* Λ ≃o Λ) (hρ : ∀ g X, rk (ρ g X) = rk X) {D : Λ → ℝ} (moves : ∀ g X, D (ρ g X) ≤ D X)
  (sorts : ∀ F, ∑ t ∈ range T, D (sorted F T (t + 1)) ≤ ∑ t ∈ range T, D (F t))
include hρ moves sorts

theorem exists_single (g : G) : ∃ O, ControlsAutomorphisms ρ T {g} O ∧ ∀ F, ∑ t ∈ range T, D (O F t) ≤ ∑ t ∈ range T, D (F t) := by
  have d (q X Y) : dist (ρ q X) (ρ q Y) = dist X Y := by simp only [dist_eq_rk, ← OrderIso.map_sup, ← OrderIso.map_inf, hρ]
  have m (p q X) : ρ p (ρ q X) = ρ (p * q) X := by rw [map_mul]; rfl
  have d' (q X Y) : dist X (ρ q⁻¹ Y) = dist (ρ q X) Y := by rw [← d q, m, mul_inv_cancel, _root_.map_one]; rfl
  refine ⟨fun F t => ρ (g ^ t)⁻¹ (sorted (fun s => ρ (g ^ s) (F s)) T (t + 1)), ⟨?_, ?_, ?_, fun F F' => ?_, fun F => ?_, fun F B h => ?_⟩,
    fun F => (sum_le_sum fun _ _ => moves ..).trans ((sorts _).trans (sum_le_sum fun _ _ => moves ..))⟩
  · rintro F g rfl t
    rw [m, pow_succ, mul_inv_rev, mul_inv_cancel_left]; exact (ρ _).monotone (sorted_antitone _ _ (Nat.le_succ _))
  · intro q F h t
    rw [m, show q * (g ^ (t + 1))⁻¹ = (g ^ t)⁻¹ * (q * g⁻¹) by rw [pow_succ, mul_inv, mul_left_comm], ← m, iso_sorted (ρ (q * _))]
    refine (ρ _).monotone ((sorted_monotone _ _ T.le_succ).trans (sorted_shift (fun s => ?_) ..))
    rw [m, pow_succ', mul_assoc, inv_mul_cancel_left, mul_comm, ← m]; exact (ρ _).monotone (h s)
  · exact fun p a b c d e F h t => e _ (sorted_induction p a b c d (fun s _ => e _ (h s)) _)
  · simp only [total, d]; exact (sum_dist_sorted_le ..).trans (by simp only [d, le_rfl])
  · simpa only [total, energy, hρ, d'] using total_sorted_le T fun s => ρ (g ^ s) (F s)
  · have e (t : ℕ) : ρ (g ^ t) B = B := by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, ← m, h g rfl, ih]
    simp only [total_comm T _ fun _ => B]
    convert sum_dist_sorted_le (fun _ => B) (fun s => ρ (g ^ s) (F s)) T using 1 <;> refine sum_congr rfl fun t k => ?_
    · rw [d', e, (sorted_le (X := fun _ => B) (fun _ _ => le_rfl) t.succ_pos).antisymm (le_sorted (fun _ _ => le_rfl) (mem_range.1 k))]
    · rw [← d (g ^ t), e]

theorem exists_family [Finite G] (H : I → Set G) (s : Finset I) : ∃ O : Finset I → (ℕ → Λ) → ℕ → Λ, ∀ S ⊆ s, ControlsAutomorphisms ρ T (⋃ i ∈ S, H i) (O S) ∧
    (∀ F, ∑ t ∈ range T, D (O S F t) ≤ ∑ t ∈ range T, D (F t)) ∧ ∀ F, ∑ i ∈ S, total T (O S F) (O (S.erase i) F) ≤ 2 * (energy T F - energy T (O S F)) := by
  have all {H : Set G} (h : H.Finite) : ∃ O, ControlsAutomorphisms ρ T H O ∧ ∀ F, ∑ t ∈ range T, D (O F t) ≤ ∑ t ∈ range T, D (F t) := by
    induction H, h using Set.Finite.induction_on with
    | empty => exact ⟨_, controlsAutomorphisms_id ρ T, fun _ => le_rfl⟩
    | @insert g H _ _ ih =>
      obtain ⟨O, o, l⟩ := ih
      obtain ⟨P, p, k⟩ := exists_single T ρ hρ moves sorts g
      exact ⟨_, p.comp o, fun _ => (k _).trans (l _)⟩
  induction s using Finset.induction with
  | empty => exact ⟨fun _ => id, by simpa using controlsAutomorphisms_id ρ T⟩
  | insert j s _ ih =>
    obtain ⟨O, o⟩ := ih
    obtain ⟨P, p, k⟩ := all (H j).toFinite
    refine ⟨fun S => if j ∈ S then fun F => P (O (S.erase j) F) else O S, fun S l => ?_⟩
    obtain ⟨a, d, b⟩ := o _ (subset_insert_iff.1 l)
    by_cases m : j ∈ S
    · simp only [ite_eq_left m]
      refine ⟨by simpa only [← set_biUnion_insert, insert_erase m] using p.comp a, fun _ => (k _).trans (d _), fun F => ?_⟩
      rw [← add_sum_erase _ _ m, ite_eq_right (notMem_erase j S), total_comm]
      refine (add_le_add (p.cost _) ((sum_le_sum fun i k => ?_).trans (b F))).trans (by linarith)
      rw [ite_eq_left (mem_erase.2 ⟨(mem_erase.1 k).1.symm, m⟩), erase_right_comm]; exact p.contract ..
    · rw [erase_eq_of_notMem m] at a b d
      simpa only [mem_erase, m, and_false, ite_false] using ⟨a, d, b⟩

end

variable {L : Lin} [Tensor L] {α : Type*} [Fintype α] {κ : Type} [Finite κ] [Fintype I] (Q : Partition L α) (X : L.Sub Unit) (π : α → Perm I)

theorem leak_act_sign_le (σ : α → κ → κ) (s) : shuffleExcessLeak Q σ (act (sign Q s) X) ≤ shuffleExcessLeak Q σ X := by
  let f := (sign Q s).1
  let Δ : L.Map κ κ := ⟨fun x c => f (x c), inter fun c => f.graph.comap (.prod (.pull fun _ => c) (.pull fun _ => c)),
    fun x y => mem_inter.trans ((forall_congr' fun c => rel_comap_prod.trans (by simp)).trans funext_iff.symm)⟩
  have a x c : Δ x c = f (x c) := rfl
  have e : (act (sign Q s) X).pow κ = Δ.image (X.pow κ) := by
    ext y; refine mem_pow.trans ((forall_congr' fun c => mem_img (v := y c)).trans ?_)
    simp [Classical.skolem, forall_and, funext_iff, a, mem_elements₃, f]
  have r a v : f (proj Q {a} v) = proj Q {a} ((s a : ℤ) • v) := (reflect_apply Q s (proj_single_mem Q)).trans (map_zsmul ..).symm
  have k a v : proj Q {a} (f v) = f (proj Q {a} v) := by nth_rw 1 [← sum_proj_apply Q v, map_sum f]; simp only [r, Hard.proj_sum]
  have c : (mixPull Q σ).comp Δ = Δ.comp (mixPull Q σ) := by ext; simp [mixPull_apply, a, k]
  rw [shuffleExcessLeak_eq, shuffleExcessLeak_eq, e, ← Lin.Map.image_comp, c, Lin.Map.image_comp]; exact Δ.excess_image_le₄ ..

omit [DecidableEq I] in
theorem leak_sum_shuffledRankExcess_sorted_le (F) : ∑ t ∈ range T, shuffledLeakRankExcess Bool Q (sorted F T (t + 1)) π ≤ ∑ t ∈ range T, shuffledLeakRankExcess Bool Q (F t) π := by
  let S := mixPull Q fun a (c : I → Bool) => c ∘ π a
  let S' := mixPull Q fun a (c : I → Bool) => c ∘ (π a).symm
  let e : L.Sub _ ≃o L.Sub _ := Equiv.toOrderIso ⟨S.image, S'.image, fun _ => by rw [← Lin.Map.image_comp, mixPull_symm_comp_mixPull, Lin.Map.image_one],
    fun _ => by erw [← Lin.Map.image_comp, mixPull_symm_comp_mixPull Q fun a => (π a).symm, Lin.Map.image_one]⟩ (fun _ _ => S.image_mono) fun _ _ => S'.image_mono
  let φ : BoundedLatticeHom (L.Sub Unit) (L.Sub (I → Bool)) :=
    ⟨⟨⟨pow _, fun _ _ => pow_sup ..⟩, fun _ _ => by ext; simp [forall_and]⟩, by ext; simp, by ext; simp [funext_iff]⟩
  have d X : dist (e (φ X)) (φ X) = 2 * shuffledLeakRankExcess Bool Q X π := by
    rw [dist_eq_two_mul_excess, shuffledLeakRankExcess, shuffleExcessLeak_eq]; erw [rk_shuffle, add_sub_cancel_right]; rfl
  simpa [← iso_sorted, ← hom_sorted, d, ← mul_sum] using sum_dist_sorted_le (fun t => e (φ (F t))) (fun t => φ (F t)) T

structure IsSmoothing (S : Finset I) (F : ℕ → L.Sub Unit) : Prop where
  anti (t) : F (t + 1) ≤ F t
  lowers : ∀ i ∈ S, ∀ A t, proj Q ((π · i) ⁻¹' A) ∈ into (F (t + 1)) (F t)
  idle {B} : (∀ i ∈ S, SplitsBy Q (π · i) B) → ∑ t ∈ range T, dist (F t) B ≤ T * dist X B
  leak : ∑ t ∈ range T, shuffledLeakRankExcess Bool Q (F t) π ≤ T * shuffledLeakRankExcess Bool Q X π

theorem exists_smoothings (two : Halves L) :
    ∃ F : Finset I → ℕ → L.Sub Unit, ∀ S, IsSmoothing T Q X π S (F S) ∧ ∑ i ∈ S, total T (F S) (F (S.erase i)) ≤ 2 * T ^ 2 := by
  obtain ⟨O, o⟩ := exists_family T (act.comp (sign Q)) (fun _ => rk_act _) (D := (shuffledLeakRankExcess Bool Q · π)) (fun _ _ => leak_act_sign_le ..)
    (leak_sum_shuffledRankExcess_sorted_le T Q π) (fun i => {s | ∃ A, s ⁻¹' {-1} = (π · i) ⁻¹' A}) univ
  refine ⟨fun S => O S fun _ => X, fun S => ?_⟩
  obtain ⟨o, d, c⟩ := o S (subset_univ S)
  have anti t : O S (fun _ => X) (t + 1) ≤ O S (fun _ => X) t := by simpa using o.keeps (g := 1) (F := fun _ => X) (by simp [Steps]) t
  refine ⟨⟨anti, fun i m A t => ?_, fun h => (o.idle _ fun g m => ?_).trans (by simp [total]), by simpa using d fun _ => X⟩, ?_⟩
  · obtain ⟨g, e⟩ := exists_sign ((π · i) ⁻¹' A)
    exact e ▸ two.proj_mem Q (anti t) (o.steps _ g (Set.mem_iUnion₂.2 ⟨i, m, A, e⟩) t)
  · obtain ⟨i, m, A, e⟩ := Set.mem_iUnion₂.1 m
    exact act_eq_iff.2 (sign_mem Q (e ▸ h i m A))
  · have a : 0 ≤ energy T (O S fun _ => X) := sum_nonneg fun t _ => mul_nonneg t.cast_nonneg (rk_nonneg _)
    have b : energy T (fun _ => X) ≤ #(range T) • (T : ℝ) := sum_le_card_nsmul _ _ _ fun t m =>
      (mul_le_of_le_one_right t.cast_nonneg (rk_le_one X)).trans (mod_cast (mem_range.1 m).le)
    rw [card_range, nsmul_eq_mul] at b; linarith [c fun _ => X]

end LanglandsGroupTheory.Hard
