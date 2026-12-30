import Gln.GaussianModel.RankTwo.Square.Tilings

noncomputable section
namespace RankTwoForms.Integers.Taylor
open Filter Topology MeasureTheory Set

structure Tiling (s : Finset Posn) (ℓ : ℝ) (A : Set Posn) : Prop where
  disjoint : (s : Set Posn).PairwiseDisjoint (boxAt · ℓ)
  subset : ∀ x ∈ s, boxAt x ℓ ⊆ A
  volume_eq : volume A = .ofReal (s.card * ℓ)

variable {s : Finset Posn} {ℓ b : ℝ} {A : Set Posn} {m n : ℕ}

theorem Tiling.ae_eq (t : Tiling s ℓ A) : (⋃ x ∈ s, boxAt x ℓ) =ᵐ[volume] A :=
  ae_eq_of_subset_of_measure_ge (iUnion₂_subset t.subset) (by rw [measure_biUnion_finset t.disjoint (by simp)]; simp [t.volume_eq])
    (s.measurableSet_biUnion (by simp)).nullMeasurableSet (t.volume_eq ▸ ENNReal.ofReal_ne_top)

theorem mem_closure_boxAt (ξ : Posn) (p : 0 < ℓ) : ξ ∈ closure (boxAt ξ ℓ) := by
  wlog l : sideOf ℓ ≤ 2⁻¹ generalizing ℓ
  · exact closure_mono (boxAt_mono (min_le_left ..)) (this (lt_min p (volOf_pos (a := 2⁻¹) (by simp))) ((sideOf_le_iff (by simp)).2 (min_le_right ..)))
  have := sideOf_pos p
  rw [boxAt_eq_positionBox (.inl l), positionBox, closure_prod_eq, closure_Ioo (by linarith)]
  exact ⟨by simp [this.le], subset_closure (by simpa)⟩

theorem _root_.RankTwoForms.Tiling.exists_finset {α : Type} [Fintype α] {c : α → Posn} (t : RankTwoForms.Tiling b ℓ c) (ξ) : ∃ s, Tiling s ℓ (boxAt ξ b) := by
  classical
  refine ⟨Finset.univ.image (ξ + c ·), ?_, Finset.forall_mem_image.2 fun k _ => t.subset ξ k, ?_⟩
  · rw [Finset.coe_image]; rintro _ ⟨j, -, rfl⟩ _ ⟨k, -, rfl⟩ h
    exact t.disjoint ξ (mt (congrArg (ξ + c ·)) h)
  · rw [Finset.card_image_of_injective _ fun j k h => by_contra fun n => (nonempty_boxAt (ξ := ξ + c k) t.pos).ne_empty (by
      simpa [Function.onFun, add_left_cancel h] using t.disjoint ξ n), volume_boxAt, Finset.card_univ, t.card_mul]

theorem le_integral_of_covers {g : Posn → ℝ} {c : ℝ} (r : ℝ) (p : 0 < n) (i : Integrable g) (z : 0 ≤ g)
    (h : ∀ (s : Finset Posn) y, (∀ᵐ σ : Posn, |σ.1| ≤ r → σ ∈ ⋃ x ∈ s, boxAt (y + x) (volOf (n : ℝ)⁻¹)) → c ≤ ∑ x ∈ s, g (y + x)) :
    volOf (n : ℝ)⁻¹ * c ≤ ∫ u, g u := by
  obtain ⟨m, big⟩ := exists_nat_gt (2 * |r| + 1)
  have b : 0 < (n : ℝ)⁻¹ := by positivity
  have one : (1 : ℝ) ≤ m := by linarith [abs_nonneg r]
  obtain ⟨s, t⟩ : ∃ s, Tiling s (volOf (n : ℝ)⁻¹) (boxAt (-|r| - 1, 0) m) := by
    obtain rfl | l : n = 1 ∨ 2 ≤ n := by omega
    · simpa using (tiling_nat m).exists_finset _
    · exact (exists_tiling_one l).elim fun _ t => ((tiling_nat m).comp t).exists_finset _
  have j (x) : IntegrableOn (fun y => g (y + x)) (boxAt 0 (volOf (n : ℝ)⁻¹)) := (i.comp_add_right x).integrableOn
  rw [← integral_boxAt_const (ξ := 0) (volOf_pos b).le]
  refine (setIntegral_mono_on (by simp) (integrable_finsetSum s fun x _ => j x) (by simp) fun y k => h s y ?_).trans ?_
  · filter_upwards [(measurePreserving_sub_right volume y).quasiMeasurePreserving.ae (t.ae_eq.trans (boxAt_ae_eq one)).mem_iff] with σ e l
    have := e.2 (by have := mem_boxAt.1 k; have := Nat.cast_inv_le_one (α := ℝ) n; simp [sideOf_volOf b.le] at *; grind)
    simpa only [mem_iUnion, sub_mem_boxAt, add_comm] using this
  · rw [integral_finsetSum s fun x _ => j x]
    simp only [integral_boxAt_add, zero_add]
    rw [← integral_biUnion_finset s (by simp) t.disjoint fun _ _ => i.integrableOn]
    exact setIntegral_le_integral i (.of_forall z)

end RankTwoForms.Integers.Taylor
