import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.LevelIndependence

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  (𝒜 : Adic σ F K) {z ζ : Fin 3 → F} {m : σ → ℕ} {w w' : ℝ} {A B : Addr → ℝ} {M N L : Set (Mark F K)} {μ ν : Mark F K} {Y Y' : K.Sub Unit}
  {J : Type*} [Fintype J]

theorem count_nonneg (hw : 0 < w) : 0 ≤ count 𝒜 z w M := countAt_nonneg 𝒜 hw

theorem count_le (hw : 0 < w) : count 𝒜 z w M ≤ w ^ 3 := countAt_le 𝒜 hw

variable (hz : LinearIndependent ℚ_[ℓ] z) (hw : 0 < w)
include hz hw

theorem count_empty : count 𝒜 z w ∅ = w ^ 3 := have _ := hz; countAt_empty 𝒜 (isLevel_stdLevel σ).poly hw

variable (hM : IsProblem M)

theorem count_le_add {μ ν : J → Mark F K} (hμ : ∀ a, IsThickness (μ a).thick) (hν : ∀ a, IsThickness (ν a).thick) (e : ∀ a, (μ a).shift = (ν a).shift) :
    count 𝒜 z w (.range μ) ≤ count 𝒜 z w (.range ν) +
      ∑ a, (mass ((μ a).thick ⊔ (ν a).thick) - mass (μ a).thick + mass (μ a).thick * exc (μ a).sub (ν a).sub) :=
  countAt_le_add 𝒜 hz (isLevel_stdLevel σ) hw hμ hν e

theorem abs_count_sub_le {μ ν : J → Mark F K} (hμ : ∀ a, IsThickness (μ a).thick) (hν : ∀ a, IsThickness (ν a).thick) (e : ∀ a, (μ a).shift = (ν a).shift) :
    |count 𝒜 z w (.range μ) - count 𝒜 z w (.range ν)| ≤ ∑ a, (massDist (μ a).thick (ν a).thick + mass (μ a).thick * dist (μ a).sub (ν a).sub) :=
  abs_countAt_sub_le 𝒜 hz (isLevel_stdLevel σ) hw hμ hν e

include hM

theorem count_le_count (hN : IsProblem N) (h : Stronger M N) : count 𝒜 z w M ≤ count 𝒜 z w N :=
  countAt_le_countAt 𝒜 hz (isLevel_stdLevel σ).poly hw hM hN h

theorem count_anti (h : N ⊆ M) : count 𝒜 z w M ≤ count 𝒜 z w N := count_le_count 𝒜 hz hw hM (hM.subset h) (.of_subset h)

theorem count_sub_mem (l : w ≤ w') : count 𝒜 z w' M - count 𝒜 z w M ∈ Set.Icc 0 (w' ^ 3 - w ^ 3) :=
  countAt_sub_mem 𝒜 hz (isLevel_stdLevel σ).poly hw hM l

theorem count_mono (l : w ≤ w') : count 𝒜 z w M ≤ count 𝒜 z w' M := sub_nonneg.1 (count_sub_mem 𝒜 hz hw hM l).1

theorem abs_count_sub_le_degree (hw' : 0 < w') : |count 𝒜 z w M - count 𝒜 z w' M| ≤ |w ^ 3 - w' ^ 3| :=
  abs_countAt_sub_le_degree 𝒜 hz (isLevel_stdLevel σ).poly hw hM hw'

theorem count_sub_union_le (hN : IsProblem N) (hL : IsProblem L) (h : Stronger M N) (l : w ≤ w') :
    count 𝒜 z w M - count 𝒜 z w (M ∪ L) ≤ count 𝒜 z w' N - count 𝒜 z w' (N ∪ L) :=
  countAt_sub_union_le 𝒜 hz (isLevel_stdLevel σ).poly hw hM hN hL h l

theorem count_sub_insert_le (hN : IsProblem N) (hμ : IsThickness μ.thick) (h : Stronger M N) (l : w ≤ w') :
    count 𝒜 z w M - count 𝒜 z w (insert μ M) ≤ count 𝒜 z w' N - count 𝒜 z w' (insert μ N) := by
  simpa only [Set.union_insert, Set.union_empty] using count_sub_union_le 𝒜 hz hw hM hN (.insert .empty hμ) h l

theorem count_insert_le (hμ : IsThickness μ.thick) : count 𝒜 z w (insert μ M) ≤ count 𝒜 z w M := count_anti 𝒜 hz hw (hM.insert hμ) (by simp)

theorem count_insert_le_add (hA : IsThickness A) (hB : IsThickness B) :
    count 𝒜 z w (insert ⟨ζ, A, Y⟩ M) ≤ count 𝒜 z w (insert ⟨ζ, B, Y'⟩ M) + (mass (A ⊔ B) - mass A + mass A * exc Y Y') := by
  simpa only [Set.range_const, Set.union_singleton, Fintype.sum_unique, count] using countAt_union_le_add 𝒜 hz (isLevel_stdLevel σ) hw hM
    (μ := fun _ : Unit => ⟨ζ, A, Y⟩) (ν := fun _ => ⟨ζ, B, Y'⟩) (fun _ => hA) (fun _ => hB) fun _ => rfl

theorem count_eq_of_sol (hN : IsProblem N)
    (h : ∀ R : Chart (Idx (stdLevel σ) w), (∀ μ ∈ M ∪ N, On (↑R.sites)ᶜ μ.sub) → sol 𝒜 z R M = sol 𝒜 z R N) : count 𝒜 z w M = count 𝒜 z w N :=
  (countAt_le_of_sol 𝒜 hz (isLevel_stdLevel σ).poly hw hM hN fun R o => (h R o).le).antisymm
    (countAt_le_of_sol 𝒜 hz (isLevel_stdLevel σ).poly hw hN hM fun R o => (h R (Set.union_comm .. ▸ o)).ge)

private theorem count_top_mark (hA : IsThickness A) : count 𝒜 z w (insert ⟨ζ, A, ⊤⟩ M) = count 𝒜 z w M :=
  count_eq_of_sol 𝒜 hz hw (hM.insert hA) hM fun R _ => by simp [sol_insert]

theorem count_sub_insert_le_mass (hμ : IsThickness μ.thick) : count 𝒜 z w M - count 𝒜 z w (insert μ M) ≤ mass μ.thick * (1 - rk μ.sub) := by
  rw [sub_le_iff_le_add']
  simpa [count_top_mark 𝒜 hz hw hM hμ, excess_of_ge₂] using count_insert_le_add 𝒜 (ζ := μ.shift) (Y := ⊤) (Y' := μ.sub) hz hw hM hμ hμ

theorem count_insert_sup (hA : IsThickness A) (hB : IsThickness B) :
    count 𝒜 z w (insert ⟨ζ, A ⊔ B, Y⟩ M) = count 𝒜 z w (insert ⟨ζ, A, Y⟩ (insert ⟨ζ, B, Y⟩ M)) := by
  refine count_eq_of_sol 𝒜 hz hw (hM.insert (hA.sup hB)) (.insert (hM.insert hB) hA) fun R o => ?_
  have k (A) : Indep (kernel 𝒜 z R ζ A) Y := On.indep_compl (on_kernel 𝒜 R) (o _ (.inl (.inl rfl)))
  have := inf_sup_pow (k A) (k B)
  simp only [Lin.Sub.pow_unit] at this
  simp only [sol_insert, kernel_sup 𝒜 R hz (isLevel_stdLevel σ).poly, this]; ac_rfl

theorem count_insert_inf (hA : IsThickness A) :
    count 𝒜 z w (insert ⟨ζ, A, Y ⊓ Y'⟩ M) = count 𝒜 z w (insert ⟨ζ, A, Y⟩ (insert ⟨ζ, A, Y'⟩ M)) := by
  refine count_eq_of_sol 𝒜 hz hw (hM.insert hA) (.insert (hM.insert hA) hA) fun R o => ?_
  have k : On R.sites (kernel 𝒜 z R ζ A) := on_kernel 𝒜 R
  have := inf_sup_pow (On.indep_compl k (o _ (.inr (.inl rfl)))).symm (On.indep_compl k (o _ (.inr (.inr (.inl rfl))))).symm
  simp only [Lin.Sub.pow_unit, sup_comm _ (kernel ..)] at this
  simp only [sol_insert, this]; ac_rfl

omit hw hM in
theorem continuous_count {X : Type*} [TopologicalSpace X] {w : X → ℝ} {A : J → X → Addr → ℝ} {Y : J → X → K.Sub Unit} (hw : ∀ x, 0 < w x) (c : Continuous w)
    (hA : ∀ a, IsFamily (A a)) (hY : ∀ a, Continuous (Y a)) (ζ : J → Fin 3 → F) :
    Continuous fun x => count 𝒜 z (w x) (.range fun a => ⟨ζ a, A a x, Y a x⟩) := continuous_countAt 𝒜 hz (isLevel_stdLevel σ) hw c hA hY ζ

end SteinbergRankThree.Coordinates
