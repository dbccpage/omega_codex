import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Kernels
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.BoundedMaps
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PolynomialSequences

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  (𝒜 : Adic σ F K) {z ζ : Fin 3 → F} {m : σ → ℕ} {w w' : ℝ} {A B : Addr → ℝ} {M N L : Set (Mark F K)} {μ ν : Mark F K} {Y Y' : K.Sub Unit}
  {J : Type*} [Fintype J]

theorem countAt_nonneg (hw : 0 < w) : 0 ≤ countAt 𝒜 z m w M := by
  rw [countAt_eq_portion]; exact mul_nonneg (by positivity) (portion_nonneg 𝒜)

theorem countAt_le (hw : 0 < w) : countAt 𝒜 z m w M ≤ w ^ 3 := by
  rw [countAt_eq_portion]; exact mul_le_of_le_one_right (by positivity) (portion_le_one 𝒜)

theorem Mark.cond_mono (e : μ.shift = ν.shift) (l : ∀ u, ν.thick u ≤ max (μ.thick u) 0) {x} (h : μ.cond z m w x) : ν.cond z m w x := by
  rw [Mark.cond, ← e]; exact Vanishes.mono h fun u p => (le_max_iff.1 (l u)).resolve_right p.not_ge

variable (hz : LinearIndependent ℚ_[ℓ] z)
include hz

section
variable (hm : σ.Poly fun i => ℓ ^ m i) (hw : 0 < w)
include hm hw

omit hz in
theorem countAt_empty : countAt 𝒜 z m w ∅ = w ^ 3 := by rw [countAt_eq_portion, (hasSize_idx hm hw.le).portion_empty]

theorem IsProblem.exists_chart_countAt (hM : IsProblem M) : ∃ R : Chart (Idx m w), 𝒜.top R = ⊤ ∧ (∀ μ ∈ M, On (↑R.sites)ᶜ μ.sub) ∧
    ∀ N ⊆ M, countAt 𝒜 z m w N = w ^ 3 * rk (sol 𝒜 z R N) := by
  obtain ⟨R, -, t, o⟩ := hM.exists_chart 𝒜 hm hw Set.countable_empty
  refine ⟨R, t, o, fun N l => ?_⟩
  rw [rk_sol_countAt 𝒜 R hz hm hw (hM.subset l) fun μ h => o μ (l h), t]; simp [field]

theorem countAt_le_of_sol (hM : IsProblem M) (hN : IsProblem N)
    (h : ∀ R : Chart (Idx m w), (∀ μ ∈ M ∪ N, On (↑R.sites)ᶜ μ.sub) → sol 𝒜 z R M ≤ sol 𝒜 z R N) : countAt 𝒜 z m w M ≤ countAt 𝒜 z m w N := by
  obtain ⟨R, -, o, e⟩ := (hM.union hN).exists_chart_countAt 𝒜 hz hm hw
  grw [e M (by simp), e N (by simp), h R o]

theorem countAt_le_countAt (hM : IsProblem M) (hN : IsProblem N) (h : Stronger M N) : countAt 𝒜 z m w M ≤ countAt 𝒜 z m w N :=
  countAt_le_of_sol 𝒜 hz hm hw hM hN fun R _ => h.sol_le 𝒜 R

theorem countAt_sub_union_le (hM : IsProblem M) (hN : IsProblem N) (hL : IsProblem L) (h : Stronger M N) (l : w ≤ w') :
    countAt 𝒜 z m w M - countAt 𝒜 z m w (M ∪ L) ≤ countAt 𝒜 z m w' N - countAt 𝒜 z m w' (N ∪ L) := by
  trans countAt 𝒜 z m w N - countAt 𝒜 z m w (N ∪ L)
  · obtain ⟨R, -, o, e⟩ := ((hM.union hN).union hL).exists_chart_countAt 𝒜 hz hm hw
    rw [e M (by grind), e N (by grind), e _ (by grind), e _ (by grind), ← mul_sub, ← mul_sub, sol_union, sol_union, ← excess_eq_rank_sub_rank_inf₂, ← excess_eq_rank_sub_rank_inf₂]
    gcongr; exact h.sol_le 𝒜 R
  obtain ⟨B, b⟩ := exists_hasBoundedDistortion hz
  have e (μ : Mark F K) (x : ∀ i, Idx m w i → F) : (μ.cond z m w' fun i => polyInverse z m w' i (poly z i (x i))) ↔ μ.cond z m w x := by
    have k (i) := b.poly_polyInverse (m := m) (i := i) (w := w') (below_mono (by gcongr) (poly_mem_below (z := z) (x i)))
    simp only [Mark.cond, k]
  simp only [countAt_eq_portion, ← mul_sub]
  exact portion_sub_le 𝒜 (hasSize_idx hm hw.le) (hasSize_idx hm (hw.le.trans l)) (hN.union hL).finite (fun μ _ => μ.isCond hz hm)
    (fun μ _ => μ.isCond hz hm) (fun i => polyInverse z m w' i ∘ₗ poly z i) (fun x h => b.moderate_polyInverse hm ((b.tame_poly hm).2 h) _) (by simp)
    (fun μ _ x _ => (e μ x).2) fun μ _ _ x _ => (e μ x).1

theorem countAt_sub_mem (hM : IsProblem M) (l : w ≤ w') : countAt 𝒜 z m w' M - countAt 𝒜 z m w M ∈ Set.Icc 0 (w' ^ 3 - w ^ 3) := by
  constructor
  · obtain ⟨B, b⟩ := exists_hasBoundedDistortion hz
    have k (i) (x : Idx m w i → F) := b.poly_polyInverse (m := m) (i := i) (w := w') (below_mono (by gcongr) (poly_mem_below (z := z) x))
    rw [sub_nonneg, countAt_eq_portion, countAt_eq_portion]
    exact portion_le_of_injective 𝒜 (hasSize_idx hm hw.le) (hasSize_idx hm (hw.le.trans l)) hM.finite (fun μ _ => μ.isCond hz hm)
      (fun μ _ => μ.isCond hz hm) (fun i => polyInverse z m w' i ∘ₗ poly z i) (fun x h => b.moderate_polyInverse hm ((b.tame_poly hm).2 h) _)
      (fun x _ h => (b.faint_poly hm).1 (by simpa [k] using (b.faint_poly hm).2 h)) fun μ _ x _ h => by simpa [Mark.cond, k] using h
  · have := countAt_sub_union_le 𝒜 hz hm hw .empty .empty hM (.of_subset le_rfl) l
    rw [Set.empty_union, countAt_empty 𝒜 hm hw, countAt_empty 𝒜 hm (hw.trans_le l)] at this
    linarith

theorem abs_countAt_sub_le_degree (hM : IsProblem M) (hw' : 0 < w') : |countAt 𝒜 z m w M - countAt 𝒜 z m w' M| ≤ |w ^ 3 - w' ^ 3| := by
  obtain l | l := le_total w w'
  · have h := countAt_sub_mem 𝒜 hz hm hw hM l
    rw [abs_sub_comm, abs_sub_comm (w ^ 3)]; exact abs_le_abs_of_nonneg h.1 h.2
  · have h := countAt_sub_mem 𝒜 hz hm hw' hM l
    exact abs_le_abs_of_nonneg h.1 h.2

end

variable (hm : IsLevel m)
include hm

theorem exc_kernel_sup_le (hw : 0 < w) (R : Chart (Idx m w)) (t : 𝒜.top R = ⊤) (hA : IsThickness A) (hB : IsThickness B) (o : On (↑R.sites)ᶜ Y)
    (o' : On (↑R.sites)ᶜ Y') : w ^ 3 * exc (kernel 𝒜 z R ζ A ⊔ Y) (kernel 𝒜 z R ζ B ⊔ Y') ≤ mass (A ⊔ B) - mass A + mass A * exc Y Y' := by
  have a := excess_kernel_le₂ 𝒜 (ζ := ζ) R hz hm hw hA hB
  have b := excess_kernel_le₂ 𝒜 (ζ := ζ) R hz hm hw .zero hA
  have k : On R.sites (kernel 𝒜 z R ζ A) := on_kernel 𝒜 R
  have c := excess_sup_pow₂ (On.indep_compl k o).symm (On.indep_compl k o').symm
  rw [kernel_of_nonpos 𝒜 R (by simp), mass_of_nonpos (A := 0) (by simp), mass_congr (B := A) (by simp [max_comm]), t, excess_of_ge₂ le_top] at b
  simp only [t, show rk (⊤ : K.Sub Unit) = 1 by simp, one_mul, sub_zero, Lin.Sub.pow_unit, sup_comm _ (kernel ..)] at a b c
  have := exc_nonneg Y Y'
  grw [excess_triangle₄ _ (kernel 𝒜 z R ζ A ⊔ Y'), c, excess_sup_right_le, a, b]
  exact le_of_eq (by field_simp; ring)

theorem countAt_union_le_add (hw : 0 < w) (hM : IsProblem M) {μ ν : J → Mark F K} (hμ : ∀ a, IsThickness (μ a).thick)
    (hν : ∀ a, IsThickness (ν a).thick) (h : ∀ a, (μ a).shift = (ν a).shift) : countAt 𝒜 z m w (M ∪ .range μ) ≤ countAt 𝒜 z m w (M ∪ .range ν) +
      ∑ a, (mass ((μ a).thick ⊔ (ν a).thick) - mass (μ a).thick + mass (μ a).thick * exc (μ a).sub (ν a).sub) := by
  classical
  obtain ⟨R, t, o, e⟩ := ((hM.union (.range hμ)).union (hM.union (.range hν))).exists_chart_countAt 𝒜 hz hm.poly hw
  have k (s : Finset J) : w ^ 3 * exc (sol 𝒜 z R (M ∪ μ '' s)) (sol 𝒜 z R (M ∪ ν '' s)) ≤
      ∑ a ∈ s, (mass ((μ a).thick ⊔ (ν a).thick) - mass (μ a).thick + mass (μ a).thick * exc (μ a).sub (ν a).sub) := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s n ih =>
      simp only [Finset.coe_insert, Set.image_insert_eq, Set.union_insert, sol_insert, Finset.sum_insert n, h a]
      grw [excess_inf_inf, mul_add, ih, exc_kernel_sup_le 𝒜 hz hm hw R t (hμ a) (hν a) (o _ (by simp)) (o _ (by simp)), add_comm]
  grw [e _ Set.subset_union_left, e _ Set.subset_union_right, ← k, ← mul_add]
  simp only [Finset.coe_univ, Set.image_univ]
  gcongr; exact rk_le_rk_add_excess ..

theorem countAt_le_add (hw : 0 < w) {μ ν : J → Mark F K} (hμ : ∀ a, IsThickness (μ a).thick) (hν : ∀ a, IsThickness (ν a).thick)
    (e : ∀ a, (μ a).shift = (ν a).shift) : countAt 𝒜 z m w (.range μ) ≤ countAt 𝒜 z m w (.range ν) +
      ∑ a, (mass ((μ a).thick ⊔ (ν a).thick) - mass (μ a).thick + mass (μ a).thick * exc (μ a).sub (ν a).sub) := by
  simpa only [Set.empty_union] using countAt_union_le_add 𝒜 hz hm hw .empty hμ hν e

theorem abs_countAt_sub_le (hw : 0 < w) {μ ν : J → Mark F K} (hμ : ∀ a, IsThickness (μ a).thick) (hν : ∀ a, IsThickness (ν a).thick)
    (e : ∀ a, (μ a).shift = (ν a).shift) : |countAt 𝒜 z m w (.range μ) - countAt 𝒜 z m w (.range ν)| ≤
      ∑ a, (massDist (μ a).thick (ν a).thick + mass (μ a).thick * dist (μ a).sub (ν a).sub) := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · grw [countAt_le_add 𝒜 hz hm hw hμ hν e]
    unfold massDist; gcongr with a
    exacts [mass_mono (hμ a) inf_le_left, mass_nonneg _, excess_le_dist₂ ..]
  · grw [countAt_le_add 𝒜 hz hm hw (ν := fun a => ⟨(ν a).shift, (μ a).thick, (ν a).sub⟩) hν hμ fun _ => rfl,
      countAt_le_add 𝒜 hz hm hw (μ := fun a => ⟨(ν a).shift, (μ a).thick, (ν a).sub⟩) hμ hμ fun a => (e a).symm, add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun a _ => ?_)
    simp only [excess_self₃, sup_idem, sub_self, mul_zero, add_zero, zero_add, massDist, sup_comm (ν a).thick, dist_comm (μ a).sub]
    rw [add_comm]; gcongr
    exacts [mass_mono (hν a) inf_le_right, mass_nonneg _, excess_le_dist₂ ..]

theorem continuous_countAt {X : Type*} [TopologicalSpace X] {w : X → ℝ} {A : J → X → Addr → ℝ} {Y : J → X → K.Sub Unit} (hw : ∀ x, 0 < w x)
    (c : Continuous w) (hA : ∀ a, IsFamily (A a)) (hY : ∀ a, Continuous (Y a)) (ζ : J → Fin 3 → F) :
    Continuous fun x => countAt 𝒜 z m (w x) (.range fun a => ⟨ζ a, A a x, Y a x⟩) := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 ?_
  have k (a) := ((hA a).isThickness x).family.continuous_massDist (hA a)
  refine squeeze_zero (g := fun y => ∑ a, (massDist (A a x) (A a y) + mass (A a x) * dist (Y a x) (Y a y)) + |w x ^ 3 - w y ^ 3|)
    (fun _ => dist_nonneg) (fun y => ?_) (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  rw [dist_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add (abs_countAt_sub_le 𝒜 hz hm (hw x) (μ := fun a => ⟨ζ a, A a x, Y a x⟩) (ν := fun a => ⟨ζ a, A a y, Y a y⟩)
    (fun a => (hA a).isThickness x) (fun a => (hA a).isThickness y) fun _ => rfl)
    (abs_countAt_sub_le_degree 𝒜 hz hm.poly (hw x) (.range fun a => (hA a).isThickness y) (hw y)))

end SteinbergRankThree.Coordinates
