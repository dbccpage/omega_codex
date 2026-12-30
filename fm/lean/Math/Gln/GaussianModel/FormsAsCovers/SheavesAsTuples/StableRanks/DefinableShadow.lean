import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.ImageRanks
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

noncomputable section

namespace FormsAsCovers.Tuples.Stable
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset Maass

variable {L : Lin} [Ranked L] {I : Type*} (A : Set (Op L)) (𝒰 : Ultrafilter I) (X : I → L.Sub Unit) (t : ℝ)

def meet (Z : L.Sub Unit) : ℝ := limUnder 𝒰 fun i => rk (X i ⊓ Z)

theorem tendsto_meet (Z : L.Sub Unit) : Tendsto (fun i => rk (X i ⊓ Z)) 𝒰 (𝓝 (meet 𝒰 X Z)) := by
  obtain ⟨r, -, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (𝒰.map fun i => rk (X i ⊓ Z))
    (Ultrafilter.mem_map.2 (univ_mem' fun _ => ⟨rk_nonneg _, rk_le_one _⟩))
  exact tendsto_nhds_limUnder ⟨r, h⟩

theorem isClosed_definable : IsClosed {Z | Definable A Z} := IsSeqClosed.isClosed fun _ _ => Definable.lim

theorem supermodular : Supermodular (Definable A) fun Z => meet 𝒰 X Z - t * rk Z where
  nonempty := ⟨_, .bot⟩
  sup := .sup
  inf := .inf
  add_le {Y Z} _ _ := by
    have T := tendsto_meet 𝒰 X
    have := le_of_tendsto_of_tendsto' ((T Y).add (T Z)) ((T (Y ⊔ Z)).add (T (Y ⊓ Z))) fun i => by
      rw [← rk_sup_add_inf, ← inf_inf_distrib_left]; gcongr 2; exact le_inf_sup
    linear_combination this + t * rk_sup_add_inf Y Z
  closed c := by
    have : Continuous (meet 𝒰 X) := LipschitzWith.continuous <| .of_le_add fun Y Z =>
      le_of_tendsto_of_tendsto' (tendsto_meet ..) ((tendsto_meet ..).add_const _) fun i => by
        have := dist_inf_inf (X i) Y (X i) Z; have := abs_le.1 (abs_rk_sub_le (X i ⊓ Y) (X i ⊓ Z)); simp only [dist_self] at *; linarith
    exact (isClosed_definable A).inter (isClosed_le continuous_const (this.sub (continuous_rk.const_mul t)))
  bounded := ⟨1 + |t|, fun Z _ => by
    have := le_of_tendsto' (tendsto_meet 𝒰 X Z) fun _ => rk_le_one _
    nlinarith [rk_nonneg Z, rk_le_one Z, neg_abs_le t, abs_nonneg t]⟩

variable [Complete L]

def level : L.Sub Unit := leastMax (Definable A) fun Z => meet 𝒰 X Z - t * rk Z

theorem level_spec : IsMaximiser (Definable A) (fun Z => meet 𝒰 X Z - t * rk Z) (level A 𝒰 X t) := (supermodular ..).least

variable {A 𝒰 X} in
theorem img_level {a : Op L} {Y : I → L.Sub Unit} (m : a ∈ A) (h : ∀ᶠ i in 𝒰, img a (X i) ≤ Y i) :
    img a (level A 𝒰 X t) ≤ level A 𝒰 Y t := by
  have x := level_spec A 𝒰 X t; have y := level_spec A 𝒰 Y t
  refine img_le_iff.2 ((x.of_le (x.mem.inf (.pre m y.mem)) ?_).leastMax_le.trans inf_le_right)
  generalize level A 𝒰 X t = Z at *; generalize level A 𝒰 Y t = Z' at *
  have h₁ := y.le ((x.mem.img m).sup y.mem)
  have h₂ := exc_img_eq_exc_pre a Z Z'; rw [exc, excess_eq_rank_sub_rank_inf₂] at h₂
  have h₃ := le_of_tendsto_of_tendsto ((tendsto_meet 𝒰 X Z).sub (tendsto_meet 𝒰 X (Z ⊓ pre a Z')))
    ((tendsto_meet 𝒰 Y (img a Z ⊔ Z')).sub (tendsto_meet 𝒰 Y Z')) <| h.mono fun i l => by
      have := excess_mono₃ (le_inf ((img_mono inf_le_left).trans l) ((img_mono (inf_le_right (b := Z))).trans (le_sup_left (b := Z')))) (le_refl Z')
      simpa [exc_img_eq_exc_pre, excess_eq_rank_sub_rank_inf₂ (X i ⊓ Z), excess_eq_rank_sub_rank_inf₂ (Y i ⊓ _), inf_assoc] using this
  linear_combination h₁ + h₃ + t * h₂

theorem sum_level {n : ℕ} (pos : 0 < n) : ∀ᶠ i in 𝒰, |∑ s ∈ range n, rk (level A 𝒰 X (s / n)) - n * rk (X i)| < 2 := by
  refine (((tendsto_meet 𝒰 X ⊤).const_mul (n : ℝ)).const_sub (∑ s ∈ range n, rk (level A 𝒰 X (s / n)))).abs.eventually_lt_const (u := 2) ?_
    |>.mono (by simp)
  have p : (0 : ℝ) < n := by positivity
  let Z (s : ℕ) := level A 𝒰 X (s / n)
  let h (s : ℕ) := n * meet 𝒰 X (Z s) - s * rk (Z s)
  have le (s : ℕ) {Y} (d : Definable A Y) : n * meet 𝒰 X Y - s * rk Y ≤ h s := by
    have := mul_le_mul_of_nonneg_left ((level_spec A 𝒰 X (s / n)).le d) p.le
    simpa only [mul_sub, ← mul_assoc, mul_div_cancel₀ _ p.ne'] using this
  have d s : Definable A (Z s) := (level_spec ..).mem
  have h₀ : h 0 = n * meet 𝒰 X ⊤ := le_antisymm (by
    simpa [h, p] using le_of_tendsto_of_tendsto' (tendsto_meet 𝒰 X (Z 0)) (tendsto_meet 𝒰 X ⊤) fun _ => rk_mono (by simp))
    (by simpa using le 0 .top)
  have h₁ : h n = 0 := le_antisymm (by simpa [h, p] using le_of_tendsto' (tendsto_meet 𝒰 X (Z n)) fun _ => rk_mono inf_le_right)
    (le_trans (by simpa [p] using ge_of_tendsto' (tendsto_meet 𝒰 X ⊥) fun _ => rk_nonneg _) (le n .bot))
  have u : ∑ s ∈ range n, (h s - h (s + 1)) ≤ ∑ s ∈ range n, rk (Z s) := sum_le_sum fun s _ => by
    have := le (s + 1) (d s); simp only [h] at *; push_cast at *; linarith
  have v : ∑ s ∈ range n, rk (Z (s + 1)) ≤ ∑ s ∈ range n, (h s - h (s + 1)) := sum_le_sum fun s _ => by
    have := le s (d (s + 1)); simp only [h] at *; push_cast at *; linarith
  have w := sum_range_sub' (fun s => rk (Z s)) n
  rw [sum_range_sub', h₀, h₁] at u v; rw [sum_sub_distrib] at w
  rw [abs_lt]; constructor <;> linarith [rk_le_one (Z 0), rk_nonneg (Z n)]

end FormsAsCovers.Tuples.Stable
