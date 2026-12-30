import Gln.GaussianModel.SteinbergRankThree.Labels.NormalBasis.Splitting
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

noncomputable section

namespace SteinbergRankThree.NormalBasis.Equivariant
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory Finset

variable {Γ H : Type} [Group Γ] [MulAction Γ H] [TopologicalSpace H] [MeasurableSpace H] {Ω : Lin} [Tensor Ω] {ρ : Γ → SitedFieldEmbedding Ω Ω}
  (A : Equivariant H ρ) (ν : Measure H) (u : ℝ) (R : Ω.Sub Unit)

def size : ℝ := ∫ g, exc R (A.K g) ∂ν

def gain : ℝ := u * rk R - A.size ν R

def best [Complete Ω] : Ω.Sub Unit := greatestMax (fun _ => True) (A.gain ν u)

theorem size_nonneg : 0 ≤ A.size ν R := integral_nonneg fun _ => exc_nonneg ..

theorem size_top : A.size ν ⊤ = ν.real .univ * A.q := by simp [size, corank]

variable [BorelSpace H]

theorem size_map [ContinuousConstSMul Γ H] (γ : Γ) : A.size (ν.map (γ • ·)) R = A.size ν (ρ γ R) := by
  refine (integral_map_equiv (.smul γ) _).trans (integral_congr_ae (.of_forall fun g => ?_))
  simp [← A.map γ g]

variable [IsFiniteMeasure ν]

theorem integrable : Integrable (fun g => exc R (A.K g)) ν :=
  .of_bound (continuous_excess₃ continuous_const A.continuous).aestronglyMeasurable A.q (.of_forall fun g => by simp [abs_of_nonneg, excess_kernel_le₄])

theorem size_le (X Y) : A.size ν X ≤ A.size ν Y + ν.real .univ * exc X Y := by
  rw [← smul_eq_mul, ← integral_const, size, size, ← integral_add (A.integrable ..) (integrable_const _)]
  exact integral_mono (A.integrable ..) ((A.integrable ..).add (integrable_const _)) fun g => (excess_triangle₄ _ Y _).trans_eq (add_comm ..)

theorem size_add (X Y) : A.size ν (X ⊔ Y) + A.size ν (X ⊓ Y) ≤ A.size ν X + A.size ν Y := by
  have i := A.integrable ν
  simp only [size, ← integral_add (i _) (i _)]
  refine integral_mono ((i _).add (i _)) ((i _).add (i _)) fun g => ?_
  have a := rk_sup_add_inf (X ⊔ A.K g) (Y ⊔ A.K g)
  have b : rk (X ⊓ Y ⊔ A.K g) ≤ rk ((X ⊔ A.K g) ⊓ (Y ⊔ A.K g)) := rk_mono (by order)
  rw [← sup_sup_distrib_right] at a
  simp only [exc]; linarith

theorem supermodular : Supermodular (fun _ => True) (A.gain ν u) where
  nonempty := ⟨⊥, trivial⟩
  sup _ _ := trivial
  inf _ _ := trivial
  add_le {X Y} _ _ := by simp only [gain]; linear_combination A.size_add ν X Y - u * rk_sup_add_inf X Y
  closed c := by
    have : Continuous (A.size ν) := (LipschitzWith.of_le_add_mul' (ν.real .univ) fun X Y => by grw [A.size_le ν X Y, excess_le_dist₂]).continuous
    simpa using isClosed_le continuous_const (by unfold gain; fun_prop : Continuous (A.gain ν u))
  bounded := ⟨|u|, fun X _ => by unfold gain; nlinarith [A.size_nonneg ν X, le_abs_self u, abs_nonneg u, rk_nonneg X, rk_le_one X]⟩

variable [Complete Ω]

theorem le_best : u * rk R - A.size ν R ≤ u * rk (A.best ν u) - A.size ν (A.best ν u) := (A.supermodular ν u).greatest.le (Y := R) trivial

theorem on_best : On A.sites (A.best ν u) :=
  (A.supermodular ν u).on_greatestMax A.countable fun p f X _ => ⟨trivial, by
    have e (g) : exc (perm p X) (A.K g) = exc X (A.K g) := by rw [← (perm p).excess_hom_eq X, On.fixed (A.lies g) f]
    simp [gain, size, e]⟩

theorem best_anti {ν' : Measure H} (l : ν' ≤ ν) : A.best ν u ≤ A.best ν' u := by
  have := isFiniteMeasure_of_le ν l
  refine ((A.supermodular ν u).compare (A.supermodular ν' u) fun X Y _ _ => ⟨trivial, trivial, ?_⟩).2
  have e (X) : A.size ν X = A.size (ν - ν') X + A.size ν' X := by
    rw [size, size, size, ← integral_add_measure (A.integrable ..) (A.integrable ..), Measure.sub_add_cancel_of_le l]
  have := A.size_le (ν - ν') (X ⊓ Y) X
  rw [excess_eq_zero₂.2 inf_le_left] at this
  simp only [gain, e]; linear_combination this + A.size_add ν' X Y - u * rk_sup_add_inf X Y

theorem best_le_map [ContinuousConstSMul Γ H] {k} (h : Separates H k ρ) (γ : Γ) : A.best ν u ≤ ρ γ (A.best (ν.map (γ • ·)) u) := by
  have e (X : Ω.Sub Unit) : ρ γ (ρ γ⁻¹ X) = X := by rw [← SitedFieldEmbedding.comp_apply, ← h.mul]; simp [h.one]
  rw [← e (A.best ν u), Emb.le_iff]
  exact IsMaximiser.le_greatestMax ⟨trivial, fun Y _ => by simpa [gain, size_map, e] using A.le_best ν u (ρ γ Y)⟩

theorem excess_best_le₂ : u * exc R (A.best ν u) ≤ A.size ν R := by
  unfold exc; linarith [A.le_best ν u (R ⊔ A.best ν u), A.size_add ν R (A.best ν u), A.size_nonneg ν (R ⊓ A.best ν u)]

variable (n : ℕ)

def stack : Ω.Sub (Fin n × Unit) := .pi fun j => A.best ν ((j + 1) / n)

omit [BorelSpace H] [IsFiniteMeasure ν] in
theorem excess_stack_eq_sum : exc (R.right (Fin n)) (A.stack ν n) = ∑ j ∈ range n, exc R (A.best ν ((j + 1) / n)) := by
  rw [sum_range]; exact excess_pi₂ ..

theorem on_stack : On A.sites (A.stack ν n) := (On _).pi fun _ => A.on_best ..

theorem stack_anti {ν' : Measure H} (l : ν' ≤ ν) : A.stack ν n ≤ A.stack ν' n :=
  fun _ m => Lin.Sub.mem_pi.2 fun j => A.best_anti ν _ l (Lin.Sub.mem_pi.1 m j)

theorem stack_le_map [ContinuousConstSMul Γ H] {k} (h : Separates H k ρ) (γ : Γ) : A.stack ν n ≤ ρ γ (A.stack (ν.map (γ • ·)) n) := by
  rw [stack, stack, Lax.map_pi]
  exact fun _ m => Lin.Sub.mem_pi.2 fun j => A.best_le_map ν _ h γ (Lin.Sub.mem_pi.1 m j)

variable {n} (p : 0 < n)
include p

theorem corank_stack (l : ν.real .univ ≤ 1) : exc ⊤ (A.stack ν n) ∈ Set.Icc (n * A.q * ν.real .univ - 1) (n * A.q * ν.real .univ) := by
  have p : (0 : ℝ) < n := by positivity
  let B (j : ℕ) := A.best ν (j / n)
  let F (j : ℕ) := j * (1 - rk (B j)) + n * A.size ν (B j)
  have key (j R) : F j ≤ j * (1 - rk R) + n * A.size ν R := by
    have := mul_le_mul_of_nonneg_left (A.le_best ν (j / n) R) p.le
    simp only [mul_sub, ← mul_assoc, mul_div_cancel₀ _ p.ne'] at this
    simp only [F, B]; linarith
  have e : exc ⊤ (A.stack ν n) = ∑ j ∈ range n, (1 - rk (B (j + 1))) := by
    rw [← show (⊤ : Ω.Sub Unit).right (Fin n) = ⊤ by ext; simp, excess_stack_eq_sum]; simp [exc, B]
  rw [e]
  constructor
  · refine le_trans ?_ (sum_le_sum (f := fun j => F (j + 1 + 1) - F (j + 1)) fun j _ => ?_)
    · rw [sum_range_sub (F <| · + 1)]
      have a : F (0 + 1) ≤ 1 := by simpa [size, exc] using key 1 ⊥
      have b := A.size_le ν ⊤ (B (n + 1))
      grw [size_top, mul_le_of_le_one_left (exc_nonneg ..) l] at b
      simp [exc] at b
      grw [a]; simp only [F]; push_cast; nlinarith [rk_le_one (B (n + 1))]
    · grw [key _ (B (j + 1))]; simp only [F]; push_cast; linarith
  · refine (sum_le_sum (g := fun j => F (j + 1) - F j) fun j _ => ?_).trans ?_
    · grw [key j (B (j + 1))]; simp only [F]; push_cast; linarith
    · grw [sum_range_sub, key n ⊤, size_top]; simp [F]; nlinarith [A.size_nonneg ν (B 0)]

theorem excess_stack_le : exc (R.right (Fin n)) (A.stack ν n) ≤ n * A.size ν R * (1 + Real.log n) := by
  have := A.size_nonneg ν R
  grw [← harmonic_le_one_add_log, excess_stack_eq_sum, harmonic]
  push_cast; rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  grw [← A.excess_best_le₂ ν ((j + 1) / n) R]
  exact le_of_eq (by field_simp)

end SteinbergRankThree.NormalBasis.Equivariant
