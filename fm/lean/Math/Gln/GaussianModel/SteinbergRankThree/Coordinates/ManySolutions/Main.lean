import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Marks
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MaximumPrinciple
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.LevelIndependence
import Gln.GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Existence
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import Gln.GaussianModel.Foundations.Statement.Codes

namespace SteinbergRankThree.Coordinates
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Many Matrix

variable [Datum]

theorem Many.count_eq_passing {σ : Scale} {K : Lin} [Tensor K] [Complete K] [AdicAction σ K] {α : Type} [Finite α] {A : α → Addr → ℝ} (Y : α → K.Sub Unit)
    (t : ∀ a, IsThickness (A a)) {𝕜 : Coef} {z : Fin 3 → Cl} (h : LinearIndependent ℚ_[ℓ] z) (k : ∀ j, z j ∈ 𝕜.field) {w : ℝ} (p : 0 < w) :
    count (adic K 𝕜) (lower 𝕜 z) w (.range fun a => ⟨0, A a, Y a⟩) = w ^ 3 * passing 𝕜 Y (point z (stdLevel σ) w A) := by
  have e : (fun j => 𝕜.field.val (lower 𝕜 z j)) = z := by simp only [lower, k]; rfl
  generalize lower 𝕜 z = y at e; subst e
  rw [count_eq_portion _ (h.of_comp 𝕜.field.val.toLinearMap) (isLevel_stdLevel σ) p (.range t), ← Set.image_univ, portion_image]
  refine congrArg _ (portion_congr _ fun a _ x _ => forall_congr' fun C => eventually_congr (.of_forall fun i => ?_))
  have same (b n) : ‖(shifted (site (fun j => 𝕜.field.val (y j)) b) (poly (fun j => 𝕜.field.val (y j)) i fun u => (x i u : Cl))).coeff n‖ =
      ‖(shifted (site y b) (poly y i (x i))).coeff n‖ := by
    change _ = ‖(𝕜.field.val : 𝕜.field →+* Cl) _‖
    rw [← MvPolynomial.coeff_map, map_shifted]
    simp only [poly, Fintype.linearCombination_apply, MvPolynomial.smul_eq_C_mul, map_sum, map_mul, MvPolynomial.map_C, map_binom₃]; rfl
  simp only [point_mulVec, Subtype.forall, add_zero]
  refine forall_congr' fun r => ?_
  split_ifs with m
  · simp only [m, same, forall_const]
  · simp [m, (Real.exp_pos _).le]

theorem Many.exists_directions (z : Hs) : ∃ b : Fin 3 → D, LinearIndependent Cl fun k => site z.vec (matL (b k)) := by
  let f (a : Fin 3 → M3 ℚ_[ℓ]) : M3 Cl := .of fun k => site z.vec (a k)
  have c : Continuous f := continuous_matrix fun k j => by simp only [f, of_apply, site_apply, dot_apply]; fun_prop
  have one : f (fun k => single k 2 1) = 1 := by
    ext k j; simp [f, site_apply, dot_apply, single_apply, one_apply, Fin.sum_univ_three, z.vec_two]
  have o : IsOpen {a : M3 Cl | a.det ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  obtain ⟨b, h⟩ := (DenseRange.piMap fun _ : Fin 3 => denseRange_matL).exists_mem_open (o.preimage c) ⟨fun k => single k 2 1, by simp [one]⟩
  have := linearIndependent_rows_of_det_ne_zero h
  exact ⟨b, this⟩

variable {τ : Scale} {L : Lin} [World L] [Motives.HasReadings L] {W : AllFields τ L} {𝒱 : Ultrafilter ℕ}
  {K : Lin} [Tensor K] [ValuedField K] [AdicField (τ.outer 𝒱) K] (𝔇 : Deep W 𝒱 K) {P : Class K}

theorem Many.HasMarks.manySolutions {L₀ : Lin} [World L₀] {s : Set (L₀.Sub Unit)} (h : HasMarks s) (e : Emb L₀ L)
    (keeps : ∀ ⦃ι : Type⦄ [Finite ι] ⦃Z : L₀.Sub ι⦄, Neutral Z → Neutral (e Z)) (mem : ∀ X ∈ s, P (𝔇.hat (udiag 𝒱 L (e X)))) :
    ManySolutions P := by
  intro A hA w p ρ ρ₀
  obtain ⟨z₀, r, special⟩ := exists_thick 𝔇
  obtain ⟨b, indep⟩ := exists_directions z₀
  obtain ⟨𝕜, k⟩ := exists_coef z₀.vec
  obtain ⟨B, dist⟩ := exists_hasBoundedDistortion z₀.indep
  obtain ⟨𝒞, B₀, l, dom⟩ := exists_isDomain B
  obtain ⟨V, H, cV, H₀, win⟩ := Change.exists_window fun _ : Unit => hA
  obtain ⟨ε, ε₀, κ, κ₀, special⟩ := special H b cV dom.compact p
  obtain ⟨c, c₀, marks⟩ := exists_marks h hA r ρ₀ ε₀
  obtain ⟨T, T₀, maximum⟩ := dom.exists_side K (dist.mono l) indep k (fun _ => site_mem k _) p H₀ (mul_pos κ₀ c₀)
  obtain ⟨R, special⟩ := special c c₀ T T₀
  obtain ⟨𝕜₁, special, le₁⟩ := (special.and (eventually_ge_atTop 𝕜)).exists
  refine ⟨w ^ 3 * (κ * c / 2), by positivity, fun δ δ₀ => ?_⟩
  obtain ⟨n, A', Y, t, sub, neutral, le, disj, tilts, bal⟩ := marks δ δ₀ R
  have win' : Window V H A' := fun a u l => (win () u (l.trans_le (le a u))).imp_left (le a u).trans
  let j := ((𝔇.hat.comp (udiag 𝒱 L).toPoint).toPPoint (Integers.constants L)).toPartialFieldEmb fun _ _ X Y x y =>
    ((congrArg rk (𝔇.hat_sup x y)).symm.trans ((𝔇.hat.rk_eq _).trans ((udiag 𝒱 L).rk_eq _))).ge
  refine ⟨n, A', _, t, fun a => mem _ (sub a), fun a u l => ⟨le a u, fun b => disj a b u l⟩, bal (j.toPartialRankEmbedding.comp (e.toPartialRankEmbedding _) keeps), fun z 𝕜' has => ?_⟩
  have all (j) : z.vec j ∈ 𝕜' := by fin_cases j; exacts [has 0, has 1, by simp]
  rw [count_eq_passing _ t z.indep all p]
  refine mul_le_mul_of_nonneg_left (maximum _ t cV win' (special.mono fun m many g m' => ?_) z.indep all) (by positivity)
  rw [← passing_thick_mono _ _ dist k (fun _ => site_mem k _) le₁ p T₀]
  refine many win' disj (fun a => keeps (neutral a)) (fun u₀ u => ?_) g m'
  obtain ⟨X, x, rank, near⟩ := tilts u₀ u
  exact ⟨e X, keeps x, (e.rk_eq X).trans rank, by simpa only [excess_eq_rank_sub_rank_inf₂, ← e.map_inf, e.rk_eq] using near⟩

theorem manySolutions (h : ∀ X : L.Sub Unit, Neutral X → P (𝔇.hat (udiag 𝒱 L X))) : ManySolutions P :=
  let ⟨_, _, n, has⟩ := exists_hasMarks (Line.hasPatterns (L := L))
  has.manySolutions 𝔇 (.id L) (fun _ _ _ => id) fun X m => h X (n X m)

end SteinbergRankThree.Coordinates
