import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Shadow

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Maass.Adic Half Set CoordinateFunctions

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {σ : Scale} {K K' : Lin} [Tensor K] [Complete K]
  [Tensor K'] [Complete K'] {R S T U : Set Site} {I I' : K.Sub Unit} {c δ w : ℝ} {z : Fin 3 → F} {M : Set (Mark F K)} {β : Addr → ℝ}

omit [Datum] [NormedAlgebra ℚ_[ℓ] F] [Complete K] in
private theorem adic_map_id (𝒜 : Adic σ F K) : 𝒜.map (.id K) = 𝒜 := by
  obtain ⟨⟨⟩⟩ := 𝒜
  simp only [Adic.map, Matrices.map]; congr; exact funext fun _ => Lin.Map.graph_injective (Hom.map_graph ..).symm

theorem within_eq (𝒜 : Adic σ F K) (X) :
    within 𝒜 z w M β X = (count 𝒜 z w (insert ⟨0, β, X⟩ M) - count 𝒜 z w (insert ⟨0, β, ⊥⟩ M)) / mass β := by unfold within reading; ring

variable [IsUltrametricDist F]

theorem supermodular_within (𝒜 : Adic σ F K) (hz : LinearIndependent ℚ_[ℓ] z) (hw : 0 < w) (hM : IsProblem M) (b : IsThickness β) (p : 0 < mass β) :
    Supermodular (within 𝒜 z w M β) 0 1 := by
  have lip (X Y) := count_insert_le_add 𝒜 (ζ := 0) (Y := X) (Y' := Y) hz hw hM b b
  simp only [sup_idem, sub_self, zero_add] at lip
  refine ⟨sub_self _, fun X Y => ?_, fun {X Y} l => ?_, fun {X Y} l => ?_⟩ <;> simp only [within_eq, ← add_div, ← sub_div]
  · have := count_sub_insert_le 𝒜 hz hw (hM.insert (μ := ⟨0, β, X⟩) b) (μ := ⟨0, β, Y⟩) (hM.insert (μ := ⟨0, β, X ⊔ Y⟩) b) b
      (forall_mem_insert.2 ⟨⟨_, .inl rfl, rfl, fun _ => le_max_left .., le_sup_left⟩, Stronger.of_subset (subset_insert ..)⟩) le_rfl
    simp only [← count_insert_inf 𝒜 hz hw hM b, inf_of_le_left (le_sup_right (a := X) (b := Y)), inf_comm Y X] at this
    exact div_le_div_of_nonneg_right (by linarith) p.le
  · rw [zero_mul]; exact div_nonneg (by simpa [excess_eq_zero₂.2 l] using lip X Y) p.le
  have := lip Y X
  rw [excess_eq_rank_sub_rank_inf₂, inf_of_le_right l] at this
  rw [div_le_iff₀ p]; linarith

namespace Reader
variable {q : Reader K}

theorem stacks_of_disjoint (l : q.label.In (On R)) (i : On U I) (d : Disjoint (T ∩ U) R) : q.Stacks T I := fun t =>
  l.off_of_disjoint d (shadow_on_inter (Shadow.lawSupportedIn_ind I) ((Flag.isLat_class (On U)).ind i) T t)

theorem stacks_of_sites (l : q.label.In (On R)) (d : Disjoint T R) (I) : q.Stacks T I := stacks_of_disjoint l (on_univ I) (by simpa)

namespace Stacks
variable (h : q.Stacks T I)
include h

theorem hasIntegral (c : ℝ) : q.label.HasIntegral (c • shadow T (.ind I) : GaussianFoundations.Flag _) (q.stack T c I) :=
  Label.hasIntegral_flag (GaussianFoundations.Flag.In.smul (P := (q.label.Off ·)) h (Flag.isLat_class _) c)

theorem mem {k : SubField K} (l : q.label.In k.toClass) (i : k I) : k (q.stack T c I) := (h.hasIntegral c).mem k.closed l (shadow_mem i T c)

theorem on (l : q.label.In (On S)) (i : On U I) (s : T ∩ U ⊆ S) : On S (q.stack T c I) := (h.hasIntegral c).mem (On.closed S) l <|
  GaussianFoundations.Flag.In.smul (P := (On S ·)) (fun t => On.mono (shadow_on_inter (Shadow.lawSupportedIn_ind I) ((Flag.isLat_class (On U)).ind i) T t) s) (Flag.isLat_class _) c

theorem map_stack (j : SitedFieldEmbedding K K') : j (q.stack T c I) = (q.map j).stack T c (j I) := by
  have := (h.hasIntegral c).image j
  simp only [map_shadow] at this; exact this.eq.symm

theorem dist_le (h' : q.Stacks T I') (m : c ∈ Icc 0 1) : dist (q.stack T c I) (q.stack T c I') ≤ dist I I' := by
  have s (I : K.Sub Unit) := CoordinateFunctions.lawSupportedIn_smul₂ (lawSupportedIn_shadow (Shadow.lawSupportedIn_ind I) T) m
  rw [q.uniform.dist_eq_dist (h.hasIntegral c) (h'.hasIntegral c) (s I) (s I'), GaussianFoundations.Flag.dist_smul _ _ m.1]
  grw [m.2, dist_shadow_le (Shadow.lawSupportedIn_ind I) (Shadow.lawSupportedIn_ind I')]
  have i : Flag.Integrates ((Ioc 0 1).indicator fun _ => dist I I') (dist I I') := ⟨by simp [MeasureTheory.integrable_indicator_iff], by simp⟩
  refine (one_mul _).trans_le ((Flag.integrates_dist ..).le i fun t => ?_)
  simp only [Flag.ind_apply, indicator, mem_Ioc]; split_ifs <;> simp_all

end Stacks

variable (q) (𝒜 : Adic σ F K) (hz : LinearIndependent ℚ_[ℓ] z) (ζ : Fin 3 → F)
include hz

theorem supermodular : Supermodular (q.withinAt 𝒜 z ζ) 0 1 :=
  supermodular_within 𝒜 hz (q.degreeAt_pos 0) (q.isProblem 0 ζ) q.isThickness_scaledThicknessAt q.mass_scaledThicknessAt

theorem isShadow : IsShadow (fun _ => True) (q.withinAt 𝒜 z ζ) (q.flag 𝒜 z ζ) :=
  (q.supermodular 𝒜 hz ζ).isShadowOf (by constructor <;> simp) (by simp)

theorem flag_lawSupportedIn_Icc : (q.flag 𝒜 z ζ).LawSupportedIn (Icc 0 1) := (q.isShadow 𝒜 hz ζ).lawSupportedIn_of_supermodular (by constructor <;> simp) (q.supermodular 𝒜 hz ζ)

theorem on_flag (o : ∀ a, On S (q.sub a)) (t) : On S (q.flag 𝒜 z ζ t) := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable_family o
  refine ⟨T, l, c, fun g f => ?_⟩
  have h := q.isShadow 𝒜 hz ζ
  refine DFunLike.congr_fun ((h.map (GaussianFoundations.Flag.Map.isEmb_ofEmb (perm g)) (fun Y => iff_of_true trivial ⟨_, trivial, perm_perm_inv g Y⟩) fun X => ?_).unique h) t
  have := count_perm 𝒜 (z := z) (w := q.degreeAt 0) (M := insert ⟨0, q.scaledThicknessAt, X⟩ (q.problem 0 ζ)) g
  simp only [image_insert_eq, Pattern.problem, ← range_comp', On.fixed (o _) f] at this
  simp only [within_eq, Pattern.problem, ← this]; rfl

theorem isShadow_on (o : ∀ a, On T (q.sub a)) : IsShadow (On T ·) (q.withinAt 𝒜 z ζ) (q.flag 𝒜 z ζ) :=
  (q.isShadow 𝒜 hz ζ).restrict (fun _ _ => trivial) (q.on_flag 𝒜 hz ζ o)

theorem hasIntegral : q.label.HasIntegral (q.flag 𝒜 z ζ) (q.valueOver 𝒜 z ζ) :=
  let ⟨_, _, _, _, d, a, b⟩ := q.apart; Label.hasIntegral_flag fun t => b.off_of_disjoint d (q.on_flag 𝒜 hz ζ a t)

theorem on_valueOver (o : q.In (On S)) : On S (q.valueOver 𝒜 z ζ) := (q.hasIntegral 𝒜 hz ζ).mem (On.closed S) o.label (q.on_flag 𝒜 hz ζ o.sub)

theorem rk_valueOver : rk (q.valueOver 𝒜 z ζ) = q.readingAtParameter 𝒜 z ζ 0 q.scaledThicknessAt ⊥ := by
  rw [q.uniform.rk_eq_mean (q.hasIntegral 𝒜 hz ζ) (q.flag_lawSupportedIn_Icc 𝒜 hz ζ), (q.isShadow 𝒜 hz ζ).mean]
  simp [within, reading, count_insert_top]

theorem valueOver_le (o : q.label.Off I) (e : q.readingAtParameter 𝒜 z ζ 0 q.scaledThicknessAt I ≤ 0) : q.valueOver 𝒜 z ζ ≤ I := by
  refine q.uniform.le (q.hasIntegral 𝒜 hz ζ) (Label.hasIntegral_const o) fun t m => ?_
  have s := q.supermodular 𝒜 hz ζ
  refine s.le_of_max (fun _ _ _ => le_rfl) m.1 ((q.isShadow 𝒜 hz ζ).max t trivial) ?_
  have top : q.readingAtParameter 𝒜 z ζ 0 q.scaledThicknessAt ⊤ = 0 := by simp [reading, count_insert_top]
  have := s.ge (le_top (a := q.flag 𝒜 z ζ t ⊔ I))
  simp only [within, Pattern.readingAtParameter] at *; linarith

theorem dist_stack_le (o : ∀ a, On T (q.sub a)) (s : q.Stacks T I) (m : c ∈ Icc 0 1) (h : ∀ X, On T X → |c * rk (I ⊓ X) - q.withinAt 𝒜 z ζ X| ≤ δ) :
    dist (q.stack T c I) (q.valueOver 𝒜 z ζ) ≤ √(2 * δ) := by
  have b := CoordinateFunctions.lawSupportedIn_smul₂ (lawSupportedIn_shadow (Shadow.lawSupportedIn_ind I) T) m
  rw [q.uniform.dist_eq_dist (s.hasIntegral c) (q.hasIntegral 𝒜 hz ζ) b (q.flag_lawSupportedIn_Icc 𝒜 hz ζ)]
  exact dist_le_sqrt (isShadow_smul T I m.1) (q.isShadow_on 𝒜 hz ζ o) b (q.flag_lawSupportedIn_Icc 𝒜 hz ζ) h

theorem dist_stack_valueOver_le_sqrt_of_readings (o : ∀ a, On T (q.sub a)) (s : q.Stacks T I) (m : c ∈ Icc 0 1)
    (h : ∀ X, On T X → |c * exc I X - q.readingAtParameter 𝒜 z ζ 0 q.scaledThicknessAt X| ≤ δ) : dist (q.stack T c I) (q.valueOver 𝒜 z ζ) ≤ √(4 * δ) := by
  refine (q.dist_stack_le 𝒜 (δ := δ + δ) hz ζ o s m fun X x => ?_).trans_eq (by ring_nf)
  refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans (add_le_add (h ⊥ (On T).bot) (h X x)))
  rw [excess_bot₂, excess_eq_rank_sub_rank_inf₂]; congr 1; simp only [within, Pattern.readingAtParameter]; ring

theorem dist_stack_min (o : ∀ a, On T (q.sub a)) (s : q.Stacks T I) (m : c ∈ Icc 0 (1 + δ))
    (h : ∀ X, On T X → |c * exc I X - q.readingAtParameter 𝒜 z ζ 0 q.scaledThicknessAt X| ≤ δ) : dist (q.stack T (min c 1) I) (q.valueOver 𝒜 z ζ) ≤ √(8 * δ) := by
  refine (q.dist_stack_valueOver_le_sqrt_of_readings 𝒜 (δ := 2 * δ) hz ζ o s (by simp [m.1]) fun X x => ?_).trans_eq (by ring_nf)
  have h := abs_le.1 (h X x)
  have := (excess_le_rk₂ I X).trans (rk_le_one _)
  have := exc_nonneg I X
  rw [abs_le]; rcases min_cases c 1 with ⟨e, l⟩ | ⟨e, l⟩ <;> rw [e] <;> constructor <;> nlinarith [m.2]

theorem map_valueOver [IsRich K] (j : SitedFieldEmbedding K K') : j (q.valueOver 𝒜 z ζ) = (q.map j).valueOver (𝒜.map j) z ζ := by
  obtain ⟨T, U, t, -, d, o, l⟩ := q.apart
  have hm := isLevel_stdLevel σ
  have hw := q.degreeAt_pos 0
  have p := q.mass_scaledThicknessAt
  obtain ⟨R, r, top, off⟩ := (q.isProblem 0 ζ).exists_chart 𝒜 hm.poly hw t
  obtain ⟨I, e⟩ := exists_down (N := kernel 𝒜 z R 0 q.scaledThicknessAt) R.sites.countable_toSet t r.symm (on_kernel 𝒜 R) (On _).top
    (on_sol 𝒜 (z := z) (M := q.problem 0 ζ) R (forall_mem_range.2 o)) le_top le_top
  let c := q.degreeAt 0 ^ 3 * (1 - rk (kernel 𝒜 z R 0 q.scaledThicknessAt)) / mass q.scaledThicknessAt
  have m : c ∈ Icc 0 1 := by
    have := excess_kernel_le₂ 𝒜 (ζ := 0) R hz hm hw .zero q.isThickness_scaledThicknessAt
    rw [kernel_of_nonpos 𝒜 R (A := 0) fun _ => le_rfl, top, mass_of_nonpos (A := 0) fun _ => le_rfl, mass_congr (B := q.scaledThicknessAt) (by simp [max_comm]),
      le_div_iff₀' (by positivity)] at this
    exact unitInterval.div_mem (mul_nonneg (by positivity) (sub_nonneg.2 (rk_le_one _))) p.le (by simpa [excess_eq_rank_sub_rank_inf₂] using this)
  have key {K' : Lin} [Tensor K'] [Complete K'] (j : SitedFieldEmbedding K K') : j (q.stack T c I) = (q.map j).valueOver (𝒜.map j) z ζ := by
    rw [(stacks_of_sites l d I).map_stack, ← dist_le_zero]
    refine ((q.map j).dist_stack_valueOver_le_sqrt_of_readings _ (δ := 0) hz ζ (fun a => j.on (o a)) (stacks_of_sites (fun V => j.on (l V)) d _) m fun X x => ?_).trans (by simp)
    have k := excess_solutions_eq (𝒜.map j) (ζ := 0) R hz hm hw ((q.map j).isProblem 0 ζ) q.isThickness_scaledThicknessAt
      (forall_mem_range.2 fun a => j.on (off _ ⟨a, rfl⟩)) (On.mono x r.subset_compl_right)
    replace k := Eq.trans (by simp only [sol, Pattern.problem, iInf_range, kernel, ← 𝒜.map_top, ← 𝒜.map_ker', j.map_inf, j.map_iInf, j.map_sup]; rfl) k |>
      (e j X x).symm.trans
    simp only [← 𝒜.map_top, top, j.rk_eq, show rk (⊤ : K.Sub Unit) = 1 by simp, one_mul] at k
    rw [abs_nonpos_iff, sub_eq_zero, div_mul_eq_mul_div, mul_assoc, k, mul_div_cancel₀ _ (by positivity)]; rfl
  have one := key (.id K)
  rw [adic_map_id] at one
  rw [← key j]; exact congrArg (fun X : K.Sub Unit => j X) one.symm

end SteinbergRankThree.Coordinates.Reader
