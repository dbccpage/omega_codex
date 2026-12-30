import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Slopes
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.PieceSections
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
namespace SteinbergRankThree.Descent.Pieces
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology MeasureTheory

section
variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {A B : (Fun k).Sub Unit}

theorem isClosed_height {f : (Fun k).Sub Unit → ℝ} (c : Continuous f) : IsClosed {Y | S.V.Subsheaf Y ∧ height S Y ≤ f Y} := by
  refine isSeqClosed_iff_isClosed.1 fun Z Y z t => ?_
  have y : S.V.field Y := (S.V.field.closed _).mem_of_tendsto t (.of_forall fun n => (z n).1.1)
  have h (m n : ℕ) : tiltHt m ((S.V.height 0).emb Y) ≤ f Y - tiltHt n ((S.V.height 1).emb Y) := by
    refine le_sub_iff_add_le.2 (ge_of_tendsto' ((Continuous.tendsto' (f := fun X => f X + (m + n) * dist X Y) (by fun_prop) _ _ (by simp)).comp t) fun j => ?_)
    have h i (m : ℕ) := (tiltHt_le m.cast_nonneg ((z j).1.2 i) ((S.V.height i).emb Y)).trans_eq
      (congrArg (ht ((S.V.height i).emb (Z j)) + (m : ℝ) * ·) ((S.V.height i).emb.dist_eq (z j).1.1 y))
    have g := (z j).2
    rw [height, dot_one_chern (z j).1, Fin.sum_univ_two] at g
    dsimp only [Function.comp]
    linarith [h 0 m, h 1 n]
  have a n := Change.ht_le_iff.2 (h · n)
  have b := Change.ht_le_iff.2 fun n => le_sub_comm.1 (a n).2
  have s : S.V.Subsheaf Y := ⟨y, Fin.forall_fin_two.2 ⟨(a 0).1, b.1⟩⟩
  exact ⟨s, by rw [height, dot_one_chern s, Fin.sum_univ_two]; linarith [b.2]⟩

theorem height_submodular (a : S.V.Subsheaf A) (b : S.V.Subsheaf B) : height S (A ⊔ B) + height S (A ⊓ B) ≤ height S A + height S B := by
  simpa only [Surf.dot_add_right] using (Surf.Chern.submodular a b).dot (S.nef_rulings zero_le_one)

variable (S A) in
def lack (μ : ℝ) (Y : (Fun k).Sub Unit) : ℝ := height S Y + μ * rk Y - (height S A + μ * rk A)

theorem Gentle.lack_nonneg {μ} (h : Gentle S A μ) (b : S.V.Subsheaf B) (l : A ≤ B) : 0 ≤ lack S A μ B := by
  unfold lack; linarith [h.2 b l le_top]

end

variable {K F : RankTwoForms.Ground} (e : K.Hom F) {N : (Fun F.k).Sub Unit} {A Y Z : (Fun K.k).Sub Unit} {μ η s q δ : ℝ}

theorem subsheaf_map (a : K.S.V.Subsheaf A) : F.S.V.Subsheaf (Fun.map e.emb A) :=
  ⟨field_map e a.1, fun i => e.change.toChange_apply A ▸ (e.change.toChange.bdl i a.1).2 (a.2 i)⟩

theorem height_map (a : K.S.V.Subsheaf A) : height F.S (Fun.map e.emb A) = height K.S A := by
  rw [height, height, dot_one_chern a, dot_one_chern (subsheaf_map e a), ← e.change.toChange_apply]
  exact Finset.sum_congr rfl fun i _ => e.change.toChange.ht i a.1 (a.2 i)

theorem Gentle.map (h : Gentle K.S A μ) : Gentle F.S (Fun.map e.emb A) μ :=
  ⟨subsheaf_map e h.1, by simpa using safe_one e h.1 (Class.top _) le_top h.2⟩

variable (N A) in
structure Step (s : ℝ) (Z : (Fun K.k).Sub Unit) : Prop where
  subsheaf : K.S.V.Subsheaf Z
  le : A ≤ Z
  min {Y : _} : K.S.V.field Y → A ≤ Y → exc N (Fun.map e.emb Z) + s * rk Z ≤ exc N (Fun.map e.emb Y) + s * rk Y

theorem step_self (a : K.S.V.Subsheaf A) : Step e N A 1 A := ⟨a, le_rfl, fun {Y} _ l => by
  have := excess_triangle₄ N (Fun.map e.emb Y) (Fun.map e.emb A)
  rw [(Fun.map e.emb).excess_hom_eq, excess_of_ge₂ l] at this; linarith⟩

theorem exists_steps (n : F.S.V.const N) (a : Gentle K.S A μ) (q0 : 0 < q) (q1 : q < 1)
    (h : μ * exc N (Fun.map e.emb A) - height F.S (N ⊓ Fun.map e.emb A) ≤ δ) :
    ∃ (s : ℕ → ℝ) (Z : ℕ → _), s 0 = 1 ∧ (∀ j, q ^ j ≤ s j ∧ s j * q ≤ q ^ j ∧ Step e N A (s j) (Z j)) ∧
      ∀ J, ∑ j ∈ .range J, s j * lack K.S A μ (Z j) ≤ δ / (1 - q) := by
  obtain ⟨B, -, b⟩ := exists_shadowSteps e (N ⊔ Fun.map e.emb A)
  have n' := Surf.subsheaf_const n
  obtain ⟨i₁, r⟩ := integral_rk_shadowSteps fun s _ => b s
  obtain ⟨ae, i₂, le⟩ := (safe_one e).integral_le (F.S.nef_rulings zero_le_one) (Class.sup _ n' (subsheaf_map e a.1)) fun s _ => b s
  have step {s} (l : s < 1) (z : K.S.V.Subsheaf (B s)) : Step e N A s (B s) := by
    have min {Y} (y : K.S.V.field Y) : exc (N ⊔ Fun.map e.emb A) (Fun.map e.emb (B s)) + s * rk (B s) ≤
        exc (N ⊔ Fun.map e.emb A) (Fun.map e.emb Y) + s * rk Y := by simp only [excess_eq_rank_sub_rank_inf₂]; linarith [(b s).le y]
    simp only [Hulls.excess_sup_eq_add₅, ← Hom.map_sup, (Fun.map e.emb).excess_hom_eq] at min
    have le : A ≤ B s := by
      have := min (K.S.V.field.sup z.1 a.1.1)
      rw [sup_right_idem, excess_eq_zero₂.2 le_sup_right, exc.eq_1 A, sup_comm A] at this
      exact le_sup_right.trans (eq_of_le_of_rk_le le_sup_left (by nlinarith)).ge
    exact ⟨z, le, fun y l => by simpa only [excess_eq_zero₂.2 l, excess_eq_zero₂.2 le, sup_of_le_left l, sup_of_le_left le, zero_add] using min y⟩
  let f (s) := lack K.S A μ (B s)
  have i₃ := i₂.add (i₁.const_mul μ)
  have int : IntegrableOn f (.Ioo 0 1) := Integrable.sub i₃ (integrable_const _)
  have total : ∫ s in .Ioo 0 1, f s ≤ δ := by
    refine (integral_sub i₃ (integrable_const _)).trans_le ?_
    rw [integral_add' i₂ (i₁.const_mul μ), integral_const_mul, r, setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, smul_eq_mul]
    rw [exc, show rk (Fun.map e.emb A) = rk A by simp] at h
    linarith [show _ ≤ height F.S _ from le, height_submodular n' (subsheaf_map e a.1), height_map e a.1,
      show height F.S N = 0 by rw [height, Surf.Chern.const n, Surf.dot_zero_right]]
  have lt j : q ^ (j + 1) < q ^ j := pow_lt_pow_right_of_lt_one₀ q0 q1 j.lt_succ_self
  have sub j : Set.Ioo (q ^ (j + 1)) (q ^ j) ⊆ .Ioo 0 1 := Set.Ioo_subset_Ioo (by positivity) (pow_le_one₀ q0.le q1.le)
  have ex (j : ℕ) : ∃ s ∈ Set.Ioo (q ^ (j + 1)) (q ^ j), Step e N A s (B s) ∧ s * f s ≤ (∫ s in .Ioo (q ^ (j + 1)) (q ^ j), f s) / (1 - q) := by
    obtain ⟨s, m, l⟩ := exists_notMem_null_le_average (by simpa using lt j) (int.mono_set (sub j))
      (ae_iff.1 ((ae_restrict_of_ae_restrict_of_subset (sub j) ae).and (ae_restrict_mem measurableSet_Ioo)))
    obtain ⟨z, m⟩ := not_not.1 m
    have p := step (sub j m).2 z
    refine ⟨s, m, p, (mul_le_mul m.2.le l (a.lack_nonneg z p.le) (by positivity)).trans_eq ?_⟩
    have := (sub_pos.2 q1).ne'
    rw [setAverage_eq, Real.volume_real_Ioo_of_le (lt j).le, smul_eq_mul, show q ^ j - q ^ (j + 1) = q ^ j * (1 - q) by ring]
    field_simp
  choose s m p small using ex
  refine ⟨fun | 0 => 1 | j + 1 => s j, fun | 0 => A | j + 1 => B (s j), rfl,
    fun | 0 => ⟨by simp, by simpa using q1.le, step_self e a.1⟩ | j + 1 => ⟨(m j).1.le, by grw [pow_succ, ← (m j).2], p j⟩, fun J => ?_⟩
  have key J : ∑ j ∈ .range J, s j * f (s j) ≤ δ / (1 - q) := by
    refine (Finset.sum_le_sum fun j _ => small j).trans ?_
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right (sub_pos.2 q1), ← integral_biUnion_finset (s := fun j => .Ioo (q ^ (j + 1)) (q ^ j)) _ (fun _ _ => measurableSet_Ioo)
      ((pow_right_anti₀ q0.le q1.le).pairwise_disjoint_on_Ioo_succ.set_pairwise _) fun j _ => int.mono_set (sub j)]
    refine (setIntegral_mono_set int ?_ (Set.iUnion₂_subset fun j _ => sub j).eventuallyLE).trans total
    filter_upwards [ae, ae_restrict_mem measurableSet_Ioo] with s z m using a.lack_nonneg z (step m.2 z).le
  obtain _ | J := J
  · exact key 0
  · rw [Finset.sum_range_succ']
    exact le_of_eq_of_le (by simp [f, lack]) (key J)

variable (N) in
def rationalSubsheafFunctional (a : Gentle K.S A μ) (p : 0 < η) {t : ℝ} (z : 0 ≤ t) : Super ((Fun K.k).Sub Unit) where
  P Y := K.S.V.Subsheaf Y ∧ A ≤ Y
  d Y := -(η * (t * exc N (Fun.map e.emb Y) + rk Y) + lack K.S A μ Y)
  nonempty := ⟨A, a.1, le_rfl⟩
  sup x y := ⟨Class.sup _ x.1 y.1, le_sup_of_le_left x.2⟩
  inf x y := ⟨Class.inf _ x.1 y.1, le_inf x.2 y.2⟩
  super {X Y} x y := by
    have := Hulls.excess_submodular₄ N (Fun.map e.emb X) N (Fun.map e.emb Y)
    rw [sup_idem, inf_idem, ← Hom.map_sup, ← Hom.map_inf] at this
    unfold lack
    linear_combination height_submodular x.1 y.1 + (η + μ) * rk_sup_add_inf X Y + (η * t) * this
  bounded := ⟨0, fun Y y => neg_nonpos.2 (add_nonneg (mul_nonneg p.le (add_nonneg (mul_nonneg z (exc_nonneg ..)) (rk_nonneg _))) (a.lack_nonneg y.1 y.2))⟩
  closed c := by
    convert (isClosed_height (S := K.S) (f := fun Y => height K.S A + μ * rk A - μ * rk Y - c - η * (t * exc N (Fun.map e.emb Y) + rk Y))
      (by fun_prop)).inter (isClosed_eq (f := fun Y => exc A Y) (g := fun _ => 0) (by fun_prop) continuous_const) using 1
    ext Y
    exact ⟨fun ⟨y, h⟩ => ⟨⟨y.1, by unfold lack at h; linarith⟩, excess_eq_zero₂.2 y.2⟩, fun ⟨y, h⟩ => ⟨⟨y.1, excess_eq_zero₂.1 h⟩, by unfold lack; linarith [y.2]⟩⟩

theorem exists_chain (n : F.S.V.const N) (a : Gentle K.S A μ) (p : 0 < η) (q0 : 0 < q) (q1 : q < 1)
    (h : μ * exc N (Fun.map e.emb A) - height F.S (N ⊓ Fun.map e.emb A) ≤ δ) :
    ∃ (Y : ℕ → _) (s E : ℕ → ℝ), Y 0 = A ∧ Monotone Y ∧ Tendsto (fun j => exc N (Fun.map e.emb (Y j))) atTop (𝓝 0) ∧
      (∀ J, ∑ j ∈ .range J, E j ≤ δ / (1 - q) / η) ∧ ∀ j, Gentle K.S (Y j) (μ + η) ∧ 0 < s j ∧ 0 ≤ E j ∧
        Sparse (K.S.V.field.image (Fun.map e.emb)) N (Fun.map e.emb (Y j)) (s j) (E j) ∧
        s j * (rk (Y (j + 1)) - rk (Y j)) ≤ (exc N (Fun.map e.emb (Y j)) - exc N (Fun.map e.emb (Y (j + 1)))) / q ^ 2 + E j := by
  obtain ⟨s, Z, one, z, sum⟩ := exists_steps e n a q0 q1 h
  choose lo hi z using z
  have s0 j : 0 < s j := (pow_pos q0 j).trans_le (lo j)
  let w (Y : (Fun K.k).Sub Unit) := exc N (Fun.map e.emb Y)
  have anti : Antitone w := fun _ _ l => excess_mono₃ le_rfl ((Fun.map e.emb).mono l)
  let P (j) := rationalSubsheafFunctional e N a p (inv_pos.2 (s0 j)).le
  let Best (j) (Y) := (P j).P Y ∧ ∀ X, (P j).P X → (P j).d X ≤ (P j).d Y
  have d j Y : (P j).d Y = -(η * ((s j)⁻¹ * w Y + rk Y) + lack K.S A μ Y) := rfl
  have first : Best 0 A := ⟨⟨a.1, le_rfl⟩, fun X x => by
    rw [d, d, one, show lack K.S A μ A = 0 from sub_self _]
    linear_combination a.lack_nonneg x.1 x.2 + η * (step_self e (N := N) a.1).min x.1.1 x.2⟩
  have best j : Best j ((P j).best 0) := ⟨(P j).best_mem 0, fun X x => by simpa [(P j).H_eq] using (P j).le_H x 0⟩
  obtain ⟨Y, y0, y, mono⟩ : ∃ Y : ℕ → _, Y 0 = A ∧ (∀ j, Best j (Y j)) ∧ Monotone Y := by
    let Y : ℕ → _ := fun | 0 => A | j + 1 => (P (j + 1)).best 0
    have y : ∀ j, Best j (Y j) := fun | 0 => first | _ + 1 => best _
    refine ⟨Y, rfl, y, monotone_nat_of_le_succ fun j => (le_sup_left (b := Y (j + 1))).trans
      ((P (j + 1)).le_best ((P j).sup (y j).1 (y (j + 1)).1) ?_)⟩
    have l : (s j)⁻¹ ≤ (s (j + 1))⁻¹ := inv_anti₀ (s0 _) ((le_of_mul_le_mul_right (hi (j + 1)) q0).trans (lo j))
    have h₁ := (P (j + 1)).super (y j).1 (y (j + 1)).1
    have h₂ := (y j).2 _ ((P j).inf (y j).1 (y (j + 1)).1)
    rw [Super.gap, Super.H_eq, show (P (j + 1)).best 0 = Y (j + 1) from rfl]
    simp only [d] at h₁ h₂ ⊢
    linear_combination h₁ + h₂ + η * mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 (anti (inf_le_left (a := Y j) (b := Y (j + 1)))))
  have min j {X} (x : K.S.V.Subsheaf X) (l : A ≤ X) :
      w (Y j) + s j * rk (Y j) + s j * lack K.S A μ (Y j) / η ≤ w X + s j * rk X + s j * lack K.S A μ X / η := by
    have := s0 j
    convert mul_le_mul_of_nonneg_left (neg_le_neg_iff.1 ((y j).2 X ⟨x, l⟩)) (div_pos this p).le using 1 <;> field_simp <;> ring!
  have pos j {X} (x : K.S.V.Subsheaf X) (l : A ≤ X) : 0 ≤ s j * lack K.S A μ X / η := div_nonneg (mul_nonneg (s0 j).le (a.lack_nonneg x l)) p.le
  refine ⟨Y, s, fun j => s j * lack K.S A μ (Z j) / η, y0, mono, ?_, fun J => by grw [← Finset.sum_div, sum],
    fun j => ⟨⟨(y j).1.1, fun X x l _ => ?_⟩, s0 j, pos j (z j).1 (z j).2, ?_, ?_⟩⟩
  · have t : Tendsto s atTop (𝓝 0) := squeeze_zero (fun j => (s0 j).le) (fun j => (le_div_iff₀ q0).2 (hi j))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).div_const q)
    refine squeeze_zero (fun _ => exc_nonneg ..) (fun j => ?_) (zero_mul (1 + lack K.S A μ ⊤ / η) ▸ t.mul_const (1 + lack K.S A μ ⊤ / η))
    have := min j (Class.top _) le_top
    rw [show w ⊤ = 0 by simp [w], show rk (⊤ : (Fun K.k).Sub Unit) = 1 by simp] at this
    linear_combination this + pos j (y j).1.1 (y j).1.2 + mul_nonneg (s0 j).le (rk_nonneg (Y j))
  · have := (y j).2 X ⟨x, (y j).1.2.trans l⟩
    simp only [d, lack] at this
    linear_combination this + η * mul_le_mul_of_nonneg_left (anti l) (inv_pos.2 (s0 j)).le
  · rintro _ ⟨X, x, rfl⟩ l
    replace l : Y j ≤ X := excess_eq_zero₂.1 (((Fun.map e.emb).excess_hom_eq ..).symm.trans (excess_eq_zero₂.2 l))
    rw [(Fun.map e.emb).excess_hom_eq, excess_of_ge₂ l]
    linear_combination min j (z j).1 (z j).2 + (z j).min x ((y j).1.2.trans l) + pos j (y j).1.1 (y j).1.2
  · have u := s0 j
    have v := s0 (j + 1)
    have ratio : s j / s (j + 1) ≤ 1 / q ^ 2 := by rw [div_le_div_iff₀ v (by positivity), sq, ← mul_assoc, one_mul]; grw [hi j, ← lo (j + 1), pow_succ]
    have h := mul_le_mul_of_nonneg_left (min (j + 1) (y j).1.1 (y j).1.2) (div_pos u v).le
    simp only [mul_add, mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ v.ne'] at h
    linear_combination h + mul_le_mul_of_nonneg_right ratio (sub_nonneg.2 (anti (mono j.le_succ))) + pos j (y (j + 1)).1.1 (y (j + 1)).1.2 +
      min j (z j).1 (z j).2 + (z j).min (y j).1.1.1 (y j).1.2

end SteinbergRankThree.Descent.Pieces
