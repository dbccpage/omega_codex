import Gln.GaussianModel.RankTwo.Points.Blocks.VanishingMeanErrors
import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.LiouvilleInequality
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic
import Gln.GaussianModel.RankTwo.BaseField.Basic

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory Finset Real ValuedField
open Weight (IsIntegral IsLimit)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {φ ψ : Far W → ℝ} {a b c θ : ℝ}
  {α ι κ T : Type} [Finite ι] [Finite κ] [TopologicalSpace T] [TopologicalSpace.MetrizableSpace T] [SecondCountableTopology T] [MeasurableSpace T]
  [OpensMeasurableSpace T]

namespace Blocks

def MeanLE (φ : Far W → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∃ g : PrimePlace L → ℝ, Measurable g ∧ Bdd g ∧ (∀ x, 0 ≤ g x) ∧
  (∀ᶠ t in atTop, ∫ x, g x ∂primeLaw W t ≤ c + ε) ∧ ∀ F, φ F ≤ ultrafilterLimitMean F.𝒰 fun i => g (F.p i, F.v i)

namespace MeanLE

theorem mono (h : MeanLE φ a) (k : ∀ F, ψ F ≤ φ F) (l : a ≤ b := by rfl) : MeanLE ψ b := fun ε e =>
  let ⟨g, m, b, p, i, h⟩ := h ε e; ⟨g, m, b, p, i.mono fun _ _ => by linarith, fun F => (k F).trans (h F)⟩

theorem of_forall_pos (h : ∀ ε > 0, MeanLE φ (c + ε)) : MeanLE φ c := fun ε e => by
  simpa only [add_assoc, add_halves] using h _ (half_pos e) _ (half_pos e)

theorem const (p : 0 ≤ c) : MeanLE (fun _ : Far W => c) c := fun ε e => ⟨fun _ => c, by fun_prop, by fun_prop, by simp [p, e.le]⟩

theorem add (h : MeanLE φ a) (k : MeanLE ψ b) : MeanLE (fun F => φ F + ψ F) (a + b) := fun ε e => by
  obtain ⟨⟨f, m, b, p, i, h⟩, g, n, c, q, j, k⟩ := And.intro (h _ (half_pos e)) (k _ (half_pos e))
  refine ⟨fun x => f x + g x, m.add n, b.add c, fun x => add_nonneg (p x) (q x), ?_, fun F => by simpa using add_le_add (h F) (k F)⟩
  filter_upwards [i, j] with t i j
  rw [integral_add (b.integrable m.aestronglyMeasurable) (c.integrable n.aestronglyMeasurable)]; linarith

theorem mul (h : MeanLE φ a) (o : 0 ≤ c) : MeanLE (fun F => c * φ F) (c * a) := fun ε e => by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e c
  obtain ⟨g, m, b, p, i, h⟩ := h δ d
  exact ⟨fun x => c * g x, by fun_prop, by fun_prop, fun x => mul_nonneg o (p x), i.mono fun t i => by rw [integral_const_mul]; nlinarith,
    fun F => by simpa using mul_le_mul_of_nonneg_left (h F) o⟩

theorem sum {s : Finset α} {φ : α → Far W → ℝ} {c : α → ℝ} (h : ∀ j ∈ s, MeanLE (φ j) (c j)) : MeanLE (fun F => ∑ j ∈ s, φ j F) (∑ j ∈ s, c j) := by
  induction s using Finset.cons_induction with
  | empty => exact const le_rfl
  | cons j s n k => simpa only [sum_cons] using (h j (by simp)).add (k fun j m => h j (by simp [m]))

theorem summable {φ : ℕ → Far W → ℝ} {c : ℕ → ℝ} (h : ∀ n, MeanLE (φ n) (c n)) (s : Summable c) (o : ∀ n F, 0 ≤ φ n F) :
    ∀ᶠ F in typicalFar W, Summable (φ · F) := by
  choose g m b p int h using fun n => h n ((1 / 2) ^ n) (by positivity)
  have j n t : Integrable (g n) (primeLaw W t) := (b n).integrable (m n).aestronglyMeasurable
  filter_upwards [typicalFar_bounded (W := W) (f := fun k x => ∑ n ∈ range k, g n x) (c := ∑' n, (|c n| + (1 / 2) ^ n))
    (fun _ _ k _ => sum_le_sum_of_subset_of_nonneg (range_mono k) fun _ _ _ => p ..) (fun _ _ => sum_nonneg fun _ _ => p ..)
    (fun _ _ => integrable_finsetSum _ fun _ _ => j ..) fun k => ((range k).eventually_all.2 fun n _ => int n).mono fun t h => by
      rw [integral_finsetSum _ fun _ _ => j ..]
      exact (sum_le_sum fun n m => (h n m).trans (by grw [← le_abs_self])).trans
        ((s.abs.add summable_geometric_two).sum_le_tsum _ fun _ _ => by positivity)] with F ⟨M, l⟩
  refine summable_of_sum_range_le (c := M) (o · _) fun n => (sum_le_sum fun n _ => h n _).trans ?_
  rw [← Weight.map_sum]
  exact le_of_tendsto (tendsto_ultrafilterLimitMean _ _ (.sum _ fun n => (b n).comp _)) (l n)

theorem exists_le {φ : α → Far W → ℝ} (h : ∀ ε > 0, ∃ j, MeanLE (φ j) ε) : ∀ᶠ F in typicalFar W, ∀ ε > 0, ∃ j, φ j F ≤ ε := by
  choose j h using fun n : ℕ => h ((1 / 2) ^ n) (by positivity)
  refine (summable (φ := fun n F => max (φ (j n) F) 0) (fun n ε e => ?_) summable_geometric_two (by simp)).mono fun F s ε e => ?_
  · obtain ⟨g, m, b, p, i, h⟩ := h n ε e
    exact ⟨g, m, b, p, i, fun F => max_le (h F) (Weight.nonneg _ (fun _ => p _) (b.comp _))⟩
  · exact (s.tendsto_atTop_zero.eventually_le_const e).exists.elim fun _ l => ⟨_, le_of_max_le_left l⟩

theorem le_zero (h : MeanLE φ 0) : ∀ᶠ F in typicalFar W, φ F ≤ 0 :=
  (exists_le (φ := fun _ : Unit => φ) fun _ e => ⟨(), h.mono (fun _ => le_rfl) e.le⟩).mono fun _ h => le_of_forall_gt_imp_ge_of_dense (by simpa using h)

theorem of_rare {g : RayPrime → L.Place → ℝ} (m : ∀ p, Measurable (g p)) (b : Bdd fun x : PrimePlace L => g x.1 x.2) (o : ∀ p v, 0 ≤ g p v)
    (h : Rare fun p => ∫ v, g p v ∂placesOver W.primes p - c) : MeanLE (fun F : Far W => ultrafilterLimitMean F.𝒰 fun i => g (F.p i) (F.v i)) c := by
  have m' : Measurable fun x : PrimePlace L => g x.1 x.2 := measurable_from_prod_countable_right m
  refine fun ε e => ⟨_, m', b, fun _ => o .., ?_, fun _ => le_rfl⟩
  have one := RankTwoForms.Motives.PrimeWeights.tendsto_sum zero_le_one
  filter_upwards [(h.div one one_ne_zero).eventually_le_const (u := ε) (by simpa), one.eventually_const_lt one_pos, eventually_ge_atTop firstWindow] with t h w t0
  rw [IsError.integral_primeLaw ⟨o, b, m⟩ t0]
  grw [inv_mul_le_iff₀ w, mul_add, ← (div_le_iff₀' w).1 h, sum_mul, ← sum_add_distrib]
  gcongr with p; rw [← mul_add]; gcongr; grind

end MeanLE

@[fun_prop] theorem bdd_dist (V : α → L.Div) (v : α → L.Place) (θ : α → ℝ) (X Y : α → L.Sub ι) :
    Bdd fun a => (testAt (V a) (v a)).dist (θ a) (X a) (Y a) := .of_le (fun _ => testAt_dist_nonneg ..) fun _ => testAt_dist_le ..

@[fun_prop] theorem bdd_test (V : α → L.Div) (v : α → L.Place) (θ : α → ℝ) (f : Mat ι κ) (X : α → L.Sub ι) :
    Bdd fun a => testAt (V a) (v a) (θ a) f (X a) := .of_le (fun _ => testAt_nonneg ..) fun _ => testAt_le_rk ..

theorem meanLE_prod [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] (μ : Weight T) [μ.IsIntegral] (w : RayPrime → Weight α)
    [∀ p, (w p).IsIntegral] [μ.IsMean] [∀ p, (w p).IsMean] {g : RayPrime → L.Place → T × α → ℝ} {c : T → ℝ}
    (m : ∀ p a, Measurable (g p · a)) (k : ∀ p v a, Continuous fun B => g p v (B, a)) (b : Bdd fun x : PrimePlace L × _ => g x.1.1 x.1.2 x.2)
    (o : ∀ p v a, 0 ≤ g p v a) (mc : Measurable c) (bc : Bdd c)
    (h : ∀ B, Rare fun p => (w p fun a => ∫ v, g p v (B, a) ∂placesOver W.primes p) - c B) :
    MeanLE (fun F : Far W => ultrafilterLimitMean F.𝒰 fun i => μ.prod (w (F.p i)) (g (F.p i) (F.v i))) (μ c) := by
  have j p : Measurable fun x : L.Place × T × α => g p x.1 x.2 :=
    (measurable_from_prod_countable_left (f := fun x : (T × L.Place) × α => g p x.1.2 (x.1.1, x.2)) fun a =>
      measurable_uncurry_of_continuous_of_measurable (u := fun B v => g p v (B, a)) (k p · a) fun _ => m ..).comp
        (f := fun x : L.Place × T × α => ((x.2.1, x.1), x.2.2)) (by fun_prop)
  have b' p : Bdd fun x : L.Place × _ => g p x.1 x.2 := b.comp fun x : _ × _ => ((p, x.1), x.2)
  have i : Bdd fun x : (RayPrime × T) × α => ∫ v, g x.1.1 v (x.1.2, x.2) ∂placesOver W.primes x.1.1 :=
    let ⟨C, l⟩ := b; ⟨C, fun x => (norm_integral_le_of_norm_le_const (f := (g x.1.1 · _)) (.of_forall fun v => l ((_, v), _))).trans (by simp)⟩
  refine .of_rare (g := fun p v => μ.prod (w p) (g p v)) (fun p => IsIntegral.measurable _ (j p) (b' p))
    (Weight.bdd_apply' (fun x : PrimePlace L => μ.prod (w x.1)) b) (fun p v => Weight.nonneg _ (o p v) (b.comp ((p, v), ·))) ?_
  simp only [IsIntegral.integral _ _ (j _) (b' _)]; simp only [Weight.prod_apply, ← Weight.map_sub]
  exact .mean μ h (fun p => (IsIntegral.measurable _ (j p).stronglyMeasurable.integral_prod_left'.measurable (i.comp fun x : _ × _ => ((p, x.1), x.2))).sub mc)
    ((Weight.bdd_apply' (fun x : _ × T => w x.1) i).sub (bc.comp _))

end Blocks

open Blocks

namespace Far
variable (F : Far W) (w : RayPrime → Weight α) (X Y Z : RayPrime → α → L.Sub ι)

def fibre (a : F.I → α) : F.K.Res.Sub ι := ValuedField.red (F.limit.lim fun i => X (F.p i) (a i))

def gapAt (θ : ℝ) : ℝ := ultrafilterLimitMean F.𝒰 fun i => w (F.p i) fun a => (testAt (power W (F.p i) 1) (F.v i)).dist θ (X (F.p i) a) (Y (F.p i) a)

def gap : ℝ := ⨅ θ : Set.Ioi (0 : ℝ), F.gapAt w X Y θ

variable [∀ p, (w p).IsMean]

theorem gapAt_eq : F.gapAt w X Y θ = ((ultrafilterLimitMean F.𝒰).bind fun i => (w (F.p i)).map (i, ·)) fun x =>
    (testAt (power W (F.p x.1) 1) (F.v x.1)).dist θ (X (F.p x.1) x.2) (Y (F.p x.1) x.2) := rfl

theorem gapAt_nonneg : 0 ≤ F.gapAt w X Y θ := by rw [gapAt_eq]; exact Weight.nonneg _ (by simp) (bdd_dist ..)

theorem gap_nonneg : 0 ≤ F.gap w X Y := Real.iInf_nonneg fun _ => F.gapAt_nonneg ..

theorem gap_le (p : 0 < θ) : F.gap w X Y ≤ F.gapAt w X Y θ := ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => F.gapAt_nonneg ..⟩ (⟨θ, p⟩ : Set.Ioi (0 : ℝ))

theorem gap_triangle : F.gap w X Z ≤ F.gap w X Y + F.gap w Y Z := le_ciInf_add_ciInf fun a b => by
  refine (F.gap_le w X Z (lt_min a.2 b.2)).trans ?_
  simp only [gapAt_eq, ← Weight.map_add]
  refine Weight.mono _ (fun x => (testAt_dist_triangle _ _ _ _ (Y (F.p x.1) x.2) _).trans ?_) (bdd_dist ..) (.add (bdd_dist ..) (bdd_dist ..))
  gcongr <;> simp

variable {X Y}

theorem gap_le_dist (h : ∀ p a, dist (X p a) (Y p a) ≤ c) : F.gap w X Y ≤ c := (F.gap_le w X Y one_pos).trans <| by
  rw [gapAt_eq]; exact Weight.le_const _ (fun _ => (testAt_dist_le ..).trans (h ..)) (bdd_dist ..)

variable {w} in
theorem le_gap {u} (h : IsLimit F.𝒰 (fun i => w (F.p i)) u) (x : HasLim fun a : _ × α => X a.1 a.2) (y : HasLim fun a : _ × α => Y a.1 a.2) :
    (u fun a => dist (F.fibre X a) (F.fibre Y a)) ≤ F.gap w X Y := le_ciInf fun θ => by
  have (a : F.I → α) : HasLim fun i => X (F.p i) (a i) := x.comp _ fun i => (F.p i, a i)
  have (a : F.I → α) : HasLim fun i => Y (F.p i) (a i) := y.comp _ fun i => (F.p i, a i)
  have t (a : F.I → α) := F.limit.tendsto_distMod (fun i => X (F.p i) (a i)) (fun i => Y (F.p i) (a i)) θ.2
  have b := Bdd.of_mem fun a => isClosed_Icc.mem_of_tendsto (t a) (.of_forall fun _ => ⟨testAt_dist_nonneg .., testAt_dist_le_card ..⟩)
  rw [gapAt, ultrafilterLimitMean_eq (h.tendsto t b)]
  exact u.mono (fun a => le_of_forall_pos_le_add fun ε e => ge_of_tendsto ((t a).add_const ε) (F.limit.le_dist_red_iff.1 le_rfl θ θ.2 ε e)) (b' := b)

def Keeps {n} (μ : Weight T) (f : Mat ι κ) (X : T → (Fin n → ℕ) → L.Sub ι) : Prop :=
  ∀ u, IsLimit F.𝒰 (fun i => μ.prod ((slopes (F.p i)).pow n)) u →
    (ultrafilterLimitMean F.𝒰 fun i => μ.prod ((slopes (F.p i)).pow n) fun a => rk ((X a.1 fun j => a.2 j % F.p i).map f)) ≤
      u fun a => rk ((F.fibre (fun p (a : T × (Fin n → ℕ)) => X a.1 fun j => a.2 j % p) a).map f)

end Far

namespace Blocks

theorem typical_keeps {n} (μ : Weight T) [μ.IsIntegral] [μ.IsMean] (f : Mat ι κ) {X : T → (Fin n → ℕ) → L.Sub ι} (x : HasLim fun a : T × _ => X a.1 a.2)
    (k : ∀ ζ, Continuous (X · ζ)) (b : ∀ B ζ, Bdl (X B ζ)) (h : ∀ B, ∃ C, ∀ t ≥ 1, ∀ ζ : Fin n → ℕ, (∀ j, ζ j ≤ exp t) → ht (X B ζ) ≤ C * t) :
    ∀ᶠ F in typicalFar W, F.Keeps μ f X := by
  let Z (p : RayPrime) (a : T × (Fin n → ℕ)) := X a.1 fun j => a.2 j % p
  have := meanLE_prod (W := W) μ (fun p => (slopes p).pow n) (c := fun _ => 0) (g := fun p v a => rk ((Z p a).map f) - testAt (power W p 1) v (√p)⁻¹ f (Z p a))
    (by fun_prop) (fun p v a => (show Continuous fun X : L.Sub ι => rk (X.map f) - testAt (power W p 1) v (√p)⁻¹ f X by fun_prop).comp (k fun j => a j % p))
    (.sub (.rk _) (bdd_test ..)) (by simp) (by fun_prop) (by fun_prop) fun B => by
      obtain ⟨C, h⟩ := h B
      simp only [sub_zero]
      refine Rare.residues (C := classDeg * C) (d := fun p ζ => ∫ v, rk ((X B ζ).map f) - testAt (power W p 1) v (√p)⁻¹ f (X B ζ) ∂placesOver _ p)
        (fun _ _ => integral_nonneg fun _ => by simp) fun t o ζ l S => ?_
      grw [mul_assoc, ← h t o ζ l, ← sum_integral_loss_le f W.primes S (fun p => log p / classDeg * (√p)⁻¹) (b B ζ), mul_sum]
      have := classDeg_pos
      refine sum_le_sum fun p _ => le_of_eq ?_
      simp only [Planes.power_eq, one_mul, testAt_smul _ _ _ _ (W.primes.div_nonneg _) (div_nonneg (log_prime_pos p).le classDeg.cast_nonneg), ← mul_assoc]
      congr 1; field_simp
  filter_upwards [(this.mono (fun _ => le_rfl) (by simp)).le_zero] with F l u h
  have (a : F.I → _) : HasLim fun i => Z (F.p i) (a i) := x.comp _ fun i => ((a i).1, fun j => (a i).2 j % F.p i)
  simp only [Weight.map_sub, sub_nonpos] at l
  have t (a : F.I → _) := tendsto_ultrafilterLimitMean F.𝒰 (fun i => testAt (power W (F.p i) 1) (F.v i) (√(F.p i))⁻¹ f (Z (F.p i) (a i))) (bdd_test ..)
  have b := Bdd.of_mem fun a => isClosed_Icc.mem_of_tendsto (t a) (.of_forall fun _ => ⟨testAt_nonneg .., testAt_le_card ..⟩)
  rw [ultrafilterLimitMean_eq (h.tendsto (f := fun i a => testAt (power W (F.p i) 1) (F.v i) (√(F.p i))⁻¹ f (Z (F.p i) a)) t b)] at l
  refine l.trans (u.mono (fun a => F.limit.le_rk_map_red_iff.2 fun θ p ε e => ?_) b)
  filter_upwards [((t a).add_const ε).eventually_const_le (lt_add_of_pos_right _ e),
    ((tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp F.tendsto)).inv_tendsto_atTop).eventually_le_const p] with i l k
  exact l.trans (add_le_add_left (monotone_testAt _ _ _ _ k) _)

end Blocks
end RankTwoForms.Points
