import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Finset Real

variable {K : Lin} [Tensor K] {β : Type} {T : Set Site} {g : ℕ → Equiv.Perm Site} {m : ℕ} {θ δ s w : ℝ} {A : K.Sub Unit}

variable (g m) in
def power (A : K.Sub Unit) : K.Sub Unit := (range m).inf fun a => perm (g a) A

variable [ValuedField K] {Y : K.Mod Unit} {ι : Type} [Finite ι]

def mark (θ : ℝ) (X : K.Sub ι) (Y : K.Mod ι) : ℝ := len (lat X) (Y ⊔ ball θ) / θ

theorem mul_mark (X : K.Sub ι) (Y) (p : 0 < θ := by positivity) : θ * mark θ X Y = len (lat X) (Y ⊔ ball θ) := mul_div_cancel₀ _ p.ne'
theorem mark_nonneg (X : K.Sub ι) (Y) (p : 0 ≤ θ) : 0 ≤ mark θ X Y := div_nonneg (len_nonneg ..) p
theorem mark_le_rk (X : K.Sub ι) (Y) (p : 0 < θ) : mark θ X Y ≤ rk X :=
  (div_le_iff₀' p).2 ((len_mono_right _ le_sup_right).trans_eq (len_lat_ball X p.le))

theorem prod_inf_sub {F : Finset β} {I : β → K.Mod Unit} {A : β → K.Sub Unit} (h : Spaced F fun a => (I a).prod (sub (A a))) :
    ∏ a ∈ F, I a ⊓ sub (A a) = (∏ a ∈ F, I a) ⊓ sub (F.inf A) := by
  refine Spaced.induction F h (by simp) fun a E n _ _ d e => ?_
  rw [prod_cons, prod_cons, inf_cons, e, Hom.map_inf, mul_inf_sub, mul_comm, mul_inf_sub, mul_comm, inf_assoc]

theorem lat_power (c : Copies ∅ T g) (o : On T A) : ∏ a ∈ range m, move (g a) (lat A) = lat (power g m A) := by
  simp only [move_lat]; exact finsetProd_lat

theorem rk_power (c : Copies ∅ T g) (o : On T A) : rk (power g m A) = rk A ^ m := by
  have := congrArg frk (lat_power (m := m) c o)
  rw [fibreRank_finsetProd] at this
  simpa using this.symm

variable (g m θ Y) in
def marks : K.Mod Unit := ∏ a ∈ range m, move (g a) (Y ⊓ ball 0 ⊔ ball θ)

theorem ball_le_marks (c : Copies ∅ T g) (y : Lies T Y) : ball (m * θ) ≤ marks g m θ Y := by
  simpa [marks] using finsetProd_mono (F := range m) (I := fun _ => ball θ) (J := fun a => move (g a) (Y ⊓ ball 0 ⊔ ball θ)) fun _ _ => by simp

set_option maxHeartbeats 600000 in
theorem concentrated (c : Copies ∅ T g) (o : On T A) (y : Lies T Y) (p : 0 < θ) :
    Concentrated (lat (power g m A)) (lat (power g m A) ⊓ marks g m θ Y) (m * (θ * mark θ A Y / rk A)) (m * (θ ^ 2 / 4)) ∧
      rk A ^ m * (m * (θ * mark θ A Y / rk A)) ≤ len (lat (power g m A)) (marks g m θ Y) := by
  have b : Y ⊓ ball 0 ⊔ ball θ ≤ ball 0 := sup_le (by simp) (ball_le_ball p.le)
  have e : (Y ⊓ ball 0 ⊔ ball θ) ⊓ sub A = lat A ⊓ (Y ⊔ ball θ) := by
    rw [lat, sup_comm, ← sup_inf_assoc_of_le _ (ball_le_ball p.le), sup_comm]; ac_rfl
  have h := concentrated_power (I := (Y ⊓ ball 0 ⊔ ball θ) ⊓ sub A) (N := lat A) (A := ⊥) (H := θ) c (range m) (by simp [e]) (by
    simpa [twist_lat] using inf_le_right.trans le_sup_right)
  have prod : ∏ a ∈ range m, move (g a) ((Y ⊓ ball 0 ⊔ ball θ) ⊓ sub A) = lat (power g m A) ⊓ marks g m θ Y := by
    have : marks g m θ Y ≤ ball 0 := finsetProd_le_ball fun _ _ => move_le_ball.2 b
    simp only [Hom.map_inf, move_sub]
    rw [prod_inf_sub (by spaced), lat.eq_def (power ..), inf_assoc, inf_of_le_right this, inf_comm]; rfl
  have mean : expMean (lat A) ((Y ⊓ ball 0 ⊔ ball θ) ⊓ sub A) = θ * mark θ A Y / rk A := by
    rw [e, expMean, ValuedField.vol, len_inf, len_of_le (inf_le_left (a := lat A)), mul_mark]; simp
  constructor
  · rw [prod, lat_power c o, show ((range m).sup fun a => perm (g a) (⊥ : K.Sub Unit)) = ⊥ by simp] at h
    simpa [mean] using h
  by_cases z : rk A = 0
  · simp [z, len_nonneg]
  have := expMean_finsetProd (F := range m) (N := fun a => move (g a) (lat A)) (I := fun a => move (g a) ((Y ⊓ ball 0 ⊔ ball θ) ⊓ sub A))
    (by simp [z]) fun a _ => ((concentrated_of_le (a := 0) (b := θ) (M := lat A) (by simp [e, twist_zero])
      (by simpa [twist_lat] using inf_le_right.trans le_sup_right)).move _).comm
  simp only [expMean_move, mean, prod, lat_power c o, sum_const, card_range, nsmul_eq_mul] at this
  rw [← this, expMean, ValuedField.vol, len_inf, len_of_le (inf_le_left (a := lat (power g m A)) (b := marks g m θ Y))]
  simp [rk_power c o, mul_div_cancel₀, z]

variable (g m θ) in
def volume (F : Finset β) (B : β → K.Sub Unit) : ℝ := len (F.sup fun b => lat (power g m (B b))) (ball θ) / θ

theorem dominate [DecidableEq β] (c : Copies ∅ T g) {F : Finset β} {B : β → K.Sub Unit} (a : β) (o : ∀ b, On T (B b)) (y : Lies T Y) (p : 0 < θ)
    (d : 0 ≤ δ) (z : 0 < m) (n : 0 ≤ s) (h : ∀ b ∈ F, mark θ (B b) Y / rk (B b) ≤ s ∧ rk (B b) ^ m ≤ w) :
    rk (B a) ^ m * (mark θ (B a) Y / rk (B a) - (s + δ)) ≤
      volume g m (m * θ) (insert a F) B - volume g m (m * θ) F B + #F * (w * exp (-(2 * δ ^ 2 * m))) := by
  have one : (1 : ℝ) ≤ m := mod_cast z
  have low := ball_le_marks (m := m) (θ := θ) c y
  have con (b) := (concentrated (m := m) c (o b) y p).1
  have mean := (concentrated (m := m) c (o a) y p).2
  have rank (b) := rk_power (m := m) c (o b)
  unfold volume
  generalize marks g m θ Y = Λ at *
  obtain ⟨P, e⟩ : ∃ P : β → K.Sub Unit, ∀ b, power g m (B b) = P b := ⟨_, fun _ => rfl⟩
  simp only [e] at con rank mean ⊢
  have W (b t) : lat (P b) ≲ twist t Λ := ⟨t + m * θ, by grw [lat_le_ball, ← low]; simp⟩
  have W' (b t) : twist t (lat (P b)) ≲ Λ := ⟨m * θ - t, by grw [lat_le_ball, ← low]; simp⟩
  have tail (b) (i : b ∈ F) : len (lat (P b)) (twist (-(m * θ * (s + δ))) Λ) ≤ m * θ * (w * exp (-(2 * δ ^ 2 * m))) := by
    have k := (con b).twist_add_len_le (x := m * θ * δ) (by positivity)
    have := (pow_nonneg (rk_nonneg _) _).trans (h b i).2
    rw [← len_twist_left _ _ _ (twist_zero Λ ▸ W b 0)]
    refine ((len_mono (twist_le_twist ?_ le_rfl) inf_le_right ?_).trans k).trans ?_
    · grw [mul_div_assoc, (h b i).1]; linarith
    · exact Within.trans ⟨_, by rw [twist_twist, neg_add_cancel, twist_zero]⟩ (con b).comm.1
    · rw [show -(m * θ * δ) ^ 2 / (2 * (m * (θ ^ 2 / 4))) = -(2 * δ ^ 2 * m) by field_simp; ring, show frk (lat (P b)) = rk (P b) by simp, rank]
      grw [(h b i).2, (sqrt_le_left (y := m * θ) (by positivity)).2 (by nlinarith [mul_pos (zero_lt_one.trans_le one) (pow_pos p 2)])]
      linarith
  have u : 0 ≤ m * θ * (s + δ) := by positivity
  have S : (F.sup fun b => lat (P b)) ≤ ball 0 := Finset.sup_le (by simp)
  have sum := (len_finsetSup_le F _ _ fun b _ => W b _).trans (sum_le_sum tail)
  rw [sup_insert]
  generalize (F.sup fun b => lat (P b)) = Z at *
  have a1 := len_triangle (lat (P a)) (twist (m * θ * (s + δ)) (lat (P a))) Λ ⟨_, le_rfl⟩ (W' ..)
  have bdd : Z ⊔ ball (m * θ) ≲ twist (-(m * θ * (s + δ))) Λ := ⟨m * θ, by
    grw [sup_le S (ball_le_ball (by positivity)), ← le_twist Λ (by linarith), ← low]; simp⟩
  have a2 := len_triangle (lat (P a)) (Z ⊔ ball (m * θ)) _ (by within) bdd
  rw [len_twist_self _ u, span_lat, rank, len_twist_left _ _ _ (twist_zero Λ ▸ W a 0)] at a1
  rw [len_sup_of_le (low.trans (le_twist _ (by linarith)))] at a2
  rw [sum_const, nsmul_eq_mul] at sum
  rw [len_sup_eq (lat (P a)) Z (ball (m * θ)), add_div, add_sub_cancel_right, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  rw [mul_div_assoc] at mean
  linarith

theorem volume_eq {g'} (t : T.Countable) (c : Copies ∅ T g) (c' : Copies ∅ T g') {B : β → K.Sub Unit} (o : ∀ b, On T (B b)) (F) :
    volume g m θ F B = volume g' m θ F B := by
  obtain ⟨h, -, e⟩ := c.exists_perm c' Set.countable_empty t
  rw [volume, volume, ← len_move h]
  simp [power, e _ (On.mono (o _) Set.subset_union_right)]

end SteinbergForms.Canonical.Types
