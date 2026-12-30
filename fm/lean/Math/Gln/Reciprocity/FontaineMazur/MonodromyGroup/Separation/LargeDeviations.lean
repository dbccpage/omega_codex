import Gln.Reciprocity.FontaineMazur.Extension.LocalIndependence
import Gln.Reciprocity.FontaineMazur.Ground.Product.Reduction

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Bundle

variable {Λ : DepthSpace} {G : Ground Λ} {E E' : Bundle Λ} {δ : Λ} (h : 0 < δ) {α β : ℝ}

def meetDim (S T : E.Sub) : ℝ := val (E.reduce h S ⊓ E.reduce h T)

theorem meetDim_nonneg (S T : E.Sub) : 0 ≤ meetDim h S T := CompleteMetricLattice.val_nonneg _

theorem meetDim_comm (S T : E.Sub) : meetDim h S T = meetDim h T S := by
  rw [meetDim, inf_comm, meetDim]

theorem meetDim_eq (S T : E.Sub) : meetDim h S T = val S - lengthMod δ S T / size δ := by
  rw [← relVal_reduce h, relVal, val_reduce, meetDim]; ring

theorem meetDim_le (S T : E.Sub) : meetDim h S T ≤ val S := (val_mono inf_le_left).trans (val_reduce h S).le

theorem meetDim_sub (e : Embedding E E') (S T : E.Sub) : meetDim h (e.sub S) (e.sub T) = meetDim h S T := by
  simp [meetDim_eq]

theorem meetDim_le_add (S T S' T' : E.Sub) :
    meetDim h S T ≤ meetDim h S' T' + relVal S S' + relVal T T' := by
  have a := relVal_inf_add_relVal_sup_le (E.reduce h S) (E.reduce h S') (E.reduce h T) (E.reduce h T')
  have b := val_sub_val (E.reduce h S ⊓ E.reduce h T) (E.reduce h S' ⊓ E.reduce h T')
  unfold meetDim
  linarith [relVal_reduce_le h S S', relVal_reduce_le h T T',
    relVal_nonneg (E.reduce h S ⊔ E.reduce h T) (E.reduce h S' ⊔ E.reduce h T'),
    relVal_nonneg (E.reduce h S' ⊓ E.reduce h T') (E.reduce h S ⊓ E.reduce h T)]

namespace Separation

def power (y : G.Sub) : ℕ → G.Sub
  | 0 => ⊤
  | l + 1 => G.tensor.left y ⊓ G.tensor.right (power y l)

def fewFactorsOutside (a : G.Sub) : (l m : ℕ) → G.Sub
  | 0, 0 => ⊥
  | _ + 1, 0 => ⊥
  | 0, _ + 1 => ⊤
  | l + 1, m + 1 => G.tensor.right (fewFactorsOutside a l (m + 1)) ⊓ (G.tensor.left a ⊔ G.tensor.right (fewFactorsOutside a l m))

@[simp] theorem fewFactorsOutside_zero (a : G.Sub) (l : ℕ) : fewFactorsOutside a l 0 = ⊥ := by cases l <;> rfl

theorem val_power (y : G.Sub) (l : ℕ) : val (power y l) = val y ^ l := by
  induction l with
  | zero => simp [power]
  | succ l ih => rw [power, G.tensor.val_inf, ih, pow_succ']

theorem relVal_power_le (y a : G.Sub) (l m : ℕ) :
    relVal (power y l) (fewFactorsOutside a l m) * 2 ^ m ≤ (val y + 2 * relVal y a) ^ l := by
  have y0 := CompleteMetricLattice.val_nonneg y
  have e0 := relVal_nonneg y a
  have zero (l : ℕ) : relVal (power y l) (fewFactorsOutside a l 0) * 2 ^ 0 ≤ (val y + 2 * relVal y a) ^ l := by
    rw [fewFactorsOutside_zero, relVal_of_ge bot_le, val_power, CompleteMetricLattice.val_bot, sub_zero, pow_zero, mul_one]
    gcongr; linarith
  induction l generalizing m with
  | zero =>
    cases m with
    | zero => exact zero 0
    | succ m => simp [fewFactorsOutside, relVal_eq_zero_iff.2 le_top]
  | succ l ih =>
    cases m with
    | zero => exact zero _
    | succ m =>
      rw [power, fewFactorsOutside]
      refine (mul_le_mul_of_nonneg_right (relVal_inf_le ..) (by positivity)).trans ?_
      rw [G.tensor.relVal_inf_right, G.tensor.relVal_inf_sup]
      linear_combination val y * ih (m + 1) + 2 * relVal y a * ih m

def MeetThinly (δ : Λ) (β : ℝ) (a b : G.Sub) : Prop :=
  ∀ δ', 0 ≤ δ' → δ' ≤ δ → size δ' * val a - lengthMod δ' a b ≤ β * size δ'

variable [G.SplitPlaces] {a b : G.Sub}

theorem MeetThinly.val_le (thin : MeetThinly δ β a b) (Z : G.Red h) :
    val (G.reduce h (G.tensor.left a) ⊓ G.reduce h (G.tensor.left b) ⊓ G.tensor.redRight h Z) ≤ β * val Z := by
  have ne : false ≠ true := by decide
  have length (A : G.Red h) : relVal A.lat (-δ +ᵥ G.o) = size δ * val A := by
    simpa [relVal_of_ge (bot_le : ⊥ ≤ A)] using Red.relVal_lat A ⊥
  set Z' := (G.copy true).red h Z
  have key := Ground.IsSupportedOnFactors.relVal_red_inf_red_inf_le (s := {false}) (Z := Z'.lat) (a := β) (η := 0)
    (G.latOn_copy (by simp) Z.lat) Z'.ge Z'.le (G.on_copy_self a) (G.on_copy_self b) (by simpa using fun δ' x y => thin δ' x y)
  have e : (G.copy₂ ne).red h (G.tensor.redRight h Z) = Z' := Red.ext (by simp [Z'])
  rw [← (G.copy₂ ne).val_red h, InfHomClass.map_inf, InfHomClass.map_inf, ← Embedding.reduce_sub, ← Embedding.reduce_sub, e,
    G.copy₂_left, G.copy₂_left]
  rw [← lat_reduce h, ← lat_reduce h, ← Red.lat_inf, ← Red.lat_inf, length, length, Embedding.val_red] at key
  exact le_of_mul_le_mul_left (key.trans_eq (by ring)) (size_pos h)

theorem MeetThinly.meetDim_step (thin : MeetThinly δ β a b) (U U' V V' : G.Sub) :
    meetDim h (G.tensor.right U ⊓ (G.tensor.left a ⊔ G.tensor.right U'))
      (G.tensor.right V ⊓ (G.tensor.left b ⊔ G.tensor.right V')) ≤
      β * meetDim h U V + meetDim h U' V + meetDim h U V' := by
  set t := G.tensor
  have miss (W : G.Red h) (a U' V : G.Sub) (hV : W ≤ G.reduce h (t.right V))
      (ha : W ≤ G.reduce h (t.left a ⊔ t.right U')) : relVal W (G.reduce h (t.left a)) ≤ meetDim h U' V := by
    rw [reduce_sup h (t.contact_left_right h.le _ _), t.reduce_right] at ha
    rw [t.reduce_right] at hV
    have le : W ≤ t.redRight h (G.reduce h U' ⊓ G.reduce h V) ⊔ G.reduce h (t.left a) := by
      rw [InfHomClass.map_inf, sup_comm, (t.distributes_reduce h _ _ a).sup_inf]
      exact le_inf ha (le_sup_of_le_right hV)
    refine (relVal_mono le le_rfl).trans ?_
    rw [relVal_sup_eq_of_le le_rfl]
    refine (relVal_mono le_rfl bot_le).trans_eq ?_
    rw [relVal_of_ge bot_le, t.val_redRight, G.dim_eq, Red.val_bot, one_mul, sub_zero, meetDim]
  rw [meetDim]
  set W := G.reduce h (t.right U ⊓ (t.left a ⊔ t.right U')) ⊓ G.reduce h (t.right V ⊓ (t.left b ⊔ t.right V'))
  have hU : W ≤ G.reduce h (t.right U) := inf_le_of_left_le (reduce_mono h inf_le_left)
  have hV : W ≤ G.reduce h (t.right V) := inf_le_of_right_le (reduce_mono h inf_le_left)
  have ma := miss W a U' V hV (inf_le_of_left_le (reduce_mono h inf_le_right))
  have mb := miss W b V' U hU (inf_le_of_right_le (reduce_mono h inf_le_right))
  have both : val (W ⊓ (G.reduce h (t.left a) ⊓ G.reduce h (t.left b))) ≤ β * meetDim h U V := by
    refine (val_mono (le_inf inf_le_right (inf_le_of_left_le ?_))).trans (thin.val_le h _)
    rw [InfHomClass.map_inf, ← Tensor.reduce_right, ← Tensor.reduce_right]
    exact le_inf hU hV
  have := relVal_inf_le W (G.reduce h (t.left a)) (G.reduce h (t.left b))
  rw [relVal] at this
  linarith [meetDim_comm h V' U]

theorem MeetThinly.meetDim_fewFactorsOutside_le (thin : MeetThinly δ β a b) (hβ : 0 ≤ β) {x : ℝ} (hx : 1 ≤ x) (l m n : ℕ) :
    meetDim h (fewFactorsOutside a l m) (fewFactorsOutside b l n) ≤ x ^ (m + n) * (β + 2 / x) ^ l := by
  induction l generalizing m n with
  | zero =>
    refine (meetDim_le ..).trans ((val_mono le_top).trans ?_)
    simpa using one_le_pow₀ hx
  | succ l ih =>
    rcases m with _ | m
    · exact (meetDim_le ..).trans (by simp; positivity)
    rcases n with _ | n
    · exact (meetDim_comm ..).trans_le ((meetDim_le ..).trans (by simp; positivity))
    rw [fewFactorsOutside, fewFactorsOutside]
    refine (thin.meetDim_step h ..).trans ?_
    grw [ih, ih, ih]
    have : x ≠ 0 := by positivity
    rw [pow_succ (β + 2 / x)]
    generalize (β + 2 / x) ^ l = z
    apply le_of_eq; field_simp; ring

variable (G) in
theorem exists_tolerance (hβ : 0 ≤ β) (lt : β < α) : ∃ e > (0 : ℝ), ∀ τ > (0 : ℝ), ∃ l m : ℕ,
    (∀ y a : G.Sub, val y = α → relVal y a ≤ e → relVal (power y l) (fewFactorsOutside a l m) ≤ τ * α ^ l) ∧
    ∀ {δ : Λ} (h : 0 < δ) {a b : G.Sub}, MeetThinly δ β a b → meetDim h (fewFactorsOutside a l m) (fewFactorsOutside b l m) ≤ τ * α ^ l := by
  have pos : 0 < α := hβ.trans_lt lt
  obtain ⟨x, hx, small⟩ : ∃ x : ℝ, 1 ≤ x ∧ 2 / x < α - β :=
    ((eventually_ge_atTop 1).and ((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const (sub_pos.2 lt))).exists
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / x ^ 2 by positivity)
    (show (β + 2 / x) / α < 1 by rw [div_lt_one pos]; linarith)
  rw [lt_div_iff₀ (by positivity)] at hn
  obtain ⟨e, he, near⟩ : ∃ e > (0 : ℝ), ((α + 2 * e) / α) ^ n / 2 < 1 := by
    have : Continuous fun e : ℝ => ((α + 2 * e) / α) ^ n / 2 := by fun_prop
    exact ((this.tendsto 0).eventually_lt_const (by norm_num [pos.ne'])).exists_gt
  refine ⟨e, he, fun τ hτ => ?_⟩
  obtain ⟨m, first, second⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) near).eventually_le_const hτ).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hn).eventually_le_const hτ)).exists
  refine ⟨n * m, m, fun y a hy ha => ?_, fun h a b thin => (thin.meetDim_fewFactorsOutside_le h hβ hx ..).trans ?_⟩
  · rw [div_pow, ← pow_mul, div_pow, div_div, div_le_iff₀ (by positivity), ← mul_assoc] at first
    refine le_of_mul_le_mul_right ((relVal_power_le ..).trans (le_trans ?_ first)) (by positivity)
    have := relVal_nonneg y a
    rw [hy]; gcongr
  · rwa [mul_pow, ← pow_mul, ← pow_mul, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), two_mul, mul_comm] at second

end Separation

end FontaineMazurTheory.Monodromy
