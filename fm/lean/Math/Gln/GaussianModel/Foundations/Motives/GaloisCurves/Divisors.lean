import Gln.GaussianModel.Foundations.Motives.GaloisCurves.RegularDivisors

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Places MeasureTheory Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L]

theorem signedOrder_abs (V : L.Div) : ∀ᵐ v, signedOrder |V| v = |signedOrder V v| := by
  filter_upwards [signedOrder_inf (-V) (- -V)] with v h
  rw [← neg_sup, signedOrder_neg, signedOrder_neg, signedOrder_neg, signedOrder_neg, min_neg_neg, neg_inj] at h; exact h

theorem signedOrder_sum_abs {α : Type} (s : Finset α) (V : α → L.Div) : ∀ᵐ v, signedOrder (∑ a ∈ s, |V a|) v = ∑ a ∈ s, |signedOrder (V a) v| := by
  induction s using Finset.cons_induction with
  | empty => simp [signedOrder]
  | cons a s _ ih => filter_upwards [ih, signedOrder_abs (V a), signedOrder_add |V a| (∑ a ∈ s, |V a|)] with v p q r using by simp only [Finset.sum_cons, p, q, r]

variable (L) in
abbrev Point := {f : L.Div →ₗ[ℝ] ℝ // ∀ U V, f (U ⊔ V) = max (f U) (f V)}

instance : Inhabited (Point L) := ⟨0, by simp⟩

theorem ae_exists_point (s : Finset L.Div) {ε : ℝ} (e : 0 < ε) : ∀ᵐ v, ∃ f : Point L, ∀ V ∈ s, |f.1 V - signedOrder V v| < ε := by
  let U := ∑ V : s, |V.1|
  let W (q : s → ℚ) := ∑ V : s, |V.1 - (q V : ℝ) • U|
  have a q : ∀ᵐ v, signedOrder (W q) v = ∑ V : s, |signedOrder V.1 v - q V * signedOrder U v| := by
    filter_upwards [signedOrder_sum_abs .univ fun V : s => V.1 - (q V : ℝ) • U, ae_all_iff.2 fun V : s => signedOrder_sub V.1 ((q V : ℝ) • U),
      ae_all_iff.2 fun V : s => signedOrder_smul (q V) U] with v p q r using by simp only [W, p, q, r]
  have b q (δ : ℚ) : ∀ᵐ v, signedOrder (W q) v < δ * signedOrder U v → ∃ x, (W q).1 x < δ * U.1 x := by
    by_cases! h : ∃ x, (W q).1 x < δ * U.1 x
    · exact .of_forall fun _ _ => h
    filter_upwards [signedOrder_of_nonneg (sub_nonneg.2 (show (δ : ℝ) • U ≤ W q from h)), signedOrder_sub (W q) ((δ : ℝ) • U), signedOrder_smul δ U] with v p r t l
    linarith [order_nonneg (W q - (δ : ℝ) • U) v]
  filter_upwards [ae_all_iff.2 a, ae_all_iff.2 fun q => ae_all_iff.2 (b q), signedOrder_sum_abs .univ fun V : s => V.1] with v a b (u : signedOrder U v = _)
  have one (f : s → ℝ) (V) : |f V| ≤ ∑ V, |f V| := Finset.single_le_sum (f := (|f ·|)) (by simp) (Finset.mem_univ V)
  obtain z | z := le_or_gt (signedOrder U v) 0
  · exact ⟨⟨0, by simp⟩, fun V m => by simpa using ((one _ ⟨V, m⟩).trans (u.ge.trans z)).trans_lt e⟩
  obtain ⟨δ, d, d'⟩ := exists_rat_btwn (div_pos (half_pos e) z)
  obtain ⟨q, (h : ∑ V : s, |signedOrder V.1 v - q V * signedOrder U v| < _)⟩ := (DenseRange.piMap fun _ : s => Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    (s := {q | ∑ V : s, |signedOrder V.1 v - q V * signedOrder U v| < δ * signedOrder U v}) (isOpen_lt (by fun_prop) continuous_const)
    ⟨fun V => signedOrder V.1 v / signedOrder U v, by simpa [z.ne'] using mul_pos d z⟩
  obtain ⟨x, k⟩ := b q δ ((a q).trans_lt h)
  replace k (V : s) : |V.1.1 x - q V * U.1 x| < δ * U.1 x := (one (fun V => V.1.1 x - q V * U.1 x) V).trans_lt (by simpa [W] using k)
  have t : 0 ≤ signedOrder U v / |U.1 x| := by positivity
  refine ⟨⟨(signedOrder U v / |U.1 x|) • (LinearMap.proj x ∘ₗ Submodule.subtype _), fun _ _ => mul_max_of_nonneg _ _ t⟩, fun V m => ?_⟩
  have p := pos_of_mul_pos_right ((abs_nonneg _).trans_lt (k ⟨V, m⟩)) d.le
  change |signedOrder U v / |U.1 x| * V.1 x - _| < _
  have h₁ := abs_lt.1 ((one _ ⟨V, m⟩).trans_lt h)
  have h₂ := (abs_lt.1 (k ⟨V, m⟩)).imp (mul_lt_mul_of_pos_left · (div_pos z p)) (mul_lt_mul_of_pos_left · (div_pos z p))
  simp only [mul_neg, mul_sub, mul_left_comm (_ / _), div_mul_cancel₀ _ p.ne'] at h₁ h₂
  rw [lt_div_iff₀ z] at d'
  rw [abs_of_pos p, abs_lt]; constructor <;> linarith

variable (L) in
abbrev Index := (Finset L.Div × ℕ) × L.Place

def TendstoPlaceFunction (f : Index L → ℝ) (J : L.Place → ℝ) : Prop := Tendsto (fun x => f x - J x.2) (atTop.curry (ae volume)) (𝓝 0)

namespace TendstoPlaceFunction
variable {f g : Index L → ℝ} {J E : L.Place → ℝ}

theorem self (J : L.Place → ℝ) : TendstoPlaceFunction (J ·.2) J := by simpa [TendstoPlaceFunction] using tendsto_const_nhds
theorem add (h : TendstoPlaceFunction f J) (k : TendstoPlaceFunction g E) : TendstoPlaceFunction (f + g) (J + E) := by simpa [TendstoPlaceFunction, add_sub_add_comm] using Tendsto.add h k
theorem smul (h : TendstoPlaceFunction f J) (c : ℝ) : TendstoPlaceFunction (c • f) (c • J) := by simpa [TendstoPlaceFunction, mul_sub] using Tendsto.const_mul c h

theorem sup (h : TendstoPlaceFunction f J) (k : TendstoPlaceFunction g E) : TendstoPlaceFunction (f ⊔ g) (J ⊔ E) :=
  squeeze_zero_norm (fun _ => abs_max_sub_max_le_max ..) (by simpa using (Tendsto.abs h).max (Tendsto.abs k))

theorem unique (h : TendstoPlaceFunction f J) (k : TendstoPlaceFunction f E) : ∀ᵐ v, J v = E v := by
  classical
  have (n : ℕ) : ∀ᵐ v, |E v - J v| < 1 / (n + 1) := by
    simpa using (eventually_curry_iff.1 (Metric.tendsto_nhds.1 (Tendsto.sub h k) (1 / (n + 1)) (by positivity))).exists
  filter_upwards [ae_all_iff.2 this] with v h
  exact (eq_of_abs_sub_nonpos (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => (h n).le)).symm

end TendstoPlaceFunction

def point (x : Index L) : Point L := Classical.epsilon fun f => ∀ V ∈ x.1.1, |f.1 V - signedOrder V x.2| < 1 / (x.1.2 + 1)

theorem names_point_signedOrder (V : L.Div) : TendstoPlaceFunction (fun x => (point x).1 V) (signedOrder V) := Metric.tendsto_nhds.2 fun ε e => by
  obtain ⟨n, h⟩ := exists_nat_one_div_lt e
  refine eventually_curry_iff.2 ((eventually_ge_atTop ({V}, n)).mono fun i l => (ae_exists_point i.1 (Nat.one_div_pos_of_nat (n := i.2))).mono fun v k => ?_)
  rw [Real.dist_0_eq_abs]
  exact (Classical.epsilon_spec k V (l.1 (by simp))).trans ((Nat.one_div_le_one_div l.2).trans_lt h)

variable (L) in
def named : Submodule ℝ (Index L → ℝ) where
  carrier := {f | ∃ J ∈ signed L, TendstoPlaceFunction f J}
  zero_mem' := ⟨0, zero_mem _, .self 0⟩
  add_mem' := fun ⟨_, m, h⟩ ⟨_, n, k⟩ => ⟨_, add_mem m n, h.add k⟩
  smul_mem' c _ := fun ⟨_, m, h⟩ => ⟨_, Submodule.smul_mem _ c m, h.smul c⟩

def value (f : named L) : L.Place → ℝ := f.2.choose

theorem value_mem (f : named L) : value f ∈ signed L := f.2.choose_spec.1
theorem names_self_value (f : named L) : TendstoPlaceFunction f (value f) := f.2.choose_spec.2
theorem value_add (f g : named L) : ∀ᵐ v, value (f + g) v = value f v + value g v := (names_self_value _).unique ((names_self_value f).add (names_self_value g))
theorem value_smul (c : ℝ) (f : named L) : ∀ᵐ v, value (c • f) v = c * value f v := (names_self_value _).unique ((names_self_value f).smul c)

variable (L) in
@[reducible] def newDivisors : Divisors where
  P := Index L
  group := named L
  sup_mem := fun ⟨_, m, h⟩ ⟨_, n, k⟩ => ⟨_, sup_mem_signed m n, h.sup k⟩
  degree := ⟨⟨fun f => ∫ v, value f v, fun f g => (integral_congr_ae (value_add f g)).trans
    (integral_add (integrable_of_signed (value_mem f)) (integrable_of_signed (value_mem g)))⟩,
    fun c f => (integral_congr_ae (value_smul c f)).trans (integral_const_mul ..)⟩
  degree_nonneg f p := by
    have := (names_self_value f).sup (.self 0)
    rw [sup_eq_left.2 (by exact p)] at this
    exact integral_nonneg_of_ae ((this.unique (names_self_value f)).mono fun _ => max_eq_left_iff.1)

def toNamedDiv : L.Div →ₗ[ℝ] named L := (LinearMap.pi fun x => (point x).1).codRestrict _ fun V => ⟨_, signedOrder_mem V, names_point_signedOrder V⟩

end GaussianFoundations.Motives.GaloisCurveConstruction
