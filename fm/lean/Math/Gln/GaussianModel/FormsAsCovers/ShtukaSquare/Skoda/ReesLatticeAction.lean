import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.ReesLattice
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Eigenvalues
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Measure

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand.Place Set Filter Topology MeasureTheory
open QuaternionForms.Valued.LengthLaw (area)
open scoped ENNReal

variable {L : Type} [CField L] {sec : ℝ → L → Prop} {A : ℕ → ℕ → Set L} {b : L} {δ : ℝ}

def Rules (sec : ℝ → L → Prop) (A : ℕ → ℕ → Set L) (b : L) : Prop := ∀ μ : Measure (Pt (Entire L) × Bar), IsProbabilityMeasure μ →
  (∀ q s, sec q s → height μ.fst s ≤ .ofReal (10 * q) ∧ (IsUnit s → height μ.fst (Ring.inverse s) ≤ .ofReal (10 * q))) →
  (∀ j t, ∀ s ∈ A j t, ∀ᵐ p ∂μ, (j * p.2 - 5 * t : ℝ) ≤ v (special p.1 s)) → ∀ᵐ p ∂μ, (p.2 : ℝ) ≤ mean (special p.1 b)

theorem Moves.mem {t N : ℕ → ℕ} {G : ∀ n, Grid L (t n) (N n)} {a} (h : Moves G 0 a b) : b ∈ ring G := ⟨a, h⟩

variable (rules : Rules sec A b) (dense : Fractions fun s => ∃ q, sec q s) (unit : ∃ σ ∈ A 1 0, IsUnit σ) (u : IsUnit b) (pos : 0 < δ) {ι : Type} (𝒱 : Filter ι) [𝒱.NeBot]
include rules dense unit u pos

theorem Rules.false_of_eigen {B : ι → CSubring L} (S : ∀ i, Eigen (B i)) {w : ∀ i, (S i).X → Bar} (mw : ∀ i, Measurable (w i))
    (secs : ∀ q s, sec q s → 0 ≤ q ∧ ∀ᶠ i in 𝒱, s ∈ B i ∧ ∫⁻ x, pole ((S i).hom x s) ∂(S i).μ ≤ .ofReal (10 * q) ∧
      (IsUnit s → ∫⁻ x, len ((S i).hom x s) ∂(S i).μ ≤ .ofReal (10 * q)))
    (gens : ∀ j t, ∀ s ∈ A j t, ∀ᶠ i in 𝒱, s ∈ B i ∧ ∀ᵐ x ∂(S i).μ, (j * w i x - 5 * t : ℝ) ≤ v ((S i).hom x s))
    (big : ∀ᶠ i in 𝒱, b ∈ B i ∧ (∀ x, (-5 : ℝ) ≤ v ((S i).hom x b)) ∧ ∫⁻ x, len ((S i).hom x b) ∂(S i).μ ≠ ∞ ∧
      .ofReal δ ≤ ∫⁻ x, .ofReal (w i x - mean ((S i).hom x b)) ∂(S i).μ) : False := by
  have mem {q s} (h : sec q s) := (secs q s h).2.mono fun _ => And.left
  obtain ⟨μ, prob, k⟩ := exists_joint 𝒱 S mw (dense.mono fun _ ⟨_, h⟩ => mem h)
  have heights (q s) (h : sec q s) : height μ.fst s ≤ .ofReal (10 * q) ∧ (IsUnit s → height μ.fst (Ring.inverse s) ≤ .ofReal (10 * q)) :=
    ((k s (mem h)).1 _ (by linarith [(secs q s h).1])).imp (· ((secs q s h).2.mono fun _ h => h.2.1)) fun k u => k u ((secs q s h).2.mono fun _ h => h.2.2 u)
  have fin (a : L) : ∀ᵐ p ∂μ, a ∈ (special p.1).finite := ae_of_ae_map (p := fun y => a ∈ (special y).finite) measurable_fst.aemeasurable <|
    ae_finite_of_closure (μ := μ.fst) <| Metric.mem_closure_iff.2 fun ε p => by
      obtain ⟨β, σ, ⟨q, m⟩, ⟨r, n⟩, u, d⟩ := dense a _ (half_pos p)
      exact ⟨β * Ring.inverse σ, (((height_mul_le ..).trans (add_le_add (heights _ _ m).1 ((heights _ _ n).2 u))).trans_lt (by finiteness)).ne,
        by rw [dist_eq_norm, rank_sub_fraction u]; linarith⟩
  have laws (a : L) : LawMeasurable fun p : Pt (Entire L) × Bar => special p.1 a := fun s => (lawMeasurable_special a s).comp measurable_fst
  have low {s} {φ : Bar → ℝ} (c : Continuous φ) (u : IsUnit s) (h : ∀ᶠ i in 𝒱, s ∈ B i ∧ ∀ᵐ x ∂(S i).μ, φ (w i x) ≤ v ((S i).hom x s)) :
      ∀ᵐ p ∂μ, φ p.2 ≤ v (special p.1 s) := ae_le_v (laws s) measurable_snd c fun r r' l =>
    (k s (h.mono fun _ => And.left)).2 u fin r r' (fun p => max (φ p.1 - r') 0 * p.2) (by fun_prop) <| h.mono fun i h => integral_nonpos_of_ae <| h.2.mono fun x h => by
      obtain o | o := le_or_gt (φ (w i x)) r'
      · simp [o]
      · exact mul_nonpos_of_nonneg_of_nonpos le_sup_right ((area_mem l _).2.trans (by simp [rks_eq_zero_of_le h o]))
  have main := rules μ prob heights fun j t s m => by
    obtain ⟨σ, n, u⟩ : ∃ σ, (∀ᶠ i in 𝒱, σ ∈ B i ∧ ∀ᵐ x ∂(S i).μ, (j * w i x - 5 * t : ℝ) ≤ v ((S i).hom x σ)) ∧ IsUnit σ := by
      obtain ⟨σ, n, u⟩ := unit
      refine ⟨σ ^ j, (gens _ _ σ n).mono fun i h => ⟨pow_mem h.1 j, h.2.mono fun x l => ?_⟩, u.pow j⟩
      clear m
      induction j with
      | zero => exact le_v_of_le (s := 0) (by simp [PartialHom.map_one]) (by simp)
      | succ j ih => rw [pow_succ, PartialHom.map_mul _ (pow_mem h.1 j) h.1]; exact le_v_mul_of_le ih l (by push_cast; linarith)
    have c : Continuous fun w : Bar => (j * w - 5 * t : ℝ) := by fun_prop
    obtain ⟨γ, e⟩ := resolvent_spec (Ring.inverse σ * s)
    have u' : IsUnit (s + σ * ↑(-γ)) := by
      simpa [mul_add, sub_eq_add_neg, Ring.mul_inverse_cancel_left _ _ u] using u.mul (.of_mul_eq_one _ e)
    have l := low c u' <| by
      filter_upwards [gens j t s m, n] with i a b
      have c := mul_mem b.1 ((B i).coe_const_mem (-γ))
      refine ⟨add_mem a.1 c, (a.2.and b.2).mono fun x h => ?_⟩
      rw [PartialHom.map_add _ a.1 c, PartialHom.map_mul _ b.1 ((B i).coe_const_mem _)]
      exact le_v_add h.1 (h.2.trans (v_le_mul_right (PartialHom.int ..) _))
    filter_upwards [l, low c u n, fin (s + σ * ↑(-γ)), fin σ, fin γ] with p a b f g h
    rw [show s = s + σ * ↑(-γ) + σ * γ by simp, (special p.1).map_add f (mul_mem g h), (special p.1).map_mul g h]
    exact le_v_add a (b.trans (v_le_mul_right (special_const γ) _))
  have cut {E : Type} [VField E] {a : E} (h : (-5 : ℝ) ≤ v a) (n : ℕ) := sub_area h n.cast_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  have cont (n : ℕ) : Continuous fun p : Bar × ℝ => max ((p.1 : ℝ) - ((n : ℝ) - p.2)) 0 := by fun_prop
  have int (n : ℕ) := integrable_test (μ := μ) (laws b) measurable_snd (-5) n (cont n)
  refine pos.not_ge (le_of_le_of_eq (ge_of_tendsto' (tendsto_integral_of_dominated_convergence (f := 0) (fun _ => 6) (fun n => (int n).1) (by simp)
    (fun n => .of_forall fun p => ?_) ?_) fun n => ?_) (by simp))
  · have := (le_abs_self _).trans (abs_area_le (-5) n (special p.1 b))
    rw [abs_of_nonneg (by linarith [n.cast_nonneg (α := ℝ)])] at this
    exact (abs_of_nonneg le_sup_right).trans_le (max_le (by dsimp only; linarith [p.2.2.2]) (by simp))
  · filter_upwards [main, low (φ := fun _ => -5) continuous_const u (big.mono fun _ h => ⟨h.1, .of_forall h.2.1⟩)] with p l h
    simp only [cut h]
    refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le le_sup_right, fun ε (e : 0 < ε) => ?_⟩
    obtain o | o := lt_or_ge ((len (special p.1 b)).toReal - ε) 0
    · exact .of_forall fun n => max_lt (by rw [mean] at l; linarith [show 0 ≤ lenTo n (special p.1 b) by simp]) e
    filter_upwards [((QuaternionForms.tendsto_lenTo (special p.1 b)).comp tendsto_natCast_atTop_atTop).eventually_const_lt
      (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg o).2 (sub_lt_self _ e)).trans_le ENNReal.ofReal_toReal_le)] with n k
    exact max_lt (by rw [mean] at l; linarith [(ENNReal.ofReal_lt_ofReal_iff_of_nonneg o).1 k]) e
  have := (k b (big.mono fun _ => And.left)).2 u fin (-5) n _ ((continuous_const (y := δ)).fun_sub (cont n)) <| big.mono fun i ⟨m, l, f, h⟩ => by
    have j := integrable_test (μ := (S i).μ) ((S i).lawMeasurable m) (mw i) (-5) n (cont n)
    rw [integral_sub (by simp) j, integral_const, probReal_univ, one_smul, sub_nonpos, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal j (.of_forall fun _ => le_sup_right)]
    refine h.trans (lintegral_mono_ae ((ae_lt_top ((S i).lawMeasurable m).len f).mono fun x f => ENNReal.ofReal_le_ofReal (le_sup_of_le_left ?_)))
    dsimp only
    grw [cut (l x), mean, (ENNReal.ofReal_le_iff_le_toReal f.ne).1 ((le_iSup _ n).trans (len_eq_iSup _).ge)]
  simpa [integral_sub (integrable_const δ) (int n)] using this

theorem Rules.false_of_grids {t N : ℕ → ℕ} (G : ι → ∀ n, Grid L (t n) (N n)) (long : Tendsto t atTop atTop)
    (thin : ∀ i a, Tendsto (fun n => ‖(G i n).e (t n - a)‖) atTop (𝓝 1))
    (secs : ∀ q s, sec q s → ∃ (k a : ℕ) (c : L), 0 < k ∧ a ≤ k * q ∧ IsPow s k c ∧ ∀ᶠ i in 𝒱, s ∈ ring (G i) ∧ Moves (G i) 0 a c)
    (gens : ∀ j t, ∀ s ∈ A j t, ∀ᶠ i in 𝒱, Moves (G i) 0 (j + t) s ∧ Moves (G i) j (j + t) s) (deg : ∀ᶠ i in 𝒱, Moves (G i) 0 1 b)
    (big : ∀ᶠ i in 𝒱, ∀ l : ℕ, ∃ c, IsPow b l c ∧ Moves (G i) 0 l c ∧
      ∀ᶠ n in atTop, ∀ (g : 𝔖) μ, g • c ⫫ (G i n).frame → (G i n).Rep l (g • c) μ → l * δ ≤ (G i n).excess l μ) : False := by
  choose M ζ hζ hM using fun i => exists_rotation (G i) long (thin i)
  choose S w mw hS using fun i => exists_eigen (M i) (hζ i) (hM i · |>.1)
  have degree {i a s} (h : Moves (G i) 0 a s) : (M i).Degree a (.mk s h.mem) := fun g => by simpa using (hM i (g • CSubring.Ty.mk s h.mem)).2.1 0 a (h.smul g)
  have bounds {i a s} (h : Moves (G i) 0 a s) := (hS i _).1 a (degree h)
  refine rules.false_of_eigen dense unit u pos 𝒱 S mw (fun q s h => ?_) (fun j t s m => (gens j t s m).mono fun i h => ⟨h.1.mem, ?_⟩) ?_
  · obtain ⟨k, a, c, z, l, p, h⟩ := secs q s h
    have q0 : 0 ≤ q := nonneg_of_mul_nonneg_right (a.cast_nonneg.trans l) (by simpa)
    refine ⟨q0, h.mono fun i ⟨m, h⟩ => ⟨m, ?_⟩⟩
    simp only [(S i).hom_apply m]
    obtain ⟨g, e⟩ := p.exists_smul ((isPow_tensorPower default k (CSubring.Ty.mk s m)).map (ring (G i)).incl)
    have pow (x) : IsPow ((S i).val x (.mk s m)) k (g • (S i).val x (.mk c h.mem)) := by
      rw [← map_smul, show g • CSubring.Ty.mk c _ = _ from CSubring.Ty.ext e]; exact (isPow_tensorPower ..).map _
    have low (x) : (-(5 * q) : ℝ) ≤ v ((S i).val x (.mk s m)) := le_v_of_isPow (pow x) z (by rw [v_smul]; exact le_v_of_le ((bounds h).1 x) (by linarith))
    have poles {E : Type} [VField E] {c : E} {r : ℝ} (p : 0 ≤ r) (h : (-r : ℝ) ≤ v c) : pole c ≤ .ofReal r :=
      (poleAt_le_of_le_v h 0).trans (ENNReal.ofReal_le_ofReal (by simpa using mul_le_of_le_one_right p (by simp)))
    refine ⟨lintegral_le_const (.of_forall fun x => (poles (by positivity) (low x)).trans (by gcongr; norm_num)), fun u => ?_⟩
    refine (ENNReal.mul_le_mul_iff_right (a := k) (by simpa using z.ne') (by simp)).1 ?_
    calc _ ≤ ∫⁻ x, len ((S i).val x (.mk c h.mem)) + k * .ofReal (5 * q) ∂(S i).μ := (lintegral_const_mul_le ..).trans <| lintegral_mono fun x =>
          (le_add_self.trans (len_of_isPow (pow x) (low x)).ge).trans (by grw [len_smul, poles (by positivity) (low x)])
      _ ≤ _ := by
        grw [lintegral_add_right _ measurable_const, (bounds h).2 (p.isUnit u), lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  · simp only [(S i).hom_apply h.1.mem]
    exact (hS i _).2.1 j t (degree h.1) fun g => by simpa using (hM i (g • CSubring.Ty.mk s h.1.mem)).2.1 j _ (h.2.smul g)
  filter_upwards [deg, big] with i h k
  simp only [(S i).hom_apply h.mem]
  refine ⟨h.mem, fun x => le_v_of_le ((bounds h).1 x) (by simp), ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((bounds h).2 u), (hS i _).2.2 (degree h) δ fun l c p => ?_⟩
  obtain ⟨c', p', m, k⟩ := k l
  obtain ⟨g, e : g • c' = c⟩ := p'.exists_smul (p.map (ring (G i)).incl)
  exact (hM i c).2.2 l _ (e ▸ m.smul g) (k.mono fun n k j => by simpa only [mul_smul, e] using k (j * g))

end FormsAsCovers.Blur.Skoda
