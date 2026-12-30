import Gln.GaussianModel.SteinbergForms.Local.Kummer.TowerPushforward

noncomputable section

namespace SteinbergForms.Local.Kummer

open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Topology Lengths MeasureTheory
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Shtuka)

def Light {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (B : ℝ) (A : X → Prop) : Prop :=
  ∃ h, Measurable h ∧ ∫⁻ x, h x ∂μ ≤ .ofReal B ∧ ∀ x, A x → .ofReal (f x) ≤ h x

theorem Light.eventually {X : Type} [MeasurableSpace X] {μ : Measure X} {f B} {A : ℕ → X → Prop} (h : ∀ m, Light μ f B (A m)) :
    Light μ f B fun x => ∀ᶠ m in atTop, A m x := by
  choose h m i l using h
  exact ⟨_, .liminf m, (lintegral_liminf_le m).trans (liminf_le_of_frequently_le' (.of_forall i)), fun x e => le_liminf_of_le (h := e.mono (l · x))⟩

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n a : ℕ} {z : Shtuka Cl n} {O : Set (Shtuka Cl n)}
  {τ T : Shtuka Cl n → ℝ} {x w η : Fin n ⊕ Fin n → Cl} {B : ℝ}

structure Semi (T : Shtuka Cl n → ℝ) : Prop where
  nonneg (z : Shtuka Cl n) : 0 ≤ T z
  le (z : Shtuka Cl n) : T z ≤ 1
  near (z : Shtuka Cl n) : ∀ s < T z, ∀ᶠ y in near z, s < T y

theorem Semi.integrable (h : Semi T) (a z) : Integrable (fun b => T (shift a z b)) (haar n) :=
  .of_mem_Icc 0 1 (LowerSemicontinuous.measurable (f := fun b => T (shift a z b)) fun _ s l =>
    (tendsto_shift (tendsto_const_pure.mono_right (pure_le_near z)) tendsto_id).eventually
    (h.near _ s l)).aemeasurable (.of_forall fun _ => ⟨h.nonneg _, h.le _⟩)

theorem Semi.square (h : Semi T) : Semi fun z => 1 - (1 - T z) ^ 2 := by
  refine ⟨fun z => by nlinarith [h.nonneg z, h.le z], fun z => by nlinarith, fun z s l => ?_⟩
  obtain ⟨t, a, b⟩ := (((show Continuous fun t : ℝ => 1 - (1 - t) ^ 2 by fun_prop).tendsto _).eventually_const_lt l).exists_lt
  exact (h.near z t a).mono fun y l => by nlinarith [h.le y]

theorem Over.core (h : Over a w z) (l : ∀ v, ‖w v‖ < 1) : z ∈ core n a := fun i j => by
  have := Leaf.Roots.norm_log (x := (ℓ ^ a : ℚ_[ℓ]) • z.entry i j) (by simpa using (h.mem i j).trans_lt sq_lt)
  rw [Leaf.Roots.smul_apply, mul_one, map_smul, show Leaf.Roots.log _ = _ from h.log i j, Algebra.smul_def, map_pow, map_natCast, ← mul_assoc,
    mul_div_cancel₀ _ (by simp), norm_mul, norm_mul, norm_pow, norm_ell] at this
  exact this ▸ mul_lt_of_lt_one_right (pow_pos (inv_pos.2 Lengths.ell_pos) 2) ((mul_le_of_le_one_left (norm_nonneg _) (l _).le).trans_lt (l _))

theorem IsRank.mean_le (h : IsRank K a O τ) (s : Semi (O.indicator τ)) (hx : ∀ v, ‖x v‖ < 1) (hw : ∀ v, ‖w v‖ < 1) (hη : ∀ v, ‖η v‖ < 1) (nz : ∀ v, η v ≠ 0)
    (l : ∀ (b : _ → ℤ_[ℓ]) z, Over a (fun v => w v + (b v : ℚ_[ℓ]) • η v) z → mean a (O.indicator τ) z ≤ B) (o : Over a x z) : mean a (O.indicator τ) z ≤ B := by
  suffices ∀ ε > 0, mean a (O.indicator τ) z - 2 * ε ≤ B + ε + ε from le_of_forall_pos_le_add fun ε p => by linarith [this (ε / 4) (by positivity)]
  intro ε p
  obtain ⟨δ, d, key⟩ := hadamard_mean K a hx hw hη nz p
  have one {U G ω} (u : U ⊆ O) (c : IsChart a U G ω) (P : Stage σ K U G) : Light (haar n) (fun b => O.indicator τ (shift a z b) - 2 * ε) (B + ε + ε) fun b =>
      (∀ z ∈ U, P.test 1 z ≤ τ z + ε) ∧ τ (shift a z b) - ε ≤ P.test δ (shift a z b) ∧ shift a z b ∈ U ∧ ω (shift a z b) ≤ ε * δ := by
    by_cases k : ∀ z ∈ U, P.test 1 z ≤ τ z + ε
    swap; · exact ⟨0, measurable_const, by simp, fun _ h => (k h.1).elim⟩
    obtain ⟨Q, up, lo⟩ := P.exists_extend c
    refine ⟨_, (Q.continuous_test o.mem δ).measurable.ennreal_ofReal, ?_, fun b ⟨_, t, m, w⟩ => ENNReal.ofReal_le_ofReal ?_⟩
    · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of (Q.continuous_test o.mem δ)) (.of_forall fun _ => test_nonneg _ _ (mul_pos d.1 Q.depth_pos).le)]
      refine ENNReal.ofReal_le_ofReal (key Q (fun b y o => ?_) z o)
      refine (integral_mono (integrable_of (Q.continuous_test o.mem 1)) ((s.integrable a y).add (integrable_const ε)) fun b => (up _ (shift_mem o.mem b)).trans ?_).trans ?_
      · by_cases m : shift a y b ∈ U
        exacts [by simpa [m, u m] using k _ m, by simpa [m] using add_nonneg (s.nonneg _) p.le]
      · simpa [integral_add (s.integrable a y), mean] using l b y o
    · simp only [Set.indicator_of_mem (u m)]; linarith [lo _ m δ d, (div_le_iff₀ d.1).2 w]
  obtain ⟨U, ω, h, e⟩ := h
  choose u G c P up lo using h
  obtain ⟨f, -, i, g⟩ := Light.eventually fun j => .eventually fun k => .eventually fun l => .eventually fun m => one (u j k l) (c j k l) (P j k l m)
  have g (b) : .ofReal (O.indicator τ (shift a z b) - 2 * ε) ≤ f b := by
    by_cases m : shift a z b ∈ O
    · exact g b ((e _ ⟨m, (o.shift b).core hx⟩ _ (mul_pos p d.1)).mono fun j h => h.mono fun k h => h.mono fun l h =>
        (up j k l ε p).and ((lo j k l _ h.1 δ d.1 ε p).and (.of_forall fun _ => h)))
    · simp [m, ENNReal.ofReal_of_nonpos, p.le]
  obtain ⟨y, o⟩ := exists_over a fun v => (line_lt (hw v) (hη v) 0).le
  have : 0 ≤ B := (integral_nonneg fun _ => s.nonneg _).trans (l 0 y o)
  have := (integral_eq_lintegral_pos_part_sub_lintegral_neg_part ((s.integrable a z).sub (integrable_const (2 * ε)))).trans_le
    ((sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ((lintegral_mono g).trans i)))
  rw [integral_sub' (s.integrable a z) (integrable_const _)] at this
  simpa [mean] using this

theorem IsRank.mean_le_near (h : IsRank K a O τ) (s : Semi (O.indicator τ)) (hw : ∀ v, ‖w v‖ < 1)
    (l : ∀ᶠ w in 𝓝 w, ∃ z, Over a w z ∧ mean a (O.indicator τ) z ≤ B) (m : z ∈ core n a) : mean a (O.indicator τ) z ≤ B := by
  obtain ⟨x, hx, o⟩ := exists_under m
  obtain ⟨r, p, l⟩ := Metric.eventually_nhds_iff.1 l
  obtain ⟨η, q, e⟩ := NormedField.exists_norm_lt Cl (lt_min p one_pos)
  rw [lt_min_iff] at e
  refine h.mean_le s hx hw (fun _ => e.2) (fun _ => norm_pos_iff.1 q) (fun b y o => ?_) o
  obtain ⟨y', o', l⟩ := @l (fun v => w v + (b v : ℚ_[ℓ]) • η) ((dist_pi_lt_iff p).2 fun v => by
    rw [dist_self_add_left, norm_smul]; exact (mul_le_of_le_one_left q.le (b v).2).trans_lt e.1)
  rwa [o'.mean_eq o]

theorem IsRank.mean_le_rational (h : IsRank K a O τ) (s : Semi (O.indicator τ)) {c : Cl} (nz : c ≠ 0) (l : ∀ z, IsRational c z → O.indicator τ z ≤ B)
    (m : z ∈ core n a) : mean a (O.indicator τ) z ≤ B := by
  obtain ⟨x, hx, o⟩ := exists_under m
  obtain ⟨t, q, e⟩ := NormedField.exists_norm_lt ℚ_[ℓ] (one_div_pos.2 (norm_pos_iff.2 nz))
  refine h.mean_le (w := 0) (η := Sum.elim (fun _ => t • c) fun _ => ℓ) s hx (by simp)
    (Sum.rec (fun _ => (norm_smul ..).trans_lt ((lt_div_iff₀ (norm_pos_iff.2 nz)).1 e)) fun _ => norm_ell.trans_lt Leaf.ell_inv_lt)
    (by simp [norm_pos_iff.1 q, nz]) (fun b y o => ?_) o
  refine (integral_mono (s.integrable a y) (integrable_const B) fun d => l _ ⟨fun i => ℓ ^ 2 / ℓ ^ a * b (.inl i) * t, fun j => b (.inr j) * ℓ, fun i j => ?_⟩).trans (by simp)
  simp [o.log, Algebra.smul_def]; ring

theorem frequently_near {r γ : ℝ} (s : Semi T) (hw : ∀ v, ‖w v‖ < 1) (o : Over a w z) (p : 0 < γ) (r1 : r ≤ 1) (up : ∀ z ∈ core n a, mean a T z ≤ r)
    (lo : ∀ B, (∀ᶠ w in 𝓝 w, ∃ z, Over a w z ∧ mean a (fun z => 1 - (1 - T z) ^ 2) z ≤ B) → (2 - r) * r ≤ B) : ∃ᶠ y in near z, |T y - r| < γ := fun h => by
  obtain ⟨U, u, V, v, h⟩ := eventually_prod_iff.1 ((tendsto_shift (a := a) (z := z) (b := 0) tendsto_fst tendsto_snd).eventually ((shift_zero (a := a) (z := z)).symm ▸ h))
  obtain ⟨W, sub, op, m⟩ := _root_.mem_nhds_iff.1 v
  have q : 0 < (haar n).real W := ENNReal.toReal_pos (op.measure_ne_zero _ ⟨_, m⟩) (measure_ne_top _ _)
  refine (lo ((2 - r) * r - (haar n).real W * γ ^ 2) ?_).not_gt (sub_lt_self _ (by positivity))
  filter_upwards [o.eventually u, eventually_all.2 fun v => ((continuous_apply v).norm.tendsto w).eventually_lt_const (hw v)] with w ⟨y, u, o⟩ l
  have i := (integrable_const (μ := haar n) (γ ^ 2)).indicator op.measurableSet
  have j := (s.integrable a y).const_mul (2 - 2 * r)
  have := integral_mono ((s.square.integrable a y).add i) (j.add (integrable_const (r ^ 2))) fun b => by
    have : W.indicator (fun _ => γ ^ 2) b ≤ (T (shift a y b) - r) ^ 2 :=
      Set.indicator_apply_le' (fun m => sq_le_sq.2 (by simpa [abs_of_pos p] using h u (sub m))) fun _ => sq_nonneg _
    simp only [Pi.add_apply]; linarith
  rw [integral_add' (s.square.integrable a y) i, integral_add' j (integrable_const _), integral_indicator_const _ op.measurableSet, integral_const_mul,
    integral_const, probReal_univ] at this
  have k := mul_le_mul_of_nonneg_left (up y (o.core l)) (sub_nonneg.2 r1)
  exact ⟨y, o, by simp only [mean, smul_eq_mul] at this k ⊢; linarith⟩

end SteinbergForms.Local.Kummer
