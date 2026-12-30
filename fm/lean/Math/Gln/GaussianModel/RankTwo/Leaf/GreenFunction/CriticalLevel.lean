import Gln.GaussianModel.RankTwo.Leaf.GreenFunction.Dwork

noncomputable section
namespace RankTwoForms.Leaf.Green
open GaussianFoundations Filter Topology Finset MeasureTheory
open GaussianFoundations.Motives (Qbar)

variable {τ : Maass.Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {V : Place 𝓕 K} {D : Degrees V}
  {k : FldInt} {I J : Ideal FldInt} {v : ℕ} {n ρ ρ' : ℝ} {x : Orbit} {a b s t : ℚ} {c : Orbit → ℂ} {T : ℕ → ℚ} {Q : ℚ → Orbit} {φ φ' : ℚ → 𝕋}

theorem of_rat {p : ℝ → Prop} {a b : ℝ} (c : IsClosed {x | p x}) (l : a < b) (h : ∀ q : ℚ, a < q → q < b → p q) : p a ∧ p b := by
  have := closure_minimal ((Rat.denseRange_cast.open_subset_closure_inter (isOpen_Ioo (a := a) (b := b))).trans (closure_minimal (by grind) c)) c
  rw [closure_Ioo l.ne] at this; exact ⟨this (by grind), this (by grind)⟩

theorem Split.mono (h : Split D Q J ρ φ) (d : I ≤ J) (l : ρ ≤ ρ') : Split D Q I ρ' φ :=
  fun M C u z a p => h M C u z (fun i => l.trans_lt (a i)) fun i => ⟨(p i).1, (p i).2.1.mono d, (p i).2.2⟩

theorem Split.congr (h : Split D Q I ρ φ) (c) (e : ∀ t : ℚ, ρ < t → ∀ k ∈ I, k • φ' t = k • (φ t + c)) : Split D Q I ρ φ' := fun M C u z a p => by
  refine le_of_tendsto' (x := (atTop : Filter ℕ)) (C.tendsto_zeros (f := fun _ i t => ∫ θ, u i (θ - c) (Q t) (θ + φ t))
    fun i j t l => tendsto_const_nhds_iff.2 ?_) fun _ => h M C (fun i θ => u i (θ - c)) z a fun i =>
    ⟨(p i).1.comp (by fun_prop), fun ω e θ => (p i).2.1.eq (fun k m => by simp [smul_sub, e k m]), fun _ => (p i).2.2 _⟩
  rw [← integral_add_right_eq_self _ (φ' t - φ t)]
  congr 1; ext θ
  rw [(p i).2.1.eq (φ := θ) (fun k m => by simp [smul_sub, e t ((a j).trans_le (by simpa)) k m])]; simp [add_assoc]

structure Units (D : Degrees V) (k : FldInt) (T : ℕ → ℚ) where
  M : ℕ → System D 1
  u : ℕ → Orbit → ℝ
  c : ℕ → Orbit → ℂ
  ne : k ≠ 0
  deep : Tendsto (fun j => (T j : ℝ)) atTop atTop
  whole (j) : (fun x => .const _ (-u j x)) ∈ M j
  mem (j a) : ‖a‖ ≤ 1 → scaledMode k (c j) a ∈ M j
  le (j x) : ‖c j x‖ ≤ u j x
  small {x : Orbit} {s} : x.Over V 0 s → Tendsto (fun j => u j x / T j) atTop (𝓝 0)
  large {y : ℕ → Orbit} (s) : (∀ j, (y j).Over V 0 (T j + s)) → Tendsto (fun j => u j (y j) / T j) atTop (𝓝 1) ∧ ∀ᶠ j in atTop, T j ≤ 3 * ‖c j (y j)‖

theorem System.exists_dilate (M : System D n) (z : k ≠ 0) : ∃ N : System D n, (∀ c a, Green.scaledMode 1 c a ∈ M → Green.scaledMode k (fun x => c (x.mul z)) a ∈ N) ∧
    ∀ u : Orbit → ℝ, (fun x => .const _ (u x)) ∈ M → (fun x => .const _ (u (x.mul z))) ∈ N :=
  (M.exists_affine z 0 0).imp fun N h => ⟨fun c a m => by convert h _ m using 1; ext; simp [Green.scaledMode, mode_apply], fun u m => by simpa using h _ m⟩

def Units.dilate (E : Units D 1 T) (z : k ≠ 0) : Units D k T where
  M j := ((E.M j).exists_dilate z).choose
  u j x := E.u j (x.mul z)
  c j x := E.c j (x.mul z)
  ne := z
  deep := E.deep
  whole j := ((E.M j).exists_dilate z).choose_spec.2 _ (E.whole j)
  mem j a l := ((E.M j).exists_dilate z).choose_spec.1 _ _ (E.mem j a l)
  le _ _ := E.le _ _
  small o := E.small (o.mul z)
  large s o := E.large _ fun j => add_assoc _ s _ ▸ (o j).mul z

def Degrees.critical (D : Degrees V) : ℝ := sInf ((↑) '' {s | Carries D 1 s})

def Degrees.level (D : Degrees V) (k : FldInt) : ℝ := D.critical - V.ord k

theorem Degrees.level_of_notMem (h : k ∉ V.ideal) : D.level k = D.critical := by simp [level, V.ord_of_notMem h]

variable (o : ∀ t, (Q t).Over V 0 t)

namespace Units
variable (E : Units D k T)

def amp (Q : ℚ → Orbit) (φ : ℚ → 𝕋) (j : ℕ) (t : ℚ) : ℂ := E.c j (Q t) * ex (k • φ t)

def slack (Q : ℚ → Orbit) (s : ℚ) (j : ℕ) : ℝ := 1 - (E.u j (Q (T j)) - E.u j (Q s)) / (T j - s)

theorem zero (j) : 0 ∈ E.M j := by simpa using E.mem j 0

theorem linear (h : Split D Q (.span {k}) ρ φ) (j) (p : ρ < a) (l : a < b ∧ a ≤ s ∧ s < T j ∧ b ≤ T j) :
    ‖(E.amp Q φ j (T j) - E.amp Q φ j s) / (T j - s : ℝ) - (E.amp Q φ j b - E.amp Q φ j a) / (b - a : ℝ)‖ ≤ E.slack Q s j := by
  obtain ⟨ψ, e⟩ := exists_ex one_ne_zero ((E.amp Q φ j (T j) - E.amp Q φ j s) / (T j - s : ℝ) - (E.amp Q φ j b - E.amp Q φ j a) / (b - a : ℝ))
  have v (t θ) : scaledMode k (E.c j) (ex (ψ - k • θ)) (Q t) (θ + φ t) = (E.amp Q φ j t * ex ψ).re := by
    rw [scaledMode, mode_apply, mul_comm (ex _), amp, mul_assoc, mul_assoc, ← ex_add, ← ex_add]; congr 3; module
  have := h (E.M j) ⟨![a, s], ![b, T j], by simp [l], by simp [l]⟩ ![fun θ => scaledMode k (E.c j) (ex (ψ - k • θ)), fun _ x => .const _ (-E.u j x)] (E.zero j)
    (by simpa [p] using p.trans_le (Rat.cast_le.2 l.2.1)) (by simp +contextual [Per, E.whole, E.mem]; constructor <;> fun_prop)
  replace e := congr(($e).re)
  simp only [one_smul, sub_mul, div_mul_eq_mul_div, Complex.sub_re, Complex.div_ofReal_re, Complex.ofReal_re] at e
  simp [Chain.zeros, v, -Complex.mul_re] at this
  rw [← e, slack]; linear_combination this

theorem tendsto_ratio (E : Units D k T) (s : ℚ) : Tendsto (fun j => (T j / (T j - s) : ℝ)) atTop (𝓝 1) := by
  refine (by simpa using ((E.deep.const_div_atTop s).const_sub 1).inv₀ : Tendsto (fun j => (1 - s / T j : ℝ)⁻¹) _ _).congr' ?_
  filter_upwards [E.deep.eventually_ne_atTop 0] with j n; rw [one_sub_div n, inv_div]

include o

theorem top : Tendsto (fun j => E.u j (Q (T j)) / T j) atTop (𝓝 1) ∧ ∀ᶠ j in atTop, T j ≤ 3 * ‖E.c j (Q (T j))‖ := E.large 0 (by simp [o])

theorem slack_arbitrarily_small (s) : Tendsto (E.slack Q s) atTop (𝓝 0) := by
  have := (((E.top o).1.sub (E.small (o s))).mul (E.tendsto_ratio s)).const_sub 1
  simp only [sub_zero, mul_one, sub_self] at this
  exact this.congr' ((E.deep.eventually_ne_atTop 0).mono fun j n => by simp only [slack]; field_simp)

theorem exists_slope (h : Split D Q (.span {k}) ρ φ) : ∃ σ : ℕ → ℂ, (∀ j, ‖σ j‖ = ‖T j / E.c j (Q (T j))‖) ∧ (∀ᶠ j in atTop, ‖σ j‖ ≤ 3) ∧
    ∀ a b : ℚ, ρ < a → a < b → Tendsto (fun j => σ j * (E.amp Q φ j b - E.amp Q φ j a)) atTop (𝓝 (b - a)) := by
  let σ (j) : ℂ := T j / E.amp Q φ j (T j)
  have n : ∀ᶠ j in atTop, E.amp Q φ j (T j) ≠ 0 ∧ ‖σ j‖ ≤ 3 := by
    filter_upwards [(E.top o).2, E.deep.eventually_gt_atTop 0] with j l p
    have : 0 < ‖E.c j (Q (T j))‖ := by linarith
    exact ⟨norm_pos_iff.1 (by simpa [amp] using this), by simpa [σ, amp, abs_of_pos p, div_le_iff₀ this]⟩
  refine ⟨σ, by simp [σ, amp], n.mono fun _ => And.right, fun a b p l => ?_⟩
  have z {f : ℕ → ℂ} (h : Tendsto f atTop (𝓝 0)) := isBoundedUnder_le_mul_tendsto_zero (f := σ) ⟨3, n.mono fun _ => And.right⟩ h
  have d : ∀ᶠ j in atTop, b < T j := by simpa using E.deep.eventually_gt_atTop b
  have i := z (squeeze_zero_norm' (d.mono fun j d => E.linear (b := b) h j p (by grind)) (E.slack_arbitrarily_small o a))
  have s := z (f := fun j => E.amp Q φ j a / T j) (squeeze_zero_norm' ((E.deep.eventually_gt_atTop 0).mono fun j p => by
    simp [amp, abs_of_pos p]; grw [E.le]) (E.small (o a)))
  convert ((((s.const_sub 1).mul (E.tendsto_ratio a).ofReal).sub i).mul_const (b - a : ℂ)).congr' _ using 2
  · simp
  filter_upwards [n, d, E.deep.eventually_ne_atTop 0] with j ⟨n, _⟩ d t
  have : (T j - a : ℂ) ≠ 0 := by norm_cast; grind
  have : (b - a : ℂ) ≠ 0 := by norm_cast; grind
  have : (T j : ℂ) ≠ 0 := by simpa using t
  simp only [σ]; push_cast; field

end Units

namespace Units
variable (E : Units D 1 T)
include o E

theorem nonempty : (((↑) : ℚ → ℝ) '' {s | Carries D 1 s}).Nonempty :=
  have ⟨j, l, p⟩ := ((E.top o).2.and (E.deep.eventually_gt_atTop 0)).exists
  ⟨_, T j, ⟨1, E.c j, _, ⟨_, E.mem j⟩, o _, norm_pos_iff.1 (by linarith)⟩, rfl⟩

theorem bddBelow : BddBelow (((↑) : ℚ → ℝ) '' {s | Carries D 1 s}) := by
  obtain ⟨j, l, p, e⟩ := ((E.top o).2.and <| (E.deep.eventually_gt_atTop 0).and <|
    (((E.small (o 0)).const_mul 9).add ((E.slack_arbitrarily_small o 0).const_mul 6)).eventually_lt_const (u := 1) (by simp)).exists
  refine ⟨-T j, Set.forall_mem_image.2 fun s h => not_lt.1 fun b => ?_⟩
  obtain ⟨φ, h⟩ := Carries.split o h one_ne_zero
  have q : 0 < T j := by simpa using p
  have i := E.linear (a := -T j) (b := 0) (s := 0) h j (by simpa) (by grind)
  obtain ⟨N, z, m⟩ := System.exists_neg (E.zero j) (E.whole j)
  have a := N.jensen (J := Unit) ⟨![-T j, 0], ![0, T j], by simpa, by simp [q.le]⟩ (f := fun _ => ![-fun x => .const _ (-E.u j x), 0]) z (by simp [z, m])
    (fun _ => o) Subsingleton.pairwise
  simp [Chain.zeros, avg_apply] at a
  simp [← sub_div, abs_of_pos p] at i
  have n (a b c : ℂ) : ‖a‖ ≤ ‖a - b - (b - c)‖ + ‖b‖ + ‖b‖ + ‖-c‖ := le_trans (by ring_nf; rfl) norm_add₄_le
  specialize n (E.amp Q φ j (T j)) (E.amp Q φ j 0) (E.amp Q φ j (-T j))
  have v (t) : ‖E.amp Q φ j t‖ = ‖E.c j (Q t)‖ := by simp [amp]
  simp only [slack, norm_neg, v, Rat.cast_zero, sub_zero] at i e n
  field_simp at i e a
  linarith [E.le j (Q 0), E.le j (Q (-T j))]

theorem critical_le (h : Carries D 1 s) : D.critical ≤ s := csInf_le (E.bddBelow o) ⟨s, h, rfl⟩

theorem level_le (z : k ≠ 0) (h : Carries D k s) : D.level k ≤ s := not_lt.1 fun l => by
  obtain ⟨φ, h⟩ := h.split o z
  obtain ⟨a, p, l⟩ := exists_rat_btwn l
  obtain ⟨b, q, l'⟩ := exists_rat_btwn l
  obtain ⟨σ, -, -, e⟩ := (E.dilate z).exists_slope o h
  have (t : ℚ) (l : t < D.level k) (j) : (E.dilate z).c j (Q t) = 0 := by_contra fun n => by
    have := E.critical_le o ⟨_, _, _, ⟨_, E.mem j⟩, (o t).mul z, n⟩
    push_cast [Degrees.level] at this l; linarith
  specialize e a b p (by simpa using q)
  simp [amp, this, l, l', eq_comm (a := (0 : ℂ)), sub_eq_zero] at e; simp [e] at q

theorem norm_le (z : k ≠ 0) (h : IsSingleModeAmplitude D n k c) (p : x.Over V 0 t) : ‖c x‖ ≤ n * |t - D.level k| := by
  refine (of_rat (p := fun r => ‖c x‖ ≤ n * |t - r|) (isClosed_le continuous_const (by fun_prop)) (sub_one_lt _) fun s _ l => ?_).2
  have : c (Q s) = 0 := by_contra fun n => l.not_ge (E.level_le o z ⟨_, _, _, h, o s, n⟩)
  simpa [this] using h.lipschitz z (o s) p

theorem per {M : System D n} {f} (z : 0 ∈ M) (h : f ∈ M) (l : t ≤ D.critical) : Per V.ideal (f (Q t)) := per_of_coef V.p.ideal.ne_bot fun k d => by
  have n : k ≠ 0 := by rintro rfl; simp at d
  rw [← D.level_of_notMem d] at l
  by_contra c
  simpa [c, l.antisymm (E.level_le o n ⟨_, _, _, M.isSingleModeAmplitude_coef z h k, o t, c⟩)] using E.norm_le o n (M.isSingleModeAmplitude_coef z h k) (o t)

theorem exists_split (ord : V.HasOrd I v) : ∃ φ, Split D Q I (D.critical - v) φ := by
  have (ρ) (l : D.critical - v < ρ) : ∃ φ, Split D Q I ρ φ := by
    obtain ⟨_, ⟨s, h, rfl⟩, l⟩ := exists_lt_of_csInf_lt (E.nonempty o) (sub_lt_iff_lt_add.1 l)
    exact (split_of_carries (D := D) (s := s - v) o ord fun k _ z e => by simpa [e] using Carries.dilate o h one_ne_zero z).imp
      fun φ h => Split.mono h le_rfl (by push_cast; linarith)
  choose! φ h using this
  obtain ⟨𝒰, l⟩ := Ultrafilter.exists_le (𝓝[>] (D.critical - v))
  obtain ⟨ψ, lim⟩ : ∃ ψ, Tendsto φ 𝒰 (𝓝 ψ) := ⟨_, (𝒰.map φ).le_nhds_lim⟩
  refine ⟨ψ, fun M C u z a p => ?_⟩
  have cont (i) := (p i).1
  refine le_of_tendsto ((Continuous.tendsto (f := fun φ : ℚ → 𝕋 => C.zeros fun i t => ∫ θ, u i θ (Q t) (θ + φ t)) (by fun_prop) _).comp lim) (.filter_mono l ?_)
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun i => Ioo_mem_nhdsGT (a i)] with ρ l b using h ρ l M C u z (fun i => (b i).2) p

end Units

variable (E : Units D 1 T) (U : Units D k T)
include o E

theorem Units.exists_linear (h : Split D Q (.span {k}) (D.level k) φ) : ∃ σ : ℕ → ℂ, (∀ j, ‖σ j‖ = ‖T j / U.c j (Q (T j))‖) ∧ (∀ᶠ j in atTop, ‖σ j‖ ≤ 3) ∧
    ∀ t : ℚ, D.level k < t → Tendsto (fun j => σ j * U.amp Q φ j t) atTop (𝓝 (t - D.level k : ℝ)) := by
  obtain ⟨σ, e, b, h⟩ := U.exists_slope o h
  refine ⟨σ, e, b, fun t l => Metric.tendsto_nhds.2 fun ε p => ?_⟩
  obtain ⟨a, q, r⟩ := exists_rat_btwn (lt_min l (show D.level k < D.level k + ε / 5 by linarith))
  rw [lt_min_iff, Rat.cast_lt] at r
  filter_upwards [b, Metric.tendsto_nhds.1 (h a t q r.1) (ε / 5) (by linarith)] with j b d
  calc _ = ‖σ j * (U.amp Q φ j t - U.amp Q φ j a) - (t - a) + σ j * U.amp Q φ j a - (a - D.level k : ℝ)‖ := by rw [dist_eq_norm]; push_cast; ring_nf
    _ ≤ ε / 5 + 3 * (1 * |a - D.level k| * 1) + |a - D.level k| := by
      grw [norm_sub_le, norm_add_le, ← dist_eq_norm, d, norm_mul, b, amp, norm_mul, E.norm_le o U.ne ⟨_, U.mem j⟩ (o a), norm_ex, Complex.norm_real]; rfl
    _ < ε := by rw [abs_of_pos (sub_pos.2 q)]; linarith

theorem Split.phase (z : k ≠ 0) (h : Split D Q (.span {k}) (D.level k) φ) (h' : Split D Q (.span {k}) ρ φ') (l : D.level k ≤ ρ) (p : ρ < a) (q : a < b) :
    ex (k • (φ' a - φ a)) = ex (k • (φ' b - φ b)) := by
  let U := E.dilate z
  obtain ⟨σ, e, -, h⟩ := E.exists_linear o U h
  obtain ⟨σ', e', -, h'⟩ := U.exists_slope o h'
  let v (t : ℚ) : ℂ := (t - D.level k) • ex (k • (φ' t - φ t))
  have pos (t : ℚ) (r : a ≤ t) : ρ < t := p.trans_le (by simpa)
  have lim (t : ℚ) (r : a ≤ t) : Tendsto (fun j => σ j * U.amp Q φ' j t) atTop (𝓝 (v t)) := by
    simpa [v, Units.amp, mul_assoc, ← ex_add, smul_sub] using (h t (l.trans_lt (pos t r))).mul_const (ex (k • (φ' t - φ t)))
  have n (t : ℚ) (r : a ≤ t) : ‖v t‖ = t - D.level k := by simp only [v]; rw [norm_smul_of_nonneg (by linarith [pos t r]), norm_ex, mul_one]
  have r : a < (a + b) / 2 := by linarith
  have := tendsto_nhds_unique (((lim a le_rfl).add (lim b q.le)).sub ((lim _ r.le).const_mul 2)).norm
    (((h' _ b (pos _ r.le) (by linarith)).sub (h' _ _ p r)).norm.congr fun j => by rw [← mul_sub, norm_mul, e', ← e, ← norm_mul]; ring_nf)
  replace this : v a + v b = 2 * v ((a + b) / 2) := by rw [← sub_eq_zero, ← norm_eq_zero, this]; simp; ring
  have s : SameRay ℝ (v a) (v b) := sameRay_iff_norm_add.2 (by simp [this, n, r.le, q.le]; ring)
  have z (t : ℚ) (r : a ≤ t) := (sub_pos.2 (l.trans_lt (pos t r))).ne'
  have := s.inv_norm_smul_eq (norm_ne_zero_iff.1 (n a le_rfl ▸ z a le_rfl)) (norm_ne_zero_iff.1 (n b q.le ▸ z b q.le))
  rw [n a le_rfl, n b q.le, inv_smul_smul₀ (z a le_rfl), inv_smul_smul₀ (z b q.le)] at this
  exact this

theorem Split.unique (ord : V.HasOrd I v) (h : Split D Q I (D.critical - v) φ) (h' : Split D Q I ρ φ') (l : D.critical - v ≤ ρ) :
    ∃ c, ∀ t : ℚ, ρ < t → ∀ k ∈ I, k • φ' t = k • (φ t + c) := by
  obtain ⟨_, β, unit, inj, -⟩ := ord.names
  have (a b : ℚ) (p : ρ < a) (q : a < b) := inj _ _ fun j => have s := I.span_singleton_le_iff_mem.2 (unit j).1
    have e : D.level (β j) = D.critical - v := by rw [Degrees.level, (unit j).2.2]
    Split.phase o E (unit j).2.1 (Split.mono h s e.ge) (Split.mono h' s le_rfl) (e.trans_le l) p q
  obtain ⟨a, p⟩ := exists_rat_gt ρ
  refine ⟨φ' a - φ a, fun t q k m => ?_⟩
  rw [smul_add, show k • (φ' a - φ a) = k • (φ' t - φ t) by
    obtain l | rfl | l := lt_trichotomy a t; exacts [this _ _ p l k m, rfl, (this _ _ q l k m).symm]]; module

theorem Units.green (h : Split D Q (.span {k}) ρ φ) (l : D.level k ≤ ρ) : ∃ σ : ℕ → ℂ, (∀ᶠ j in atTop, ‖σ j‖ ≤ 3) ∧
    ∀ t : ℚ, ρ < t → Tendsto (fun j => σ j * U.amp Q φ j t) atTop (𝓝 (t - D.level k : ℝ)) := by
  obtain ⟨φ', h'⟩ := E.exists_split o (V.hasOrd_span U.ne)
  obtain ⟨c, e⟩ := Split.unique o E (V.hasOrd_span U.ne) h' h l
  obtain ⟨σ, -, b, h⟩ := E.exists_linear o U h'
  refine ⟨fun j => σ j / ex (k • c), by simpa using b, fun t p => (h t (l.trans_lt p)).congr fun j => ?_⟩
  have : ex (k • c) ≠ 0 := norm_ne_zero_iff.1 (by simp)
  simp only [amp, e t p k (Ideal.mem_span_singleton_self k), smul_add, ex_add]; field

theorem Units.exists_origins : ∃ φ, Split D Q ⊤ D.critical φ ∧ Split D Q V.ideal (D.critical - 1) φ := by
  obtain ⟨φ, h⟩ := E.exists_split o (V.hasOrd_pow 0)
  obtain ⟨φ', h'⟩ := E.exists_split o (V.hasOrd_pow 1)
  obtain ⟨c, e⟩ := Split.unique o E (V.hasOrd_pow 1) h' (Split.mono h (by simp) le_rfl) (by simp)
  simp only [pow_zero, pow_one, Ideal.one_eq_top, Nat.cast_zero, Nat.cast_one, sub_zero] at h h' e
  exact ⟨fun t => if D.critical < t then φ t else φ' t + c, Split.congr h 0 (by simp +contextual), Split.congr h' c (by grind)⟩

end RankTwoForms.Leaf.Green
