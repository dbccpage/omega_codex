import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.Defs
import Gln.Reciprocity.FontaineMazur.WittVectors.Ground

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

variable {a a' l l' : ℝ} {f f' : Ω → ℤ} {g : Ω' → ℤ} {n : ℕ}

theorem carries_value (n : ℕ) : Carries 2 (value n) := by
  refine ⟨{0, -((2 ^ n : ℕ) : ℤ)}, Finset.card_le_two, fun x y => ?_⟩
  simp only [value, Finset.mem_insert, Finset.mem_singleton]
  obtain h | h := lt_or_ge (x.val + y.val) (2 ^ n)
  · have := ZMod.val_add_of_lt h
    omega
  · have := ZMod.val_add_val_of_le h
    omega

theorem carries_spaced (n N R : ℕ) : Carries 4 (spaced n N R) := by
  obtain ⟨s, hs, h⟩ := carries_value n
  obtain ⟨t, ht, k⟩ := carries_value N
  refine ⟨Finset.image₂ (fun x y => x + R * y) s t, (Finset.card_image₂_le ..).trans (Nat.mul_le_mul hs ht), fun x y =>
    Finset.mem_image₂.2 ⟨_, h x.1 y.1, _, k x.2 y.2, ?_⟩⟩
  simp only [spaced, Prod.fst_add, Prod.snd_add]
  ring

theorem exists_digits {n N m : ℕ} (eq : n + N = m) : ∃ e : Ball n × Ball N ≃ Ball m, ∀ x, value m (e x) = spaced n N (2 ^ n) x := by
  subst eq
  refine ⟨.ofBijective (fun x => (x.1.val + 2 ^ n * x.2.val : ℕ)) ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun z => ⟨((z.val : ℕ), (z.val / 2 ^ n : ℕ)), ?_⟩, by simp [pow_add]⟩), fun x => ?_⟩
  · dsimp only
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (z.val_lt.trans_eq (pow_add ..))), Nat.mod_add_div,
      ZMod.natCast_zmod_val]
  · rw [Equiv.ofBijective_apply, value, ZMod.val_natCast_of_lt (by rw [pow_add]; nlinarith [x.1.val_lt, x.2.val_lt])]
    rfl

namespace WindowLaws

theorem dilate_interval (u a l : ℝ) : dilate u (interval a l) = interval (a + u) l := by
  simp only [interval, dilate_window, ← Real.exp_add, add_right_comm]

theorem interval_le (lower : a ≤ a') (upper : a' + l' ≤ a + l) : interval a' l' ≤ interval a l :=
  ModP.DigitProfile.window_mono (Real.exp_le_exp.2 lower) (Real.exp_le_exp.2 upper)

theorem interval_le_one (a l : ℝ) : (fun _ : Unit => interval a l) ≤ (1 : ℝ≥0) • 1 := by
  rw [one_smul]
  exact fun _ => ModP.DigitProfile.window_le_one _ _ _

theorem isSupportedIn_interval {q : ℝ} (pos : 0 < q) (le : l ≤ log q) (a : ℝ) : (interval a l).IsSupportedIn 1 (exp a) (q * exp a) :=
  (ModP.DigitProfile.isSupportedIn_window ..).mono le_rfl le_rfl (by grw [le, Real.exp_add, Real.exp_log pos, mul_comm])

theorem logInner_interval (nonneg : 0 ≤ l) (a : ℝ) : ModP.logInner (interval a l) (interval a l) = l := by
  rw [interval, logInner_window_self (Real.exp_pos a) (by simpa), ← Real.exp_sub]
  simp

theorem full_move {E E' : Discrete.SampleSpace → Ω} (h : AlwaysFull X (fun _ : Unit => interval a l) fun o _ => f (E o))
    (hE : Discrete.Uniform E) (hE' : Discrete.Uniform E') (a' : ℝ) : AlwaysFull X (fun _ : Unit => interval a' l) fun o _ => f (E' o) := by
  have := (AlwaysFull.of_uniform (f := fun x _ => f x) h hE hE').dilate (a' - a)
  rwa [dilate_interval, add_sub_cancel] at this

theorem legs_of_not (h : ¬AlwaysFull X (fun _ : Unit => interval a l) fun o _ => f ((Placement.std Ω 0).get o)) : legs W a l f = 0 :=
  dif_neg h

theorem filt_legs (h : AlwaysFull X (fun _ : Unit => interval a l) fun o _ => f ((Placement.std Ω 0).get o)) :
    Point.filt (legs W a l f) = W.window (fun _ : Unit => interval a l) fun o _ => f ((Placement.std Ω 0).get o) :=
  W.windowPoint_filt (f := fun x _ => f x) h (Placement.uniform _)

theorem isLocal (Q : Placement Ω) (f : Ω → ℤ) : Discrete.IsLocal fun o (_ : Unit) => (f (Q.get o) : NumberField.RingOfIntegers ℚ) :=
  Q.uniform.isLocal.comp fun x (_ : Unit) => (f x : NumberField.RingOfIntegers ℚ)

theorem full_const_mul {r : ℤ} (ne : r ≠ 0) (Q : Placement Ω) :
    (AlwaysFull X (fun _ : Unit => interval a l) fun o _ => (r * f (Q.get o) : ℤ)) ↔
      AlwaysFull X (fun _ : Unit => interval a l) fun o _ => f (Q.get o) := by
  have ne' : (r : NumberField.RingOfIntegers ℚ) ≠ 0 := mod_cast ne
  simp only [Int.cast_mul]
  exact ⟨fun h => h.of_path_eq (isLocal Q f) (funext fun _ => (FiltrationCone.digitPoint_smul_right (isLocal Q f) ne').symm),
    fun h => h.smul_right ne'⟩

abbrev entry (f : Ω → ℤ) (x : Ω) (_ : Unit) : NumberField.RingOfIntegers ℚ := f x

theorem independent {α β : Type} (Q : Placement (Ω × Ω')) (u : Ω → α) (v : Ω' → β) :
    Discrete.Independent (fun o => u (Q.fst.get o)) fun o => v (Q.snd.get o) :=
  (Discrete.Uniform.independent (E := Q.fst.get) (E' := Q.snd.get) Q.uniform).comp u v

theorem whole_read (Q : Placement Ω) : Point.read (G.points.whole Ω) Q = ModP.info _ Q.get :=
  (Point.block_read Q 1).trans (info_get Q).symm

theorem coneAdd_read (x y : G.points.Point Ω) (Q : Placement Ω) : Point.read (x ∔ y) Q = Point.read x Q ∔ Point.read y Q :=
  (Point.isConeEmbedding_read Q).map_coneAdd x y

end WindowLaws

theorem wide_value (nonneg : 0 ≤ l) (le : l ≤ n * log 2) : Wide X l (value n) := by
  refine ⟨nonneg, ?_⟩
  simp only [value, Int.cast_natCast]
  exact alwaysFull_val Nat.prime_two (Real.exp_pos 0) (fun _ => WindowLaws.isSupportedIn_interval (by positivity) (by simpa) 0)
    ((Placement.std (Ball n) 0).map (Equiv.funUnique Unit _).symm).uniform

theorem relabel_legs (e : Ω ≃ Ω') (eq : ∀ x, g (e x) = f x) : G.points.relabel e (legs W a l f) = legs W a l g := by
  obtain rfl : g = f ∘ e.symm := funext fun x => by simp [← eq]
  by_cases h : AlwaysFull X (fun _ : Unit => interval a l) fun o _ => f ((Placement.std Ω 0).get o)
  · exact W.relabel_windowPoint (f := fun x _ => f x) h (Placement.uniform _) e
  rw [WindowLaws.legs_of_not W h, G.points.relabel_zero, WindowLaws.legs_of_not W (f := f ∘ e.symm) fun k =>
    h (WindowLaws.full_move (f := f) k ((Placement.std Ω' 0).map e.symm).uniform (Placement.uniform _) a)]

theorem legs_const_mul {r : ℤ} (ne : r ≠ 0) : legs W a l (fun x => r * f x) = legs W a l f := by
  by_cases h : AlwaysFull X (fun _ : Unit => interval a l) fun o _ => f ((Placement.std Ω 0).get o)
  · refine Point.ext ?_
    rw [WindowLaws.filt_legs W h, WindowLaws.filt_legs W (f := fun x => r * f x) ((WindowLaws.full_const_mul ne _).2 h)]
    simp only [Int.cast_mul]
    exact W.window_smul_right (WindowLaws.isLocal _ f) (Int.cast_ne_zero.2 ne)
  rw [WindowLaws.legs_of_not W h, WindowLaws.legs_of_not W (f := fun x => r * f x) (mt (WindowLaws.full_const_mul ne _).1 h)]

theorem inner_info_legs_nonneg {α : Type} (Z : Ω → α) : 0 ≤ ⟪G.points.info Z, legs W a l f⟫ := by
  by_cases hZ : IsUniform Z; swap
  · simp [G.points.info_of_not_isUniform hZ]
  by_cases h : AlwaysFull X (fun _ : Unit => interval a l) fun o _ => f ((Placement.std Ω 0).get o); swap
  · simp [WindowLaws.legs_of_not W h]
  have loc := (Placement.std Ω 0).uniform.isLocal.comp Z
  rw [Witt.points_info hZ, ← Point.inner_filt, WindowLaws.filt_legs W h]
  exact W.inner_window_nonneg h ((ModP.dependsOnVar_info loc).isFinitelySupported loc)

namespace Wide
variable (h : Wide X l f)
include h

theorem alwaysFull (a : ℝ) {E : Discrete.SampleSpace → Ω} (hE : Discrete.Uniform E) :
    AlwaysFull X (fun _ : Unit => interval a l) fun o _ => f (E o) := WindowLaws.full_move h.full (Placement.uniform _) hE a

theorem mono (nonneg : 0 ≤ l') (le : l' ≤ l) : Wide X l' f := ⟨nonneg, h.full.of_le fun _ => WindowLaws.interval_le le_rfl (by linarith)⟩

theorem congr (e : Ω ≃ Ω') (eq : ∀ x, g (e x) = f x) : Wide X l g := by
  obtain rfl : g = f ∘ e.symm := funext fun x => by simp [← eq]
  exact ⟨h.nonneg, h.alwaysFull 0 ((Placement.std Ω' 0).map e.symm).uniform⟩

theorem const_mul {r : ℤ} (ne : r ≠ 0) : Wide X l fun x => r * f x := ⟨h.nonneg, (WindowLaws.full_const_mul ne _).2 h.full⟩

theorem add_right (g : Ω' → ℤ) : Wide X l fun x : Ω × Ω' => f x.1 + g x.2 := by
  refine ⟨h.nonneg, ?_⟩
  simp only [Int.cast_add]
  exact (h.alwaysFull 0 (Placement.std (Ω × Ω') 0).fst.uniform).add_of_independent
    (WindowLaws.independent _ (WindowLaws.entry f) (WindowLaws.entry g))

theorem add_left (g : Ω' → ℤ) : Wide X l fun x : Ω' × Ω => g x.1 + f x.2 := (h.add_right g).congr (.prodComm ..) fun _ => add_comm ..

theorem read_legs (a : ℝ) (Q : Placement Ω) : (legs W a l f).read Q = W.window (fun _ : Unit => interval a l) fun o _ => f (Q.get o) :=
  W.windowPoint_read (f := fun x _ => f x) (h.alwaysFull a Q.uniform) Q.uniform Q

theorem norm_sq (a : ℝ) : ‖legs W a l f‖ ^ 2 = l := by
  have full := h.alwaysFull a (Placement.std Ω 0).uniform
  rw [← Point.norm_filt, WindowLaws.filt_legs W full, W.norm_window_sq full]
  simp [FiltrationCone.profileInner, WindowLaws.logInner_interval h.nonneg]

theorem mass_eq (a : ℝ) : G.points.mass (legs W a l f) = l := by
  have Q := Placement.std Ω 0
  rw [Points.mass, ← Point.inner_read _ _ Q, h.read_legs, WindowLaws.whole_read,
    W.inner_window_info (h.alwaysFull a Q.uniform) Q.uniform fun _ _ e => by simp only [e]]
  simp [FiltrationCone.profileMass, interval, ModP.DigitProfile.logMass_window (Real.exp_pos a), h.nonneg, ← Real.exp_sub]

theorem sum_zero (a : ℝ) : G.points.sum (legs W a l f) (0 : G.points.Point Ω') = legs W a l fun x => f x.1 :=
  W.sum_windowPoint_zero (f := fun x _ => f x) (h.alwaysFull a (Placement.std Ω 0).uniform) (Placement.uniform _)

theorem dist_sq_le (h' : Wide X l' f) (a a' : ℝ) : dist (legs W a l f) (legs W a' l' f) ^ 2 ≤ |a - a'| + |a + l - (a' + l')| := by
  have full := h.alwaysFull a (Placement.std Ω 0).uniform
  have full' := h'.alwaysFull a' (Placement.std Ω 0).uniform
  have compact := (full.oneDigit ()).isCompactlySupported
  have overlap : min (a + l) (a' + l') - max a a' ≤ ModP.logInner (interval a l) (interval a' l') := by
    obtain le | le := le_total (min (a + l) (a' + l') - max a a') 0
    · exact le.trans (le_trans (by simp [ModP.logInner]) (compact.logInner_le_logInner (a' := 0) (b' := 0) (by simp)))
    exact (WindowLaws.logInner_interval le (max a a')).ge.trans (compact.logInner_le_logInner fun j μ =>
      mul_le_mul' (WindowLaws.interval_le (le_max_left ..) (by simp) j μ) (WindowLaws.interval_le (le_max_right ..) (by simp) j μ))
  rw [← Point.dist_filt, WindowLaws.filt_legs W full, WindowLaws.filt_legs W full']
  refine (W.dist_window_sq_le full full').trans ?_
  simp only [FiltrationCone.profileInner, Finset.univ_unique, Finset.sum_singleton, WindowLaws.logInner_interval h.nonneg, WindowLaws.logInner_interval h'.nonneg]
  linarith [max_sub_min_eq_abs' a a', max_sub_min_eq_abs' (a + l) (a' + l'), min_add_max a a', min_add_max (a + l) (a' + l')]

theorem dist_le (h' : Wide X l f') (a : ℝ) {s : Finset ℤ} (mem : ∀ x, f x - f' x ∈ s) :
    dist (legs W a l f) (legs W a l f') ≤ 4 * √(log s.card) := by
  have := Fintype.ofFinite Ω
  have u := (Placement.std Ω 0).uniform
  rw [← Point.dist_filt, WindowLaws.filt_legs W (h.alwaysFull a u), WindowLaws.filt_legs W (h'.alwaysFull a u)]
  refine (W.dist_window_le (h.alwaysFull a u) (h'.alwaysFull a u) (WindowLaws.interval_le_one a l)).trans ?_
  rw [NNReal.coe_one, mul_one, ← s.card_map ⟨fun z (_ : Unit) => (z : NumberField.RingOfIntegers ℚ),
    fun _ _ e => Int.cast_injective (congrFun e ())⟩]
  gcongr
  exact (u.entropy_comp fun x (_ : Unit) => (f x - f' x : NumberField.RingOfIntegers ℚ)).trans_le
    (Finset.entropy_le_log_card Finset.univ_nonempty fun x _ => Finset.mem_map.2 ⟨_, mem x, funext fun _ => Int.cast_sub ..⟩)

theorem drop (a : ℝ) (g : Ω' → ℤ) : (legs W a l fun x : Ω × Ω' => f x.1 + g x.2) ∔ G.points.sum 0 (G.points.whole Ω') =
    G.points.sum (legs W a l f) (G.points.whole Ω') := Point.ext_read fun Q => by
  have := W.window_add_coneAdd_info (U' := fun o _ => g (Q.snd.get o)) (Z := Q.snd.get) (h.alwaysFull a Q.fst.uniform)
    (WindowLaws.independent Q (WindowLaws.entry f) id) (fun _ _ e => by simp only [e]) (WindowLaws.interval_le_one a l)
  rw [one_smul, ← WindowLaws.whole_read] at this
  rw [WindowLaws.coneAdd_read]
  simp only [Point.sum_read, Point.zero_read, zero_coneAdd, h.read_legs, (h.add_right g).read_legs, Int.cast_add]
  exact this

theorem shear (h' : Wide X l' g) (lower : a' ≤ a) (upper : a + l ≤ a' + l') :
    (legs W a l fun x : Ω × Ω' => f x.1 + g x.2) ∔ G.points.sum 0 (legs W a' l' g) = G.points.sum (legs W a l f) (legs W a' l' g) :=
  Point.ext_read fun Q => by
    rw [WindowLaws.coneAdd_read]
    simp only [Point.sum_read, Point.zero_read, zero_coneAdd, h.read_legs, h'.read_legs, (h.add_right g).read_legs, Int.cast_add]
    exact W.window_add_coneAdd_window (h.alwaysFull a Q.fst.uniform) (h'.alwaysFull a' Q.snd.uniform)
      (WindowLaws.independent Q (WindowLaws.entry f) (WindowLaws.entry g)) fun _ => WindowLaws.interval_le lower upper

end Wide

theorem legs_value (a : ℝ) (n : ℕ) : legs W a (n * log 2) (value n) = G.points.whole _ := Point.ext_read fun Q => by
  have := W.window_val Nat.prime_two (Real.exp_pos a) (Q.map (Equiv.funUnique Unit _).symm).uniform
  rw [info_get, Placement.block_map, ← Point.block_read] at this
  rw [(wide_value (by positivity) le_rfl).read_legs, interval, Real.exp_add, Real.exp_nat_mul, Real.exp_log two_pos, mul_comm]
  simp only [value, Int.cast_natCast]
  exact this

theorem legs_add (h : Wide X (l + l') f) (nonneg : 0 ≤ l) (nonneg' : 0 ≤ l') (a : ℝ) :
    legs W a (l + l') f = legs W a l f ∔ legs W (a + l) l' f := Point.ext_read fun Q => by
  have full := h.alwaysFull a Q.uniform
  have eq : (fun _ : Unit => interval a (l + l')) = (fun _ => interval a l) + fun _ => interval (a + l) l' := funext fun _ => by
    rw [interval, ← add_assoc]
    exact (window_add_adjacent (by simpa) (by simpa)).symm
  rw [WindowLaws.coneAdd_read, h.read_legs, (h.mono nonneg (by linarith)).read_legs, (h.mono nonneg' (by linarith)).read_legs]
  rw [eq] at full ⊢
  exact W.window_add full

variable (P) in
include P in
theorem WindowLaws.exists_point (x : G.points.Point Ω) {y : RealFiltration G.Sub} {H ε A : ℝ} (hy : HtLE y H) (near : dist (Point.filt x) y ≤ ε)
    (pos : 0 < A) : ∃ u : G.points.Point Ω, dist x u ≤ 2 * ε + √(2 * H / A) ∧ HtLE u.filt (H + A * ε ^ 2 / 2) := by
  obtain ⟨d, d0, rfl⟩ : ∃ d : Λ, 0 ≤ d ∧ size d = A := ⟨(A / log 2) • P 2, smul_nonneg (by positivity) (P.nonneg 2), by
    rw [size_smul, P.size_eq Nat.prime_two]; exact div_mul_cancel₀ _ (by positivity)⟩
  have hd : 0 < d := d0.lt_of_ne (by rintro rfl; simp at pos)
  rw [dist_comm] at near
  refine ⟨Point.mk (approximant d x.filt) ((isSubcone_isPoint _).2 _ _
    (isPoint_barycentre ⟨fun _ _ => d0, fun _ _ _ _ ne => (ne rfl).elim⟩ fun _ => x.isPoint)), ?_,
    (htLE_approximant_of_near hd _ hy).mono (by gcongr)⟩
  rw [dist_comm]
  exact (dist_approximant_le_of_near hd x.filt hy).trans (by gcongr)

theorem exists_rate : ∃ c > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {l} {f : Ω → ℤ}, Wide X l f →
    (∀ x, |(f x : ℝ)| ≤ exp s) → ∀ a, ∃ y : G.points.Point Ω, dist (legs W a l f) y ≤ (1 + l) * s ^ (-c) ∧
      HtLE y.filt (s * (exp (a + l) - exp a + exp (a + l) * s ^ (-c))) := by
  obtain ⟨c, c0, rate⟩ := exists_height_rate X
  refine ⟨c / 4, by positivity, ?_⟩
  filter_upwards [rate, eventually_gt_atTop 0,
    (tendsto_rpow_neg_atTop (show 0 < c / 4 by positivity)).eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)]
    with s rate s0 small Ω _ _ l f h le a
  have l0 := h.nonneg
  have full := h.alwaysFull a (Placement.std Ω 0).uniform
  obtain ⟨y, near, hy⟩ := rate W (exp a) (exp (a + l)) _ (Real.exp_pos a) (by simpa) full fun o _ => by
    simpa [NumberField.house_intCast] using le _
  have r0 : 0 < s ^ (-(c / 4)) := by positivity
  rw [show s ^ (-c) = (s ^ (-(c / 4))) ^ 4 by rw [← Real.rpow_mul_natCast s0.le]; congr 1; push_cast; ring] at near hy
  rw [← Real.exp_sub, Real.log_exp, add_sub_cancel_left, ← interval, ← WindowLaws.filt_legs W full] at near
  generalize s ^ (-(c / 4)) = r at *
  have r2 : r ^ 2 ≤ r / 4 := by nlinarith
  have r4 : r ^ 4 ≤ r / 4 := (pow_le_pow_of_le_one r0.le (by linarith) (by norm_num)).trans r2
  obtain ⟨u, close, hu⟩ := WindowLaws.exists_point P _ hy near (A := 2 * s * exp (a + l) / ((1 + l) * r ^ 2) ^ 2) (by positivity)
  refine ⟨u, close.trans ?_, hu.mono ?_⟩
  · calc _ ≤ 2 * ((1 + l) * r ^ 4) + 2 * ((1 + l) * r ^ 2) := by
          refine add_le_add_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) _
          grw [show exp (a + l) - exp a + exp (a + l) * r ^ 4 ≤ 4 * exp (a + l) by nlinarith [Real.exp_pos a, Real.exp_pos (a + l)]]
          exact le_of_eq (by field_simp; ring)
      _ ≤ _ := by linear_combination 2 * (1 + l) * (r2 + r4)
  · calc _ = s * (exp (a + l) - exp a + exp (a + l) * (2 * r ^ 4)) := by field_simp; ring
      _ ≤ _ := by gcongr; linarith

theorem isLow_legs {I : Type} {S : Scale I} {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] {l s u : I → ℝ} {f : ∀ i, A i → ℤ}
    (a : I → ℝ) (h : ∀ i, Wide X (l i) (f i)) (bounded : S.Bounded l) (nonneg : ∀ i, 0 ≤ s i) (le : ∀ i x, |(f i x : ℝ)| ≤ exp (s i))
    (small : S.Small fun i => a i + l i + log (s i + 1) - u i) : Poles.IsLow S (fun i => legs W (a i) (l i) (f i)) u := by
  intro b hb
  obtain ⟨c, c0, rate⟩ := exists_rate W
  obtain ⟨M, M0, rate⟩ := (atTop_basis' 0).eventually_iff.1 (Real.tendsto_exp_atTop.eventually rate)
  have l0 (i) := (h i).nonneg
  obtain ⟨e, he, e0, above⟩ := (((small.add hb).add (S.small_const (M + log 2))).add
    (((S.small_one.bounded.add bounded).small_log fun i => by linarith [l0 i]).const_mul c⁻¹)).exists_nonneg
  suffices ∀ i, ∃ y : G.points.Point (A i), dist (legs W (a i) (l i) (f i)) y ≤ √(e i) + 1 ∧ HtLE y.filt (exp (u i - b i)) by
    choose y near low using this
    exact ⟨y, (he.short_sqrt.add (S.short_const 1)).mono (fun _ => dist_nonneg) near, low⟩
  intro i
  specialize l0 i
  specialize e0 i
  specialize nonneg i
  obtain short | long := le_total (l i) (e i)
  · refine ⟨0, le_add_of_le_of_nonneg (Real.le_sqrt_of_sq_le ?_) zero_le_one, htLE_zero.mono (Real.exp_pos _).le⟩
    simpa [EuclideanCone.dist_sq_eq, (h i).norm_sq] using short
  have h' := (h i).mono (sub_nonneg.2 long) (by linarith)
  have log₁ : 0 ≤ log (s i + 1) := Real.log_nonneg (by linarith)
  have log₂ : 0 ≤ c⁻¹ * log (1 + l i) := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  obtain ⟨t, ht⟩ : ∃ t, t = M + log (s i + 1) + c⁻¹ * log (1 + l i) := ⟨_, rfl⟩
  have digits : s i + 1 ≤ exp t := (Real.log_le_iff_le_exp (by positivity)).1 (by linarith)
  obtain ⟨y, near, low⟩ := rate (show M ≤ t by linarith) h' (fun x => (le i x).trans (Real.exp_le_exp.2 (by linarith))) (a i)
  have r0 : 0 ≤ exp t ^ (-c) := by positivity
  have one : (1 + l i) * exp t ^ (-c) ≤ 1 := by
    rw [← Real.exp_mul, ← Real.exp_log (show 0 < 1 + l i by positivity), ← Real.exp_add, Real.exp_le_one_iff]
    linarith [(inv_mul_le_iff₀ c0).1 (show c⁻¹ * log (1 + l i) ≤ t by linarith)]
  refine ⟨y, (dist_triangle ..).trans (add_le_add (Real.le_sqrt_of_sq_le (((h i).dist_sq_le W h' (a i) (a i)).trans
    (by simp [abs_of_nonneg e0]))) (near.trans (by nlinarith))), low.mono ?_⟩
  calc _ ≤ exp t * (exp (a i + (l i - e i)) - 0 + exp (a i + (l i - e i)) * 1) := by gcongr <;> [positivity; nlinarith]
    _ = exp (t + (a i + (l i - e i)) + log 2) := by rw [Real.exp_add _ (log 2), Real.exp_add t, Real.exp_log two_pos]; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith [above i])

end FontaineMazurTheory.Local.Infinity.Legs
