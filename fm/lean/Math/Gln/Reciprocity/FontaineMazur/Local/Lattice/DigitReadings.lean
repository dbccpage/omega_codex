import Gln.Reciprocity.FontaineMazur.Local.Lattice.Digits

noncomputable section

open Real FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale

namespace FontaineMazurTheory.Local.Lattice

section

variable {M : ℕ} [NeZero M] (z : ℂ) (w w' : RealDigits M)

theorem precision_pos (M : ℕ) [NeZero M] : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)

theorem realDigits_add_realLift : realDigits M (z + realLift w) = realDigits M z + w := by
  have := (precision_pos M).ne'
  simp only [realDigits, realLift, Complex.add_re, Complex.add_im, mul_add, mul_div_cancel₀ _ this, Int.floor_add_natCast]
  ext <;> simp

@[simp] theorem realDigits_zero : realDigits M 0 = 0 := by simp [realDigits]

@[simp] theorem realLift_zero : realLift (0 : RealDigits M) = 0 := by simp [realLift, Complex.ext_iff]

@[simp] theorem realDigits_realLift : realDigits M (realLift w) = w := by simpa using realDigits_add_realLift 0 w

theorem realDigits_sub : realDigits M (realLift w - realLift w') = w - w' := by
  rw [eq_sub_iff_add_eq, ← realDigits_add_realLift]; simp

theorem norm_realLift_le : ‖realLift w‖ ≤ 2 := by
  have le (a : ZMod M) : |(a.val : ℝ) / M| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (precision_pos M)]; exact_mod_cast a.val_lt.le
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (le w.1) (le w.2)).trans (by norm_num))

theorem abs_lift_sub_le (x : ℝ) : M * |((((⌊M * x⌋ : ℤ) : ZMod M).val : ℝ) / M - x + ⌊x⌋)| ≤ 1 := by
  have pos := precision_pos M
  have e : ((((⌊M * x⌋ : ℤ) : ZMod M).val : ℤ)) = ⌊M * x⌋ - M * ⌊x⌋ := by
    rw [ZMod.val_intCast, Int.emod_def, Int.natCast_mul_floor_div_cancel (NeZero.ne M)]
  have e' : ((((⌊M * x⌋ : ℤ) : ZMod M).val : ℝ)) = ⌊M * x⌋ - M * ⌊x⌋ := by exact_mod_cast e
  rw [e', show ((⌊M * x⌋ : ℝ) - M * ⌊x⌋) / M - x + ⌊x⌋ = (⌊M * x⌋ - M * x) / M by field_simp; ring, abs_div,
    abs_of_pos pos, mul_div_cancel₀ _ pos.ne', abs_le]
  constructor <;> linarith [Int.floor_le (M * x), Int.lt_floor_add_one (M * x)]

end

variable {I J ι : Type} {S : Scale I} {S' : Scale J} {Ω : I → Type} {M : I → ℕ} {c c' : I → ℝ}

theorem mild_exp (h : S.Small c) : Mild S fun i => exp (c i) := ⟨c, h, fun _ => le_rfl⟩

theorem Mild.mono : Mild S c → (∀ i, c' i ≤ c i) → Mild S c' | ⟨f, h, le⟩, k => ⟨f, h, fun i => (k i).trans (le i)⟩

theorem mild_const (a : ℝ) : Mild S fun _ => a := ⟨_, S.small_const a, fun _ => by linarith [add_one_le_exp a]⟩

theorem Mild.mul (h : Mild S c) (k : Mild S c') (pos : ∀ i, 0 ≤ c i := by intros; positivity) : Mild S fun i => c i * c' i := by
  obtain ⟨f, h, le⟩ := h
  obtain ⟨g, k, le'⟩ := k
  exact ⟨_, h.add k, fun i => by rw [exp_add]; nlinarith [le i, le' i, pos i, exp_pos (g i)]⟩

theorem Mild.add : Mild S c → Mild S c' → Mild S fun i => c i + c' i
  | ⟨f, h, le⟩, ⟨g, k, le'⟩ => ((mild_const 2).mul (mild_exp (h.max k))).mono fun i => by
    linarith [le i, le' i, exp_le_exp.2 (le_max_left (f i) (g i)), exp_le_exp.2 (le_max_right (f i) (g i))]

theorem mild_sum (s : Finset ι) {c : ι → I → ℝ} (h : ∀ j, Mild S (c j)) : Mild S fun i => ∑ j ∈ s, c j i := by
  induction s using Finset.cons_induction with
  | empty => simpa using mild_const 0
  | cons j s _ ih => simpa only [Finset.sum_cons] using (h j).add ih

theorem Mild.pull {p : J → I} (h : Mild S c) (hp : ∀ {f}, S.Small f → S'.Small fun j => f (p j)) : Mild S' fun j => c (p j) :=
  let ⟨_, h, le⟩ := h; ⟨_, hp h, fun _ => le _⟩

theorem Mild.smallRange_of_abs_le {n : ∀ i, Ω i → ℤ} (h : Mild S c) (le : ∀ i x, |(n i x : ℝ)| ≤ c i) : S.HasSmallRange n := by
  obtain ⟨f, hf, k⟩ := h
  obtain ⟨g, hg, k'⟩ := (mild_exp hf).add (mild_const 1)
  have : S.HasSmallRange fun i x => (n i x).natAbs := fewValues_of_lt (n := fun i => ⌊exp (f i)⌋₊ + 1)
    (hg.mono fun i => (log_le_iff_le_exp (by positivity)).2 (by push_cast; linarith [Nat.floor_le (exp_pos (f i)).le, k' i]))
    fun i x => Nat.lt_succ_of_le (Nat.le_floor (by simpa using (le i x).trans (k i)))
  refine (this.prod (hasSmallRange_of_finite fun i x => decide (0 ≤ n i x))).of_factors fun i x y e => ?_
  simp only [Prod.mk.injEq, decide_eq_decide] at e
  omega

theorem Mild.fewValues_floor_sub_floor {x y : ∀ i, Ω i → ℝ} (h : Mild S c) (le : ∀ i ω, |x i ω - y i ω| ≤ c i) :
    S.HasSmallRange fun i ω => ⌊x i ω⌋ - ⌊y i ω⌋ := (h.add (mild_const 1)).smallRange_of_abs_le fun i ω => by
  have := abs_le.1 (le i ω)
  rw [Int.cast_sub, abs_le]
  constructor <;> linarith [Int.floor_le (x i ω), Int.lt_floor_add_one (x i ω), Int.floor_le (y i ω), Int.lt_floor_add_one (y i ω)]

variable (S M) in
def Null (f : ∀ i, Ω i → ℂ) : Prop := ∃ (g : ∀ i, Ω i → ℂ) (c : I → ℝ), S.HasSmallRange g ∧ Mild S c ∧ ∀ i x, M i * ‖f i x - g i x‖ ≤ c i

section Null

variable {f g : ∀ i, Ω i → ℂ}

theorem null_of_fewValues (h : S.HasSmallRange f) : Null S M f := ⟨f, _, h, mild_const 0, by simp⟩

theorem Mild.null (h : Mild S c) (le : ∀ i x, M i * ‖f i x‖ ≤ c i) : Null S M f := ⟨_, c, hasSmallRange_const fun _ => 0, h, by simpa using le⟩

theorem Null.of_eq (h : Null S M f) (e : ∀ i x, f i x = g i x) : Null S M g := funext₂ e ▸ h

theorem Null.add : Null S M f → Null S M g → Null S M fun i x => f i x + g i x
  | ⟨_, _, a, b, le⟩, ⟨_, _, a', b', le'⟩ => ⟨_, _, a.add a', b.add b', fun i x => by
    grw [add_sub_add_comm, norm_add_le, mul_add, le, le']⟩

theorem Null.mul {a : I → ℂ} : Null S M f → (Mild S fun i => ‖a i‖) → Null S M fun i x => a i * f i x
  | ⟨_, _, few, b, le⟩, h => ⟨_, _, few.map fun i z => a i * z, h.mul b, fun i x => by
    grw [← mul_sub, norm_mul, mul_left_comm, le]⟩

theorem Null.sub (h : Null S M f) (k : Null S M g) : Null S M fun i x => f i x - g i x :=
  (h.add (k.mul (a := fun _ => -1) (mild_const _))).of_eq fun _ _ => by ring

theorem null_sum (s : Finset ι) {f : ι → ∀ i, Ω i → ℂ} (h : ∀ j, Null S M (f j)) : Null S M fun i x => ∑ j ∈ s, f j i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using null_of_fewValues (hasSmallRange_const fun _ => 0)
  | cons j s _ ih => simpa only [Finset.sum_cons] using (h j).add ih

theorem Null.smallRange_realDigits (h : Null S M f) : S.HasSmallRange fun i x => realDigits (M i) (f i x) := by
  obtain ⟨g, c, few, mild, le⟩ := h
  have re := mild.fewValues_floor_sub_floor (x := fun i x => M i * (f i x).re) (y := fun i x => M i * (g i x).re) fun i x => by
    grw [← mul_sub, abs_mul, Nat.abs_cast, ← Complex.sub_re, Complex.abs_re_le_norm, le]
  have im := mild.fewValues_floor_sub_floor (x := fun i x => M i * (f i x).im) (y := fun i x => M i * (g i x).im) fun i x => by
    grw [← mul_sub, abs_mul, Nat.abs_cast, ← Complex.sub_im, Complex.abs_im_le_norm, le]
  refine (few.prod (re.prod im)).of_factors fun i x y e => ?_
  simp only [Prod.mk.injEq] at e
  obtain ⟨e, a⟩ := e
  simp only [e, sub_left_inj] at a
  simp only [realDigits, a]

variable [∀ i, NeZero (M i)]

theorem Mild.null_realLift (h : Mild S c) (le : ∀ i x, ‖f i x‖ ≤ c i) :
    Null S M fun i x => realLift (realDigits (M i) (f i x)) - f i x := by
  have re := h.fewValues_floor_sub_floor (x := fun i x => (f i x).re) (y := fun _ _ => 0) fun i x => by grw [sub_zero, Complex.abs_re_le_norm, le]
  have im := h.fewValues_floor_sub_floor (x := fun i x => (f i x).im) (y := fun _ _ => 0) fun i x => by grw [sub_zero, Complex.abs_im_le_norm, le]
  refine ⟨_, _, (re.prod im).map fun _ n => -(⟨n.1, n.2⟩ : ℂ), mild_const (1 + 1), fun i x => ?_⟩
  grw [Complex.norm_le_abs_re_add_abs_im]
  simp only [Int.floor_zero, sub_zero, sub_neg_eq_add, mul_add]
  exact add_le_add (abs_lift_sub_le (f i x).re) (abs_lift_sub_le (f i x).im)

theorem null_realLift_add (w w' : ∀ i, Ω i → RealDigits (M i)) :
    Null S M fun i x => realLift (w i x + w' i x) - (realLift (w i x) + realLift (w' i x)) := by
  simpa only [realDigits_add_realLift, realDigits_realLift] using (mild_const (S := S) (2 + 2)).null_realLift (M := M)
    fun i x => norm_add_le_of_le (norm_realLift_le (w i x)) (norm_realLift_le (w' i x))

end Null

variable {R : I → Type} [∀ i, CommRing (R i)] [∀ i, NeZero (M i)]

variable (S) in
structure Reads (w : ∀ i, Ω i → Digit (R i) (M i)) (z : ∀ i, Ω i → R i × ℂ) : Prop where
  adic : ∀ i x, (w i x).1 = (z i x).1
  real : Null S M fun i x => realLift (w i x).2 - (z i x).2

variable (S) in
def ReadsMat (m : ∀ i, Ω i → Reg ι (R i) (M i)) (n : ∀ i, Ω i → Mat ι (R i)) : Prop :=
  ∀ j l, Reads S (fun i x => entry (m i x) j l) fun i x => n i x j l

variable {w w' : ∀ i, Ω i → Digit (R i) (M i)} {z z' : ∀ i, Ω i → R i × ℂ} {m m' : ∀ i, Ω i → Reg ι (R i) (M i)}
  {n n' : ∀ i, Ω i → Mat ι (R i)} {a a' b : ∀ i, Mat ι (R i)} {e : ∀ i, R i × ℂ}

theorem reads_lift (w : ∀ i, Ω i → Digit (R i) (M i)) : Reads S w fun i x => lift (w i x) :=
  ⟨fun _ _ => rfl, null_of_fewValues (fewValues_of_eq_zero fun _ _ => sub_self _)⟩

theorem reads_lifts (m : ∀ i, Ω i → Reg ι (R i) (M i)) : ReadsMat S m fun i x => lifts (m i x) := fun _ _ => reads_lift _

theorem Mild.reads (h : Mild S c) (le : ∀ i x, ‖(z i x).2‖ ≤ c i) : Reads S (fun i x => dig (M i) (z i x)) z :=
  ⟨fun _ _ => rfl, h.null_realLift le⟩

theorem Reads.add (h : Reads S w z) (k : Reads S w' z') : Reads S (fun i x => w i x + w' i x) fun i x => z i x + z' i x :=
  ⟨by simp [h.adic, k.adic], ((null_realLift_add (fun i x => (w i x).2) fun i x => (w' i x).2).add (h.real.add k.real)).of_eq
    fun _ _ => by simp only [Prod.snd_add]; ring⟩

theorem ReadsMat.add (h : ReadsMat S m n) (k : ReadsMat S m' n') : ReadsMat S (fun i x => m i x + m' i x) fun i x => n i x + n' i x :=
  fun j l => (h j l).add (k j l)

theorem Reads.close (h : Reads S w z) (k : Reads S w' z') (eq : ∀ i x, z i x = z' i x) : S.Close w w' :=
  ⟨((h.real.sub k.real).smallRange_realDigits.map fun i r => ((0 : R i), r)).of_eq fun i x =>
    Prod.ext (by simp [h.adic, k.adic, eq]) (by simp [eq, realDigits_sub])⟩

variable [Fintype ι]

theorem ReadsMat.close (h : ReadsMat S m n) (k : ReadsMat S m' n') (eq : ∀ i x, n i x = n' i x) : S.Close m m' := by
  have : S.HasSmallRange fun i x j l => entry (m i x) j l - entry (m' i x) j l :=
    fewValues_pi fun j => fewValues_pi fun l => ((h j l).close (k j l) (by simp [eq])).few
  exact ⟨this.map fun i f => ((.of fun j l => (f j l).1, .of fun j l => (f j l).2) : Reg ι (R i) (M i))⟩

theorem reads_combination {w : ι → ∀ i, Ω i → Digit (R i) (M i)} {z : ι → ∀ i, Ω i → R i × ℂ} {c : ι → ∀ i, R i × ℂ}
    (h : ∀ j, Reads S (w j) (z j)) (mild : ∀ j, Mild S fun i => ‖(c j i).2‖) {u u' : ∀ i, Ω i → R i × ℂ}
    (eq : ∀ i x, u i x = ∑ j, c j i * lift (w j i x)) (eq' : ∀ i x, u' i x = ∑ j, c j i * z j i x) :
    Reads S (fun i x => dig (M i) (u i x)) u' := by
  have k := (mild_sum .univ fun j => (mild j).mul (mild_const 2)).reads (M := M) (z := u) fun i x => by
    rw [eq, Prod.snd_sum]
    exact norm_sum_le_of_le _ fun j _ => norm_mul_le_of_le le_rfl (norm_realLift_le _)
  refine ⟨by simp [dig, eq, eq', Prod.fst_sum, lift, (h _).adic], (k.real.add (null_sum .univ fun j => (h j).real.mul (mild j))).of_eq ?_⟩
  simp [eq, eq', Prod.snd_sum, lift, mul_sub]

theorem Reads.scale (h : Reads S w z) (he : Mild S fun i => ‖(e i).2‖) : Reads S (fun i x => scale (e i) (w i x)) fun i x => e i * z i x :=
  reads_combination (ι := Unit) (fun _ => h) (c := fun _ => e) (fun _ => he) (by simp) (by simp)

theorem Reads.line (h : Reads S w z) (ha : MildMat S a) : ReadsMat S (fun i x => line (a i) (w i x)) fun i x => z i x • a i :=
  fun j l => reads_combination (ι := Unit) (fun _ => h) (c := fun _ i => a i j l) (fun _ => ha j l)
    (u := fun i x => lift (w i x) * a i j l) (by simp [mul_comm]) (by simp [mul_comm])

theorem ReadsMat.form (h : ReadsMat S m n) (ha : MildMat S a) : Reads S (fun i x => form (a i) (m i x)) fun i x => (a i * n i x).trace :=
  reads_combination (ι := ι × ι) (fun j => h j.2 j.1) (c := fun j i => a i j.1 j.2) (fun _ => ha _ _)
    (fun _ _ => by rw [Fintype.sum_prod_type]; rfl) fun _ _ => by rw [Fintype.sum_prod_type]; rfl

theorem ReadsMat.act (h : ReadsMat S m n) (ha : MildMat S a) (hb : MildMat S b) :
    ReadsMat S (fun i x => act (a i) (b i) (m i x)) fun i x => a i * n i x * b i := fun j l => by
  have eq i (n : Mat ι (R i)) : (a i * n * b i) j l = ∑ k : ι × ι, a i j k.2 * b i k.1 l * n k.2 k.1 := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_right_comm]
  exact reads_combination (ι := ι × ι) (fun k => h k.2 k.1) (c := fun k i => a i j k.2 * b i k.1 l)
    (fun k => by simpa using (ha j k.2).mul (hb k.1 l)) (u := fun i x => (a i * lifts (m i x) * b i) j l) (fun _ _ => eq ..) fun _ _ => eq ..

theorem MildMat.mul (ha : MildMat S a) (hb : MildMat S b) : MildMat S fun i => a i * b i := fun j l =>
  (mild_sum .univ fun k => (ha j k).mul (hb k l)).mono fun i => by
    simp only [Matrix.mul_apply, Prod.snd_sum]; exact norm_sum_le_of_le _ fun _ _ => norm_mul_le ..

theorem MildMat.trace (ha : MildMat S a) : Mild S fun i => ‖(a i).trace.2‖ :=
  (mild_sum .univ fun k => ha k k).mono fun i => by rw [Matrix.trace, Prod.snd_sum]; exact norm_sum_le ..

theorem MildMat.smul (ha : MildMat S a) (he : Mild S fun i => ‖(e i).2‖) : MildMat S fun i => e i • a i :=
  fun j l => by simpa using he.mul (ha j l)

theorem mildMat_one [DecidableEq ι] : MildMat S fun i => (1 : Mat ι (R i)) := fun j l =>
  (mild_const 1).mono fun i => by simp only [Matrix.one_apply]; split_ifs <;> simp

theorem MildMat.pull {p : J → I} (h : MildMat S a) (hp : ∀ {f}, S.Small f → S'.Small fun j => f (p j)) : MildMat S' fun j => a (p j) :=
  fun j l => (h j l).pull hp

theorem isAlmostHom_scale (he : Mild S fun i => ‖(e i).2‖) : S.IsAlmostHom fun i => scale (M := M i) (e i) :=
  ⟨(((reads_lift _).add (reads_lift _)).scale he).close (((reads_lift _).scale he).add ((reads_lift _).scale he)) fun _ _ => mul_add ..⟩

theorem isAlmostHom_line (ha : MildMat S a) : S.IsAlmostHom fun i => line (M := M i) (a i) :=
  ⟨(((reads_lift _).add (reads_lift _)).line ha).close (((reads_lift _).line ha).add ((reads_lift _).line ha)) fun _ _ => add_smul ..⟩

theorem isAlmostHom_form (ha : MildMat S a) : S.IsAlmostHom fun i => form (M := M i) (a i) :=
  ⟨(((reads_lifts _).add (reads_lifts _)).form ha).close (((reads_lifts _).form ha).add ((reads_lifts _).form ha)) (by simp [Matrix.mul_add])⟩

theorem isAlmostHom_act (ha : MildMat S a) (hb : MildMat S b) : S.IsAlmostHom fun i => act (M := M i) (a i) (b i) :=
  ⟨(((reads_lifts _).add (reads_lifts _)).act ha hb).close (((reads_lifts _).act ha hb).add ((reads_lifts _).act ha hb))
    (by simp [Matrix.mul_add, Matrix.add_mul])⟩

theorem close_act_act {b' : ∀ i, Mat ι (R i)} (ha : MildMat S a) (hb : MildMat S b) (ha' : MildMat S a') (hb' : MildMat S b') :
    S.Close (fun i m => act (M := M i) (a' i) (b' i) (act (a i) (b i) m)) fun i => act (a' i * a i) (b i * b' i) :=
  (((reads_lifts fun _ m => m).act ha hb).act ha' hb').close ((reads_lifts fun _ m => m).act (ha'.mul ha) (hb.mul hb')) (by simp [Matrix.mul_assoc])

section

variable {R : Type} [CommRing R] {M : ℕ} [NeZero M] (a b : Mat ι R) (m : Reg ι R M)

@[simp] theorem scale_one (z : Digit R M) : scale 1 z = z := by simp [scale, dig, lift]

@[simp] theorem act_one [DecidableEq ι] : act 1 1 m = m := by
  refine Prod.ext ?_ ?_ <;> funext j l <;> simp [act, matrixDigits, lifts, lift, entry]

theorem map_fst_mul : (a * b).map Prod.fst = a.map Prod.fst * b.map Prod.fst := Matrix.map_mul (f := RingHom.fst R ℂ)

theorem map_snd_mul : (a * b).map Prod.snd = a.map Prod.snd * b.map Prod.snd := Matrix.map_mul (f := RingHom.snd R ℂ)

theorem act_fst : (act a b m).1 = a.map Prod.fst * m.1 * b.map Prod.fst := by simp only [act, matrixDigits, map_fst_mul]; rfl

theorem act_snd : (act a b m).2 = (a.map Prod.snd * m.2.map realLift * b.map Prod.snd).map (realDigits M) := by
  rw [show m.2.map realLift = (lifts m).map Prod.snd from rfl, ← map_snd_mul, ← map_snd_mul]; rfl

end

end FontaineMazurTheory.Local.Lattice
