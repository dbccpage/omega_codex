import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.MarkedPlaces
import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.Defs
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.Defs
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.Reading
import Gln.Reciprocity.FontaineMazur.Boxes.Excess.Main

noncomputable section

open Function Set Real Filter NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped BigOperators RealInnerProductSpace

namespace FontaineMazurTheory.Fine.HalfLevelBoxReading

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {T : Member B W} (ι : InfinitePlace B.E)

theorem pair_range_le {P : Points} (β : P.Pairing) [β.IsLocal] {K A C : Type} [AddCommGroup K] [Finite K]
    [AddCommGroup A] [Finite A] [AddCommGroup C] [Finite C] (j : K →+ A) (f : A →+ C) (inj : Injective (f.comp j))
    (θ : A → C) (add : ∀ a z, θ (a + j z) = θ a + f (j z)) (x : P.Point A) (y : P.Point C) :
    β.pair (P.subgroupPointNoise j.range) x ≤
      β.pair (P.subgroupPointNoise (f.comp j).range) y + P.shearDist θ x y * √(log (Nat.card K)) := by
  have first := β.pair_le_shearBy_pair θ (P.subgroupPointNoise (j.range.prod ⊥)) x y
  have second := β.shearBy_subgroupPointNoise_pair_le f j.range ⊥ x y
  have split : shearBy θ = (shearBy fun a => θ a - f a).trans (shearBy f) := by ext <;> simp [add_assoc]
  have bot : j.range ⊓ AddSubgroup.comap f ⊥ = ⊥ := le_bot_iff.1 (by
    rintro _ ⟨⟨z, rfl⟩, h⟩
    simp [(injective_iff_map_eq_zero _).1 inj z h])
  rw [split, ← P.relabel_relabel, P.relabel_subgroupPointNoise (shearBy fun a => θ a - f a) (L := j.range.prod ⊥)
    fun a b => and_congr_right fun ⟨z, e⟩ => by simp [show a.1 = b.1 + j z by simp [e], add]] at first
  have norm : ‖P.subgroupPointNoise j.range‖ = √(log (Nat.card K)) := by
    rw [Nat.card_congr (AddMonoidHom.ofInjective (Injective.of_comp (f := f) inj)).toEquiv, ← P.norm_subgroupPointNoise_sq,
      sqrt_sq (EuclideanCone.norm_nonneg _)]
  grw [second] at first
  rw [bot] at first
  simpa [P.subgroupPointNoise_prod, norm, AddMonoidHom.map_range] using first

section Data

variable (T) in
def value (t n : ℕ) (g : Γ) (f : T.Reg n) : B.Digits t :=
  B.mul (B.radix ^ t / B.radix ^ n) n t (B.atLevel n (T.reader.form g) f)

theorem value_shift {t n N : ℕ} (le : n ≤ N) (g : Γ) (f : T.Reg n) : value T t N g (B.shift n N f) = value T t n g f := by
  rw [value, value, ← B.leading_read, ← B.leading_read, B.read_shift le]

theorem value_self {t : ℕ} (g : Γ) (f : T.Reg t) : value T t t g f = B.atLevel t (T.reader.form g) f := by
  rw [value, ← B.leading_read, B.leading_read_self]

theorem read_rep {n : ℕ} (h g : Γ) (f : T.Reg n) :
    B.read n (T.reader.form (h * g)) (T.rep n h f) = B.read n (T.reader.form g) f := by
  induction f using Base.Level.ind
  rw [T.rep_mk, B.read_mk, B.read_mk, T.form_mul]

variable {J : Type*} (S : Scale J) (c : J → Case T) (size : ∀ j, S.size j ≤ (c j).k) (t n : J → ℕ) (g : J → Γ)

variable (T) in
theorem isAlmostHom_value : S.IsAlmostHom fun j => value T (t j) (n j) (g j) :=
  (Scale.isAlmostHom_mul (fun j => B.radix ^ t j / B.radix ^ n j) n t).comp
    (S.isAlmostHom fun j => B.atLevel (n j) (T.reader.form (g j)))

variable (T) in
theorem isAlmostHom_gauge (r : J → B.Space) : S.IsAlmostHom fun j (x : T.Reg (n j) × B.Digits (t j)) =>
    value T (t j) (n j) (g j) x.1 - B.mul (r j) (t j) (t j) x.2 :=
  ((isAlmostHom_value T S t n g).comp Scale.isAlmostHom_fst).sub ((Scale.isAlmostHom_mul r t t).comp Scale.isAlmostHom_snd)

abbrev vector (T : Member B W) (S : W.Stage) (t n : ℕ) (X : ℝ) : S.Point (T.Reg n × B.Digits t) :=
  fineMark T.reader ι T.w T.trace S t n X 1 ∔ S.neg _

theorem isUpper_box (le : ∀ j, t j ≤ n j) : (readMarked S c size).IsUpper
    (fun j => (c j).S.relabel (T.act (n j) (g j)) (T.reader.box (c j).S (t j) (n j) 1 (c j).X 1) ∔ (c j).S.neg _)
    fun j _ v => almostKer (value T (t j) (n j) (g j * (c j).S.frob v)) := by
  refine (readMarked S c size).isUpper
    (x := fun j _ v => (c j).S.reading (t j) (B.read (n j) (T.reader.form (g j * (c j).S.frob v)))) (fun j => ?_) fun x =>
    Scale.represents_reading_almostKer (fun j => T.reader.fills (le j) _) (isAlmostHom_value T S t n _)
      (Scale.close_of_eq fun j => B.leading_read _ _)
  have h := (T.reader.isBarycentre_box (c j).S (t j) (n j) one_pos (c j).pos 1).relabel (T.act (n j) (g j))
  rw [one_mul] at h
  refine h.congr fun p _ v => ?_
  rw [inv_one, one_mul, AdicRep.Reader.mark, Points.relabel_smul,
    Points.relabel_reading_eq _ (T.reader.fills (le j) _) (T.act (n j) (g j)) (read_rep (g j) _)]
  rfl

theorem isUpper_vector (le : ∀ j, t j ≤ n j) : (readMarked S c size).IsUpper
    (fun j => (c j).S.relabel (markAct T.toAdicRep (t j) (n j) (g j)) (vector ι T (c j).S (t j) (n j) (c j).X))
    fun j _ v => almostKer fun x : T.Reg (n j) × B.Digits (t j) => value T (t j) (n j) (g j * (c j).S.frob v) x.1 -
      B.mul (slope ι T.w (c j).X (T.trace ((c j).S.frob v))) (t j) (t j) x.2 := by
  simp only [Points.relabel_coneAdd, Points.relabel_neg]
  have fills (j h r) := T.reader.fills_displaced (le j) h fun z : B.Digits (t j) => B.toTorus (B.seed z * r)
  refine (readMarked S c size).isUpper (x := fun j _ v => (c j).S.reading (t j) fun x : T.Reg (n j) × B.Digits (t j) =>
    B.read (n j) (T.reader.form (g j * (c j).S.frob v)) x.1 -
      B.toTorus (B.seed x.2 * slope ι T.w (c j).X (T.trace ((c j).S.frob v)))) (fun j => ?_) fun x =>
    Scale.represents_reading_almostKer (fun j => fills j _ _) (isAlmostHom_gauge T S t n _ _)
      (((Scale.isAlmostHom_leading t).map_sub _ _).trans (Scale.close_of_eq fun j x => ?_))
  · refine ((isBarycentre_fineMark T.reader ι T.w T.trace (c j).S (t j) (n j) (c j).pos 1).relabel _).congr fun p _ v => ?_
    rw [inv_one, one_mul, fineDatum, AdicRep.Reader.displaced, Points.relabel_smul]
    exact congrArg _ (Points.relabel_reading_eq _ (fills j _ _) _ fun x => by simp only [markAct_apply, read_rep])
  · rw [B.leading_read, mul_comm (B.seed _), B.leading_toTorus_seed, B.mul_radix_pow_div_self, value]

end Data

theorem slope_eq_mul (w : ℕ) (X : ℝ) (a : 𝓞 B.E) : slope ι w X a = B.emb a * slope ι w X 1 := by
  rw [slope, slope, ← Pi.single_mul_right, map_one, Pi.one_apply, mul_one_div]

def Case.level (c : Case T) : ℕ := c.n + ⌈2 * log c.X⌉₊ * T.w

theorem Case.le_level (c : Case T) : c.k ≤ c.level := c.k_le_n.trans (Nat.le_add_right ..)

theorem Case.norm_trace_le (c : Case T) {p : ℕ} (hp : p ∈ window 1 c.X) (v : c.S.Place p) :
    ‖B.emb (T.trace (c.S.frob v)) * B.radix ^ c.k / B.radix ^ c.level‖ ≤ T.bound * 3 ^ T.w := by
  have := T.one_le_bound
  have one := c.one_le
  have root : √p ≤ 3 * c.X := sqrt_le_iff.2 ⟨by positivity, by nlinarith [c.isLarge.le_three_mul hp]⟩
  have pow : c.X ≤ 2 ^ ⌈2 * log c.X⌉₊ := by
    rw [← log_le_log_iff c.pos (by positivity), log_pow]
    nlinarith [Nat.le_ceil (2 * log c.X), log_nonneg one, log_two_gt_d9]
  grw [B.norm_mul_div_le _ c.le_level, div_le_iff₀ (by positivity), (T.trace_spec (c.isFrob hp v)).2, root, pow, mul_pow,
    ← mul_assoc, ← pow_mul]
  gcongr
  exacts [one_le_two, by have := c.k_le_n; unfold Case.level; omega]

theorem close_value_along {p : Case T → ℕ} (mem : ∀ c, p c ∈ window 1 c.X) (v : ∀ c, c.S.Place (p c)) :
    (Case.scale T).Close (fun c z => value T c.k c.level (c.S.frob (v c))
        (B.along c.level T.vec (B.mul (slope ι T.w c.X 1 * B.radix ^ c.level / B.radix ^ c.k) c.k c.level z)))
      fun c z => B.mul (slope ι T.w c.X (T.trace (c.S.frob (v c)))) c.k c.k z := by
  have eq (c : Case T) (ω z) : value T c.k c.level (c.S.frob (v c)) (B.along c.level T.vec (B.mul ω c.k c.level z)) =
      B.ofReal c.k (B.radix ^ c.k / B.radix ^ c.level * B.emb (T.trace (c.S.frob (v c)) * B.floor (ω * B.toReal z))) := by
    rw [value, B.atLevel_along, ← (T.trace_spec (c.isFrob (mem c) (v c))).1, B.mul_eq ω, Base.ofReal,
      ← B.ofInt_mul, B.mul_ofInt (b := 1) _ _ (by simp)]
  simp only [eq]
  simp only [B.mul_eq]
  have slight := (((Case.scale T).mild_of_le _ fun c => c.norm_trace_le (mem c) (v c)).slight.mul
    (Scale.slight_fract fun (c : Case T) (z : B.Digits c.k) =>
      slope ι T.w c.X 1 * B.radix ^ c.level / B.radix ^ c.k * B.toReal z)).neg
  refine Scale.Slight.close_ofReal (slight.of_eq fun c z => ?_) Case.k
  rw [map_mul, slope_eq_mul ι T.w c.X (T.trace _)]
  generalize B.emb (B.floor _) = F
  ext w
  have := B.radix_ne_zero w
  simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply, Pi.neg_apply]
  field_simp
  ring

variable (n : Case T → ℕ) (ge : ∀ c, c.k ≤ n c) (le : ∀ c, n c ≤ c.n)

include ge in
theorem arrow_vector : (Case.scale T).Arrow (fun c x => (B.shift (M := T.M) c.k (n c)).prodMap (.id (B.Digits c.k)) x)
    (fun c => vector ι T c.S c.k c.k c.X) fun c => vector ι T c.S c.k (n c) c.X := by
  have upper (n ge) := isUpper_vector ι (Case.scale T) (fun c => c) (fun _ => le_rfl) Case.k n (fun _ => 1) ge
  simp only [map_one, Points.relabel_one] at upper
  exact (upper Case.k fun _ => le_rfl).arrow (upper n ge) (Scale.isAlmostHom _) fun x =>
    Scale.maps_ker_ker (isAlmostHom_gauge T _ Case.k Case.k _ _) (isAlmostHom_gauge T _ Case.k n _ _) (fun _ a => a)
      (Scale.close_of_eq fun c x => by simp only [AddMonoidHom.coe_prodMap, Prod.map, value_shift (ge c), AddMonoidHom.id_apply])

include ge le in
theorem exists_arrow_box : ∃ d : ∀ c : Case T, B.Digits c.k → T.Reg c.level,
    (Case.scale T).Arrow (fun c (x : T.Reg (n c) × B.Digits c.k) => B.shift (n c) c.level x.1 - d c x.2)
      (fun c => vector ι T c.S c.k (n c) c.X) fun c => T.reader.box c.S c.k c.level 1 c.X 1 ∔ c.S.neg _ := by
  have mark := isUpper_vector ι (Case.scale T) (fun c => c) (fun _ => le_rfl) Case.k n (fun _ => 1) ge
  have box := isUpper_box (Case.scale T) (fun c => c) (fun _ => le_rfl) Case.k Case.level (fun _ => 1) Case.le_level
  simp only [map_one, Points.relabel_one, one_mul] at mark box
  obtain ⟨d, second, close⟩ : ∃ d : ∀ c : Case T, B.Digits c.k → T.Reg c.level, (Case.scale T).IsAlmostHom d ∧
      ∀ {p : Case T → ℕ}, (∀ c, p c ∈ window 1 c.X) → ∀ v : ∀ c, c.S.Place (p c),
      (Case.scale T).Close (fun c z => value T c.k c.level (c.S.frob (v c)) (d c z))
        fun c z => B.mul (slope ι T.w c.X (T.trace (c.S.frob (v c)))) c.k c.k z :=
    ⟨_, ((Case.scale T).isAlmostHom fun c => B.along c.level T.vec).comp (Scale.isAlmostHom_mul
      (fun c : Case T => slope ι T.w c.X 1 * B.radix ^ c.level / B.radix ^ c.k) Case.k Case.level), close_value_along ι⟩
  have first := (Case.scale T).isAlmostHom fun c => B.shift (M := T.M) (n c) c.level
  have hom := (first.comp (Scale.isAlmostHom_fst (B := fun c : Case T => B.Digits c.k))).sub (second.comp Scale.isAlmostHom_snd)
  refine ⟨d, mark.arrow box hom fun x => ?_⟩
  have top := isAlmostHom_value T (Case.scale T) Case.k Case.level fun c => c.S.frob (x.v c)
  have gauge := isAlmostHom_gauge T (Case.scale T) Case.k n (fun c => c.S.frob (x.v c))
    fun c => slope ι T.w c.X (T.trace (c.S.frob (x.v c)))
  have split := top.map_sub (fun c (y : T.Reg (n c) × B.Digits c.k) => B.shift (n c) c.level y.1) fun c y => d c y.2
  have level (c : Case T) : n c ≤ c.level := (le c).trans (Nat.le_add_right ..)
  simp only [value_shift (level _)] at split
  have close := (close x.mem x.v).comp fun c (y : T.Reg (n c) × B.Digits c.k) => y.2
  have all := split.trans (Scale.Close.rfl.sub close)
  exact Scale.maps_ker_ker gauge top (fun _ a => a) all

theorem subgroupPointNoise_shift (P : Points) {k n : ℕ} (le : k ≤ n) :
    P.subgroupPointNoise (B.shift (M := T.M) k n).range = T.low P k n := by
  rw [P.subgroupPointNoise_eq]
  exact P.noise_infoSubWhole_congr fun x y => QuotientAddGroup.eq_iff_sub_mem.trans (by
    rw [AddMonoidHom.mem_range, B.exists_shift_eq_iff le, smul_sub, sub_eq_zero])

include ge le in
theorem small_vectorPole : (Case.scale T).Small fun c =>
    𝔼 v : c.S.Place c.q, vectorPole (c.S.atDepth v c.δ) (B.shift (M := T.M) c.k (n c)) (vector ι T c.S c.k (n c) c.X) := by
  obtain ⟨d, arrow⟩ := exists_arrow_box ι n ge le
  obtain ⟨C, h⟩ := T.isIntegral.low_pair_le
  refine Case.small_of_eventually ((small_rpow C (a := 3 / 4) (by norm_num)).add
    (arrow.short.mul_sqrt (bounded_mul (T.rank * B.unit)))) ?_
  have large (m : ℕ) : ∀ᶠ c in Case.filter T, c.q ^ 2 * ((c.level : ℝ) + 2) ^ m ≤ min c.X c.δ := by
    refine Case.eventually_iff.2 fun q _ _ θ pos => ?_
    filter_upwards [FibrePointBoxesNoise.eventually_mul_log_pow_le (q ^ 2) (3 * T.w + 3) m,
      FibrePointBoxesNoise.eventually_mul_log_pow_le (q ^ 2 / θ) (3 * T.w + 3) m, tendsto_log_atTop.eventually_ge_atTop 1]
    rintro _ h h' one c rfl rfl deep
    rw [← mul_div_right_comm, div_le_iff₀' pos] at h'
    refine le_trans ?_ (le_min h (h'.trans deep))
    gcongr
    have cube := le_self_pow₀ one three_ne_zero
    have : (⌈2 * log c.X⌉₊ : ℝ) ≤ 3 * log c.X ^ 3 := by linarith [Nat.ceil_lt_add_one (a := 2 * log c.X) (by linarith)]
    simp only [Case.level, Nat.cast_add, Nat.cast_mul]
    nlinarith [c.n_le, T.w.cast_nonneg (α := ℝ)]
  filter_upwards [large C, large 1] with c h₁ h₂
  rw [le_min_iff] at h₁ h₂
  have one : (1 : ℝ) ≤ c.q := mod_cast c.prime.pos
  have key := h c.S (c.sees.kernel c.level (by nlinarith [one_le_pow₀ (n := 2) one, c.level.cast_nonneg (α := ℝ)]))
    c.k_pos c.le_level c.prime c.good (δ := c.δ) one_pos (le_trans (by gcongr; nlinarith) h₁.1) (by linarith) fun _ => 1
  have comp : ((B.shift (M := T.M) (n c) c.level).comp (.fst _ (B.Digits c.k))).comp
      ((AddMonoidHom.inl _ _).comp (B.shift (M := T.M) c.k (n c))) = B.shift c.k c.level :=
    AddMonoidHom.ext fun x => B.shift_shift (.inl ⟨ge c, (le c).trans (Nat.le_add_right ..)⟩) x
  refine (Finset.expect_le_expect fun v _ => pair_range_le (c.S.atDepth v c.δ) _
    ((B.shift (M := T.M) (n c) c.level).comp (.fst _ (B.Digits c.k))) (by rw [comp]; exact B.shift_injective c.le_level)
    (fun x => B.shift (n c) c.level x.1 - d c x.2) (by simp [add_sub_right_comm]) _
    (T.reader.box c.S c.k c.level 1 c.X 1 ∔ c.S.neg _)).trans ?_
  rw [comp, subgroupPointNoise_shift _ c.le_level, T.log_card_reg]
  simp only [Points.Pairing.pair_coneAdd_neg, Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
    T.mass_low _ c.le_level, T.isBalanced.total_eq] at key ⊢
  linarith

variable (T)

theorem small_pole_vector : (Case.scale T).Small fun c =>
    𝔼 v : c.S.Place c.q, (c.S.atDepth v c.δ).pair (c.S.noise Prod.snd) (vector ι T c.S c.k c.k c.X) := by
  refine (small_vectorPole ι Case.k (fun _ => le_rfl) Case.k_le_n).mono fun c => le_of_eq ?_
  have : ((AddMonoidHom.inl _ (B.Digits c.k)).comp (B.shift (M := T.M) c.k c.k)).range = (AddMonoidHom.snd _ _).ker := by
    ext ⟨x, z⟩; simp [-AddMonoidHom.ker_snd, eq_comm]
  simp only [vectorPole, this, Points.subgroupPointNoise_ker, AddMonoidHom.coe_snd]

theorem isTightFor_vector : (Case.scale T).IsTightFor (fun _ => .snd _ _) fun c => vector ι T c.S c.k c.k c.X := by
  refine ⟨fun _ => Prod.snd_surjective, (arrow_vector ι Case.k fun _ => le_rfl).congr (by simp), ?_⟩
  obtain ⟨C, h⟩ := T.isBalanced.norm_sq_add_le_displaced W
  refine Case.small_of_eventually ((small_pole_vector T ι).add (small_rpow (C / 2) one_half_lt_one)) ?_
  filter_upwards [Case.eventually_of_atTop (FibrePointBoxesNoise.eventually_log_pow_le 2 C)] with c large
  have key := h c.S c.sees.coarse c.k_pos le_rfl (le_trans (by grw [c.k_le]) large) (γ := 1)
    (h := fun _ v (z : B.Digits c.k) => B.toTorus (B.seed z * slope ι T.w c.X (T.trace (c.S.frob v))))
    (isBarycentre_fineMark T.reader ι T.w T.trace c.S c.k c.k c.pos 1)
  have low := Finset.le_expect Finset.univ_nonempty fun (v : c.S.Place c.q) _ =>
    (c.S.atDepth v c.δ).inner_le_pair (c.S.noise Prod.snd) (vector ι T c.S c.k c.k c.X)
  grw [← low]
  unfold vector
  generalize fineMark T.reader ι T.w T.trace c.S c.k c.k c.X 1 = η at key
  rw [AddMonoidHom.coe_snd, coneAdd_comm, ← c.S.coneAdd_neg_assoc, coneAdd_comm _ η, c.S.coneAdd_neg_assoc, ← Points.noise,
    c.S.noise_infoSubWhole_snd, c.S.inner_coneAdd_neg, EuclideanCone.inner_comm, ← sqrt_eq_rpow]
  simp only [T.low_self, norm_coneAdd_sq, Points.norm_sum_zero, Points.norm_neg_sq, Points.mass_sum, Points.mass_neg,
    Points.mass_zero, T.log_card_reg] at key ⊢
  linarith

theorem isApproxSubgroupOn_markVector : (Case.scale T).IsCrudeSubgroupOn (fun c => (B.shift (M := T.M) c.k c.n).prodMap (.id (B.Digits c.k)))
    fun c => vector ι T c.S c.k c.n c.X := by
  have upper := isUpper_vector ι (Case.scale T) (fun c => c) (fun _ => le_rfl) Case.k Case.n (fun _ => 1) Case.k_le_n
  simp only [map_one, Points.relabel_one] at upper
  exact upper.isApproxSubgroupOn_of_isUpper (arrow_vector ι Case.n Case.k_le_n) (isTightFor_vector T ι).isCrudeSubgroup

end FontaineMazurTheory.Fine.HalfLevelBoxReading
