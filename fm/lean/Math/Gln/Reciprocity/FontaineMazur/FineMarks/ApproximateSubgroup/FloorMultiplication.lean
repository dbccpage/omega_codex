import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.RealDigits
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.Gauge

noncomputable section

open Function Set Real NumberField FontaineMazurTheory.Boxes FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine

variable {I J : Type*} {B : Base} {Ω Ω' : I → Type} {k m n : I → ℕ}

instance {M : Type} [AddCommGroup M] [Module B.Adic M] [Module.Finite B.Adic M] :
    BoundedPrimes fun i => B.Level M (n i) := by
  have dvd := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {B.ϖ}))
  have pos : Ideal.absNorm (Ideal.span {B.ϖ}) ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; simp [B.ϖ_ne_zero]
  generalize Ideal.absNorm (Ideal.span {B.ϖ}) = N at dvd pos
  refine ⟨N, fun i p hp d => Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow (n := n i) ?_)⟩
  have := Fact.mk hp
  obtain ⟨x, rfl⟩ := exists_prime_addOrderOf_dvd_card' p d
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, e⟩ := B.gen_pow_dvd_iff.2 (pow_dvd_pow_of_dvd dvd (n i))
  refine addOrderOf_dvd_of_nsmul_eq_zero (B.mk_eq_zero (f := N ^ n i • x).2 ⟨y • x, ?_⟩)
  rw [smul_smul, ← e, ← Nat.cast_smul_eq_nsmul B.Adic]
  simp

namespace Scale

variable (S : Scale I)

def Mild (c : I → B.Space) : Prop := ∃ e, S.Small e ∧ ∀ i, ‖c i‖ ≤ exp (e i)

def Slight (f : ∀ i, Ω i → B.Space) : Prop := ∃ e, S.Small e ∧ ∀ i x, ‖f i x‖ ≤ exp (e i)

variable {S} {c c' d : I → B.Space} {f g : ∀ i, Ω i → B.Space} {a : ∀ i, Ω i → 𝓞 B.E}

theorem slight_of_le (C : ℝ) (h : ∀ i x, ‖f i x‖ ≤ C) : S.Slight f :=
  ⟨_, S.small_const (log C), fun i x => (h i x).trans (le_exp_log C)⟩

theorem Slight.of_eq (h : S.Slight f) (eq : ∀ i x, f i x = g i x) : S.Slight g := (funext₂ eq : f = g) ▸ h

theorem Slight.mul : S.Slight f → S.Slight g → S.Slight fun i x => f i x * g i x
  | ⟨_, h, le⟩, ⟨_, k, le'⟩ => ⟨_, h.add k, fun i x => by grw [norm_mul_le, le, le', exp_add]⟩

theorem Slight.add : S.Slight f → S.Slight g → S.Slight fun i x => f i x + g i x
  | ⟨_, h, le⟩, ⟨_, k, le'⟩ => ⟨_, (S.small_const (log 2)).add (h.max k), fun i x => by
    grw [norm_add_le, le, le', exp_add, exp_log two_pos, two_mul]
    gcongr <;> simp⟩

theorem Slight.neg (h : S.Slight f) : S.Slight fun i x => -f i x := by simpa [Slight] using h

theorem Slight.sub (h : S.Slight f) (k : S.Slight g) : S.Slight fun i x => f i x - g i x := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem slight_lift (z : ∀ i, Ω i → B.Torus) : S.Slight fun i x => B.lift (z i x) :=
  let ⟨C, h⟩ := B.exists_cell_bound; slight_of_le C fun _ _ => h.2 _

theorem slight_seed (z : ∀ i, Ω i → B.Digits (n i)) : S.Slight fun i x => B.seed (z i x) := slight_lift _

theorem slight_fract (f : ∀ i, Ω i → B.Space) : S.Slight fun i x => f i x - B.emb (B.floor (f i x)) :=
  let ⟨C, h⟩ := B.exists_cell_bound; slight_of_le C fun _ _ => h.1 _

theorem Mild.slight (h : S.Mild c) : S.Slight fun i (_ : Ω i) => c i := h.imp fun _ h => ⟨h.1, fun i _ => h.2 i⟩

theorem Slight.mild (h : S.Slight fun i (_ : Unit) => c i) : S.Mild c := h.imp fun _ h => ⟨h.1, fun i => h.2 i ()⟩

theorem Small.mild {C : I → ℝ} (small : S.Small fun i => log (C i)) (le : ∀ i, ‖c i‖ ≤ C i) : S.Mild c :=
  ⟨_, small, fun i => (le i).trans (le_exp_log _)⟩

theorem mild_of_le (C : ℝ) (h : ∀ i, ‖c i‖ ≤ C) : S.Mild c := (S.small_const (log C)).mild h

theorem mild_const (c : B.Space) : S.Mild fun _ => c := mild_of_le _ fun _ => le_rfl

theorem Mild.of_eq (h : S.Mild c) (eq : ∀ i, c i = c' i) : S.Mild c' := funext eq ▸ h

theorem Mild.mul (h : S.Mild c) (k : S.Mild c') : S.Mild fun i => c i * c' i := (h.slight.mul k.slight).mild

theorem Mild.add (h : S.Mild c) (k : S.Mild c') : S.Mild fun i => c i + c' i := (h.slight.add k.slight).mild

theorem Mild.sub (h : S.Mild c) (k : S.Mild c') : S.Mild fun i => c i - c' i := (h.slight.sub k.slight).mild

theorem Mild.pull {T : Scale J} (h : S.Mild c) {p : J → I} (hp : ∀ {f}, S.Small f → T.Small fun j => f (p j)) :
    T.Mild fun j => c (p j) := let ⟨_, h, le⟩ := h; ⟨_, hp h, fun _ => le _⟩

theorem mild_radix_div (le : ∀ i, m i ≤ n i) : S.Mild fun i => B.radix ^ m i / B.radix ^ n i :=
  mild_of_le 1 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => by
    simpa using div_le_one_of_le₀ (pow_le_pow_right₀ (one_le_two.trans (B.two_le_norm_radix w)) (le i)) (by positivity)

theorem Mild.mul_radix_div (h : S.Mild c) (le : ∀ i, m i ≤ n i) : S.Mild fun i => c i * B.radix ^ m i / B.radix ^ n i :=
  (h.mul (mild_radix_div le)).of_eq fun _ => mul_div_assoc' ..

theorem Slight.smallRange_of_slight (h : S.Slight fun i x => B.emb (a i x)) : S.HasSmallRange a := by
  obtain ⟨e, he, le⟩ := h
  obtain ⟨e', he, nonneg, le'⟩ := he.exists_nonneg
  have box i := B.finite_box (R := fun _ => exp (e' i)) fun _ => one_le_exp (nonneg i)
  refine fewValues_of_mem_finite (fun i => (box i).1) (.mono (small_sum fun _ _ => ?_) fun i => (box i).2) fun i x w => ?_
  · simpa [log_mul] using ((S.small_const (log 7)).add he).const_mul 2
  · grw [norm_le_pi_norm, le, le']

theorem Slight.close_floor (h : S.Slight fun i x => f i x - g i x) :
    S.Close (fun i x => B.floor (f i x)) fun i x => B.floor (g i x) :=
  ⟨Slight.smallRange_of_slight (((h.sub (slight_fract f)).add (slight_fract g)).of_eq fun _ _ => by rw [map_sub]; ring)⟩

theorem Slight.close_ofReal (h : S.Slight fun i x => f i x - g i x) (n : I → ℕ) :
    S.Close (fun i x => B.ofReal (n i) (f i x)) fun i x => B.ofReal (n i) (g i x) :=
  (isAlmostHom fun i => B.ofInt (n i)).close h.close_floor

theorem Slight.fewValues_ofReal_of_slight (h : S.Slight f) (n : I → ℕ) : S.HasSmallRange fun i x => B.ofReal (n i) (f i x) :=
  (Slight.close_ofReal (g := fun _ _ => 0) (by simpa) n).fewValues_of_close (hasSmallRange_const _)

theorem isAlmostHom_floor : S.IsAlmostHom fun _ => B.floor :=
  ⟨⟨Slight.smallRange_of_slight ((((slight_fract fun _ x => x.1).add (slight_fract fun _ x => x.2)).sub
    (slight_fract fun _ (x : B.Space × B.Space) => x.1 + x.2)).of_eq fun _ _ => by rw [map_sub, map_add]; ring)⟩⟩

theorem isAlmostHom_ofReal (n : I → ℕ) : S.IsAlmostHom fun i => B.ofReal (n i) :=
  (isAlmostHom fun i => B.ofInt (n i)).comp isAlmostHom_floor

theorem isAlmostHom_ofReal_mul (c : I → B.Space) (n : I → ℕ) : S.IsAlmostHom fun i r => B.ofReal (n i) (c i * r) :=
  (isAlmostHom_ofReal n).comp (isAlmostHom_of_add fun _ => mul_add _)

theorem Slight.close_lift (h : S.Slight f) : S.Close (fun i x => B.lift (B.toTorus (f i x))) f := by
  choose e he using fun i x => B.exists_lift_eq_add (f i x)
  have few : S.HasSmallRange e := Slight.smallRange_of_slight (by simpa [he] using (slight_lift fun i x => B.toTorus (f i x)).sub h)
  exact ⟨by simpa [he] using few.map fun _ => B.emb⟩

theorem isAlmostHom_lift : S.IsAlmostHom fun _ => B.lift := by
  have inv (x) : B.toTorus (B.lift x) = x := by
    obtain ⟨r, rfl⟩ := B.toTorus_surjective x
    obtain ⟨e, h⟩ := B.exists_lift_eq_add r
    simp [h]
  exact ⟨by simpa [inv] using ((slight_lift (S := S) fun _ (x : B.Torus × _) => x.1).add (slight_lift fun _ x => x.2)).close_lift⟩

theorem isAlmostHom_seed : S.IsAlmostHom fun i (z : B.Digits (n i)) => B.seed z :=
  isAlmostHom_lift.comp (isAlmostHom fun i => B.read (n i) .id)

theorem isAlmostHom_toReal : S.IsAlmostHom fun i (z : B.Digits (n i)) => B.toReal z :=
  (isAlmostHom_of_add fun i => mul_add (B.radix ^ n i)).comp isAlmostHom_seed

theorem isAlmostHom_leading (n : I → ℕ) : S.IsAlmostHom fun i => B.leading (n i) :=
  (isAlmostHom_ofReal_mul _ n).comp isAlmostHom_lift

theorem isAlmostHom_mul (c : I → B.Space) (m n : I → ℕ) : S.IsAlmostHom fun i => B.mul (c i) (m i) (n i) :=
  (isAlmostHom_ofReal_mul c n).comp isAlmostHom_toReal

theorem Slight.close_mul_ofInt (h : S.Slight fun i x => B.emb (a i x) / B.radix ^ m i) (c : I → B.Space) (n : I → ℕ) :
    S.Close (fun i x => B.mul (c i) (m i) (n i) (B.ofInt (m i) (a i x))) fun i x => B.ofReal (n i) (c i * B.emb (a i x)) := by
  simpa [Base.mul_eq, Base.toReal, Base.seed, Base.read_ofInt, mul_assoc] using
    (isAlmostHom_ofReal_mul (fun i => c i * B.radix ^ m i) n).close h.close_lift

theorem close_mul_ofReal (rounding : S.Mild c ∨ ∀ i x, ∃ a, f i x = B.emb a)
    (wrapping : (S.Slight fun i x => f i x / B.radix ^ m i) ∨ ∀ i, ∃ b, c i * B.radix ^ m i = B.radix ^ n i * B.emb b) :
    S.Close (fun i x => B.mul (c i) (m i) (n i) (B.ofReal (m i) (f i x))) fun i x => B.ofReal (n i) (c i * f i x) := by
  obtain ⟨a, eq, near, near'⟩ : ∃ a : ∀ i, Ω i → 𝓞 B.E, (∀ i x, B.ofReal (m i) (f i x) = B.ofInt (m i) (a i x)) ∧
      (S.Slight fun i x => f i x - B.emb (a i x)) ∧ S.Slight fun i x => c i * (f i x - B.emb (a i x)) := by
    obtain h | h := rounding
    · exact ⟨_, fun _ _ => rfl, slight_fract f, h.slight.mul (slight_fract f)⟩
    · choose a e using h
      exact ⟨a, by simp [e], slight_of_le 0 (by simp [e]), slight_of_le 0 (by simp [e])⟩
  simp only [eq, mul_sub] at near' ⊢
  refine .trans ?_ (near'.close_ofReal n).symm
  obtain h | h := wrapping
  · exact ((h.sub (near.mul (mild_radix_div fun i => (m i).zero_le).slight)).of_eq fun _ _ => by
      simp only [div_eq_mul_inv]; ring).close_mul_ofInt c n
  · exact close_of_eq fun i x => B.mul_ofInt _ _ (h i).choose_spec

variable (z : ∀ i, Ω i → B.Digits (k i))

theorem close_mul_mul (eq : ∀ i, c' i * c i = d i) (rounding : S.Mild c' ∨ ∀ i, ∃ a, c i = B.emb a)
    (wrapping : (S.Mild fun i => c i * B.radix ^ k i / B.radix ^ m i) ∨
      ∀ i, ∃ b, c' i * B.radix ^ m i = B.radix ^ n i * B.emb b) :
    S.Close (fun i x => B.mul (c' i) (m i) (n i) (B.mul (c i) (k i) (m i) (z i x))) fun i x =>
      B.mul (d i) (k i) (n i) (z i x) := by
  refine (close_mul_ofReal (f := fun i x => c i * B.toReal (z i x)) (rounding.imp_right fun h i x => ?_)
    (wrapping.imp_left fun h => ?_)).trans (close_of_eq fun i x => by rw [← mul_assoc, eq]; rfl)
  · obtain ⟨a, e⟩ := h i
    exact ⟨a * B.toInt (z i x), by simp [e]⟩
  · exact (h.slight.mul (slight_seed z)).of_eq fun _ _ => by simp only [Base.toReal, div_eq_mul_inv]; ring

theorem Mild.close_mul_mul (h' : S.Mild c') (h : S.Mild c) (le : ∀ i, k i ≤ m i := by simp) :
    S.Close (fun i x => B.mul (c' i) (m i) (n i) (B.mul (c i) (k i) (m i) (z i x))) fun i x =>
      B.mul (c' i * c i) (k i) (n i) (z i x) := Scale.close_mul_mul z (fun _ => rfl) (.inl h') (.inl (h.mul_radix_div le))

theorem Mild.close_smul_mul {a : I → 𝓞 B.E} (h : S.Mild fun i => B.emb (a i)) (c : I → B.Space) (n : I → ℕ) :
    S.Close (fun i x => algebraMap _ B.Adic (a i) • B.mul (c i) (k i) (n i) (z i x)) fun i x =>
      B.mul (B.emb (a i) * c i) (k i) (n i) (z i x) := by
  simp only [← Base.mul_emb_self]
  exact Scale.close_mul_mul z (fun _ => rfl) (.inl h) (.inr fun i => ⟨_, mul_comm ..⟩)

theorem Mild.close_mul_smul {a : I → 𝓞 B.E} (h : S.Mild fun i => B.emb (a i)) (c : I → B.Space) (n : I → ℕ) :
    S.Close (fun i x => B.mul (c i) (k i) (n i) (algebraMap _ B.Adic (a i) • z i x)) fun i x =>
      B.mul (c i * B.emb (a i)) (k i) (n i) (z i x) := by
  simp only [← Base.mul_emb_self]
  exact Scale.close_mul_mul z (fun _ => rfl) (.inr fun i => ⟨_, rfl⟩) (.inl (by simpa))

theorem close_add_mul (c c' : I → B.Space) (n : I → ℕ) :
    S.Close (fun i x => B.mul (c i + c' i) (k i) (n i) (z i x)) fun i x =>
      B.mul (c i) (k i) (n i) (z i x) + B.mul (c' i) (k i) (n i) (z i x) := by
  simp only [Base.mul_eq, add_mul]
  exact (isAlmostHom_ofReal n).map_add _ _

theorem close_sub_mul (c c' : I → B.Space) (n : I → ℕ) :
    S.Close (fun i x => B.mul (c i - c' i) (k i) (n i) (z i x)) fun i x =>
      B.mul (c i) (k i) (n i) (z i x) - B.mul (c' i) (k i) (n i) (z i x) := by
  simp only [Base.mul_eq, sub_mul]
  exact (isAlmostHom_ofReal n).map_sub _ _

theorem Mild.hasSmallRange_mul (h : S.Mild fun i => c i * B.radix ^ k i) (n : I → ℕ) :
    S.HasSmallRange fun i x => B.mul (c i) (k i) (n i) (z i x) :=
  ((h.slight.mul (slight_seed z)).of_eq fun _ _ => mul_assoc ..).fewValues_ofReal_of_slight n

theorem Mild.close_mul (h : S.Mild fun i => (c i - c' i) * B.radix ^ k i) (n : I → ℕ) :
    S.Close (fun i x => B.mul (c i) (k i) (n i) (z i x)) fun i x => B.mul (c' i) (k i) (n i) (z i x) :=
  ⟨(close_sub_mul z c c' n).symm.fewValues_of_close (h.hasSmallRange_mul z n)⟩

theorem Slight.within_mul (h : S.Slight fun i x => f i x / B.radix ^ m i) (n : I → ℕ) :
    S.Within (fun i x => B.ofReal (n i) (f i x)) fun i => range (B.mul 1 (m i) (n i)) :=
  within_range.2 ⟨fun i x => B.ofReal (m i) (f i x), by
    simpa using (close_mul_ofReal (n := n) (.inl (mild_const 1)) (.inl h)).symm⟩

theorem close_low_add_high (eq : ∀ i, m i + n i = k i) :
    S.Close z fun i x => B.mul 1 (m i) (k i) (B.shift (k i) (m i) (z i x)) +
      B.shift (n i) (k i) (B.mul (B.radix ^ n i / B.radix ^ k i) (k i) (n i) (z i x)) := by
  have le i : m i ≤ k i := by have := eq i; omega
  have le' i : n i ≤ k i := by have := eq i; omega
  choose y hy using fun i x => (B.shift_eq_zero_iff (eq i)
    (x := z i x - B.mul 1 (m i) (k i) (B.shift (k i) (m i) (z i x)))).1 (by simp [B.shift_mul_of_le _ (le i)])
  have few := (close_mul_mul (S := S) (m := k) (n := n) (c := fun _ => 1) (fun i x => B.shift (k i) (m i) (z i x))
    (fun _ => mul_one _) (.inl (mild_radix_div le')) (.inr fun i => ⟨1, by simp⟩)).fewValues_of_close
    (((mild_const 1).of_eq fun i => by ext w; simp [← eq, pow_add, field]).hasSmallRange_mul _ n)
  have top := ((isAlmostHom_mul (fun i => B.radix ^ n i / B.radix ^ k i) k n).map_sub z _).trans
    (Close.rfl.sub few.close_zero)
  have one i : B.radix ^ n i / B.radix ^ k i * B.radix ^ (k i - n i) = 1 := by
    ext w; simp [← eq, pow_add, field]
  simp only [← hy, fun i => B.mul_shift_of_le (n := n i) (B.radix ^ n i / B.radix ^ k i) (le' i), one,
    Base.one_mul_digits, sub_zero] at top
  exact ((isAlmostHom fun i => B.shift (n i) (k i)).close top).of_sub fun i x => by rw [hy]; abel

theorem Mild.logRange_mul_le (h : S.Mild c) (s : Finset (InfinitePlace B.E)) (zero : ∀ i, ∀ w ∉ s, c i w = 0)
    (m n : I → ℕ) :
    S.Small fun i => logRange (B.mul (c i) (m i) (n i)) - m i * ∑ w ∈ s, 2 * log ‖B.radix w‖ := by
  let r i w : ℂ := if w ∈ s then B.radix w ^ m i else 1
  have one_le i w : 1 ≤ ‖r i w‖ := by
    by_cases h : w ∈ s <;> simp [r, h, one_le_pow₀ (one_le_two.trans (B.two_le_norm_radix w))]
  have pos i w := one_pos.trans_le (one_le i w)
  have inv : S.Mild fun i => (r i)⁻¹ := mild_of_le 1 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => by
    simpa using inv_le_one_of_one_le₀ (one_le i w)
  obtain ⟨e, he, le⟩ : S.Slight fun i (z : B.Digits (m i)) => B.emb (B.floor (c i * B.toReal z)) / r i := by
    refine ((h.slight.mul (slight_seed fun _ z => z)).sub
      ((slight_fract fun i z => c i * B.toReal z).mul inv.slight)).of_eq fun i z => funext fun w => ?_
    generalize B.emb _ = a
    by_cases h : w ∈ s <;> simp [r, h, zero, Base.toReal, field]
  obtain ⟨e', he, nonneg, le'⟩ := he.exists_nonneg
  refine (small_sum (s := .univ) fun (_ : InfinitePlace B.E) _ => ((S.small_const (log 7)).add he).const_mul 2).mono fun i => ?_
  obtain ⟨finite, card⟩ := B.finite_box fun w => one_le_mul_of_one_le_of_one_le (one_le_exp (nonneg i)) (one_le i w)
  have a : logRange (B.mul (c i) (m i) (n i)) ≤ logRange fun z : B.Digits (m i) => B.floor (c i * B.toReal z) :=
    logRange_mono fun _ _ => congrArg (B.ofInt _)
  grw [a, logRange_le_log_ncard finite fun z w => ?_, card, sub_le_iff_le_add, ← Finset.sum_ite_mem_eq s,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  · gcongr with w
    rw [← mul_assoc, log_mul (by positivity) (pos i w).ne']
    by_cases h : w ∈ s <;> simp [r, h, log_mul]
    linarith
  · grw [← div_le_iff₀ (pos i w), ← le', ← le i z, ← norm_le_pi_norm _ w]
    simp

end Scale

end FontaineMazurTheory.Fine
