import Gln.Reciprocity.FontaineMazur.Local.Lattice.Shape.AlgebraicIntegerBalls

noncomputable section

open Real NumberField FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Lattice

variable {I : Type} {S : Scale I}

section Complement

variable {A : I → Type} [∀ i, AddCommGroup (A i)] {D : ∀ i, Set (A i)} {N : ∀ i, AddSubgroup (A i)}

theorem isComplement_of_fewValues (h : S.IsApprox D) {s : ∀ i, A i → A i} (hs : S.Within s D) (mem : ∀ i z, z - s i z ∈ N i)
    (few : ∀ (Ω : I → Type) (f : ∀ i, Ω i → A i), S.Within f D → (∀ i x, f i x ∈ N i) → S.HasSmallRange f) : IsComplement S D N := by
  have k i (z : A i) : z - s i (z : A i ⧸ N i).out ∈ N i := by
    simpa using add_mem (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' (z : A i ⧸ N i)).symm) (mem i (z : A i ⧸ N i).out)
  exact ⟨fun i z => s i (z : A i ⧸ N i).out, k, fun i z z' e => by simp only [QuotientAddGroup.eq_iff_sub_mem.2 e], hs.comp _,
    .symm ⟨few _ _ (h.sub Scale.within_self (hs.comp _)) fun i z => k i z⟩⟩

theorem IsComplement.small_log_ncard [∀ i, Finite (A i)] (h : IsComplement S D N) (ne : ∀ i, (D i).Nonempty) :
    S.Small fun i => |log (D i).ncard - log (N i).index| := by
  obtain ⟨low, mem, eq, within, close⟩ := h
  have := fun i => (ne i).to_subtype
  have iff i (x y : A i) : low i x = low i y ↔ (x : A i ⧸ N i) = y := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    exact ⟨fun e => by simpa [e] using sub_mem (mem i x) (mem i y), eq i x y⟩
  have e i : logRange (low i) = log (N i).index := (logRange_congr (iff i)).trans (logRange_mk _)
  have k := (close.symm.within (K := fun i => Set.range (low i)) (Scale.within_of_mem fun _ _ => Set.mem_range_self _)).logRange_le
  refine (k.max within.logRange_le).mono fun i => ?_
  rw [← e, abs_eq_max_neg]
  simp [logRange]

end Complement

theorem isAlmostHom_realDigits (M : I → ℕ) : S.IsAlmostHom fun i => realDigits (M i) := by
  have k : S.HasSmallRange fun _ (x : ℝ × ℝ) => ⌊x.1 + x.2⌋ - (⌊x.1⌋ + ⌊x.2⌋) := (mild_const 1).smallRange_of_abs_le fun _ x => by
    have := Int.le_floor_add x.1 x.2
    have := Int.le_floor_add_floor x.1 x.2
    norm_cast; rw [abs_le]; omega
  exact ⟨⟨(((k.comp fun i (z : ℂ × ℂ) => (M i * z.1.re, M i * z.2.re)).prod (k.comp fun i (z : ℂ × ℂ) => (M i * z.1.im, M i * z.2.im))).map
    fun i n => ((n.1, n.2) : RealDigits (M i))).of_eq (by simp [realDigits, mul_add])⟩⟩

section

variable (B : Base) (σ : InfinitePlace B.E) (n M : ℕ) (r : InfinitePlace B.E → ℝ)

abbrev Res := B.Adic ⧸ Ideal.span {B.gen ^ n}

def resEquiv : Res B n ≃ₗ[B.Adic] B.Digits n :=
  Submodule.quotEquivOfEq _ _ (by rw [← Submodule.ideal_span_singleton_smul]; simp)

instance : Finite (Res B n) := .of_equiv _ (resEquiv B n).symm.toEquiv

theorem log_card_res : log (Nat.card (Res B n)) = n * B.unit := by
  rw [Nat.card_congr (resEquiv B n).toEquiv, B.log_card_digits]

def residue : 𝓞 B.E →+* Res B n := (Ideal.Quotient.mk _).comp (algebraMap _ B.Adic)

theorem residue_surjective : Function.Surjective (residue B n) := Ideal.Quotient.mk_surjective.forall.2 fun x =>
  (B.exists_dvd_sub n x).imp fun _ h => (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)).symm

def power (m : ℕ) : Ideal (Res B n) := (Ideal.span {B.gen ^ m}).map (Ideal.Quotient.mk _)

theorem power_eq (m : ℕ) : power B n m = Ideal.span {Ideal.Quotient.mk _ (B.gen ^ m)} := by
  rw [power, Ideal.map_span, Set.image_singleton]

def number (a : 𝓞 B.E) : Res B n × ℂ := (residue B n a, (exp (-r σ) : ℝ) * B.emb a σ)

def digitSet : Set (Digit (Res B n) M) := (fun a => dig M (number B σ n r a)) '' intBall B r

variable {B n}

theorem mk_mem_power {m : ℕ} (le : m ≤ n) {x : B.Adic} : Ideal.Quotient.mk _ x ∈ power B n m ↔ B.gen ^ m ∣ x := by
  rw [power, Ideal.mem_quotient_iff_mem (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ le)), Ideal.mem_span_singleton]

theorem residue_mem_power {m : ℕ} (le : m ≤ n) {a : 𝓞 B.E} : residue B n a ∈ power B n m ↔ B.ϖ ^ m ∣ a :=
  (mk_mem_power le).trans B.gen_pow_dvd_iff

theorem log_card_quotient_power {m : ℕ} (le : m ≤ n) : log (Nat.card (Res B n ⧸ power B n m)) = m * B.unit := by
  rw [← log_card_res]
  exact congrArg (fun k : ℕ => log k) (Nat.card_congr
    (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ le))).toEquiv)

theorem norm_number (a : 𝓞 B.E) : ‖(number B σ n r a).2‖ = ‖B.emb a σ‖ / exp (r σ) := by
  rw [number, norm_mul, Complex.norm_of_nonneg (exp_pos _).le, exp_neg, inv_mul_eq_div]

theorem number_sub (a b : 𝓞 B.E) : number B σ n r (a - b) = number B σ n r a - number B σ n r b := by simp [number, mul_sub]

end

variable {B : Base} (σ : InfinitePlace B.E) (n M : I → ℕ) [∀ i, NeZero (M i)] (r : I → InfinitePlace B.E → ℝ)
  {Ω : I → Type} {a : ∀ i, Ω i → 𝓞 B.E}

theorem isAlmostHom_number : S.IsAlmostHom fun i a => dig (M i) (number B σ (n i) (r i) a) :=
  (Scale.isAlmostHom_of_add fun i => map_add (residue B (n i))).prod
    ((isAlmostHom_realDigits M).comp (φ := fun i a => (number B σ (n i) (r i) a).2) (Scale.isAlmostHom_of_add (by simp [number, mul_add])))

theorem isApprox_digitSet : S.IsApprox fun i => digitSet B σ (n i) (M i) (r i) := isApprox_intBall.image (isAlmostHom_number ..)

variable {r}

theorem Sized.within_digitSet (h : Sized S r fun i x => B.emb (a i x)) :
    S.Within (fun i x => dig (M i) (number B σ (n i) (r i) (a i x))) fun i => digitSet B σ (n i) (M i) (r i) :=
  (isAlmostHom_number σ n M r).within_image.2 ⟨a, h.within, .refl _⟩

theorem Sized.reads (h : Sized S r fun i x => B.emb (a i x)) :
    Reads S (fun i x => dig (M i) (number B σ (n i) (r i) (a i x))) fun i x => number B σ (n i) (r i) (a i x) :=
  let ⟨_, hc, le⟩ := h; hc.reads fun i x => by rw [norm_number, div_le_iff₀ (exp_pos _)]; exact le ..

variable {n M} {m : I → ℕ}

def narrow (r : InfinitePlace B.E → ℝ) (M : ℕ) (w : InfinitePlace B.E) : ℝ := r w - if w = σ then log M else 0

theorem sum_narrow (r : InfinitePlace B.E → ℝ) (M : ℕ) : ∑ w, 2 * narrow σ r M w = ∑ w, 2 * r w - 2 * log M := by
  simp [narrow, mul_sub]

theorem le_narrow_iff {r : InfinitePlace B.E → ℝ} {M : ℕ} [NeZero M] {x c : ℝ} : x ≤ c * exp (narrow σ r M σ) ↔ M * (x / exp (r σ)) ≤ c := by
  rw [narrow, if_pos rfl, exp_sub, exp_log (precision_pos M), ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀' (precision_pos M), div_le_iff₀ (exp_pos _)]

theorem Sized.fewValues_of_digits (h : Sized S r fun i x => B.emb (a i x)) (le : ∀ i, m i ≤ n i)
    (small : S.Small fun i => ∑ w, 2 * r i w - 2 * log (M i) - m i * B.unit)
    (adic : S.HasSmallRange fun i x => Ideal.Quotient.mk (power B (n i) (m i)) (residue B (n i) (a i x)))
    (real : S.HasSmallRange fun i x => realDigits (M i) (number B σ (n i) (r i) (a i x)).2) : S.HasSmallRange a := by
  obtain ⟨g, c, few, hc, near⟩ := ((null_of_fewValues (real.map fun _ => realLift)).sub (h.reads σ n M).real).of_eq fun _ _ => sub_sub_cancel ..
  obtain ⟨s, hs, eq⟩ := exists_fewValues_section (adic.prod few)
  obtain ⟨c', ⟨e', he', le'⟩, k⟩ := h.sub (h.comp s)
  obtain ⟨e, he, le₂⟩ := hc.add hc
  simp only [Prod.mk.injEq] at eq
  have : Sized S (fun i => narrow σ (r i) (M i)) fun i x => B.emb (a i x - a i (s i x)) := ⟨_, mild_exp (he.max he'), fun i x w => by
    obtain rfl | ne := eq_or_ne w σ
    · have two := near i (s i x)
      rw [(eq i x).2] at two
      rw [le_narrow_iff, ← norm_number (n := n i), number_sub, Prod.snd_sub, ← sub_sub_sub_cancel_right _ _ (g i x)]
      grw [norm_sub_le, mul_add, near, two, ← le_max_left]
      exact le₂ i
    · simp only [narrow, ne, if_false, sub_zero, map_sub]
      grw [k, le', ← le_max_right]⟩
  refine ((this.fewValues_of_dvd (m := m) (fun i x => ?_) (by simpa only [sum_narrow] using small)).add (hs.map a)).of_eq (by simp)
  rw [← residue_mem_power (le i), map_sub, ← Ideal.Quotient.eq, (eq i x).1]

theorem exists_of_digits (le : ∀ i, m i ≤ n i) (small : S.Small fun i => m i * B.unit - (∑ w, 2 * r i w - 2 * log (M i)))
    (z : ∀ i, Ω i → Digit (Res B (n i)) (M i)) : ∃ a : ∀ i, Ω i → 𝓞 B.E, (Sized S r fun i x => B.emb (a i x)) ∧
      (∀ i x, (z i x).1 - residue B (n i) (a i x) ∈ power B (n i) (m i)) ∧
      S.Close (fun i x => (z i x).2) fun i x => realDigits (M i) (number B σ (n i) (r i) (a i x)).2 := by
  choose b hb using fun i x => residue_surjective B (n i) (z i x).1
  obtain ⟨a, dvd, near⟩ := exists_congruent_sized (S := S) (m := m) (r := fun i => narrow σ (r i) (M i))
    (by simpa only [sum_narrow] using small) b fun i x w => realLift (z i x).2 * (exp (r i w) : ℝ)
  have k : Sized S r fun i x w => realLift (z i x).2 * (exp (r i w) : ℝ) :=
    ⟨_, mild_const 2, fun i x w => norm_mul_le_of_le (norm_realLift_le _) (Complex.norm_of_nonneg (exp_pos _).le).le⟩
  refine ⟨a, (k.sub (near.mono fun i w => sub_le_self _ (by split_ifs <;> positivity))).of_eq fun _ _ => sub_sub_cancel ..,
    fun i x => by rw [← hb, ← map_sub, residue_mem_power (le i)]; exact dvd i x, .symm ⟨?_⟩⟩
  obtain ⟨c, hc, near⟩ := near
  refine (hc.null (M := M) (f := fun i x => (number B σ (n i) (r i) (a i x)).2 - realLift (z i x).2) fun i x => ?_).smallRange_realDigits.of_eq
    fun i x => by rw [eq_sub_iff_add_eq, ← realDigits_add_realLift, sub_add_cancel]
  refine le_of_eq_of_le ?_ ((le_narrow_iff σ).1 (near i x σ))
  rw [← Complex.norm_of_nonneg (exp_pos (r i σ)).le, ← norm_div, norm_sub_rev]
  simp [number, sub_div, exp_neg, inv_mul_eq_div]

theorem isComplement_digitSet (kind : Bool) (le : ∀ i, m i ≤ n i)
    (small : S.Small fun i => |∑ w, 2 * r i w - (bif kind then 0 else 2 * log (M i)) - m i * B.unit|) :
    IsComplement S (fun i => digitSet B σ (n i) (M i) (r i)) fun i => tail (M i) kind (power B (n i) (m i)) := by
  have up := small.mono fun _ => le_abs_self _
  have down := small.mono fun _ => (le_abs_self _).trans (abs_sub_comm ..).le
  have few (Ω : I → Type) (f : ∀ i, Ω i → Digit (Res B (n i)) (M i)) (within : S.Within f fun i => digitSet B σ (n i) (M i) (r i))
      (mem : ∀ i x, f i x ∈ tail (M i) kind (power B (n i) (m i))) : S.HasSmallRange f := by
    obtain ⟨g, close, hg⟩ := within
    choose a ball eq using hg
    obtain rfl : _ = g := funext₂ eq
    have adic : S.HasSmallRange fun i x => Ideal.Quotient.mk (power B (n i) (m i)) (residue B (n i) (a i x)) :=
      (close.symm.few.map fun i z => Ideal.Quotient.mk (power B (n i) (m i)) z.1).of_eq fun i x => by
        rw [Prod.fst_sub, map_sub, Ideal.Quotient.eq_zero_iff_mem.2 (mem i x).1, sub_zero]; rfl
    refine close.fewValues_of_close (Scale.HasSmallRange.map (f := a) ?_ fun i a => dig (M i) (number B σ (n i) (r i) a))
    cases kind
    · exact (sized_of_le ball).fewValues_of_digits σ le up adic ((close.symm.few.map fun _ z => z.2).of_eq fun i x => by
        rw [Prod.snd_sub, show (f i x).2 = 0 from (mem i x).2, sub_zero]; rfl)
    · exact (sized_of_le ball).fewValues_of_digits σ (M := fun _ => 1) le (by simpa using up) adic (Scale.hasSmallRange_of_finite _)
  cases kind
  · obtain ⟨a, ha, mem, close⟩ := exists_of_digits σ le down fun _ z => z
    exact isComplement_of_fewValues (isApprox_digitSet ..)
      (((Scale.Close.refl fun i z => residue B (n i) (a i z)).prod close).within (ha.within_digitSet σ n M)) (fun i z => ⟨mem i z, sub_self _⟩) few
  · obtain ⟨a, ha, mem, -⟩ := exists_of_digits (S := S) σ (M := fun _ => 1) (r := r) le (by simpa using down)
      fun i (z : Digit (Res B (n i)) (M i)) => (z.1, 0)
    exact isComplement_of_fewValues (isApprox_digitSet ..) (ha.within_digitSet σ n M) (fun i z => ⟨mem i z, trivial⟩) few

variable (S n M r) in
structure IsShape : Prop where
  lower : S.Small fun i => 2 * log (M i) - ∑ w, 2 * r i w
  upper : S.Small fun i => ∑ w, 2 * r i w - n i * B.unit

def cutAt (n M : ℕ) (r : InfinitePlace B.E → ℝ) (kind : Bool) : ℕ :=
  min n ⌊(∑ w, 2 * r w - bif kind then 0 else 2 * log M) / B.unit⌋₊

theorem IsShape.small_cutAt (h : IsShape S n M r) (kind : Bool) :
    S.Small fun i => |∑ w, 2 * r i w - (bif kind then 0 else 2 * log (M i)) - cutAt (n i) (M i) (r i) kind * B.unit| :=
  ((h.lower.max h.upper).max (S.small_const B.unit)).mono fun i => by
    have pos := B.unit_pos
    have hM := log_natCast_nonneg (M i)
    have hn : 0 ≤ n i * B.unit := by positivity
    have key (d : ℝ) : d - B.unit ≤ ⌊d / B.unit⌋₊ * B.unit ∧ ⌊d / B.unit⌋₊ * B.unit ≤ max d 0 := by
      refine ⟨by linarith [(div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (d / B.unit))], ?_⟩
      grw [← le_div_iff₀ pos, ← Nat.floor_le (a := max d 0 / B.unit) (by positivity), ← le_max_left]
    rw [cutAt, Nat.cast_min, min_mul_of_nonneg _ _ pos.le]
    have hc : 0 ≤ (bif kind then 0 else 2 * log (M i)) ∧ (bif kind then 0 else 2 * log (M i)) ≤ 2 * log (M i) := by cases kind <;> simpa
    generalize (bif kind then 0 else 2 * log (M i)) = c at *
    specialize key (∑ w, 2 * r i w - c)
    generalize ⌊(∑ w, 2 * r i w - c) / B.unit⌋₊ * B.unit = x, n i * B.unit = y at *
    grind

theorem IsShape.isDigitSet (h : IsShape S n M r) :
    IsDigitSet S (fun i => digitSet B σ (n i) (M i) (r i)) fun kind i => power B (n i) (cutAt (n i) (M i) (r i) kind) :=
  ⟨isApprox_digitSet .., fun kind => isComplement_digitSet σ kind (fun _ => min_le_left ..) (h.small_cutAt kind)⟩

theorem IsShape.small_log_ncard (h : IsShape S n M r) : S.Small fun i => |log (digitSet B σ (n i) (M i) (r i)).ncard - ∑ w, 2 * r i w| :=
  ((((h.isDigitSet σ).complement true).small_log_ncard (h.isDigitSet σ).approx.nonempty).add (h.small_cutAt true)).mono fun i => by
    have : log (tail (M i) true (power B (n i) (cutAt (n i) (M i) (r i) true))).index = cutAt (n i) (M i) (r i) true * B.unit := by
      rw [tail, AddSubgroup.index_prod, cond_true, AddSubgroup.index_top, mul_one]
      exact log_card_quotient_power (min_le_left ..)
    rw [this, cond_true, sub_zero, abs_sub_comm (∑ w, _)]
    exact abs_sub_le ..

theorem IsShape.pull {J : Type} {S' : Scale J} (h : IsShape S n M r) {p : J → I} (hp : ∀ {f}, S.Small f → S'.Small fun j => f (p j)) :
    IsShape S' (fun j => n (p j)) (fun j => M (p j)) fun j => r (p j) := ⟨hp h.lower, hp h.upper⟩

theorem maps_digitSet {r' : I → InfinitePlace B.E → ℝ} {c : ∀ i, Res B (n i) × ℂ} {a : I → 𝓞 B.E} {d : I → ℕ} (pos : ∀ i, 0 < d i)
    (hd : Mild S fun i => d i) (ha : Sized S (fun i w => r' i w - r i w) fun i (_ : Unit) => B.emb (a i))
    (adic : ∀ i, (c i).1 * d i = residue B (n i) (a i))
    (real : ∀ i, M i ≠ 1 → (c i).2 * d i = (exp (r i σ - r' i σ) : ℝ) * B.emb (a i) σ) :
    S.Maps (fun i => scale (c i)) (fun i => digitSet B σ (n i) (M i) (r i)) fun i => digitSet B σ (n i) (M i) (r' i) := by
  have ne i : (d i : ℂ) ≠ 0 := by exact_mod_cast (pos i).ne'
  have one i : 1 ≤ (d i : ℝ) := by exact_mod_cast pos i
  let e i : Res B (n i) × ℂ := ((c i).1, (exp (r i σ - r' i σ) : ℝ) * B.emb (a i) σ / d i)
  have same i : scale (M := M i) (c i) = scale (e i) := by
    by_cases h : M i = 1
    · have : Subsingleton (ZMod (M i)) := ZMod.subsingleton_iff.2 h
      exact funext fun z => Prod.ext rfl (Subsingleton.elim ..)
    · exact congrArg _ (Prod.ext rfl (eq_div_of_mul_eq (ne i) (real i h)))
  have mild : Mild S fun i => ‖(e i).2‖ := let ⟨_, h, le⟩ := ha; h.mono fun i => by
    simp only [e, norm_div, norm_mul, Complex.norm_of_nonneg (exp_pos _).le, Complex.norm_natCast]
    grw [← one, le i () σ, mul_left_comm, ← exp_add]; simp
  simp only [same]
  choose x ball eq using fun i (z : digitSet B σ (n i) (M i) (r i)) => z.2
  have hx : Sized S r fun i z => B.emb (x i z) := sized_of_le ball
  have hd' {Ω : I → Type} : Sized S 0 fun i (_ : Ω i) => (d i : B.Space) := ⟨_, hd, by simp⟩
  obtain ⟨s, few, hs⟩ := exists_fewValues_section <| Sized.few (S := S) (a := fun i z => x i z - (d i : 𝓞 B.E) * B.floor (B.emb (x i z) / (d i : B.Space)))
    ((hd'.mul (sized_sub_floor fun i z => B.emb (x i z) / (d i : B.Space))).of_eq fun i z => by ext; simp [mul_sub, mul_div_cancel₀ _ (ne i)])
    (by simpa using S.small_const 0)
  choose y hy using fun i z => show (d i : 𝓞 B.E) ∣ x i z - x i (s i z) from
    ⟨B.floor (B.emb (x i z) / d i) - B.floor (B.emb (x i (s i z)) / d i), by linear_combination -hs i z⟩
  have hdy : Sized S r fun i z => B.emb (d i * y i z) := (hx.sub (hx.comp s)).of_eq fun _ _ => by rw [← hy, map_sub]
  have hy' : Sized S r fun i z => B.emb (y i z) := let ⟨c, h, le⟩ := hdy; ⟨c, h, fun i z w =>
    (le_mul_of_one_le_left (norm_nonneg _) (one i)).trans (by simpa using le i z w)⟩
  have hay : Sized S r' fun i z => B.emb (a i * y i z) := (((ha.comp fun _ _ => ()).mul hy').mono (by simp)).of_eq (by simp)
  have close := (isAlmostHom_scale mild).close ((isAlmostHom_number σ n M r).close
    (show S.Close x fun i z => d i * y i z from ⟨(few.map x).of_eq fun _ _ => by rw [← hy, sub_sub_cancel]⟩))
  simp only [eq] at close
  refine (close.trans (((hdy.reads σ n M).scale mild).close (hay.reads σ n M) fun i z => Prod.ext ?_ ?_)).within (hay.within_digitSet σ n M)
  · simp [e, number, ← adic, mul_assoc]
  · have := ne i
    simp [e, number, exp_sub, exp_neg]; field_simp

end FontaineMazurTheory.Local.Lattice
