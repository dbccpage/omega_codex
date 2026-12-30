import Gln.GaussianModel.RankTwo.Planes.Matrices.AbsoluteValues

namespace Maass.AllFields
open GaussianFoundations RankTwoForms.Planes Filter Matrix Topology NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι ι' : τ → Type} {x y : τ → Qbar} {n : τ → ℕ} {t : ℝ} {K : Type} [Field K] [NumberField K]
  {Z Z' : Set (Degrees.divisors L).P} {D E V V' : L.Div}

private theorem N_pos (i : τ) : (0 : ℝ) < τ.N i := mod_cast τ.N_pos i

instance : SumClosed (W.SizeOn Z D) where
  congr h e := ⟨h.adm.congr e, fun z m c l => ((h.le z m c l).and e).mono fun _ h => h.2 ▸ h.1, fun n => h.finite ((n.and e).mono fun _ h => h.2 ▸ h.1)⟩
  neg h := ⟨h.adm.neg, by simpa using h.le, by simpa using h.finite⟩
  long_sum {_ s f} p h := by
    have all (q : τ → Qbar → Prop) (k : ∀ x, W.SizeOn Z D x → ∀ᶠ i in τ.𝒰, q i (x i)) : ∀ᶠ i in τ.𝒰, ∀ u ∈ s i, q i (f i u) := by
      by_contra n
      obtain ⟨x, n⟩ := Eventually.choice (r := fun i x => (∃ u ∈ s i, f i u = x) ∧ ¬q i x) (by simpa using τ.𝒰.eventually_not.2 n)
      obtain ⟨i, a, b⟩ := ((k x (h x (n.mono fun _ h => h.1))).and n).exists
      exact b.2 a
    refine ⟨SumClosed.long_sum p fun x e => (h x e).adm, fun z m c l => ?_, fun n => by_contra fun e => ?_⟩
    · obtain ⟨ε, e, l⟩ := exists_pos_mul_lt (sub_pos.2 l) (W.infty.1 z)
      filter_upwards [all (fun i x => W.abs z x ≤ Real.exp ((c - W.infty.1 z * ε) * τ.N i)) fun x h => h.le z m _ (by linarith), p.le_exp e] with i a b
      exact (W.abs_sum_le z b a).trans_eq (congrArg _ (by ring))
    · obtain ⟨i, a, b⟩ := (n.and (all (fun _ x => x = 0) fun x h => by_contra fun n => e (h.finite (τ.𝒰.eventually_not.2 n)))).exists
      exact a (Finset.sum_eq_zero b)

theorem eq_zero_of_inf (d : D ⊓ V = 0) {z} (m : V.1 z ≠ 0) : D.1 z = 0 := by
  have : min (D.1 z) (V.1 z) = 0 := congrArg (·.1 z) d
  grind

namespace SizeOn
theorem congr (h : W.SizeOn Z D x) (e : ∀ᶠ i in τ.𝒰, x i = y i) : W.SizeOn Z D y := SumClosed.congr h e
theorem neg (h : W.SizeOn Z D x) : W.SizeOn Z D fun i => -x i := SumClosed.neg h
theorem add (h : W.SizeOn Z D x) (h' : W.SizeOn Z D y) : W.SizeOn Z D fun i => x i + y i := SumClosed.add h h'
theorem sub (h : W.SizeOn Z D x) (h' : W.SizeOn Z D y) : W.SizeOn Z D fun i => x i - y i := SumClosed.sub h h'

theorem mono_on (h : W.SizeOn Z D x) (s : Z' ⊆ Z) (l : ∀ z ∈ Z', D.1 z ≤ E.1 z) : W.SizeOn Z' E x :=
  ⟨h.adm, fun z m c k => h.le z (s m) c ((l z m).trans_lt k), fun n => (h.finite n).imp fun _ h z m => (h z (s m)).trans (l z m)⟩

theorem mono (h : W.SizeOn Z D x) (l : D ≤ E) : W.SizeOn Z E x := h.mono_on le_rfl fun z _ => l z

theorem on (h : W.Size D x) : W.SizeOn Z D x := h.mono_on le_top fun _ _ => le_rfl

theorem glue {Z'' D'} (h : W.SizeOn Z D x) (h' : W.SizeOn Z' D' x) (l : ∀ z ∈ Z'', z ∈ Z ∧ D.1 z ≤ E.1 z ∨ z ∈ Z' ∧ D'.1 z ≤ E.1 z) : W.SizeOn Z'' E x := by
  refine ⟨h.adm, fun z m c k => (l z m).elim (fun l => h.le z l.1 c (l.2.trans_lt k)) fun l => h'.le z l.1 c (l.2.trans_lt k), fun n => ?_⟩
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (h.finite n) (h'.finite n)
  exact ⟨A ⊓ B, fun z m => (l z m).elim (fun l => (W.rat.divisor_mono inf_le_left z).trans ((a z l.1).trans l.2))
    fun l => (W.rat.divisor_mono inf_le_right z).trans ((b z l.1).trans l.2)⟩

theorem inf (h : W.SizeOn Z D x) (h' : W.SizeOn Z E x) : W.SizeOn Z (D ⊓ E) x :=
  h.glue h' fun z m => (le_total (D.1 z) (E.1 z)).imp (⟨m, le_min le_rfl ·⟩) (⟨m, le_min · le_rfl⟩)

theorem union (h : W.SizeOn Z D x) (h' : W.SizeOn Z' D x) : W.SizeOn (Z ∪ Z') D x := h.glue h' (by simp)

theorem mul (h : W.SizeOn Z D x) (h' : W.SizeOn Z E y) : W.SizeOn Z (D + E) fun i => x i * y i := by
  refine ⟨h.adm.mul h'.adm, fun z m c (l : D.1 z + E.1 z < c) => ?_, fun n => ?_⟩
  · obtain ⟨a, l, k⟩ := exists_between (lt_sub_iff_add_lt.2 l)
    filter_upwards [h.le z m a l, h'.le z m (c - a) (by linarith)] with i h h' using (abs_mul_le_exp h h').trans_eq (congrArg _ (by ring))
  · obtain ⟨A, a⟩ := h.finite (n.mono fun _ => left_ne_zero_of_mul)
    obtain ⟨B, b⟩ := h'.finite (n.mono fun _ => right_ne_zero_of_mul)
    exact ⟨A + B, fun z m => by rw [map_add]; exact add_le_add (a z m) (b z m)⟩

theorem mul_left (h : W.SizeOn Z 0 x) (h' : W.SizeOn Z D y) : W.SizeOn Z D fun i => x i * y i := zero_add D ▸ h.mul h'
theorem mul_right (h : W.SizeOn Z D x) (h' : W.SizeOn Z 0 y) : W.SizeOn Z D fun i => x i * y i := add_zero D ▸ h.mul h'

theorem of_abs (e : K →+* Qbar) {y : τ → K} (a : Adm fun i => e (y i)) (D : Spot K →₀ ℝ)
    (h : ∀ v, (∃ z ∈ Z, ((W.wide e).div v).1 z ≠ 0) → ∀ c > D v, ∀ᶠ i in τ.𝒰, Spot.abs v (y i) ≤ Real.exp (c * τ.N i)) :
    W.SizeOn Z ((W.wide e).divisor D) fun i => e (y i) := by
  refine ⟨a, fun z m c l => ?_, fun _ => (W.exists_rat_le e D).imp fun _ h z _ => h z⟩
  obtain ⟨v, p⟩ := (W.wide e).exists_place z
  by_cases t : ((W.wide e).div v).1 z = 0
  · simp only [abs_le_exp, size_eq, p, t, mul_zero] at l ⊢
    exact .of_forall fun _ _ => by positivity
  · simpa only [abs_le_iff t, mul_div_right_comm] using h v ⟨z, m, t⟩ _ ((lt_div_iff₀ (((W.wide e).div_nonneg v z).lt_of_ne' t)).2 (p D ▸ l))

theorem pow (c : Qbar) (h : (Width.N τ).Ratio n t) : W.SizeOn Z (t • W.size c) fun i => c ^ n i := by
  refine ⟨.pow c (.of_ratio h), fun z _ d l => ((h.mul_const ((W.size c).1 z)).eventually_le_const l).mono fun i l => ?_, fun _ => ?_⟩
  · exact (W.abs_pow_le ..).trans (Real.exp_le_exp.2 ((div_le_iff₀ (N_pos i)).1 (by rwa [mul_div_right_comm])))
  · obtain ⟨k, m⟩ := Motives.Fields.exists_mem_layer c
    obtain ⟨E, h⟩ := W.exists_rat_le (algebraMap (Motives.Fields.layer k) _) (t • Logs.logs ⟨c, m⟩)
    rw [map_smul, ← size_eq] at h; exact ⟨E, fun z _ => h z⟩

theorem const (c : Qbar) : W.SizeOn Z 0 fun _ => c := by simpa using pow (W := W) (Z := Z) c (Width.ratio_const _ 1)

theorem pow_le (c : Qbar) {k : τ → ℕ} (h : (Width.N τ).Ratio n t) (l : ∀ᶠ i in τ.𝒰, k i ≤ n i) : W.SizeOn Z (t • (W.size c ⊔ 0)) fun i => c ^ k i :=
  let ⟨_, r⟩ := ((Short.of_ratio h).mono l).exists_ratio
  (pow c r).mono fun _ => (mul_le_mul_of_nonneg_left (le_max_left _ 0) (Width.ratio_nonneg _ r)).trans (mul_le_mul_of_nonneg_right (Width.ratio_le _ r h l) (le_max_right ..))

theorem of_house (e : K →+* Qbar) {y : τ → K} (h : ∀ c > t, ∀ᶠ i in τ.𝒰, IsIntegral ℤ (y i) ∧ house (y i) ≤ Real.exp (c * τ.N i)) :
    W.SizeOn Z (t • W.infty) fun i => e (y i) := by
  refine ⟨.of_admissible e (Adic.Below.of_isIntegral ((h _ (lt_add_one t)).mono fun _ h _ _ => h)).admissible, fun z _ c l => ?_,
    fun _ => ⟨.single none t, by simp [infty]⟩⟩
  obtain ⟨d, k, l⟩ := ((continuous_mul_const (W.infty.1 z)).continuousAt.eventually_lt_const l).exists_gt
  refine (h d k).mono fun i h => (W.abs_le_exp ..).2 fun n => (W.size_le_house e h.1 z).trans ((mul_le_mul_of_nonneg_right
    ((Real.log_le_iff_le_exp (norm_pos_iff.2 (by simpa using n))).2 h.2) (W.infty_nonneg z)).trans ?_)
  rw [mul_right_comm]; gcongr

theorem of_conj (K : Subfield Qbar) [NumberField K] {c : ℝ}
    (h : ∀ᶠ i in τ.𝒰, x i ∈ K ∧ IsIntegral ℤ (x i) ∧ ∀ σ : Qbar →+* ℂ, ‖σ (x i)‖ ≤ Real.exp (c * τ.N i)) : W.SizeOn Z (c • W.infty) x := by
  obtain ⟨y, e⟩ := (h.mono fun i h => (⟨⟨_, h.1⟩, rfl⟩ : ∃ y, K.subtype y = x i)).choice
  refine (of_house K.subtype fun d l => (h.and e).mono fun i ⟨h, e⟩ => ?_).congr e
  rw [← e] at h
  exact ⟨(isIntegral_algHom_iff K.subtype.toIntAlgHom K.subtype.injective).1 h.2.1, (house_le_of_conj _ (Real.exp_nonneg _) h.2.2).trans (by gcongr)⟩

theorem of_int {k : τ → ℤ} (h : ∀ c > t, ∀ᶠ i in τ.𝒰, |(k i : ℝ)| ≤ Real.exp (c * τ.N i)) : W.SizeOn Z (t • W.infty) fun i => k i := by
  simpa using of_house (W := W) (Z := Z) (Rat.castHom _) (y := fun i => k i) fun c l => (h c l).mono fun _ h => ⟨isIntegral_intCast _, by simpa⟩

theorem int {k : τ → ℤ} {c : ℝ} (p : 0 < c) (h : (Width.N τ).Ratio n t) (l : ∀ᶠ i in τ.𝒰, |(k i : ℝ)| ≤ c ^ n i) :
    W.SizeOn Z ((t * Real.log c) • W.infty) fun i => k i := of_int fun d k => by
  filter_upwards [l, (h.mul_const _).eventually_le_const k] with i l k
  exact l.trans (Real.le_exp_of_log_le (by rwa [Real.log_pow, ← div_le_iff₀ (N_pos i), mul_div_right_comm]))

theorem choose {m : τ → ℕ} (h : (Width.N τ).Ratio n t) (l : ∀ᶠ i in τ.𝒰, m i ≤ n i) (k : τ → ℕ) :
    W.SizeOn Z ((t * Real.log 2) • W.infty) fun i => (m i).choose (k i) := by
  simpa using int (W := W) (Z := Z) (k := fun i => (m i).choose (k i)) two_pos h (l.mono fun _ l => mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos l))

theorem integral (h : W.Size D x) (d : D ⊓ V = 0) : W.Integral V x := h.mono_on le_top fun _ m => (eq_zero_of_inf d m).le

theorem of_le (h : W.SizeAt V D x) (p : 0 ≤ V') (l : V' ≤ V) : W.SizeAt V' D x :=
  h.mono_on (fun z m => (((p z).lt_of_ne' m).trans_le (l z)).ne') fun _ _ => le_rfl

theorem of_le_smul {c : ℝ} (h : W.SizeAt V D x) (p : 0 ≤ V') (l : V' ≤ c • V) : W.SizeAt V' D x :=
  of_le (V := c • V) (h.mono_on (fun _ m => right_ne_zero_of_mul m) fun _ _ => le_rfl) p l

theorem vanishes_of_le (h : W.Vanishes V x) (p : 0 ≤ V') (l : V' ≤ V) : W.Vanishes V' x := (h.of_le p l).mono (neg_le_neg l)

theorem integral_of_vanishes (h : W.Vanishes V x) (p : 0 ≤ V) : W.Integral V x := h.mono (neg_nonpos.2 p)

end SizeOn

instance : RingClosed (W.SizeOn Z 0) := ⟨.const 1, .mul_left⟩

theorem integral_of_isIntegral (d : W.infty ⊓ V = 0) (a : Adm x) (h : ∀ᶠ i in τ.𝒰, IsIntegral ℤ (x i)) : W.Integral V x :=
  ⟨a, fun z m _ l => h.mono fun i h => (W.abs_le_exp ..).2 fun _ => (W.size_nonpos z _ h (eq_zero_of_inf d m)).trans (mul_pos l (N_pos i)).le, fun _ => ⟨0, by simp⟩⟩

theorem integral_pow {c : Qbar} (d : (W.size c ⊔ 0) ⊓ V = 0) (h : Short n) : W.Integral V fun i => c ^ n i :=
  (SizeOn.pow_le c h.exists_ratio.choose_spec (.of_forall fun _ => le_rfl)).mono_on le_rfl fun _ m => (mul_eq_zero_of_right _ (eq_zero_of_inf d m)).le

theorem infty_inf_of_le {α : Type} {S : Finset α} {U : α → L.Div} {d : α → ℝ} (h : ∀ a, W.infty ⊓ U a = 0) (p : 0 ≤ V) (l : V ≤ ∑ a ∈ S, d a • U a) :
    W.infty ⊓ V = 0 := Subtype.ext <| funext fun z => le_antisymm (by
  by_cases e : W.infty.1 z = 0
  · exact (min_le_left ..).trans e.le
  · exact (min_le_right ..).trans (by simpa [fun a => eq_zero_of_inf ((inf_comm ..).trans (h a)) e] using l z)) (le_min (W.infty_nonneg z) (p z))

theorem infty_inf_of_le_prime {p} {c : ℝ} (z : 0 ≤ V) (l : V ≤ c • W.splitting.div p) : W.infty ⊓ V = 0 :=
  infty_inf_of_le (S := {p}) (d := fun _ => c) W.infty_inf_div z (by rwa [Finset.sum_singleton])

theorem vanishes_prime_pow (p : Nat.Primes) (h : (Width.N τ).Ratio n t) (z : 0 ≤ V) (l : V ≤ (t * Real.log p) • W.splitting.div p) :
    W.Vanishes V fun i => ((p : ℕ) : Qbar) ^ n i := (SizeOn.pow _ h).mono_on le_rfl fun w m => by
  simpa [size_prime, eq_zero_of_inf (infty_inf_of_le_prime z l) m, mul_assoc] using l w

theorem vanishes_of_dvd (p : Nat.Primes) (h : (Width.N τ).Ratio n t) (z : 0 ≤ V) (l : V ≤ (t * Real.log p) • W.splitting.div p) (a : Adm x)
    (d : ∀ᶠ i in τ.𝒰, ∃ y, IsIntegral ℤ y ∧ x i = ((p : ℕ) : Qbar) ^ n i * y) : W.Vanishes V x := by
  simpa [p.2.ne_zero] using (vanishes_prime_pow p h z l).mul_right (integral_of_isIntegral (infty_inf_of_le_prime z l)
    ((Adm.pow ((p : ℕ) : Qbar)⁻¹ (.of_ratio h)).mul a) (d.mono fun i ⟨y, h, e⟩ => by simpa [e, p.2.ne_zero]))

private theorem at_primes (e : K →+* Qbar) {y : τ → K} (a : Adm fun i => e (y i)) {S : Finset (HeightOneSpectrum (𝓞 K))} {d f : HeightOneSpectrum (𝓞 K) → ℝ}
    (z : 0 ≤ V) (l : V ≤ ∑ 𝔭 ∈ S, d 𝔭 • (W.wide e).div (some 𝔭)) (h : ∀ 𝔭 ∈ S, ∀ c > f 𝔭, ∀ᶠ i in τ.𝒰, Spot.abs (some 𝔭) (y i) ≤ Real.exp (c * τ.N i)) :
    W.SizeAt V (∑ 𝔭 ∈ S, f 𝔭 • (W.wide e).div (some 𝔭)) fun i => e (y i) := by
  classical
  have eq (f : _ → ℝ) : ∑ 𝔭 ∈ S, f 𝔭 • (W.wide e).div (some 𝔭) = (W.wide e).divisor (∑ 𝔭 ∈ S, .single (some 𝔭) (f 𝔭)) := by simp
  rw [eq] at l ⊢
  refine .of_abs e a _ fun v ⟨w, m, t⟩ => ?_
  have := left_ne_zero_of_mul (divisor_apply t _ ▸ ((z w).lt_of_ne' m).trans_le (l w)).ne'
  obtain _ | 𝔭 := v <;> simp [Finsupp.single_apply] at this
  simpa [Finsupp.single_apply, this.1] using h 𝔭 this.1

theorem vanishes_of_abs (e : K →+* Qbar) {y : τ → K} (a : Adm fun i => e (y i)) {S : Finset (HeightOneSpectrum (𝓞 K))} {d : HeightOneSpectrum (𝓞 K) → ℝ}
    (z : 0 ≤ V) (l : V ≤ ∑ 𝔭 ∈ S, d 𝔭 • (W.wide e).div (some 𝔭))
    (h : ∀ 𝔭 ∈ S, ∀ c > -d 𝔭, ∀ᶠ i in τ.𝒰, Spot.abs (some 𝔭) (y i) ≤ Real.exp (c * τ.N i)) : W.Vanishes V fun i => e (y i) :=
  (at_primes e a z l h).mono fun w => by simpa using l w

theorem integral_of_abs (e : K →+* Qbar) {y : τ → K} (a : Adm fun i => e (y i)) {S : Finset (HeightOneSpectrum (𝓞 K))} {d : HeightOneSpectrum (𝓞 K) → ℝ}
    (z : 0 ≤ V) (l : V ≤ ∑ 𝔭 ∈ S, d 𝔭 • (W.wide e).div (some 𝔭))
    (h : ∀ 𝔭 ∈ S, ∀ c > 0, ∀ᶠ i in τ.𝒰, Spot.abs (some 𝔭) (y i) ≤ Real.exp (c * τ.N i)) : W.Integral V fun i => e (y i) := by
  simpa using at_primes e a z l h

theorem exists_sizeLe (e : K →+* Qbar) {b : ∀ i, Matrix (ι' i) (ι i) K} (a : Adic.Admissible b) (h : Entries (W.SizeOn Z D) fun i => (b i).map e) :
    (∀ᶠ i in τ.𝒰, b i = 0) ∨ ∃ E, Adic.SizeLe b E ∧ ∀ z ∈ Z, ((W.wide e).divisor E).1 z ≤ D.1 z := by
  have all (q : τ → K → Prop) (k : ∀ y : τ → K, (W.SizeOn Z D fun i => e (y i)) → ∀ᶠ i in τ.𝒰, q i (y i)) : ∀ᶠ i in τ.𝒰, ∀ u v, q i (b i u v) := by
    by_contra n
    obtain ⟨y, n⟩ := Eventually.choice (r := fun i y => (∃ u v, e (b i u v) = e y) ∧ ¬q i y) ((τ.𝒰.eventually_not.2 n).mono (by grind))
    obtain ⟨i, a, b⟩ := ((k y (h (n.mono fun _ h => h.1))).and n).exists
    exact b.2 a
  by_cases f : ∃ E, ∀ z ∈ Z, (W.rat.divisor E).1 z ≤ D.1 z
  swap; · exact .inl ((all (fun _ y => y = 0) fun y h => by simpa using mt h.finite f).mono fun _ => Matrix.ext)
  obtain ⟨A, low⟩ : ∃ A, ∀ z ∈ Z, ((W.wide e).divisor A).1 z ≤ D.1 z :=
    f.imp' (Adic.liftSize (Rat.castHom K)) fun _ => by rw [divisor_liftSize, Subsingleton.elim (e.comp _) (Rat.castHom _)]; exact id
  obtain ⟨B, -, s⟩ := a.exists_sizeLe
  have pos {v z} (t : ((W.wide e).div v).1 z ≠ 0) : 0 < ((W.wide e).div v).1 z := ((W.wide e).div_nonneg v z).lt_of_ne' t
  let T (v) := insert (B v) {c | ∃ z ∈ Z, ((W.wide e).div v).1 z ≠ 0 ∧ D.1 z / ((W.wide e).div v).1 z = c}
  have bound (v) : min (A v) (B v) ∈ lowerBounds (T v) := by
    rintro _ (rfl | ⟨z, m, t, rfl⟩)
    exacts [min_le_right .., min_le_of_left_le ((le_div_iff₀ (pos t)).2 (divisor_apply t A ▸ low z m))]
  have le {v c} (m : c ∈ T v) : sInf (T v) ≤ c := csInf_le ⟨_, bound v⟩ m
  classical
  refine .inr ⟨.onFinset (A.support ∪ B.support) (fun v => sInf (T v)) fun v => ?_, fun v c l => ?_, fun z m => ?_⟩
  · have := le (Set.mem_insert (B v) _); have := le_csInf (Set.insert_nonempty ..) (bound v)
    grind
  · obtain ⟨_, rfl | ⟨z, m, t, rfl⟩, l⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty ..) l
    · exact s v c l
    · exact all (fun i y => v.abs y ≤ _) fun y h => by simpa [abs_le_iff t, mul_right_comm c, t] using h.le z m _ ((div_lt_iff₀ (pos t)).1 l)
  · obtain ⟨v, p⟩ := (W.wide e).exists_place z
    by_cases t : ((W.wide e).div v).1 z = 0
    · simpa only [p, t, mul_zero] using low z m
    · rw [p, ← le_div_iff₀ (pos t)]; exact le (.inr ⟨z, m, t, rfl⟩)

theorem entries_of_sizeLe (e : K →+* Qbar) {b : ∀ i, Matrix (ι' i) (ι i) K} (a : Adic.Admissible b) {D} (s : Adic.SizeLe b D) :
    Entries (W.SizeOn Z ((W.wide e).divisor D)) fun i => (b i).map e := fun x k => by
  obtain ⟨y, h⟩ := (k.mono fun i ⟨u, v, k⟩ => (⟨_, k, u, v, rfl⟩ : ∃ y, e y = x i ∧ ∃ u v, b i u v = y)).choice
  exact (SizeOn.of_abs e ((Entries.of_admissible e a k).congr (h.mono fun _ h => h.1.symm)) D fun w _ c l =>
    ((s w c l).and h).mono fun _ ⟨s, _, u, v, h⟩ => h ▸ s u v).congr (h.mono fun _ h => h.1)

theorem _root_.RankTwoForms.Planes.Entries.exists_size {a : ∀ i, Matrix (ι' i) (ι i) Qbar} (h : Entries (W.SizeOn Z D) a) :
    ∃ E, (∀ z ∈ Z, E.1 z ≤ D.1 z) ∧ Entries (W.Size E) a ∧ ∀ {L' : Lin} [World L'] (φ : Ext L L'), Entries ((W.map φ).Size (φ.div E)) a := by
  obtain ⟨K, _, _, e, b, m, k⟩ := (h.mono fun _ h => h.adm).exists_admissible
  have k' := k.mono fun _ => Eq.symm
  obtain z | ⟨E, s, l⟩ := exists_sizeLe e m (h.congr k)
  · have : ∀ᶠ i in τ.𝒰, 0 = a i := (k.and z).mono fun _ h => by simp [h]
    exact ⟨D, fun _ _ => le_rfl, Entries.zero.congr this, fun _ => Entries.zero.congr this⟩
  · exact ⟨_, l, (entries_of_sizeLe e m s).congr k', fun φ => Wide.map_divisor (W.wide e) φ E ▸ (entries_of_sizeLe (W := W.map φ) e m s).congr k'⟩

theorem _root_.RankTwoForms.Planes.Entries.adm {a : ∀ i, Matrix (ι' i) (ι i) Qbar} (h : Entries (W.SizeOn Z D) a) : Entries Adm a := h.mono fun _ h => h.adm

variable (W) in
theorem exists_size {a : ∀ i, Matrix (ι' i) (ι i) Qbar} (h : Entries Adm a) : ∃ D ≥ 0, Entries (W.Size (W.rat.divisor D)) a := by
  obtain ⟨K, _, _, e, b, m, k⟩ := h.exists_admissible
  obtain ⟨D, -, s⟩ := m.exists_sizeLe
  obtain ⟨E, l⟩ := W.exists_rat_le e (-D)
  exact ⟨-E ⊔ 0, le_sup_right, ((entries_of_sizeLe e m s).congr (k.mono fun _ => Eq.symm)).mono fun _ h =>
    h.mono (.trans (by simpa [le_neg] using l) (W.rat.divisor_mono le_sup_left))⟩

variable {L' : Lin} [World L'] (φ : Ext L L')

theorem infty_map : (W.map φ).infty = φ.div W.infty := rfl

private theorem single {P} [SumClosed P] : Entries P (fun i => .of fun _ _ : Unit => x i) ↔ P x := ⟨(·.entry 0 0), (.of_eq · (by simp))⟩

theorem SizeOn.map (h : W.Size D x) : (W.map φ).Size (φ.div D) x :=
  let ⟨_, l, _, h⟩ := (single.2 h).exists_size
  (single.1 (h φ)).mono (by simpa using φ.div_nonneg (sub_nonneg.2 fun z => l z trivial))

theorem SizeOn.map_at (h : W.SizeAt V D x) (p : 0 ≤ V) : (W.map φ).SizeAt (φ.div V) (φ.div D) x := by
  obtain ⟨E, l, -, h⟩ := (single.2 h).exists_size
  have : ((E - D) ⊔ 0) ⊓ V = 0 := Subtype.ext <| funext fun z => by
    have : 0 ≤ V.1 z := p z
    have : V.1 z ≠ 0 → _ := l z
    change min (max (E.1 z - D.1 z) 0) (V.1 z) = 0; grind
  replace := congrArg φ.div this
  rw [φ.div_inf, φ.div_sup, map_sub, map_zero] at this
  exact (single.1 (h φ)).mono_on le_top fun z m => sub_nonpos.1 (max_eq_right_iff.1 (eq_zero_of_inf this m))

theorem SizeOn.map_integral (h : W.Integral V x) (p : 0 ≤ V) : (W.map φ).Integral (φ.div V) x := by simpa using h.map_at φ p
theorem SizeOn.map_vanishes (h : W.Vanishes V x) (p : 0 ≤ V) : (W.map φ).Vanishes (φ.div V) x := by simpa using h.map_at φ p

end Maass.AllFields
