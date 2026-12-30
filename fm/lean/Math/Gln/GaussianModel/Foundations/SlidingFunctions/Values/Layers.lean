import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Cell

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window log_prime_pos locDist)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {v : L.Place} {s d Δ a h u x y P : ℝ}
  {ω : PrimePlace L} {X : L.Sub Unit}

theorem Nearly.of_meanLE {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {c ε : ℝ} (h : Marks.MeanLE μ a f)
    (n : ∀ x, 0 ≤ f x) (p : 0 < c) (l : a ≤ c * ε) : Nearly μ ε (f · ≤ c) :=
  let ⟨_, i, j, k⟩ := h; (Nearly.of_integral i (k.mono fun x => (n x).trans) p (j.trans l)).mono_ae le_rfl (k.mono fun _ => le_trans)

theorem exc_redAt_le_exc_redAt_of_le (r : RegularPlace v) (p : 0 < s) (l : s ≤ d) (X Y : L.Sub Unit) :
    exc (redAt v s X) (redAt v s Y) ≤ exc (redAt v d X) (redAt v d Y) := by
  have := Integers.monotone_locDist v X Y l
  simpa [r.locDist_eq p, r.locDist_eq (p.trans_le l), dist_eq_two_mul_excess] using this

theorem excess_redAt_le (v a) (X Y : L.Sub Unit) : exc (redAt v a X) (redAt v a Y) ≤ exc X Y := by
  simpa [exc] using rk_mono ((redAt v a).sup_le X Y)

theorem thick_eq (h ξ) (ω : PrimePlace L) : D.thick h ξ ω = h * D.thick 1 ξ ω := by simp [PrimeDivisors.thick, mul_assoc]

theorem layer_step {A A₁ A₂ B : L.Sub Unit} {W : (Loc v Δ).Sub Unit} (r : RegularPlace v) (p : 0 < s) (sd : s ≤ d) (dΔ : d ≤ Δ) (x : X ≤ A) (b : B ≤ A)
    (a : A₂ ≤ A) (one : ReductionLE v s A₁ B) (two : ReductionLE v d A₂ B) (xw : redAt v Δ X ≤ W) (bw : redAt v Δ B ≤ W) :
    Δ * exc (redAt v Δ A) W + d * (exc (redAt v s X) (redAt v s A₁) - (rk B - rk A₁)) ≤
      Δ * exc (redAt v Δ A₂) W + Δ * (rk A - rk (redAt v Δ A₂ ⊔ redAt v Δ B)) := by
  have q := p.trans_le sd
  have e₁ := mul_excess_layerAt_le v (.lower q dΔ) (redAt v Δ X) (redAt v Δ A₂ ⊔ redAt v Δ B)
  simp only [lower_sup, layerAt_redAt, sup_of_le_right (two.le r q)] at e₁
  have e₂ := excess_triangle₄ (redAt v s X) (redAt v s B) (redAt v s A₁)
  grw [excess_of_ge₂ (one.le r p), exc_redAt_le_exc_redAt_of_le r p sd X B, Spec.rk_eq, Spec.rk_eq] at e₂
  have e₃ := excess_triangle₄ (redAt v Δ A) (redAt v Δ X ⊔ (redAt v Δ A₂ ⊔ redAt v Δ B)) W
  grw [excess_sup_le₂, excess_sup_le₂, excess_eq_zero₂.2 xw, excess_eq_zero₂.2 bw,
    excess_of_ge₂ (sup_le ((redAt v Δ).mono x) (sup_le ((redAt v Δ).mono a) ((redAt v Δ).mono b))), Spec.rk_eq] at e₃
  have := q.trans_le dΔ
  grw [e₂, e₃, add_sub_cancel_right, e₁]; unfold exc; linarith

namespace Stage
variable {A : Stage D Z}

theorem At.corank_le (o : A.At ω) (p : 0 ≤ y) (l : y ≤ A.R) (q : 0 ≤ u) (k : u ≤ A.R) (n : 0 < a) (z) :
    a * (1 - rk (redAt ω.2 a (A.K y z) ⊔ redAt ω.2 a (A.K' u (z * A.C.frob ω)))) ≤ D.thick y (Z.pos z - A.t) ω * (1 + 2 * A.ι) * (u * A.μ') := by
  have f := A.isOpen_outer p z; have g := A.isOpen_inner q (z * A.C.frob ω)
  have e (x) : Z.shift (z * A.C.frob ω) (u • A.inner) (x * A.C.frob (ω.1, ω.2)) = u * A.inner (x * z⁻¹) := by
    change u * _ = _; rw [Prod.mk.eta, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  have m {x} (s : 0 < A.outer (x * z⁻¹)) : Z.pos x ∈ Icc (Z.pos z - A.t) (Z.pos z - A.t + A.ι) := by
    have := A.pos_mem s; simp at this; constructor <;> linarith
  have s : Icc (Z.pos z - A.t) (Z.pos z - A.t + A.ι) ⊆ Icc (Z.pos z - A.t) (Z.pos z - A.t + 1 / 2) := by gcongr; linarith [A.ι_small]
  have c := o.sharp.corank_le (w := A.w) f g (by
    have := Rules.mass_sup_add_inf f.profile g.profile; simp only [Rules.mass_shift, Rules.mass_smul] at this
    linarith [Rules.mass_nonneg (f.inf g).profile, A.mul_outer_le_one l, A.mul_inner_le_one k, A.four_le_w]) o.regular
    (fun x i => s (m (pos_of_mul_pos_right i p))) (fun x i => s (m ((pos_of_mul_pos_right (e x ▸ i) q).trans_le (A.inner_le _)))) n
  have i : ∫ x, Z.exp x * Z.shift z (y • A.outer) x * (u * A.inner (x * z⁻¹)) ≤ exp (Z.pos z - A.t + A.ι) * y * mass (Z.shift z (u • A.inner)) := by
    rw [mass, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (mul_nonneg (Z.exp_pos x).le (f.nonneg x)) ((A.isOpen_inner q z).nonneg x))
      ((A.isOpen_inner q z).profile.integrable.const_mul _) (.of_forall fun x => ?_)
    change exp _ * (y * _) * _ ≤ _ * (u * _)
    obtain j | j := (A.open_inner.nonneg (x * z⁻¹)).eq_or_lt
    · simp [← j]
    · have : 0 < A.inner (x * z⁻¹) := j
      rw [A.outer_eq j, mul_one]; gcongr; exact (m (j.trans_le (A.inner_le _))).2
  have := o.pos; have := log_prime_pos ω.1; have := A.w_pos; have := A.mass_pos
  simp only [e] at c
  grw [i, Rules.mass_shift, Rules.mass_smul, exp_add, A.exp_ι, mul_assoc] at c
  exact le_of_mul_le_mul_left (c.trans_eq (by unfold PrimeDivisors.thick μ'; field_simp)) A.w_pos

theorem At.step (o : A.At ω) (z) (X : L.Sub Unit) (px : 0 ≤ x) (pu : 0 ≤ u) (ua : u < a) (ay : a ≤ y) (yh : y ≤ h) (l : x + y ≤ A.R) :
    letI r (h) := redAt ω.2 (D.thick h (Z.pos z - A.t) ω)
    h * exc (r h (A.K x z)) (r h X ⊔ r h (A.K' u (z * A.C.frob ω))) +
      (y - u) * (exc (r (a - u) (X ⊓ A.K x z)) (r (a - u) (A.K (x + a) z)) - (a * A.μ - u * A.μ')) ≤
        h * exc (r h (A.K (x + y) z)) (r h X ⊔ r h (A.K' u (z * A.C.frob ω))) + y * (1 + 2 * A.ι) * (u * A.μ') := by
  have f := A.isOpen_outer px z; have g := A.isOpen_inner pu (z * A.C.frob ω)
  have xR : x ≤ A.R := by linarith
  have uR : u ≤ A.R := by linarith
  have ph := Marks.thick_pos o.1 (h := h) (by linarith) (Z.pos z - A.t)
  have m : mass (Z.shift z (x • A.outer) + Z.shift (z * A.C.frob ω) (u • A.inner)) = x * mass A.outer + u * mass A.inner := by
    simp [Rules.mass_add f.profile g.profile]
  have w : _ < (A.w : ℝ) := m.trans_lt (by linarith [A.mul_outer_le_one xR, A.mul_inner_le_one uR, A.four_le_w])
  obtain ⟨B, rB, b₁, b₂, same⟩ : ∃ B, rk B = 1 - x * A.μ - u * A.μ' ∧ B ≤ A.K x z ∧ B ≤ A.K' u (z * A.C.frob ω) ∧ ∀ c ∈ Icc 0 y, ∀ d > 0,
      locDist ω.2 d (A.K (x + c) z) B = locDist ω.2 d (A.K c z) (A.K' u (z * A.C.frob ω)) := by
    refine ⟨_, (A.C.rk_K (f.add g) w).trans (by rw [m, μ, μ']; ring), A.C.K_anti f (f.add g) w (le_add_of_nonneg_right g.nonneg),
      A.C.K_anti g (f.add g) w (le_add_of_nonneg_left f.nonneg), fun c k d p => ?_⟩
    have j := A.isOpen_outer k.1 z
    rw [K, _root_.add_smul]
    refine o.sharp.locDist_add (χ := Z.shift z (x • A.outer)) (φ := Z.shift z (c • A.outer)) j g f ?_ p
    have := Rules.mass_sup_add_inf j.profile g.profile; simp only [Rules.mass_shift, Rules.mass_smul] at this ⊢
    linarith [Rules.mass_nonneg (j.inf g).profile, A.mul_outer_le_one (h := x + c) (by linarith [k.2]), A.mul_inner_le_one uR, A.four_le_w]
  have cross (c) (p : u < c) (k : c ≤ y) : ReductionLE ω.2 (D.thick (c - u) (Z.pos z - A.t) ω) (A.K (x + c) z) B := by
    have := o.crosses (h := c) pu (sub_pos.2 p) (by simp) (by linarith) z 1
    rw [pow_one] at this
    rw [ReductionLE, same c ⟨by linarith, k⟩ _ (Marks.thick_pos o.1 (sub_pos.2 p) _), this, rB, A.rk_K, A.rk_K, A.rk_K'] <;> linarith
  have key := layer_step (X := X ⊓ A.K x z) (W := redAt ω.2 (D.thick h (Z.pos z - A.t) ω) X ⊔ redAt _ _ (A.K' u (z * A.C.frob ω))) o.regular
    (Marks.thick_pos o.1 (sub_pos.2 ua) _) (Marks.thick_le o.1 (by linarith) (by linarith) le_rfl) (Marks.thick_le o.1 (by linarith) (by linarith) le_rfl)
    inf_le_right b₁ (A.K_anti px (by linarith) l z) (cross a ua ay) (cross y (by linarith) le_rfl)
    (le_sup_of_le_left ((redAt _ _).mono inf_le_left)) (le_sup_of_le_right ((redAt _ _).mono b₂))
  have e := same y ⟨by linarith, le_rfl⟩ _ ph
  simp only [o.regular.locDist_eq ph, dist_eq_two_mul_excess, exc, Spec.rk_eq] at e
  rw [rB, A.rk_K (by linarith) l, A.rk_K (by linarith) (by linarith), A.rk_K' pu uR] at e
  have c := o.corank_le (y := y) (by linarith) (by linarith) pu uR ph z
  rw [rB, A.rk_K px xR, A.rk_K (h := x + a) (by linarith) (by linarith)] at key
  refine le_of_mul_le_mul_left ?_ (Marks.thick_pos o.1 one_pos (Z.pos z - A.t))
  generalize exc (redAt ω.2 (D.thick h _ ω) (A.K x z)) _ = c₁, exc (redAt ω.2 (D.thick h _ ω) (A.K (x + y) z)) _ = c₂,
    rk (redAt ω.2 (D.thick h _ ω) (A.K (x + y) z) ⊔ redAt _ _ B) = r₁, rk (redAt ω.2 (D.thick h _ ω) (A.K y z) ⊔ _) = r₂ at key e c ⊢
  rw [show 1 - x * A.μ - r₁ = 1 - r₂ by linarith] at key
  grw [c, thick_eq h, thick_eq y, thick_eq (y - u)] at key; linarith

variable (A) in
def probe (h : ℝ) : ℝ := h / A.R ^ 2 - h / A.R ^ 3

theorem testHeight_mem_Ico (p : 0 < h) : A.probe h ∈ Ico (h / A.R ^ 2 / 2) (h / A.R ^ 2) := by
  have := A.R_pos; exact ⟨by unfold probe; field_simp; linarith [A.big], sub_lt_self _ (by positivity)⟩

theorem probe_pos_of_pos (p : 0 < h) : 0 < A.probe h := lt_of_lt_of_le (by have := A.R_pos; positivity) (testHeight_mem_Ico p).1

theorem probe_le_inv (p : 0 < h) (l : h ≤ A.R) : A.probe h ≤ A.R⁻¹ := by have := A.R_pos; grw [(testHeight_mem_Ico p).2.le, l]; field_simp; rfl

theorem rank_kernel_probe (p : 0 < h) (l : h ≤ A.R) (z) : rk (A.K' (A.probe h) z) = 1 - A.probe h * A.μ' :=
  A.rk_K' (probe_pos_of_pos p).le (by linarith [probe_le_inv p l, A.inv_le, A.small, A.big]) z

theorem At.le_image (o : A.At ω) (z) (p : 0 < h) (l : 2 * h ≤ A.R) :
    letI r (h) := redAt ω.2 (D.thick h (Z.pos z - A.t) ω)
    letI K (i : ℕ) := A.K (i * (h / A.R ^ 2)) z
    ∑ i ∈ .range (⌊A.R⌋₊ ^ 2 + 1), (exc (X ⊓ K i) (K (i + 1)) - exc (r (h / A.R ^ 3) (X ⊓ K i)) (r _ (K (i + 1)))) ≤ A.R * (A.probe h * A.μ') →
      share (A.K h z) X ≤ share (r h (A.K' (A.probe h) (z * A.C.frob ω))) (r h X) + 9 * A.ε := by
  obtain ⟨n, hn⟩ := A.whole
  have pR := A.R_pos; have big := A.big; have pu := A.probe_pos_of_pos p; have pμ := A.μ'_pos; have pε := A.ε_pos
  have hR : h ≤ A.R := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = h / A.R ^ 2 := ⟨_, rfl⟩
  have pa : 0 < a := by rw [ha]; positivity
  have eh : h = A.R ^ 2 * a := by rw [ha]; field_simp
  have ua : A.probe h < a := ha ▸ (testHeight_mem_Ico p).2
  have top {x} (k : x ≤ A.R ^ 2 + 1 + A.R) : x * a ≤ A.R := by grw [k, show A.R ^ 2 + 1 + A.R ≤ 2 * A.R ^ 2 by nlinarith]; linarith
  rw [show h / A.R ^ 3 = a - A.probe h by simp [probe, ha], ← ha, show ⌊A.R⌋₊ = n by simp [hn], Finset.sum_sub_distrib]
  set K' := A.K' (A.probe h) (z * A.C.frob ω)
  let r := redAt ω.2 (D.thick h (Z.pos z - A.t) ω)
  let c (i : ℕ) := exc (r (A.K (i * a) z)) (r X ⊔ r K')
  have ph := Marks.thick_pos o.1 p (Z.pos z - A.t)
  have len : A.R * (1 + 2 * A.ι) ≤ A.R + 2 := by grw [A.ι_le_inv]; field_simp; rfl
  have step (i) (m : i ∈ Finset.range (n ^ 2 + 1)) : A.R ^ 2 * c i + (A.R - 1) * (exc (redAt ω.2 (D.thick (a - A.probe h) (Z.pos z - A.t) ω)
      (X ⊓ A.K (i * a) z)) (redAt _ _ (A.K (↑(i + 1) * a) z))) ≤ A.R ^ 2 * c (n + i) + (A.R * (a * A.μ) + 2 * (A.probe h * A.μ')) := by
    have : (i : ℝ) ≤ A.R ^ 2 + 1 := hn ▸ mod_cast (Finset.mem_range.1 m).le
    have k := o.step (h := h) (x := i * a) (y := A.R * a) z X (by positivity) pu.le ua (by nlinarith) (by rw [eh]; gcongr; exact A.le_pow 2)
      (by rw [← add_mul]; exact top (by linarith))
    rw [show i * a + a = ↑(i + 1) * a by push_cast; ring, show i * a + A.R * a = ↑(n + i) * a by push_cast [hn]; ring] at k
    change h * c i + _ ≤ h * c (n + i) + _ at k
    have q := exc_nonneg (redAt ω.2 (D.thick (a - A.probe h) (Z.pos z - A.t) ω) (X ⊓ A.K (i * a) z)) (redAt _ _ (A.K (↑(i + 1) * a) z))
    have g : A.probe h * A.μ' ≤ a * A.μ := by grw [ua, A.μ'_le]
    refine le_of_mul_le_mul_left ?_ pa
    linear_combination k + (c (n + i) - c i) * eh + mul_le_mul_of_nonneg_right ua.le q + A.probe h * g + a * (A.probe h * A.μ') * len
  have last (i) (m : i ∈ Finset.range n) : c (n ^ 2 + 1 + i) = 0 := by
    have : (i : ℝ) ≤ A.R := hn ▸ mod_cast (Finset.mem_range.1 m).le
    refine excess_eq_zero₂.2 (le_sup_of_le_right ?_)
    simpa only [pow_one] using (o.crosses (h := ((n ^ 2 + 1 + i : ℕ) : ℝ) * a) pu.le p (by push_cast [← hn]; linarith [mul_nonneg i.cast_nonneg pa.le])
      (top (by push_cast [← hn]; linarith)) z 1).le o.regular ph
  have first (i) (m : i ∈ Finset.range n) : A.R ^ 2 * c 0 - (A.R + 2) * (A.probe h * A.μ') ≤ A.R ^ 2 * c i := by
    have : (i : ℝ) ≤ A.R := hn ▸ mod_cast (Finset.mem_range.1 m).le
    have k := o.corank_le (y := i * a) (by positivity) (top (by nlinarith)) pu.le (by linarith [top (x := 1) (by nlinarith)]) ph z
    have t := excess_triangle₄ ⊤ (r (A.K (i * a) z) ⊔ r K') (r X ⊔ r K')
    grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, excess_of_ge₂ (le_top (a := r (A.K _ z) ⊔ _))] at t
    have t : c 0 - c i ≤ 1 - rk (r (A.K (i * a) z) ⊔ r K') := by simpa [c] using t
    have := Marks.thick_pos o.1 one_pos (Z.pos z - A.t); have := A.ι_pos
    replace k := (mul_le_mul_of_nonneg_left t ph.le).trans k
    grw [thick_eq h, thick_eq (i * a), ‹(i : ℝ) ≤ A.R›] at k
    refine le_of_mul_le_mul_left (a := a * D.thick 1 (Z.pos z - A.t) ω) ?_ (by positivity)
    linear_combination k + (c i - c 0) * D.thick 1 (Z.pos z - A.t) ω * eh + a * D.thick 1 (Z.pos z - A.t) ω * (A.probe h * A.μ') * len
  have total : h * A.μ * share (A.K h z) X ≤ ∑ i ∈ .range (n ^ 2 + 1), exc (X ⊓ A.K (i * a) z) (A.K (↑(i + 1) * a) z) := by
    rw [Finset.sum_congr rfl (g := fun i : ℕ => rk (X ⊓ A.K (i * a) z) - rk (X ⊓ A.K (↑(i + 1) * a) z)) fun i m => by
      have : (↑(i + 1) : ℝ) ≤ A.R ^ 2 + 1 := hn ▸ mod_cast Finset.mem_range.1 m
      rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (A.K_anti (by positivity) (by gcongr; simp) (top (by linarith)) z)],
      Finset.sum_range_sub' fun i : ℕ => rk (X ⊓ A.K (i * a) z), share, A.rk_K p.le hR, sub_sub_cancel, mul_div_cancel₀ _ (mul_pos p A.μ_pos).ne']
    simp only [Nat.cast_zero, zero_mul, K_zero, inf_top_eq, ← excess_eq_rank_sub_rank_inf₂]; push_cast [← hn]
    exact excess_mono₃ le_rfl (A.K_anti p.le (by linarith) (top (by linarith)) z)
  have zero : c 0 = A.probe h * A.μ' * (1 - share (r K') (r X)) := by simp [c, share, exc, K', rank_kernel_probe p hR]; field_simp; ring
  have split := Finset.sum_range_add c n (n ^ 2 + 1)
  rw [add_comm n, Finset.sum_range_add, Finset.sum_eq_zero last] at split
  replace step := Finset.sum_le_sum step; replace first := Finset.sum_le_sum first
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at step first
  rw [show ((n ^ 2 + 1 : ℕ) : ℝ) = A.R ^ 2 + 1 by simp [hn]] at step; rw [← hn, zero] at first
  have m : a * A.μ ≤ (1 + 2.1 * A.ε) * (A.probe h * A.μ') := by
    have : a * (1 - A.ε) ≤ A.probe h := by grw [← A.inv_le, ha, probe]; field_simp; rfl
    grw [A.μ_le, ← this]; field_simp; nlinarith [A.small]
  have σ := share_nonneg (A.K h z) X; have σ₁ := share_le_one (A.K h z) X
  replace total : A.R ^ 2 * (A.probe h * A.μ') * share (A.K h z) X ≤ _ := le_trans (by grw [ua, A.μ'_le, ← mul_assoc, ← eh]) total
  intro loss
  change _ ≤ share (r K') (r X) + _
  have pm := mul_pos pu pμ
  have one : 1 ≤ A.R * A.ε := (inv_le_iff_one_le_mul₀' pR).1 A.inv_le
  have poly : (A.R ^ 2 + 1) * (A.R * (1 + 2.1 * A.ε) + 2) + A.R * (A.R + 2) + (A.R - 1) * A.R + A.R ^ 2 ≤ A.R ^ 3 * (1 + 9 * A.ε) := by
    nlinarith [mul_le_mul_of_nonneg_left one (sq_nonneg A.R), mul_le_mul_of_nonneg_left (A.gap 1 3) pε.le]
  have : 0 ≤ A.R - 1 := by linarith
  refine le_of_mul_le_mul_left (a := A.R ^ 3 * (A.probe h * A.μ')) ?_ (by positivity)
  linear_combination step + first - A.R ^ 2 * split + (A.R - 1) * total + (A.R - 1) * loss + A.R * (A.R ^ 2 + 1) * m +
    A.probe h * A.μ' * (poly + A.R ^ 2 * σ₁)

theorem le_image {z} (b : Bdl X) (t : ht X ≤ A.R ^ 7 * exp (Z.pos z - A.t) * (h * A.μ)) (m : h ∈ Icc A.R⁻¹ (A.R / 2)) (f : A.R ^ 20 ≤ exp P) :
    Nearly (window D 1 P) A.ε fun ω => letI r := redAt ω.2 (D.thick h (Z.pos z - A.t) ω)
      share (A.K h z) X ≤ share (r (A.K' (A.probe h) (z * A.C.frob ω))) (r X) + 9 * A.ε := by
  have pR := A.R_pos; have p := (inv_pos.2 pR).trans_le m.1; have := A.μ'_pos; have := A.μ_pos; have := A.probe_pos_of_pos p; have := A.ε_pos
  have l : 2 * h ≤ A.R := by linarith [m.2]
  have N : ((⌊A.R⌋₊ ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * A.R ^ 2 := by push_cast; grw [Nat.floor_le pR.le]; nlinarith [A.big]
  have k (i : ℕ) (m : i ≤ ⌊A.R⌋₊ ^ 2 + 1) : Bdl (A.K (i * (h / A.R ^ 2)) z) ∧ ht (A.K (i * (h / A.R ^ 2)) z) ≤ A.R ^ 7 * exp (Z.pos z - A.t) * (2 * h * A.μ) := by
    have e : i * (h / A.R ^ 2) ≤ 2 * h := by grw [m, N]; field_simp; rfl
    exact (A.ht_K (by positivity) (e.trans l) z).imp_right fun k => by grw [k, e, A.pow_le 3 7]
  have c := HasTotalLengthLeCost.sum (s := .range (⌊A.R⌋₊ ^ 2 + 1)) (H := fun _ => 5 * (A.R ^ 7 * exp (Z.pos z - A.t) * (h * A.μ))) fun i m =>
    have x := k i (Finset.mem_range.1 m).le; have y := k (i + 1) (Finset.mem_range.1 m); have e := Bdl.inf b x.1
    (cost_lengthBound_sup e y.1).le (by linarith [x.2, y.2, ht_inf_le b x.1, ht_nonneg (Bdl.inf e y.1), ht_nonneg (Bdl.sup e y.1)])
  refine (Nearly.of_meanLE (c := A.R * (A.probe h * A.μ')) (Marks.mean_thick (D := D) (h := h / A.R ^ 3) c (by positivity) (Z.pos z - A.t) 1 P)
    (fun ω => Finset.sum_nonneg fun i _ => sub_nonneg.2 ((rk_mono ((redAt _ _).sup_le ..)).trans (by simp))) (by positivity) ?_).mono_ae le_rfl
    ((A.ae_window ((A.le_pow 20).trans f)).mono fun ω o s => o.le_image z p l (by simpa [exc] using s))
  grw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, N, ← f, ← (testHeight_mem_Ico p).1, ← A.inv_le, show A.μ ≤ 2 * A.μ' by nlinarith [A.μ_le, A.small]]
  field_simp; grw [← m.1]; field_simp; linarith [A.gap 0 5]

end GaussianFoundations.SlidingFunctions.Cells.Stage
