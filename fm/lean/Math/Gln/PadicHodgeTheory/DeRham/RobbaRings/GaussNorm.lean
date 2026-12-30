import Gln.PadicHodgeTheory.DeRham.Tilt.Basic

noncomputable section

namespace DeRhamLocal.GaussAux

open WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹
local notation "⟦" x "⟧ₜ" => teichmuller p x

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem p_pos : (0 : ℝ) < p := one_pos.trans one_lt_p
theorem q_pos : 0 < 𝐪 := inv_pos.2 p_pos
theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ one_lt_p

theorem root_zero₂ (x : Flat p) : rt 0 x = x := by simpa using root_pow₂ 0 x
theorem root_root_one_eq_root_succ (n : ℕ) (x : Flat p) : rt n (rt 1 x) = rt (n + 1) x :=
  (iterateFrobeniusEquiv_symm_add_apply (Flat p) p n 1 x).symm

def tail (a : Ainf p) : Ainf p := (exists_eq_teichmuller_add a).choose
theorem eq_tail (a : Ainf p) : a = ⟦a.coeff 0⟧ₜ + p * tail a := (exists_eq_teichmuller_add a).choose_spec.1
theorem tail_coeff (a : Ainf p) (n : ℕ) : (tail a).coeff n = rt 1 (a.coeff (n + 1)) :=
  (exists_eq_teichmuller_add a).choose_spec.2 n

theorem tail_unique {a b : Ainf p} {x : Flat p} (h : a = ⟦x⟧ₜ + p * b) : a.coeff 0 = x ∧ tail a = b := by
  have h0 : a.coeff 0 = x := by
    have := congrArg (constantCoeff : Ainf p →+* Flat p) h
    rw [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero] at this
    simpa using this
  refine ⟨h0, ?_⟩
  have h1 := eq_tail a
  rw [h0] at h1
  exact mul_left_cancel₀ (WittVector.p_nonzero p (Flat p)) (add_left_cancel (h1.symm.trans h))

variable {r : ℝ}

variable (r) in
def sz (n : ℕ) (x : Flat p) : ℝ := 𝐪 ^ n * nrm x ^ r

theorem sz_nonneg (n : ℕ) (x : Flat p) : 0 ≤ sz r n x :=
  mul_nonneg (pow_nonneg q_pos.le _) (Real.rpow_nonneg (nrm_nonneg x) _)
theorem sz_le_one (hr : 0 < r) (n : ℕ) (x : Flat p) : sz r n x ≤ 1 :=
  mul_le_one₀ (pow_le_one₀ q_pos.le q_lt_one.le) (Real.rpow_nonneg (nrm_nonneg x) _)
    (Real.rpow_le_one (nrm_nonneg x) (nrm_le_one x) hr.le)
theorem sz_mul (m n : ℕ) (x y : Flat p) : sz r (m + n) (x * y) = sz r m x * sz r n y := by
  rw [sz, sz, sz, nrm_mul, Real.mul_rpow (nrm_nonneg x) (nrm_nonneg y), pow_add]; ring
theorem sz_succ (n : ℕ) (x : Flat p) : sz r (n + 1) x = 𝐪 * sz r n x := by
  rw [sz, sz, pow_succ]; ring
theorem sz_one (n : ℕ) : sz r n (1 : Flat p) = 𝐪 ^ n := by
  have : nrm (1 : Flat p) = 1 := by simp [nrm]
  rw [sz, this, Real.one_rpow, mul_one]
theorem sz_zero (hr : 0 < r) (n : ℕ) : sz r n (0 : Flat p) = 0 := by
  rw [sz, nrm_eq_zero.2 rfl, Real.zero_rpow hr.ne', mul_zero]
theorem sz_pos (n : ℕ) {x : Flat p} (h : x ≠ 0) : 0 < sz r n x :=
  mul_pos (pow_pos q_pos _)
    (Real.rpow_pos_of_pos ((nrm_nonneg x).lt_of_ne' fun e => h (nrm_eq_zero.1 e)) _)

theorem exists_nrm_eq {x : Flat p} (h : x ≠ 0) : ∃ a : ℚ, nrm x = 𝐪 ^ (a : ℝ) :=
  exists_norm_eq_rpow fun e => h (nrm_eq_zero.1 (by rw [nrm, e, norm_zero]))

theorem sz_ne (hr : 0 < r) (hi : Irrational r) (n : ℕ) (y : Flat p) {x : Flat p} (h : x ≠ 0) :
    sz r 0 y ≠ sz r (n + 1) x := by
  intro e
  have hy : y ≠ 0 := by
    rintro rfl
    rw [sz_zero hr] at e
    exact (sz_pos _ h).ne e
  obtain ⟨a, ha⟩ := exists_nrm_eq h
  obtain ⟨b, hb⟩ := exists_nrm_eq hy
  rw [sz, sz, ha, hb, pow_zero, one_mul, ← Real.rpow_mul q_pos.le, ← Real.rpow_mul q_pos.le,
    ← Real.rpow_natCast, ← Real.rpow_add q_pos] at e
  have e' := (Real.rpow_right_inj q_pos q_lt_one.ne).1 e
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hab : (b : ℝ) - a ≠ 0 := by
    intro z
    apply hn
    linear_combination r * z - e'
  refine hi ⟨(n + 1 : ℕ) / (b - a), ?_⟩
  rw [Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, div_eq_iff hab]
  linear_combination -e'

variable (p r) in
def ball (c : ℝ) : Ideal (Ainf p) := Ideal.span {a | ∃ (n : ℕ) (x : Flat p), sz r n x ≤ c ∧ a = (p : Ainf p) ^ n * ⟦x⟧ₜ}

theorem mem_ball_gen {c : ℝ} {n : ℕ} {x : Flat p} (h : sz r n x ≤ c) : (p : Ainf p) ^ n * ⟦x⟧ₜ ∈ ball p r c :=
  Ideal.subset_span ⟨n, x, h, rfl⟩

theorem teich_mem_ball {c : ℝ} {x : Flat p} (h : sz r 0 x ≤ c) : ⟦x⟧ₜ ∈ ball p r c := by
  simpa using mem_ball_gen h

theorem ball_mono {c d : ℝ} (h : c ≤ d) : ball p r c ≤ ball p r d :=
  Ideal.span_mono fun _ ⟨n, x, hx, e⟩ => ⟨n, x, hx.trans h, e⟩

theorem mul_mem_ball {c d : ℝ} {a b : Ainf p} (ha : a ∈ ball p r c) (hb : b ∈ ball p r d) :
    a * b ∈ ball p r (c * d) := by
  have : ball p r c * ball p r d ≤ ball p r (c * d) := by
    rw [ball, ball, Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨_, ⟨m, x, hx, rfl⟩, _, ⟨n, y, hy, rfl⟩, rfl⟩
    have := mem_ball_gen (r := r) (n := m + n) (x := x * y) (c := c * d) (by
      rw [sz_mul]
      exact mul_le_mul hx hy (sz_nonneg _ _) ((sz_nonneg _ _).trans hx))
    rw [map_mul, pow_add, mul_mul_mul_comm] at this
    exact this
  exact this (Ideal.mul_mem_mul ha hb)

theorem p_mem_ball : (p : Ainf p) ∈ ball p r 𝐪 := by
  simpa using mem_ball_gen (p := p) (r := r) (n := 1) (x := (1 : Flat p)) (c := 𝐪) (by rw [sz_one, pow_one])

theorem exists_of_mem_ball (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c) {a : Ainf p} (ha : a ∈ ball p r c) :
    ∃ (x : Flat p) (w b : Ainf p), sz r 0 x ≤ c ∧ b ∈ ball p r (p * c) ∧ a = ⟦x⟧ₜ * w + (p : Ainf p) * b := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨n, x, hx, rfl⟩ := h
    cases n with
    | zero => exact ⟨x, 1, 0, hx, zero_mem _, by simp⟩
    | succ n =>
      refine ⟨0, 0, p ^ n * ⟦x⟧ₜ, by rwa [sz_zero hr], mem_ball_gen ?_, by ring⟩
      rwa [sz_succ, inv_mul_le_iff₀ p_pos] at hx
  | zero => exact ⟨0, 0, 0, by rwa [sz_zero hr], zero_mem _, by simp⟩
  | add a a' _ _ h h' =>
    obtain ⟨x, w, b, hx, hb, rfl⟩ := h
    obtain ⟨y, w', b', hy, hb', rfl⟩ := h'
    rcases le_total (nrm y) (nrm x) with l | l
    · obtain ⟨z, rfl⟩ := flat_dvd_iff.2 l
      exact ⟨x, w + ⟦z⟧ₜ * w', b + b', hx, add_mem hb hb', by rw [map_mul]; ring⟩
    · obtain ⟨z, rfl⟩ := flat_dvd_iff.2 l
      exact ⟨y, ⟦z⟧ₜ * w + w', b + b', hy, add_mem hb hb', by rw [map_mul]; ring⟩
  | smul s a _ h =>
    obtain ⟨x, w, b, hx, hb, rfl⟩ := h
    exact ⟨x, s * w, s * b, hx, Ideal.mul_mem_left _ _ hb, by rw [smul_eq_mul]; ring⟩

theorem tail_mem_ball (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c) {a : Ainf p} (ha : a ∈ ball p r c) :
    sz r 0 (a.coeff 0) ≤ c ∧ tail a ∈ ball p r (p * c) := by
  obtain ⟨x, w, b, hx, hb, e⟩ := exists_of_mem_ball hr hc ha
  have e' : a = ⟦x * w.coeff 0⟧ₜ + p * (⟦x⟧ₜ * tail w + b) := by
    rw [map_mul]
    linear_combination e + ⟦x⟧ₜ * eq_tail w
  obtain ⟨h0, h1⟩ := tail_unique e'
  rw [h0, h1]
  refine ⟨?_, add_mem (Ideal.mul_mem_right _ _ (teich_mem_ball (hx.trans ?_))) hb⟩
  · rw [sz_mul 0 0]
    exact (mul_le_of_le_one_right (sz_nonneg _ _) (sz_le_one hr _ _)).trans hx
  · exact le_mul_of_one_le_left hc one_lt_p.le

variable (r) in
def term (a : Ainf p) (n : ℕ) : ℝ := sz r n (rt n (a.coeff n))

theorem term_zero (a : Ainf p) : term r a 0 = sz r 0 (a.coeff 0) := by rw [term, root_zero₂]
theorem term_succ (a : Ainf p) (n : ℕ) : term r a (n + 1) = 𝐪 * term r (tail a) n := by
  rw [term, term, sz_succ, tail_coeff, root_root_one_eq_root_succ]

theorem term_le_of_mem (hr : 0 < r) (n : ℕ) :
    ∀ {c : ℝ} (_ : 0 ≤ c) {a : Ainf p} (_ : a ∈ ball p r c), term r a n ≤ c := by
  induction n with
  | zero => intro c hc a ha; rw [term_zero]; exact (tail_mem_ball hr hc ha).1
  | succ n ih =>
    intro c hc a ha
    rw [term_succ, inv_mul_le_iff₀ p_pos]
    exact ih (mul_nonneg p_pos.le hc) (tail_mem_ball hr hc ha).2

theorem mem_of_term_le (N : ℕ) :
    ∀ {c : ℝ} (_ : 𝐪 ^ N ≤ c) {a : Ainf p} (_ : ∀ n, term r a n ≤ c), a ∈ ball p r c := by
  induction N with
  | zero =>
    intro c hc a _
    have := teich_mem_ball (p := p) (r := r) (x := (1 : Flat p)) (c := c) (by rwa [sz_one])
    simpa using Ideal.mul_mem_left _ a this
  | succ N ih =>
    intro c hc a ha
    rw [pow_succ', inv_mul_le_iff₀ p_pos] at hc
    have h1 := mul_mem_ball p_mem_ball (ih hc (a := tail a) fun n => by
      have := ha (n + 1)
      rwa [term_succ, inv_mul_le_iff₀ p_pos] at this)
    rw [inv_mul_cancel_left₀ p_pos.ne'] at h1
    rw [eq_tail a]
    exact add_mem (teich_mem_ball (term_zero a ▸ ha 0)) h1

variable (r) in
def gn (a : Ainf p) : ℝ := ⨆ n, term r a n

variable (hr : 0 < r)
include hr

theorem gaussNorm_le_iff_term_le {a : Ainf p} {c : ℝ} : gn r a ≤ c ↔ ∀ n, term r a n ≤ c :=
  ciSup_le_iff ⟨1, by rintro _ ⟨n, rfl⟩; exact sz_le_one hr _ _⟩
theorem term_le_gaussNorm (a : Ainf p) (n : ℕ) : term r a n ≤ gn r a := (gaussNorm_le_iff_term_le hr).1 le_rfl n
theorem gaussNorm_nonneg₄ (a : Ainf p) : 0 ≤ gn r a := (sz_nonneg _ _).trans (term_le_gaussNorm hr a 0)
theorem gaussNorm_le_one (a : Ainf p) : gn r a ≤ 1 := (gaussNorm_le_iff_term_le hr).2 fun _ => sz_le_one hr _ _
theorem gaussNorm_le_of_mem_ball {c : ℝ} (hc : 0 ≤ c) {a : Ainf p} (ha : a ∈ ball p r c) : gn r a ≤ c :=
  (gaussNorm_le_iff_term_le hr).2 fun n => term_le_of_mem hr n hc ha
theorem gaussNorm_pos {a : Ainf p} (h : a ≠ 0) : 0 < gn r a := by
  obtain ⟨n, hn⟩ : ∃ n, a.coeff n ≠ 0 := by
    by_contra! k
    exact h (WittVector.ext fun n => by simpa using k n)
  refine (sz_pos n fun e => hn ?_).trans_le (term_le_gaussNorm hr a n)
  rw [← root_pow₂ n (a.coeff n), e, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
theorem mem_ball_gaussNorm (a : Ainf p) : a ∈ ball p r (gn r a) := by
  by_cases h : a = 0
  · rw [h]; exact zero_mem _
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (gaussNorm_pos hr h) (q_lt_one (p := p))
    exact mem_of_term_le N hN.le (term_le_gaussNorm hr a)
theorem gaussNorm_zero₃ : gn r (0 : Ainf p) = 0 := (gaussNorm_le_of_mem_ball hr le_rfl (zero_mem _)).antisymm (gaussNorm_nonneg₄ hr _)
theorem gaussNorm_add_le_max₄ (a b : Ainf p) : gn r (a + b) ≤ max (gn r a) (gn r b) :=
  gaussNorm_le_of_mem_ball hr ((gaussNorm_nonneg₄ hr a).trans (le_max_left _ _))
    (add_mem (ball_mono (le_max_left _ _) (mem_ball_gaussNorm hr a)) (ball_mono (le_max_right _ _) (mem_ball_gaussNorm hr b)))
theorem gaussNorm_sub_le_max₂ (a b : Ainf p) : gn r (a - b) ≤ max (gn r a) (gn r b) :=
  gaussNorm_le_of_mem_ball hr ((gaussNorm_nonneg₄ hr a).trans (le_max_left _ _))
    (sub_mem (ball_mono (le_max_left _ _) (mem_ball_gaussNorm hr a)) (ball_mono (le_max_right _ _) (mem_ball_gaussNorm hr b)))
theorem gaussNorm_mul_le₃ (a b : Ainf p) : gn r (a * b) ≤ gn r a * gn r b :=
  gaussNorm_le_of_mem_ball hr (mul_nonneg (gaussNorm_nonneg₄ hr a) (gaussNorm_nonneg₄ hr b))
    (mul_mem_ball (mem_ball_gaussNorm hr a) (mem_ball_gaussNorm hr b))
theorem gaussNorm_p_pow_mul_teichmuller (n : ℕ) (x : Flat p) : gn r ((p : Ainf p) ^ n * ⟦x⟧ₜ) = sz r n x := by
  refine (gaussNorm_le_of_mem_ball hr (sz_nonneg _ _) (mem_ball_gen le_rfl)).antisymm ?_
  refine le_of_eq_of_le ?_ (term_le_gaussNorm hr _ n)
  rw [term, mul_comm, teichmuller_mul_pow_coeff, map_pow, root_pow₂]
theorem gaussNorm_teichmuller (x : Flat p) : gn r ⟦x⟧ₜ = sz r 0 x := by simpa using gaussNorm_p_pow_mul_teichmuller hr 0 x
theorem gaussNorm_natCast_p : gn r (p : Ainf p) = 𝐪 := by simpa [sz_one] using gaussNorm_p_pow_mul_teichmuller (p := p) hr 1 (1 : Flat p)
theorem gaussNorm_one₂ : gn r (1 : Ainf p) = 1 := by simpa [sz_one] using gaussNorm_p_pow_mul_teichmuller (p := p) hr 0 (1 : Flat p)

theorem gaussNorm_eq_of_sub_lt {a u : Ainf p} (h : gn r (a - u) < gn r u) : gn r a = gn r u := by
  apply le_antisymm
  · have := gaussNorm_add_le_max₄ hr u (a - u)
    rwa [add_sub_cancel, max_eq_left h.le] at this
  · have := gaussNorm_sub_le_max₂ hr a (a - u)
    rw [sub_sub_cancel] at this
    exact (le_max_iff.1 this).resolve_right h.not_ge

variable (hi : Irrational r)
include hi

theorem exists_dom_aux (N : ℕ) : ∀ {a : Ainf p} (_ : 𝐪 ^ N < gn r a),
    ∃ (n : ℕ) (x : Flat p), gn r (a - (p : Ainf p) ^ n * ⟦x⟧ₜ) < sz r n x := by
  induction N with
  | zero => intro a h; exact absurd (gaussNorm_le_one hr a) (by simpa using h)
  | succ N ih =>
    intro a h
    have hp : ∀ b : Ainf p, gn r ((p : Ainf p) * b) ≤ 𝐪 * gn r b := fun b => by
      rw [← gaussNorm_natCast_p hr]; exact gaussNorm_mul_le₃ hr _ b
    rcases lt_or_ge (𝐪 * gn r (tail a)) (sz r 0 (a.coeff 0)) with l | l
    · refine ⟨0, a.coeff 0, lt_of_le_of_lt (le_of_eq_of_le (congrArg _ ?_) (hp _)) l⟩
      linear_combination eq_tail a
    · have h1 : gn r a ≤ 𝐪 * gn r (tail a) := by
        have := gaussNorm_add_le_max₄ hr ⟦a.coeff 0⟧ₜ ((p : Ainf p) * tail a)
        rw [← eq_tail, gaussNorm_teichmuller hr] at this
        exact this.trans (max_le l (hp _))
      have h2 := h.trans_le h1
      rw [pow_succ'] at h2
      obtain ⟨n, x, hx⟩ := ih (lt_of_mul_lt_mul_left h2 q_pos.le)
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [sz_zero hr] at hx
        exact hx.not_ge (gaussNorm_nonneg₄ hr _)
      have h3 : gn r (tail a) = sz r n x := by
        rw [← gaussNorm_p_pow_mul_teichmuller hr] at hx ⊢
        exact gaussNorm_eq_of_sub_lt hr hx
      rw [h3, ← sz_succ] at l
      refine ⟨n + 1, x, ?_⟩
      have e : a - p ^ (n + 1) * ⟦x⟧ₜ = ⟦a.coeff 0⟧ₜ + p * (tail a - p ^ n * ⟦x⟧ₜ) := by
        linear_combination eq_tail a
      rw [e]
      refine (gaussNorm_add_le_max₄ hr _ _).trans_lt (max_lt ?_ ((hp _).trans_lt ?_))
      · rw [gaussNorm_teichmuller hr]
        exact l.lt_of_ne (sz_ne hr hi n _ hx0)
      · rw [sz_succ]
        exact mul_lt_mul_of_pos_left hx q_pos

theorem exists_dom {a : Ainf p} (h : a ≠ 0) :
    ∃ (n : ℕ) (x : Flat p), gn r (a - (p : Ainf p) ^ n * ⟦x⟧ₜ) < gn r ((p : Ainf p) ^ n * ⟦x⟧ₜ) := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (gaussNorm_pos hr h) (q_lt_one (p := p))
  simpa only [gaussNorm_p_pow_mul_teichmuller hr] using exists_dom_aux hr hi N hN

theorem gaussNorm_mul₃ (a b : Ainf p) : gn r (a * b) = gn r a * gn r b := by
  by_cases ha : a = 0
  · rw [ha, zero_mul, gaussNorm_zero₃ hr, zero_mul]
  by_cases hb : b = 0
  · rw [hb, mul_zero, gaussNorm_zero₃ hr, mul_zero]
  obtain ⟨m, x, hx⟩ := exists_dom hr hi ha
  obtain ⟨n, y, hy⟩ := exists_dom hr hi hb
  have e : gn r ((p : Ainf p) ^ m * ⟦x⟧ₜ * ((p : Ainf p) ^ n * ⟦y⟧ₜ)) =
      gn r ((p : Ainf p) ^ m * ⟦x⟧ₜ) * gn r ((p : Ainf p) ^ n * ⟦y⟧ₜ) := by
    rw [mul_mul_mul_comm, ← pow_add, ← map_mul, gaussNorm_p_pow_mul_teichmuller hr, gaussNorm_p_pow_mul_teichmuller hr, gaussNorm_p_pow_mul_teichmuller hr, sz_mul]
  generalize (p : Ainf p) ^ m * ⟦x⟧ₜ = u at *
  generalize (p : Ainf p) ^ n * ⟦y⟧ₜ = v at *
  have ea := gaussNorm_eq_of_sub_lt hr hx
  have eb := gaussNorm_eq_of_sub_lt hr hy
  rw [ea, eb, ← e]
  apply gaussNorm_eq_of_sub_lt hr
  rw [show a * b - u * v = a * (b - v) + (a - u) * v by ring, e]
  refine (gaussNorm_add_le_max₄ hr _ _).trans_lt (max_lt ((gaussNorm_mul_le₃ hr _ _).trans_lt ?_) ((gaussNorm_mul_le₃ hr _ _).trans_lt ?_))
  · rw [← ea]
    exact mul_lt_mul_of_pos_left hy (gaussNorm_pos hr ha)
  · exact mul_lt_mul_of_pos_right hx (eb ▸ gaussNorm_pos hr hb)

end DeRhamLocal.GaussAux
