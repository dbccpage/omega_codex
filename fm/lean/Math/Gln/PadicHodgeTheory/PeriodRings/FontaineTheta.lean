import Gln.PadicHodgeTheory.PeriodRings.Defs

open WittVector
noncomputable section
namespace PeriodRingTheory

class IsC (p : ℕ) (R C : Type) [CommRing R] [NormedField C] [Algebra R C] : Prop where
  norm_p : ‖(p : C)‖ < 1
  le_one : ∀ x : R, ‖algebraMap R C x‖ ≤ 1
  dvd : ∀ x y : R, ‖algebraMap R C x‖ ≤ ‖algebraMap R C y‖ → y ∣ x
  dense : ∀ c : C, ‖c‖ ≤ 1 → ∀ ε > 0, ∃ x : R, ‖c - algebraMap R C x‖ < ε

class IsAct (G R C : Type) [Group G] [CommRing R] [NormedField C] [Algebra R C]
    [MulSemiringAction G R] [MulSemiringAction G C] : Prop where
  smul_map : ∀ (g : G) (x : R), g • algebraMap R C x = algebraMap R C (g • x)
  norm_smul : ∀ (g : G) (c : C), ‖g • c‖ = ‖c‖

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Fact (¬ IsUnit (p : R))]
  (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

variable {p R C}

theorem norm_sub_le_of {a b c : C} {r : ℝ} (h : ‖a - b‖ ≤ r) (h' : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r := by
  rw [← sub_add_sub_cancel a b c]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')

variable (p C) in
theorem norm_p_pos : 0 < ‖(p : C)‖ := by simpa using (Fact.out : p.Prime).ne_zero

variable (R) in
include R in
theorem le_of_le_pow {s r : ℝ} (h : ∀ n, s ≤ max (‖(p : C)‖ ^ n) r) (hr : 0 ≤ r) : s ≤ r := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : C))
    (IsC.norm_p (R := R))).max (tendsto_const_nhds (x := r))
  exact (ge_of_tendsto' this h).trans (max_le hr le_rfl)

variable (R) in
include R in
theorem eq_of_le_pow {a b : C} (h : ∀ n, ‖a - b‖ ≤ ‖(p : C)‖ ^ n) : a = b := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  exact le_of_le_pow R (fun n => (h n).trans (le_max_left _ _)) le_rfl

theorem mk_eq_mk_iff {r s : R} {n : ℕ} :
    Ideal.Quotient.mk (Ideal.span {(p : R)} ^ n) r = Ideal.Quotient.mk _ s ↔
      ‖algebraMap R C r - algebraMap R C s‖ ≤ ‖(p : C)‖ ^ n := by
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_sub]
  refine ⟨?_, fun h => IsC.dvd (p := p) (C := C) _ _ (by simpa using h)⟩
  rintro ⟨c, hc⟩
  rw [hc, map_mul, norm_mul]
  simpa using mul_le_of_le_one_right (by positivity) (IsC.le_one (p := p) c)

theorem mk_eq_mk_iff' {r s : R} :
    Ideal.Quotient.mk (Ideal.span {(p : R)}) r = Ideal.Quotient.mk _ s ↔
      ‖algebraMap R C r - algebraMap R C s‖ ≤ ‖(p : C)‖ := by
  simpa [Ideal.Quotient.eq] using mk_eq_mk_iff (p := p) (C := C) (r := r) (s := s) (n := 1)

theorem thetaMod_teichmuller {x : PreTilt R p} {n : ℕ} {r : R}
    (h : Ideal.Quotient.mk _ r = PreTilt.coeff n x) :
    fontaineThetaModPPow R p n (teichmuller p x) = Ideal.Quotient.mk _ (r ^ p ^ n) := by
  have := ghostComponentModPPow_map_mk (p := p) n (teichmuller p r)
  rw [map_teichmuller, h] at this
  simpa [fontaineThetaModPPow] using this

theorem thetaMod_succ (n : ℕ) (a : Ainf p R) :
    Ideal.Quotient.factorPowSucc _ _ (fontaineThetaModPPow R p (n + 1) a) =
      fontaineThetaModPPow R p n a := by
  refine DFunLike.congr_fun (eq_of_apply_teichmuller_eq
    ((Ideal.Quotient.factorPowSucc _ _).comp (fontaineThetaModPPow R p (n + 1))) _
    ⟨n + 1, Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (p : R)) _)⟩ fun x => ?_) a
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff (n + 1) x)
  have : Ideal.Quotient.mk _ (r ^ p) = PreTilt.coeff n x := by
    rw [map_pow, hr, PreTilt.coeff_pow_p]
  rw [RingHom.comp_apply, thetaMod_teichmuller hr, thetaMod_teichmuller this, ← pow_mul,
    ← pow_succ']
  rfl

variable (p R C)

theorem exists_theta : ∃ θ : Ainf p R →+* C, ∀ a n (r : R),
    Ideal.Quotient.mk _ r = fontaineThetaModPPow R p n a →
      ‖θ a - algebraMap R C r‖ ≤ ‖(p : C)‖ ^ (n + 1) := by
  have hp : ‖(p : C)‖ < 1 := IsC.norm_p (R := R)
  have mono {m n : ℕ} (h : m ≤ n) : ‖(p : C)‖ ^ n ≤ ‖(p : C)‖ ^ m :=
    pow_le_pow_of_le_one (norm_nonneg _) hp.le h
  choose s hs using fun a n => Ideal.Quotient.mk_surjective (fontaineThetaModPPow R p n a)
  have lim (a) : ∃ c : C, ∀ n r, Ideal.Quotient.mk _ r = fontaineThetaModPPow R p n a →
      ‖c - algebraMap R C r‖ ≤ ‖(p : C)‖ ^ (n + 1) := by
    have step (n) : ‖algebraMap R C (s a (n + 1)) - algebraMap R C (s a n)‖ ≤ ‖(p : C)‖ ^ (n + 1) :=
      mk_eq_mk_iff.1 (by rw [hs a n, ← thetaMod_succ, ← hs]; rfl)
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ 1 hp
      (f := fun n => algebraMap R C (s a n)) fun n => by
        rw [dist_comm, dist_eq_norm, one_mul]
        exact (step n).trans (mono n.le_succ))
    refine ⟨c, fun n r hr => le_of_tendsto (hc.sub_const _).norm
      (Filter.eventually_atTop.2 ⟨n, fun m hm => ?_⟩)⟩
    induction hm with
    | refl => exact mk_eq_mk_iff.1 ((hs a n).trans hr.symm)
    | step hm ih => exact norm_sub_le_of ((step _).trans (mono (Nat.succ_le_succ hm))) ih
  choose θ hθ using lim
  have uniq (a c) (h : ∀ n, ∃ r, Ideal.Quotient.mk _ r = fontaineThetaModPPow R p n a ∧
      ‖algebraMap R C r - c‖ ≤ ‖(p : C)‖ ^ (n + 1)) : θ a = c := eq_of_le_pow (p := p) R fun n => by
    obtain ⟨r, hr, h⟩ := h n
    exact (norm_sub_le_of (hθ a n r hr) h).trans (mono n.le_succ)
  have near (a n) : ‖algebraMap R C (s a n) - θ a‖ ≤ ‖(p : C)‖ ^ (n + 1) :=
    (norm_sub_rev _ _).trans_le (hθ a n _ (hs a n))
  have le (a) : ‖θ a‖ ≤ 1 := by
    simpa using norm_sub_le_of (c := 0) ((hθ a 0 _ (hs a 0)).trans (mono (Nat.zero_le _)))
      (by simpa using IsC.le_one (p := p) (s a 0))
  refine ⟨⟨⟨⟨θ, uniq _ _ fun n => ⟨1, by simp⟩⟩, fun a b => uniq _ _ fun n => ⟨s a n * s b n,
    by simp [hs], ?_⟩⟩, uniq _ _ fun n => ⟨0, by simp⟩, fun a b => uniq _ _ fun n =>
    ⟨s a n + s b n, by simp [hs], ?_⟩⟩, hθ⟩
  · refine norm_sub_le_of (b := algebraMap R C (s a n) * θ b) ?_ ?_
    · rw [map_mul, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsC.le_one (p := p) _)).trans (near b n)
    · rw [← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (le b)).trans (near a n)
  · rw [map_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (near a n) (near b n))

def theta : Ainf p R →+* C := (exists_theta p R C).choose

def sharp : PreTilt R p →* C := (theta p R C : Ainf p R →* C).comp (teichmuller p)

def tiltMap (σ : R →+* R) : PreTilt R p →+* PreTilt R p :=
  Perfection.map p (Ideal.quotientMap (Ideal.span {(p : R)}) σ (by
    rw [Ideal.span_le]; rintro _ rfl
    simp [Ideal.mem_comap, Ideal.mem_span_singleton_self]))

variable {p R C}

theorem ainfMap_eq (σ : R →+* R) : ainfMap p R σ = WittVector.map (tiltMap p R σ) := rfl

theorem theta_spec (a : Ainf p R) (n : ℕ) (r : R)
    (h : Ideal.Quotient.mk _ r = fontaineThetaModPPow R p n a) :
    ‖theta p R C a - algebraMap R C r‖ ≤ ‖(p : C)‖ ^ (n + 1) :=
  (exists_theta p R C).choose_spec a n r h

theorem mem_kerTheta {a : Ainf p R} : a ∈ kerTheta p R ↔ theta p R C a = 0 := by
  simp only [kerTheta, Ideal.mem_iInf, RingHom.mem_ker]
  refine ⟨fun h => eq_of_le_pow (p := p) R fun n => ?_, fun h n => ?_⟩
  · have := theta_spec (C := C) a n 0 (h n).symm
    rw [map_zero] at this
    exact this.trans (pow_le_pow_of_le_one (norm_nonneg _) (IsC.norm_p (R := R)).le n.le_succ)
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (fontaineThetaModPPow R p n a)
    have := theta_spec (C := C) a n r hr
    rw [← hr]
    exact ((mk_eq_mk_iff (C := C) (r := 0)).2 (by rwa [map_zero, ← h])).symm

theorem sharp_def (x : PreTilt R p) : sharp p R C x = theta p R C (teichmuller p x) := rfl

theorem norm_sharp_sub {x : PreTilt R p} {r : R} (h : Ideal.Quotient.mk _ r = PreTilt.coeff 0 x) :
    ‖sharp p R C x - algebraMap R C r‖ ≤ ‖(p : C)‖ := by
  simpa [sharp_def] using theta_spec (C := C) _ 0 _ (thetaMod_teichmuller h).symm

theorem exists_eq_teichmuller_add (a : Ainf p R) : ∃ b, a = teichmuller p (a.coeff 0) + p * b := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 ((mem_span_p_iff_coeff_zero_eq_zero
    (a - teichmuller p (a.coeff 0))).2 (by simp [← constantCoeff_apply]; simp))
  exact ⟨b, by rw [← hb]; ring⟩

theorem norm_theta_le (a : Ainf p R) : ‖theta p R C a‖ ≤ 1 := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (fontaineThetaModPPow R p 0 a)
  simpa using norm_sub_le_of (c := 0) ((theta_spec (C := C) a 0 r hr).trans
    (pow_le_one₀ (norm_nonneg _) (IsC.norm_p (R := R)).le)) (by simpa using IsC.le_one (p := p) r)

theorem norm_sharp_le (x : PreTilt R p) : ‖sharp p R C x‖ ≤ 1 := norm_theta_le _

theorem norm_theta_sub_sharp (a : Ainf p R) :
    ‖theta p R C a - sharp p R C (a.coeff 0)‖ ≤ ‖(p : C)‖ := by
  obtain ⟨b, hb⟩ := exists_eq_teichmuller_add a
  rw [sharp_def, ← map_sub, sub_eq_iff_eq_add'.2 hb, map_mul, map_natCast, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_theta_le b)

def rt (n : ℕ) : PreTilt R p →+* PreTilt R p := 
  ((_root_.frobeniusEquiv (PreTilt R p) p).symm ^ n : PreTilt R p →+* PreTilt R p)

theorem coeff_tiltRoot (n : ℕ) (x : PreTilt R p) : PreTilt.coeff 0 (rt n x) = PreTilt.coeff n x := by
  simp [rt]

theorem tiltRoot_succ_pow₂ (n : ℕ) (x : PreTilt R p) : rt (n + 1) x ^ p = rt n x := by
  simp [rt, pow_succ', frobeniusEquiv_symm_pow_p]

theorem tiltRoot_pow₃ (n : ℕ) (x : PreTilt R p) : rt n x ^ p ^ n = x := by
  induction n with
  | zero => simp [rt]
  | succ n ih => rw [pow_succ', pow_mul, tiltRoot_succ_pow₂, ih]

theorem coeff_eq_zero_iff {x : PreTilt R p} {n : ℕ} :
    PreTilt.coeff n x = 0 ↔ ‖sharp p R C x‖ ≤ ‖(p : C)‖ ^ p ^ n := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 (rt n x))
  have h := norm_sharp_sub (C := C) hr
  conv_rhs => rw [← tiltRoot_pow₃ n x, map_pow, norm_pow, pow_le_pow_iff_left₀ (norm_nonneg _)
    (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  rw [← coeff_tiltRoot, ← hr, ← sub_zero (sharp p R C _)]
  refine (mk_eq_mk_iff' (C := C) (s := 0)).trans ?_
  rw [map_zero]
  exact ⟨norm_sub_le_of h, norm_sub_le_of ((norm_sub_rev _ _).trans_le h)⟩

variable (R) in
include R in
theorem roots_ext {c d : ℕ → C} (hc : ∀ n, c (n + 1) ^ p = c n) (hd : ∀ n, d (n + 1) ^ p = d n)
    (h1 : ∀ n, ‖d n‖ ≤ 1) (h : ∀ n, ‖c n - d n‖ ≤ ‖(p : C)‖) (n : ℕ) : c n = d n := by
  have it {c : ℕ → C} (hc : ∀ n, c (n + 1) ^ p = c n) (m) : c (n + m) ^ p ^ m = c n := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_mul, ← add_assoc, hc, ih]
  have hp : ‖(p : C)‖ ≤ 1 := (IsC.norm_p (R := R)).le
  refine eq_of_le_pow (p := p) R fun m => ?_
  let B := (NormedField.valuation (K := C)).integer
  let u : B := ⟨(c (n + m) - d (n + m)) / p, by
    change ‖_‖ ≤ 1
    rw [norm_div]
    exact div_le_one_of_le₀ (h _) (norm_nonneg _)⟩
  let v : B := ⟨d (n + m), h1 _⟩
  obtain ⟨w, hw⟩ := dvd_sub_pow_of_dvd_sub (p := p) (a := v + p * u) (b := v) ⟨u, by ring⟩ m
  have hp0 := norm_pos_iff.1 (norm_p_pos p C)
  have := congrArg Subtype.val hw
  simp only [u, v, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, Subring.coe_add,
    Subring.coe_mul, Subring.coe_natCast, mul_div_cancel₀ _ hp0, add_sub_cancel, it hc, it hd] at this
  rw [this, norm_mul, norm_pow, pow_succ, mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ hp (norm_nonneg _) w.2)

theorem exists_sharp_roots (c : ℕ → C) (h : ∀ n, c (n + 1) ^ p = c n) (h0 : ‖c 0‖ ≤ 1) :
    ∃ x : ℕ → PreTilt R p, ∀ n, x (n + 1) ^ p = x n ∧ sharp p R C (x n) = c n := by
  have h1 (n) : ‖c n‖ ≤ 1 := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      rwa [← h, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero]
        at ih
  choose r hr using fun n => IsC.dense (p := p) (R := R) (c n) (h1 n) _ (norm_p_pos p C)
  let x : PreTilt R p := ⟨fun n => Ideal.Quotient.mk _ (r n), fun n => by
    rw [← map_pow, mk_eq_mk_iff' (C := C), map_pow]
    refine norm_sub_le_of ?_ (hr n).le
    rw [← h, ← geom_sum₂_mul, norm_mul, norm_sub_rev]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hr _).le
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (IsC.le_one (p := p) _)) (by positivity)
      (pow_le_one₀ (norm_nonneg _) (h1 _))⟩
  refine ⟨fun n => rt n x, fun n => ⟨tiltRoot_succ_pow₂ n x, roots_ext R (c := fun n => sharp p R C (rt n x))
    (fun n => by rw [← map_pow, tiltRoot_succ_pow₂]) h h1 (fun n => ?_) n⟩⟩
  exact norm_sub_le_of (norm_sharp_sub (r := r n) (by rw [coeff_tiltRoot]; rfl))
    ((norm_sub_rev _ _).trans_le (hr n).le)

theorem exists_sharp (c : C) (h : ‖c‖ ≤ 1) : ∃ x, sharp p R C x = c := by
  choose f hf using fun c : C => IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
  obtain ⟨x, hx⟩ := exists_sharp_roots (p := p) (R := R) (fun n => f^[n] c)
    (fun n => by rw [Function.iterate_succ_apply', hf]) h
  exact ⟨x 0, (hx 0).2⟩

theorem sharp_zero : sharp p R C 0 = 0 := by simp [sharp_def]

theorem sharp_eq_zero {x : PreTilt R p} : sharp p R C x = 0 ↔ x = 0 :=
  ⟨fun h => Perfection.ext fun n => ((coeff_eq_zero_iff (C := C)).2 (by simp [h])).trans
    (map_zero _).symm, fun h => h ▸ sharp_zero⟩

theorem norm_sharp_add_sub' (x y : PreTilt R p) :
    ‖sharp p R C (x + y) - (sharp p R C x + sharp p R C y)‖ ≤ ‖(p : C)‖ := by
  have := norm_theta_sub_sharp (C := C) (teichmuller p x + teichmuller p y)
  rwa [add_coeff_zero, map_add, norm_sub_rev] at this

theorem eq_of_sharp_tiltRoot {x y : PreTilt R p} (h : ∀ n, sharp p R C (rt n x) = sharp p R C (rt n y)) :
    x = y := by
  refine Perfection.ext fun n => ?_
  change PreTilt.coeff n x = PreTilt.coeff n y
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 (rt n x))
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 (rt n y))
  rw [← coeff_tiltRoot, ← coeff_tiltRoot n y, ← hr, ← hs, mk_eq_mk_iff' (C := C)]
  exact norm_sub_le_of ((norm_sub_rev _ _).trans_le (norm_sharp_sub hr)) (h n ▸ norm_sharp_sub hs)

theorem dvd_of_norm_sharp_le {x y : PreTilt R p} (h : ‖sharp p R C x‖ ≤ ‖sharp p R C y‖) :
    y ∣ x := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [sharp_zero, norm_zero, norm_le_zero_iff, sharp_eq_zero] at h
    rw [h]
  have hy' (n) : sharp p R C (rt n y) ≠ 0 := fun e => hy <| by
    rw [← tiltRoot_pow₃ n y, sharp_eq_zero.1 e, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨z, hz⟩ := exists_sharp_roots (p := p) (R := R)
    (fun n => sharp p R C (rt n x) / sharp p R C (rt n y))
    (fun n => by rw [div_pow, ← map_pow, tiltRoot_succ_pow₂, ← map_pow, tiltRoot_succ_pow₂])
    (by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))
  have hr (n) : rt n (z 0) = z n := by
    induction n with
    | zero => rfl
    | succ n ih => exact injective_frobenius _ p ((tiltRoot_succ_pow₂ _ _).trans (ih.trans (hz n).1.symm))
  exact ⟨z 0, eq_of_sharp_tiltRoot (C := C) fun n => by
    rw [map_mul, map_mul, hr, (hz n).2, mul_div_cancel₀ _ (hy' n)]⟩

theorem norm_sharp_add_le (x y : PreTilt R p) :
    ‖sharp p R C (x + y)‖ ≤ max ‖sharp p R C x‖ ‖sharp p R C y‖ := by
  wlog h : ‖sharp p R C x‖ ≤ ‖sharp p R C y‖ generalizing x y
  · simpa only [add_comm, max_comm] using this y x (not_le.1 h).le
  obtain ⟨z, rfl⟩ := dvd_of_norm_sharp_le h
  rw [← mul_add_one, map_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_sharp_le _)).trans (le_max_right _ _)

theorem norm_sharp_add_sub (x y : PreTilt R p) :
    ‖sharp p R C (x + y) - (sharp p R C x + sharp p R C y)‖ ≤
      ‖(p : C)‖ * max ‖sharp p R C x‖ ‖sharp p R C y‖ := by
  wlog h : ‖sharp p R C x‖ ≤ ‖sharp p R C y‖ generalizing x y
  · simpa only [add_comm, max_comm] using this y x (not_le.1 h).le
  obtain ⟨z, rfl⟩ := dvd_of_norm_sharp_le h
  have := norm_sharp_add_sub' (C := C) z 1
  rw [map_one] at this
  rw [max_eq_right h, ← mul_add_one, map_mul, map_mul, ← mul_add_one, ← mul_sub, norm_mul, mul_comm]
  gcongr

theorem norm_sharp_neg (x : PreTilt R p) : ‖sharp p R C (-x)‖ = ‖sharp p R C x‖ := by
  have (x : PreTilt R p) : ‖sharp p R C (-x)‖ ≤ ‖sharp p R C x‖ := by
    rw [← neg_one_mul, map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_sharp_le _)
  exact (this x).antisymm (by simpa using this (-x))

theorem norm_sharp_sub_le_of {x y z : PreTilt R p} {r : ℝ} (h : ‖sharp p R C (x - y)‖ ≤ r)
    (h' : ‖sharp p R C (y - z)‖ ≤ r) : ‖sharp p R C (x - z)‖ ≤ r := by
  rw [← sub_add_sub_cancel x y z]
  exact (norm_sharp_add_le _ _).trans (max_le h h')

theorem exists_tilt_lim (x : ℕ → PreTilt R p) (r : ℕ → ℝ) (hr : Antitone r)
    (h0 : Filter.Tendsto r Filter.atTop (nhds 0)) (h : ∀ n, ‖sharp p R C (x (n + 1) - x n)‖ ≤ r n) :
    ∃ y, ∀ n, ‖sharp p R C (y - x n)‖ ≤ r n := by
  have hr0 (n) : 0 ≤ r n := (norm_nonneg _).trans (h n)
  have tele {n m} (hm : n ≤ m) : ‖sharp p R C (x m - x n)‖ ≤ r n := by
    induction hm with
    | refl => simpa [sharp_zero] using hr0 n
    | step hm ih => exact norm_sharp_sub_le_of ((h _).trans (hr hm)) ih
  have ev (j) : ∃ c, ∀ᶠ m in Filter.atTop, PreTilt.coeff j (x m) = c := by
    obtain ⟨k, hk⟩ := (h0.eventually_le_const (pow_pos (norm_p_pos p C) (p ^ j))).exists
    refine ⟨PreTilt.coeff j (x k), Filter.eventually_atTop.2 ⟨k, fun m hm => ?_⟩⟩
    rw [← sub_eq_zero, ← map_sub]
    exact coeff_eq_zero_iff.2 ((tele hm).trans hk)
  choose c hc using ev
  let y : PreTilt R p := ⟨c, fun j => by
    obtain ⟨m, h1, h2⟩ := ((hc j).and (hc (j + 1))).exists
    rw [← h1, ← h2, PreTilt.coeff_pow_p]⟩
  refine ⟨y, fun n => le_of_le_pow (p := p) (C := C) R (fun j => ?_) (hr0 n)⟩
  obtain ⟨m, h1, h2⟩ := ((hc j).and (Filter.eventually_ge_atTop n)).exists
  refine norm_sharp_sub_le_of (le_max_of_le_left ?_) (le_max_of_le_right (tele h2))
  refine (coeff_eq_zero_iff.1 (by rw [map_sub, h1]; exact sub_self _)).trans ?_
  exact pow_le_pow_of_le_one (norm_nonneg _) (IsC.norm_p (R := R)).le
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le

variable (C) in
include C in
theorem isDomain_tilt : IsDomain (PreTilt R p) := by
  have : Nontrivial (PreTilt R p) := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have : NoZeroDivisors (PreTilt R p) := ⟨fun {a b} h => by
    simpa only [← sharp_eq_zero (C := C), map_mul, mul_eq_zero] using h⟩
  exact NoZeroDivisors.to_isDomain _

theorem exists_eq_mul_of_theta {a : Ainf p R} (h : a.coeff 0 = 0) : ∃ b, a = p * b := by
  simpa [h] using exists_eq_teichmuller_add a

theorem kerTheta_eq_span {ξ : Ainf p R} (h : theta p R C ξ = 0)
    (h0 : ‖sharp p R C (ξ.coeff 0)‖ = ‖(p : C)‖) : kerTheta p R = Ideal.span {ξ} := by
  have hp0 := norm_pos_iff.1 (norm_p_pos p C)
  refine le_antisymm (fun a ha => ?_) (by simpa using mem_kerTheta.2 h)
  have : IsHausdorff (Ideal.span {(p : Ainf p R)}) (kerTheta p R) :=
    ⟨fun x hx => Subtype.ext (IsHausdorff.haus' (I := Ideal.span {(p : Ainf p R)}) _ fun n =>
      SModEq.zero.2 (by
        have := Submodule.mem_map_of_mem (f := (kerTheta p R).subtype) (SModEq.zero.1 (hx n))
        rw [Submodule.map_smul''] at this
        exact Submodule.smul_mono le_rfl le_top this))⟩
  let f : Ainf p R →ₗ[Ainf p R] kerTheta p R :=
    LinearMap.toSpanSingleton _ _ ⟨ξ, mem_kerTheta.2 h⟩
  have hf := surjective_of_mkQ_comp_surjective (I := Ideal.span {(p : Ainf p R)}) (f := f) ?_
  · obtain ⟨b, hb⟩ := hf ⟨a, ha⟩
    exact Ideal.mem_span_singleton'.2 ⟨b, congrArg Subtype.val hb⟩
  intro y
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ y
  have ha' := (mem_kerTheta (C := C)).1 ha
  obtain ⟨z, hz⟩ : ξ.coeff 0 ∣ a.coeff 0 := dvd_of_norm_sharp_le (C := C) <| by
    simpa [ha', h0] using norm_theta_sub_sharp (C := C) a
  obtain ⟨b, hb⟩ := exists_eq_mul_of_theta (a := teichmuller p z * ξ - a)
    (by simp [← constantCoeff_apply]; simp [hz, mul_comm, sub_eq_zero])
  have hb' : b ∈ kerTheta p R := (mem_kerTheta (C := C)).2 <| by
    simpa [h, ha', hp0] using congrArg (theta p R C) hb
  refine ⟨teichmuller p z, (Submodule.Quotient.eq _).2 ?_⟩
  convert Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (p : Ainf p R))
    (Submodule.mem_top (x := (⟨b, hb'⟩ : kerTheta p R)))
  exact Subtype.ext hb

theorem kerTheta_eq_span_sub {ϖ : PreTilt R p} (h : sharp p R C ϖ = p) :
    kerTheta p R = Ideal.span {teichmuller p ϖ - p} :=
  kerTheta_eq_span (C := C) (by rw [map_sub, ← sharp_def, h, map_natCast, sub_self])
    (by simp [← constantCoeff_apply]; simp [h])

theorem exists_sub_mem_kerTheta {a : Ainf p R} {k : ℕ} (h : ‖theta p R C a‖ ≤ ‖(p : C)‖ ^ k) :
    ∃ b, a - p ^ k * b ∈ kerTheta p R := by
  have hp0 := norm_pos_iff.1 (norm_p_pos p C)
  obtain ⟨x, hx⟩ := exists_sharp (p := p) (R := R) (theta p R C a / p ^ k)
    (by rw [norm_div, norm_pow]; exact div_le_one_of_le₀ h (by positivity))
  refine ⟨teichmuller p x, (mem_kerTheta (C := C)).2 ?_⟩
  simp [← sharp_def, hx, mul_div_cancel₀, hp0]

variable (p R C) in
include C in
theorem exists_kerTheta_gen : ∃ ξ : Ainf p R, kerTheta p R = Ideal.span {ξ} ∧
    ‖sharp p R C (ξ.coeff 0)‖ = ‖(p : C)‖ := by
  obtain ⟨ϖ, h⟩ := exists_sharp (p := p) (R := R) (p : C) (IsC.norm_p (R := R)).le
  exact ⟨_, kerTheta_eq_span_sub h, by simp [← constantCoeff_apply]; simp [h]⟩

variable (C) in
include C in
theorem mem_kerTheta_pow_of_mul {a : Ainf p R} {k m : ℕ} (h : p ^ k * a ∈ kerTheta p R ^ m) :
    a ∈ kerTheta p R ^ m := by
  have hp0 := norm_pos_iff.1 (norm_p_pos p C)
  have := isDomain_tilt (p := p) (R := R) C
  obtain ⟨ξ, hξ, h0⟩ := exists_kerTheta_gen p R C
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp [sharp_zero, eq_comm, hp0] at h0
  have key {a : Ainf p R} : ξ ∣ a ↔ theta p R C a = 0 := by
    rw [← mem_kerTheta, hξ, Ideal.mem_span_singleton]
  rw [hξ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    obtain ⟨b, rfl⟩ : ξ ∣ a := key.2 <| by
      simpa [hp0] using key.1 ((dvd_pow_self ξ m.succ_ne_zero).trans h)
    rw [pow_succ', mul_left_comm, mul_dvd_mul_iff_left hξ0] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih h)

variable (C) in
include C in
theorem eq_zero_of_mem_kerTheta_pow {a : Ainf p R} (h : ∀ m, a ∈ kerTheta p R ^ m) : a = 0 := by
  obtain ⟨ξ, hξ, h0⟩ := exists_kerTheta_gen p R C
  refine IsHausdorff.haus' (I := Ideal.span {(p : Ainf p R)}) a fun n => ?_
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, SModEq.zero, Ideal.mem_span_singleton]
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    obtain ⟨b, rfl⟩ := exists_eq_mul_of_theta (a := a) <| (sharp_eq_zero (C := C)).1 <|
      eq_of_le_pow (p := p) R fun m => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.span_singleton_pow ξ m ▸ hξ ▸ h m)
        rw [sub_zero, ← constantCoeff_apply, map_mul, map_pow, map_mul, map_pow, norm_mul, norm_pow,
          constantCoeff_apply, h0]
        exact mul_le_of_le_one_right (by positivity) (norm_sharp_le _)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih fun m => mem_kerTheta_pow_of_mul C (k := 1) (by simpa using h m))

variable {G : Type} [Group G] [MulSemiringAction G R] [MulSemiringAction G C] [IsAct G R C]

theorem sharp_tiltMap (g : G) (x : PreTilt R p) :
    sharp p R C (tiltMap p R (MulSemiringAction.toRingHom G R g) x) = g • sharp p R C x := by
  refine roots_ext (p := p) R
    (c := fun n => sharp p R C (tiltMap p R (MulSemiringAction.toRingHom G R g) (rt n x)))
    (d := fun n => g • sharp p R C (rt n x))
    (fun n => by rw [← map_pow, ← map_pow _ (rt _ _), tiltRoot_succ_pow₂])
    (fun n => by rw [← smul_pow', ← map_pow, tiltRoot_succ_pow₂])
    (fun n => (IsAct.norm_smul (R := R) _ _).trans_le (norm_sharp_le _)) (fun n => ?_) 0
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 (rt n x))
  refine norm_sub_le_of (norm_sharp_sub (r := g • r) ?_) ?_
  · refine Eq.trans ?_ (Perfection.coeff_map _ _ _ 0).symm
    rw [← PreTilt.coeff_def, ← hr]
    rfl
  · rw [← IsAct.smul_map, ← smul_sub, IsAct.norm_smul (R := R), norm_sub_rev]
    exact norm_sharp_sub hr

theorem theta_ainfMap (g : G) (a : Ainf p R) :
    theta p R C (ainfMap p R (MulSemiringAction.toRingHom G R g) a) = g • theta p R C a := by
  refine eq_of_le_pow (p := p) R fun n => ?_
  induction n generalizing a with
  | zero =>
    refine norm_sub_le_of (b := 0) ?_ ?_
    · simpa using norm_theta_le _
    · simpa [IsAct.norm_smul (R := R)] using norm_theta_le _
  | succ n ih =>
    obtain ⟨b, hb⟩ := exists_eq_teichmuller_add a
    rw [hb, ainfMap_eq]
    simp only [map_add, map_mul, map_natCast, map_teichmuller, ← sharp_def, sharp_tiltMap, smul_add,
      smul_mul', add_sub_add_left_eq_sub]
    rw [show g • (p : C) = p from map_natCast (MulSemiringAction.toRingHom G C g) p, ← mul_sub,
      norm_mul, pow_succ']
    exact mul_le_mul_of_nonneg_left (ih b) (norm_nonneg _)

end PeriodRingTheory
