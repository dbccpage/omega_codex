import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.UniformLimits
import Gln.PadicHodgeTheory.PeriodRings.LogarithmEigenvectors

noncomputable section

open PeriodRingTheory WittVector

namespace FontaineMazurTheory.DeRham.Kummer

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

local notation "𝐁" => BB p R C

variable {X : Type} {T : Subring (X → C)}

theorem norm_add_le_of {A : Type} [SeminormedAddCommGroup A] [IsUltrametricDist A] {a b : A} {r : ℝ}
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem norm_le_of_near {a b : C} {r : ℝ} (ha : ‖a‖ ≤ r) (h : ‖a - b‖ ≤ r) : ‖b‖ ≤ r := by
  simpa using norm_add_le_of ha ((norm_sub_rev b a).trans_le h)

theorem norm_pow_sub_pow_le {a b : C} (ha : ‖a‖ ≤ 1) (h : ‖a - b‖ ≤ ‖(p : C)‖) (n : ℕ) :
    ‖a ^ p ^ n - b ^ p ^ n‖ ≤ ‖(p : C)‖ ^ n := by
  have hp := IsUltrametricDist.norm_natCast_le_one C p
  have hv := Valuation.integer.integers (NormedField.valuation (K := C))
  have := hv.le_of_dvd ((pow_dvd_pow _ n.le_succ).trans (dvd_sub_pow_of_dvd_sub (p := p)
    (a := (⟨a, ha⟩ : (NormedField.valuation (K := C)).integer)) (b := ⟨b, norm_le_of_near ha (h.trans hp)⟩)
    (hv.dvd_of_le h) n))
  rw [← norm_pow]
  exact this

theorem tiltRoot_add_pow_pow (n m : ℕ) (y : PreTilt R p) : rt (n + m) y ^ p ^ m = rt n y := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, ← add_assoc, tiltRoot_succ_pow₂, ih]

@[simp] theorem tiltRoot_zero₃ (y : PreTilt R p) : rt 0 y = y := by simpa using tiltRoot_pow₃ 0 y

variable (p R) in
def tilt (T : Subring (X → C)) : Subring (X → PreTilt R p) where
  carrier := {y | ∀ n, ∃ f ∈ T, ∀ s, ‖sharp p R C (rt n (y s)) - f s‖ ≤ ‖(p : C)‖}
  zero_mem' n := ⟨0, zero_mem _, by simp [sharp_zero]⟩
  one_mem' n := ⟨1, one_mem _, by simp⟩
  add_mem' {y y'} h h' n := by
    obtain ⟨f, hf, le⟩ := h n
    obtain ⟨f', hf', le'⟩ := h' n
    refine ⟨f + f', add_mem hf hf', fun s => ?_⟩
    rw [Pi.add_apply, map_add]
    exact norm_sub_le_of (norm_sharp_add_sub' _ _) (by simpa [add_sub_add_comm] using norm_add_le_of (le s) (le' s))
  neg_mem' {y} h n := by
    obtain ⟨f, hf, le⟩ := h n
    refine ⟨-f, neg_mem hf, fun s => ?_⟩
    rw [← norm_neg]
    refine (congrArg norm ?_).trans_le (norm_add_le_of (norm_sharp_add_sub' (rt n (y s)) (-rt n (y s))) (le s))
    simp [sharp_zero]; ring
  mul_mem' {y y'} h h' n := by
    obtain ⟨f, hf, le⟩ := h n
    obtain ⟨f', hf', le'⟩ := h' n
    refine ⟨f * f', mul_mem hf hf', fun s => ?_⟩
    have hf := norm_le_of_near (norm_sharp_le _) ((le s).trans (IsC.norm_p R).le)
    convert norm_add_le_of (norm_mul_le_of_le (norm_sharp_le (rt n (y' s))) (le s))
      (norm_mul_le_of_le hf (le' s)) using 1
    · congr 1; simp; ring
    · simp

theorem mem_tilt {y : X → PreTilt R p} (h : ∀ n, (fun s => sharp p R C (rt n (y s))) ∈ T) : y ∈ tilt p R T :=
  fun n => ⟨_, h n, by simp⟩

theorem IsUniform.sharp_mem (hT : IsUniform T) {y : X → PreTilt R p} (h : y ∈ tilt p R T) (n : ℕ) :
    (fun s => sharp p R C (rt n (y s))) ∈ T := hT.closed_pow (IsC.norm_p (p := p) (C := C) R) fun m => by
  obtain ⟨f, hf, le⟩ := h (n + m)
  refine ⟨f ^ p ^ m, pow_mem hf _, fun s => ?_⟩
  rw [← tiltRoot_add_pow_pow n m, map_pow]
  exact norm_pow_sub_pow_le (norm_sharp_le _) (le s) m

theorem IsUniform.mem_tilt_of_mul (hT : IsUniform T) {y : X → PreTilt R p} {ϖ : PreTilt R p} (ne : ϖ ≠ 0)
    (h : (fun s => ϖ * y s) ∈ tilt p R T) : y ∈ tilt p R T := mem_tilt fun n => by
  have : sharp p R C (rt n ϖ) ≠ 0 := fun e => ne (by
    rw [← tiltRoot_pow₃ n ϖ, sharp_eq_zero.1 e, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)])
  simpa [this] using hT.const_mul (sharp p R C (rt n ϖ))⁻¹ (hT.sharp_mem h n)

variable (p R) in
def witt (T : Subring (X → C)) : Subring (X → Ainf p R) :=
  (RingHom.pi fun s => WittVector.map ((Pi.evalRingHom _ s).comp (tilt p R T).subtype)).range

theorem mem_witt {a : X → Ainf p R} : a ∈ witt p R T ↔ ∀ n, (fun s => (a s).coeff n) ∈ tilt p R T :=
  ⟨by rintro ⟨a, rfl⟩ n; exact (a.coeff n).2, fun h => ⟨.mk p fun n => ⟨_, h n⟩, rfl⟩⟩

theorem teichmuller_mem_witt {y : X → PreTilt R p} (h : y ∈ tilt p R T) :
    (fun s => teichmuller p (y s)) ∈ witt p R T :=
  ⟨teichmuller p ⟨y, h⟩, funext fun _ => map_teichmuller _ _ _⟩

theorem exists_witt_tail {a : X → Ainf p R} (h : a ∈ witt p R T) :
    ∃ y ∈ tilt p R T, ∃ b ∈ witt p R T, ∀ s, a s = teichmuller p (y s) + p * b s := by
  choose b hb using fun s => exists_eq_teichmuller_add (a s)
  refine ⟨_, mem_witt.1 h 0, b, mem_witt.2 fun n m => ?_, hb⟩
  have : (fun s => b s * p) ∈ witt p R T := by
    convert sub_mem h (teichmuller_mem_witt (mem_witt.1 h 0)) using 1
    funext s
    rw [Pi.sub_apply]
    linear_combination -hb s
  simpa only [mul_charP_coeff_succ, map_pow (rt _), tiltRoot_succ_pow₂] using mem_witt.1 this (n + 1) (m + 1)

theorem IsUniform.theta_mem (hT : IsUniform T) {a : X → Ainf p R} (h : a ∈ witt p R T) :
    (fun s => theta p R C (a s)) ∈ T := hT.closed_pow (IsC.norm_p (p := p) (C := C) R) fun n => by
  induction n generalizing a with
  | zero => exact ⟨0, zero_mem _, by simp [norm_theta_le]⟩
  | succ n ih =>
    obtain ⟨y, hy, b, hb, e⟩ := exists_witt_tail h
    obtain ⟨g, hg, le⟩ := ih hb
    refine ⟨_, add_mem (hT.sharp_mem hy 0) (hT.const_mul p hg), fun s => ?_⟩
    simpa [e, sharp_def, ← mul_sub, pow_succ'] using mul_le_mul_of_nonneg_left (le s) (norm_nonneg (p : C))

theorem ne_zero_of_sharp {ϖ : PreTilt R p} (hϖ : sharp p R C ϖ = p) : ϖ ≠ 0 := fun e =>
  (norm_p_pos p C).ne' (by rw [← hϖ, e, sharp_zero, norm_zero])

theorem IsUniform.exists_witt_division (hT : IsUniform T) {ϖ : PreTilt R p} (hϖ : sharp p R C ϖ = p) (k : ℕ)
    {a : X → Ainf p R} (h : a ∈ witt p R T) (small : ∀ s, ‖theta p R C (a s)‖ ≤ ‖(p : C)‖ ^ k) :
    ∃ c ∈ witt p R T, ∀ s, (p : Ainf p R) ^ k ∣ a s - (teichmuller p ϖ - p) * c s := by
  induction k generalizing a with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy, b, hb, e⟩ := exists_witt_tail h
    have dvd (s) : ϖ ∣ y s := dvd_of_norm_sharp_le (C := C) <| by
      rw [hϖ]
      refine norm_le_of_near ((small s).trans (pow_le_of_le_one (norm_nonneg _) (IsC.norm_p R).le (by simp))) ?_
      simpa [e, sharp_def] using mul_le_mul_of_nonneg_left (norm_theta_le (C := C) (b s)) (norm_nonneg (p : C))
    choose z hz using dvd
    obtain rfl := funext hz
    have mem := teichmuller_mem_witt (hT.mem_tilt_of_mul (ne_zero_of_sharp hϖ) hy)
    obtain ⟨c, hc, dvd⟩ := ih (add_mem mem hb) fun s => le_of_mul_le_mul_left (by
      simpa [e, ← sharp_def, hϖ, ← mul_add, pow_succ'] using small s) (norm_p_pos p C)
    refine ⟨_, add_mem mem (mul_mem (natCast_mem _ p) hc), fun s => (dvd s).imp fun d hd => ?_⟩
    simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, e, map_mul] at hd ⊢
    linear_combination (p : Ainf p R) * hd

variable (p R) in
def periods (T : Subring (X → C)) : Subring (X → 𝐁) := hull p ((witt p R T).map ((ιb p R C).compLeft X))

theorem ιb_mem_periods {a : X → Ainf p R} (h : a ∈ witt p R T) : (fun s => ιb p R C (a s)) ∈ periods p R T :=
  mem_hull ⟨a, h, rfl⟩ fun _ => norm_ιb_le _

theorem moving_mem_periods {σ : X → PreTilt R p →+* PreTilt R p} (hσ : ∀ y, (fun s => σ s y) ∈ tilt p R T)
    {ψ : X → 𝐁 →+* 𝐁} (hψ : ∀ s a, ψ s (ιb p R C a) = ιb p R C (WittVector.map (σ s) a))
    (le : ∀ s b, ‖ψ s b‖ ≤ ‖b‖) (b : 𝐁) : (fun s => ψ s b) ∈ periods p R T := by
  refine ⟨⟨_, fun s => le s b⟩, fun ε pos => ?_⟩
  obtain ⟨k, a, y, e, near⟩ := exists_near b pos
  refine ⟨k, fun s => ψ s y, ⟨fun s => WittVector.map (σ s) a, mem_witt.2 fun n => hσ _, funext fun s => ?_⟩,
    fun s => by rw [← map_sub]; exact (le s _).trans near.le⟩
  simpa [hψ] using (congrArg (ψ s) e).symm

theorem IsUniform.periods (hT : IsUniform T) : IsUniform (periods p R T) :=
  isUniform_hull <| moving_mem_periods (σ := fun _ => .id _) (fun _ => mem_tilt fun _ => hT.const _)
    (ψ := fun _ => .id _) (fun _ _ => rfl) fun _ _ => le_rfl

theorem ev_ιb (a : Ainf p R) : ev p R C 0 (ιb p R C a) = theta p R C a := theta_fr_ιb 0 a

theorem exists_near_periods {F : X → 𝐁} (h : F ∈ periods p R T) (m : ℕ) :
    ∃ (k : ℕ) (g : X → 𝐁), ∃ a ∈ witt p R T, ∀ s, ιb p R C (a s) = p ^ k * g s ∧
      ‖F s - g s‖ ≤ ‖(p : 𝐁)‖ ^ (m + 1) := by
  obtain ⟨k, g, ⟨a, ha, e⟩, le⟩ := h.2 _ (pow_pos (norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)) (m + 1))
  exact ⟨k, g, a, ha, fun s => ⟨congrFun e s, le s⟩⟩

theorem IsUniform.ev_mem (hT : IsUniform T) {F : X → 𝐁} (h : F ∈ Kummer.periods p R T) :
    (fun s => ev p R C 0 (F s)) ∈ T := hT.closed_pow (IsC.norm_p (p := p) (C := C) R) fun m => by
  obtain ⟨k, g, a, ha, e⟩ := exists_near_periods h m
  refine ⟨_, hT.const_mul ((p : C) ^ k)⁻¹ (hT.theta_mem ha), fun s => ?_⟩
  rw [← ev_ιb, (e s).1, map_mul, map_pow, map_natCast,
    inv_mul_cancel_left₀ (pow_ne_zero _ (norm_pos_iff.1 (norm_p_pos p C))), ← map_sub]
  exact norm_ev_le 0 (e s).2

theorem IsUniform.exists_division (hT : IsUniform T) {ϖ : PreTilt R p} (hϖ : sharp p R C ϖ = p) {F : X → 𝐁}
    (h : F ∈ Kummer.periods p R T) (zero : ∀ s, ev p R C 0 (F s) = 0) :
    ∃ G ∈ Kummer.periods p R T, ∀ s, F s = ιb p R C (teichmuller p ϖ - p) * G s := by
  choose G hG using fun s => dvd_of_toDeRham_mem_fil_one (x := F s) (kerTheta_eq_span_sub hϖ) (mem_fil_one.2 (zero s))
  have ne : 0 < ‖ιb p R C (teichmuller p ϖ - p)‖ := by
    rw [sub_eq_add_neg, ← neg_one_mul, norm_ιb_add_mul, hϖ]
    exact lt_max_of_lt_left (norm_p_pos p C)
  refine ⟨G, hT.periods.closed fun ε pos => ?_, hG⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (mul_pos ne pos) (norm_p_tiltCompletion_lt_one (p := p) (R := R) (C := C))
  obtain ⟨k, g, a, ha, e⟩ := exists_near_periods h m
  obtain ⟨c, hc, dvd⟩ := hT.exists_witt_division hϖ (k + m) ha fun s => by
    rw [← ev_ιb, (e s).1, map_mul, map_pow, map_natCast, norm_mul, norm_pow, pow_add]
    gcongr
    simpa only [map_sub, zero, zero_sub, norm_neg] using norm_ev_le 0 (e s).2
  obtain ⟨r, hr⟩ : ∃ r : 𝐁, p ^ k * r = 1 := ((isUnit_p_gaussCompletion _ _ _).pow k).exists_right_inv
  refine ⟨_, hT.periods.const_mul r (ιb_mem_periods hc), fun s => le_of_mul_le_mul_left (le_trans ?_ hm.le) ne⟩
  obtain ⟨d, hd⟩ := dvd s
  have hd := congrArg (ιb p R C) hd
  rw [map_sub, map_mul, map_mul, map_pow, map_natCast, (e s).1] at hd
  rw [← norm_mul, show ιb p R C (teichmuller p ϖ - p) * (G s - r * ιb p R C (c s)) =
    (F s - g s) + p ^ m * ιb p R C d by linear_combination r * hd - hG s + (p ^ m * ιb p R C d - g s) * hr]
  refine norm_add_le_of ((e s).2.trans (pow_le_pow_of_le_one (norm_nonneg _) norm_p_tiltCompletion_lt_one.le m.le_succ)) ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_ιb_le d)

end FontaineMazurTheory.DeRham.Kummer
