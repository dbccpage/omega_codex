import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.KummerFunctions
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.PeriodMatrix

noncomputable section

set_option maxHeartbeats 1000000

open PeriodRingTheory WittVector Polynomial

namespace FontaineMazurTheory.DeRham.Kummer

theorem exists_form {A : Type} [CommRing A] {I N : Ideal A} {form : ℕ → A → Prop} {t l : A} (one : form 0 1)
    (add : ∀ {j a b}, form j a → form j b → form j (a + b))
    (mul : ∀ {j a b}, form j a → form 1 b → form (j + 1) (a * b)) (ht : form 1 t) (hl : form 1 l) (mem : l ∈ I)
    (gen : ∀ a ∈ I, ∃ b c, a - l * b - t * c ∈ N) (surj : ∀ a ∈ I, ∃ b c, form 1 b ∧ a - b - t * c ∈ N) (j : ℕ) :
    ∀ a ∈ I ^ j, ∃ b c, form j b ∧ a - b - t ^ j * c ∈ N := by
  have pow (j) : form j (l ^ j) := by
    induction j with
    | zero => rwa [pow_zero]
    | succ j ih => rw [pow_succ]; exact mul ih hl
  have key (j) : ∀ a ∈ I ^ (j + 1), ∃ g ∈ I, ∃ a' ∈ I ^ j, a - l ^ j * g - t * a' ∈ N := by
    induction j with
    | zero => exact fun a ha => ⟨a, by simpa using ha, 0, by simp⟩
    | succ j ih =>
      intro a ha
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on ha (fun a ha m hm => ?_) ?_
      · obtain ⟨g, hg, a', ha', e⟩ := ih a ha
        obtain ⟨b, c, e'⟩ := gen m hm
        refine ⟨b * g, I.mul_mem_left _ hg, a' * (b * l) + c * a,
          add_mem (pow_succ I j ▸ Ideal.mul_mem_mul ha' (I.mul_mem_left _ mem)) (Ideal.mul_mem_left _ _ ha), ?_⟩
        exact N.mem_of_dvd (dvd_of_eq (by ring)) (add_mem (N.mul_mem_left a e') (N.mul_mem_left (l * b) e))
      · rintro x y ⟨g, hg, a, ha, e⟩ ⟨g', hg', a', ha', e'⟩
        exact ⟨_, add_mem hg hg', _, add_mem ha ha', N.mem_of_dvd (dvd_of_eq (by ring)) (add_mem e e')⟩
  induction j with
  | zero => exact fun a _ => ⟨1, a - 1, one, by simp⟩
  | succ j ih =>
    intro a ha
    obtain ⟨g, hg, a', ha', e⟩ := key j a ha
    obtain ⟨b, c, hb, e'⟩ := surj g hg
    obtain ⟨b', c', hb', e''⟩ := ih _ (add_mem ha' (Ideal.mul_mem_left _ c (Ideal.pow_mem_pow mem j)))
    exact ⟨_, c', add (mul (pow j) hb) (mul hb' ht), N.mem_of_dvd (dvd_of_eq (by ring))
      (add_mem (add_mem e (N.mul_mem_left (l ^ j) e')) (N.mul_mem_left t e''))⟩

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (GalK ℚ_[p])} (F : Family H)

local notation "𝒪" => PadicAlgClosureIntegers₄ p
local notation "𝐂" => CompletedAlgebraicClosure (PadicInt p) (Padic p)
local notation "𝐁" => BB p (PadicAlgClosureIntegers₄ p) (CompletedAlgebraicClosure (PadicInt p) (Padic p))
local notation "ϖ" => pFlat₂ p (PadicInt p) (Padic p)
local notation "𝐭" => tB p (PadicAlgClosureIntegers₄ p) (CompletedAlgebraicClosure (PadicInt p) (Padic p))

theorem frobenius_padicToPeriodRing (c : ℚ_[p]) : fr (padicToTiltCompletion p 𝒪 𝐂 c) = padicToTiltCompletion p 𝒪 𝐂 c := (exists_padicToTiltCompletion p 𝒪 𝐂).choose_spec.2.2.1 c

theorem eval_padicToPeriodRing (c : ℚ_[p]) : ev p 𝒪 𝐂 0 (padicToTiltCompletion p 𝒪 𝐂 c) = qC p 𝒪 𝐂 c :=
  congrArg (thetaP p 𝒪 𝐂) ((exists_padicToTiltCompletion p 𝒪 𝐂).choose_spec.2.1 c)

theorem padicToCompletion_coe (c : ℤ_[p]) : qC p 𝒪 𝐂 c = algebraMap 𝒪 𝐂 (algebraMap ℤ_[p] 𝒪 c) := eq_of_le_pow (p := p) 𝒪 fun n => by
  obtain ⟨d, hd⟩ := Family.dvd_sub_appr c n
  rw [sub_eq_iff_eq_add.1 hd]
  simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, map_add, map_mul, map_pow,
    map_natCast, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) ((norm_sub_le_max _ _).trans (max_le (norm_padicToCompletion_le_one d.2) (IsC.le_one p _)))

theorem norm_le_one_of_padicToCompletion {c : ℚ_[p]} (h : ‖qC p 𝒪 𝐂 c‖ ≤ 1) : ‖c‖ ≤ 1 := by
  by_contra! lt
  have inv : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ lt
  obtain ⟨d, hd⟩ := (PadicInt.norm_lt_one_iff_dvd ⟨c⁻¹, inv.le⟩).1 inv
  have hd : c⁻¹ = p * d := congrArg Subtype.val hd
  have := congrArg (‖qC p 𝒪 𝐂 ·‖) (inv_mul_cancel₀ (norm_pos_iff.1 (one_pos.trans lt)))
  simp only [hd, map_mul, map_natCast, map_one, norm_one] at this
  refine (IsC.norm_p (p := p) (C := 𝐂) 𝒪).not_ge ?_
  simpa only [this, mul_one] using norm_mul_le_of_le (norm_mul_le_of_le (le_refl ‖(p : 𝐂)‖) (norm_padicToCompletion_le_one (R := 𝒪) d.2)) h

theorem exists_eq_padic_mul_period_pow {w : ℕ} {y c : 𝐁} (eig : fr y = p ^ w * y)
    (h : jB p 𝒪 𝐂 (y - 𝐭 ^ w * c) ∈ fil p 𝒪 (w + 1)) :
    ∃ k : ℚ_[p], y = padicToTiltCompletion p 𝒪 𝐂 k * 𝐭 ^ w ∧ qC p 𝒪 𝐂 k = ev p 𝒪 𝐂 0 c := by
  rw [mem_fil_iff_cyclotomicPeriod_pow_dvd (C := 𝐂), map_sub, map_mul, map_pow] at h
  obtain ⟨y, rfl⟩ := tB_pow_dvd_of_eigenvector one_pos w (x := y) (eig_nat.2 eig) fun i hi => by
    obtain rfl : i = 0 := by omega
    exact (mem_fil_iff_cyclotomicPeriod_pow_dvd (C := 𝐂)).2 ((dvd_sub_left (dvd_mul_right _ _)).1 ((pow_dvd_pow _ w.le_succ).trans h))
  rw [map_mul, map_pow, eig_one.1 cyclotomicPeriod_spec.2.1, mul_pow, ← mul_assoc] at eig
  obtain ⟨k, rfl⟩ : ∃ k, padicToTiltCompletion p 𝒪 𝐂 k = y := (exists_padicToTiltCompletion p 𝒪 𝐂).choose_spec.2.2.2 y
    (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (norm_pos_iff.1 norm_p_tiltCompletion_pos)) (pow_ne_zero _ period_tB_ne_zero)) eig)
  obtain ⟨d, hd⟩ := h
  simp only [map_mul, map_pow] at hd
  have h : jB p 𝒪 𝐂 (padicToTiltCompletion p 𝒪 𝐂 k) - jB p 𝒪 𝐂 c = jB p 𝒪 𝐂 𝐭 ^ 1 * d :=
    mul_left_cancel₀ (pow_ne_zero w (toDeRham_t_ne_zero (p := p) (R := 𝒪) (C := 𝐂))) (by linear_combination hd)
  replace h := (mem_fil_one (C := 𝐂)).1 ((mem_fil_iff_cyclotomicPeriod_pow_dvd (C := 𝐂)).2 ⟨d, h⟩)
  simp only [map_sub, sub_eq_zero] at h
  exact ⟨k, mul_comm _ _, (eval_padicToPeriodRing k).symm.trans h⟩

namespace Family

def kummerSpan : Submodule ℚ_[p] (F.Sheet → ℚ_[p]) :=
  .span ℚ_[p] ((fun (κ : F.Sheet → ℤ_[p]) z => (κ z : ℚ_[p])) '' F.kummer)

theorem one_mem_kummerSpan : 1 ∈ F.kummerSpan := Submodule.subset_span ⟨1, F.isKummer_const 1, rfl⟩

theorem ConstantsAreKummer.mem {F : Family H} (h : F.ConstantsAreKummer) {k : F.Point → ℚ_[p]}
    (mem : (fun s => qC p 𝒪 𝐂 (k s)) ∈ F.hol) : (fun z => k z.point) ∈ F.kummerSpan := by
  obtain ⟨a, ha⟩ := F.exists_pow_mul_norm_le mem
  have e (s) : qC p 𝒪 𝐂 (p ^ a * k s) = p ^ a * qC p 𝒪 𝐂 (k s) := by rw [map_mul, map_pow, map_natCast]
  let k' (s) : ℤ_[p] := ⟨p ^ a * k s, norm_le_one_of_padicToCompletion (e s ▸ ha s)⟩
  refine (Submodule.smul_mem_iff _ (pow_ne_zero a (NeZero.ne (p : ℚ_[p])))).1
    (Submodule.subset_span ⟨_, h k' fun n => ?_, rfl⟩)
  obtain ⟨f, near⟩ := F.exists_value_near (F.isUniform.const_mul ((p : 𝐂) ^ a) mem) ha n
  refine ⟨f, fun s => IsC.dvd (p := p) (C := 𝐂) _ _ ?_⟩
  rw [map_sub, ← padicToCompletion_coe, map_pow, map_natCast, norm_pow, norm_sub_rev, show (k' s : ℚ_[p]) = p ^ a * k s from rfl, e]
  exact near s

def Periods : Type := periods p 𝒪 F.hol

instance : CommRing F.Periods := inferInstanceAs (CommRing (periods p 𝒪 F.hol))

def fibre (s : F.Point) : F.Periods →+* 𝐁 := (Pi.evalRingHom _ s).comp (periods p 𝒪 F.hol).subtype

theorem fibre_ext {a b : F.Periods} (h : ∀ s, F.fibre s a = F.fibre s b) : a = b := Subtype.ext (funext h)

theorem fibre_mem (a : F.Periods) : (fun s => F.fibre s a) ∈ periods p 𝒪 F.hol := a.2

theorem exists_fibre {G : F.Point → 𝐁} (h : G ∈ periods p 𝒪 F.hol) : ∃ a, ∀ s, F.fibre s a = G s :=
  ⟨⟨G, h⟩, fun _ => rfl⟩

theorem exists_fibre_hom {ψ : F.Point → 𝐁 →+* 𝐁} (h : ∀ b, (fun s => ψ s b) ∈ periods p 𝒪 F.hol) :
    ∃ f : 𝐁 →+* F.Periods, ∀ s b, F.fibre s (f b) = ψ s b :=
  ⟨(RingHom.pi ψ).codRestrict (periods p 𝒪 F.hol) h, fun _ _ => rfl⟩

def const : 𝐁 →+* F.Periods := (F.exists_fibre_hom (ψ := fun _ => .id _) F.isUniform.periods.const).choose

@[simp] theorem fibre_const (s : F.Point) (b : 𝐁) : F.fibre s (F.const b) = b :=
  (F.exists_fibre_hom (ψ := fun _ => .id _) F.isUniform.periods.const).choose_spec s b

def centre : Ideal F.Periods where
  carrier := {a | ∃ h ∈ F.hol, ∀ s, ev p 𝒪 𝐂 0 (F.fibre s a) = F.value F.x s * h s}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := fun ⟨h, mem, e⟩ ⟨h', mem', e'⟩ => ⟨h + h', add_mem mem mem', fun s => by
    simp only [map_add, e, e', Pi.add_apply, mul_add]⟩
  smul_mem' := fun c _ ⟨h, mem, e⟩ => ⟨_, mul_mem (F.isUniform.ev_mem (F.fibre_mem c)) mem, fun s => by
    simp only [smul_eq_mul, map_mul, e, Pi.mul_apply]; ring⟩

def IsForm (j : ℕ) (a : F.Periods) : Prop := (∀ s, fr (F.fibre s a) = p ^ j * F.fibre s a) ∧
  ∃ κ ∈ F.kummerSpan ^ j, ∀ z : F.Sheet, F.fibre z.point a = padicToTiltCompletion p 𝒪 𝐂 (κ z) * 𝐭 ^ j

theorem exists_isForm {h : F.Point → 𝐂} (mem : h ∈ F.hol) :
    ∃ a, F.IsForm 1 a ∧ ∀ s, ev p 𝒪 𝐂 0 (F.fibre s a) = F.value F.x s * h s := by
  obtain ⟨n, L, κ, log, e⟩ := F.exists_logarithm_eq mem
  obtain ⟨a, ha⟩ := F.exists_fibre (F.isUniform.periods.const_mul (padicToTiltCompletion p 𝒪 𝐂 ((p : ℚ_[p]) ^ n)⁻¹) log.mem)
  refine ⟨a, ⟨fun s => ?_, ((p : ℚ_[p]) ^ n)⁻¹ • fun z => (κ z : ℚ_[p]), ?_, fun z => ?_⟩, fun s => ?_⟩
  · rw [ha, map_mul, frobenius_padicToPeriodRing, log.eigen]; ring
  · rw [pow_one]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨κ, log.isKummer, rfl⟩)
  · rw [ha, log.central, Pi.smul_apply, smul_eq_mul, map_mul]; ring
  · rw [ha, map_mul, eval_padicToPeriodRing, e, map_inv₀, map_pow, map_natCast,
      inv_mul_cancel_left₀ (pow_ne_zero _ (norm_pos_iff.1 (norm_p_pos p 𝐂)))]

theorem exists_ev_eq {h : F.Point → 𝐂} (mem : h ∈ F.hol) : ∃ a, ∀ s, ev p 𝒪 𝐂 0 (F.fibre s a) = h s := by
  obtain ⟨n, G, hG, e⟩ := F.exists_periods_eq mem
  obtain ⟨a, ha⟩ := F.exists_fibre (F.isUniform.periods.const_mul (padicToTiltCompletion p 𝒪 𝐂 ((p : ℚ_[p]) ^ n)⁻¹) hG)
  refine ⟨a, fun s => ?_⟩
  rw [ha, map_mul, eval_padicToPeriodRing, e, map_inv₀, map_pow, map_natCast,
    inv_mul_cancel_left₀ (pow_ne_zero _ (norm_pos_iff.1 (norm_p_pos p 𝐂)))]

theorem exists_sub_t_mul {a : F.Periods} (zero : ∀ s, ev p 𝒪 𝐂 0 (F.fibre s a) = 0) (m : ℕ) :
    ∃ c, ∀ s, jB p 𝒪 𝐂 (F.fibre s (a - F.const 𝐭 * c)) ∈ fil p 𝒪 m := by
  obtain ⟨G, mem, e⟩ := F.isUniform.exists_division (sharp_pFlat₂ p ℤ_[p] ℚ_[p]) (F.fibre_mem a) zero
  obtain ⟨d, hd⟩ := (mem_fil_iff_cyclotomicPeriod_pow_dvd (C := 𝐂) (n := 1) (x := iota p 𝒪 (teichmuller p ϖ - p))).1 (by
    rw [mem_fil_one (C := 𝐂), thetaP_iota, map_sub, ← sharp_def, sharp_pFlat₂, map_natCast, sub_self])
  obtain ⟨b, hb⟩ := exists_sub_mem_fil d m
  obtain ⟨c, hc⟩ := F.exists_fibre (F.isUniform.periods.const_mul b mem)
  refine ⟨c, fun s => Ideal.mem_of_dvd _ ⟨-jB p 𝒪 𝐂 𝐭 * jB p 𝒪 𝐂 (G s), ?_⟩ hb⟩
  rw [map_sub, map_sub, e, map_mul, toDeRham_apply_Ainf, hd]
  simp only [map_mul, fibre_const, hc]
  ring

theorem isForm_of_mem (hF : F.ConstantsAreKummer) {w : ℕ} (pos : 0 < w) {a : F.Periods} (mem : a ∈ F.centre ^ w)
    (eig : ∀ s, fr (F.fibre s a) = p ^ w * F.fibre s a) : F.IsForm w a := by
  let N : Ideal F.Periods := ⨅ s, (fil p 𝒪 (w + 1)).comap ((jB p 𝒪 𝐂).comp (F.fibre s))
  have hN (a) : a ∈ N ↔ ∀ s, jB p 𝒪 𝐂 (F.fibre s a) ∈ fil p 𝒪 (w + 1) := Ideal.mem_iInf
  obtain ⟨l, hl, el⟩ := F.exists_isForm (one_mem F.hol)
  obtain ⟨b, c, ⟨eig', κ, hκ, central⟩, rest⟩ := exists_form (I := F.centre) (N := N) (form := F.IsForm)
    (t := F.const 𝐭) ⟨by simp, 1, by rw [pow_zero]; exact Submodule.one_le.1 le_rfl, by simp⟩
    (fun ⟨e, κ, h, c⟩ ⟨e', κ', h', c'⟩ => ⟨fun s => by simp only [map_add, e, e', mul_add], _, add_mem h h',
      fun z => by simp only [map_add, c, c', Pi.add_apply, add_mul]⟩)
    (fun ⟨e, κ, h, c⟩ ⟨e', κ', h', c'⟩ => ⟨fun s => by simp only [map_mul, e, e']; ring, κ * κ',
      by rw [pow_add]; exact Submodule.mul_mem_mul h h', fun z => by simp only [map_mul, c, c', Pi.mul_apply]; ring⟩)
    ⟨fun s => by rw [fibre_const, pow_one]; exact eig_one.1 cyclotomicPeriod_spec.2.1, 1, by simpa using F.one_mem_kummerSpan, by simp⟩
    hl ⟨1, one_mem _, el⟩
    (fun a ⟨h, mem, e⟩ => by
      obtain ⟨b, hb⟩ := F.exists_ev_eq mem
      obtain ⟨c, hc⟩ := F.exists_sub_t_mul (a := a - l * b) (fun s => by simp [e, el, hb]) (w + 1)
      exact ⟨b, c, (hN _).2 hc⟩)
    (fun a ⟨h, mem, e⟩ => by
      obtain ⟨b, form, hb⟩ := F.exists_isForm mem
      obtain ⟨c, hc⟩ := F.exists_sub_t_mul (a := a - b) (fun s => by simp [e, hb]) (w + 1)
      exact ⟨b, c, form, (hN _).2 hc⟩) w a mem
  choose k hk value using fun s => exists_eq_padic_mul_period_pow (w := w) (y := F.fibre s a - F.fibre s b) (c := F.fibre s c)
    (by rw [map_sub, eig, eig', mul_sub]) (by simpa only [map_sub, map_mul, map_pow, fibre_const] using (hN _).1 rest s)
  have last := hF.mem (k := k) (by simpa only [value] using F.isUniform.ev_mem (F.fibre_mem c))
  refine ⟨eig, _, add_mem hκ (le_self_pow (Submodule.one_le.2 F.one_mem_kummerSpan) pos.ne' last), fun z => ?_⟩
  rw [Pi.add_apply, map_add]
  linear_combination hk z.point + central z

theorem exists_isMotion : ∃ (moving : 𝐁 →+* F.Periods) (l : F.Periods), IsMotion H F.centre moving F.const l ∧
    (∀ s, (∀ b, F.fibre s (moving (fr b)) = fr (F.fibre s (moving b))) ∧ fr (F.fibre s l) = p * F.fibre s l) ∧
    ∀ z : F.Sheet, (F.fibre z.point).comp moving = (plus p ℤ_[p] ℚ_[p]).a z.σ ∧
      F.fibre z.point l = (plus p ℤ_[p] ℚ_[p]).τ z.σ := by
  obtain ⟨ψ, hψ, mem, comm, central⟩ := F.exists_onPeriods
  obtain ⟨moving, hm⟩ := F.exists_fibre_hom mem
  obtain ⟨η, hη, h, hol, e⟩ := F.exists_ratio
  choose ratio small e using e
  obtain ⟨l, hl⟩ := F.exists_fibre (F.isUniform.teichmullerLog_mem_periods hη small)
  obtain ⟨z, hz⟩ := F.exists_fibre (teichmuller_sub_one_mem hη)
  refine ⟨moving, l, ⟨⟨0, zero_mem _, fun s => ?_⟩, fun a ha => F.fibre_ext fun s => ?_, fun a y fix hy => ?_, z,
    ⟨h, hol, fun s => ?_⟩, F.fibre_ext fun s => ?_, fun m => ?_⟩, fun s => ⟨fun b => ?_, ?_⟩, fun z => ⟨?_, ?_⟩⟩
  · rw [fibre_const, ev_ιb, map_sub, ← sharp_def, sharp_pFlat₂, map_natCast, sub_self, Pi.zero_apply, mul_zero]
  · rw [hm, hψ, fibre_const]
    exact congrArg _ (WittVector.ext fun n => F.onTilt_kap s (ha n))
  · obtain ⟨h, hol, e⟩ := F.exists_sharp_onTilt fix hy
    refine ⟨h, hol, fun s => ?_⟩
    rw [map_sub, map_sub, hm, hψ, fibre_const, map_teichmuller, ev_ιb, ev_ιb, ← sharp_def, ← sharp_def, (e s).2,
      add_sub_cancel_left]
  · rw [hz, ev_teichmuller_sub_one, e]
  · rw [hm, hψ, map_teichmuller, ratio]
    simp only [map_mul, map_add, map_one, fibre_const, hz, add_sub_cancel]
  · obtain ⟨T, hT⟩ := F.exists_fibre (F.isUniform.logTail_mem hη small m)
    refine ⟨T, F.fibre_ext fun s => ?_⟩
    rw [map_sub, map_mul, map_pow, map_logSum, hl, hT, hz, teichmullerLog_eq_add_tail (small s) m,
      show (F.fibre s).comp (F.const.comp (padicToTiltCompletion p 𝒪 𝐂)) = padicToTiltCompletion p 𝒪 𝐂 from RingHom.ext fun _ => F.fibre_const s _,
      add_sub_cancel_left]
  · rw [hm, hm, comm]
  · rw [hl]; exact eig_one.1 (eigenvector_teichmullerLog (norm_sharp_sub_one_lt' (small s)))
  · exact (RingHom.ext (hm z.point)).trans (central z)
  · refine (hl _).trans (congrArg (lg p 𝒪 𝐂) (mul_left_cancel₀ (pflat_ne_zero (p := p) (O := ℤ_[p]) (K := ℚ_[p])) ?_))
    rw [← ratio, onTilt_sheet, smul_eq_kummerCocycle_mul, mul_comm]

theorem coefficient_mem (hH : IsOpen (H : Set (GalK ℚ_[p]))) (hF : F.ConstantsAreKummer) {d w h : ℕ} (pos : 0 < w)
    {ρ : GalK ℚ_[p] →* GL (Fin d) ℚ_[p]} {s A A'}
    (hA : IsPeriodMatrix (plus p ℤ_[p] ℚ_[p]) ρ (H ⊓ inertia ℤ_[p] ℚ_[p]) w h s A A') (i j : Fin d) :
    (fun z : F.Sheet => ρ z.σ⁻¹ i j) ∈ F.kummerSpan ^ w := by
  obtain ⟨ι, _, a, b, eig, central⟩ := hA.exists_expression _ i j
  obtain ⟨moving, l, motion, comm, sheet⟩ := F.exists_isMotion
  have e (s) : F.fibre s (∑ k, (a k).eval₂ moving l * F.const (b k)) =
      ∑ k, (a k).eval₂ ((F.fibre s).comp moving) (F.fibre s l) * b k := by
    simp only [map_sum, map_mul, hom_eval₂, fibre_const]
  obtain ⟨-, κ, mem, hκ⟩ := F.isForm_of_mem hF pos
    (motion.sum_mem hH a b fun g hg => Dvd.intro_left _ (central g hg).symm)
    fun s => by rw [e]; exact eig _ _ (comm s).1 (comm s).2
  suffices (fun z : F.Sheet => ρ z.σ⁻¹ i j) = κ from this ▸ mem
  refine funext fun z => (padicToTiltCompletion p 𝒪 𝐂).injective (mul_right_cancel₀ (pow_ne_zero w period_tB_ne_zero) ?_)
  rw [← hκ, e, (sheet z).1, (sheet z).2]
  exact (central _ z.mem).symm

end Family

end FontaineMazurTheory.DeRham.Kummer
