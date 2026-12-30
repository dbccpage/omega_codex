import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.Nonvanishing.Twist
import Gln.GaussianModel.RankTwo.Automorphic.AnalyticStatements.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Reflection.Parameters

noncomputable section
namespace Automorphic.Reflection
open NumberField Finset ComplexConjugate Filter Asymptotics
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S P : Finset (Place F)} {p m n : ℕ} {v : Place F} {a b a' b' : Ideal (𝓞 F) → ℂ}
attribute [local irreducible] ideals

def inner (a b : Ideal (𝓞 F) → ℂ) (u h : ℝ) : ℂ := ∑ 𝔫 ∈ block F u h, a 𝔫 * conj (b 𝔫) * wt 𝔫

theorem without_dvd {c 𝔫} (one : ∀ v, c v 0 = 1) (n : 𝔫 ≠ ⊥) (m : v ∈ S) (d : v.asIdeal ∣ 𝔫) : euler (without S c) 𝔫 = 0 := by
  rw [euler_without one n, ite_eq_right_iff]; exact fun h => (h v m d).elim

theorem without_norm {c} (one : ∀ v, c v 0 = 1) (prime : p.Prime) (h : ∀ w, p ∣ pnorm w → w ∈ S) (𝔫 : Ideal (𝓞 F)) (n : 𝔫 ≠ ⊥) (d : p ∣ 𝔫.absNorm) :
    euler (without S c) 𝔫 = 0 := by
  rw [← prod_primeFactors n, map_prod, prime.prime.dvd_finsetProd_iff] at d
  obtain ⟨w, m, d⟩ := d
  exact without_dvd one n (h w (prime.dvd_of_dvd_pow (d.trans (map_pow _ _ _).dvd))) ((mem_primeFactors n).1 m)

variable (S a b a' b' m n) in
structure Chain where
  Ω : Type
  U : Ultrafilter Ω
  o : Ω → Setup S
  K : Ω → Finset ((Place F → ℤ) × ℝ)
  fits (x) : (o x).Fits a b a' b' m n (K x)
  tendsto : Tendsto (fun x => (o x).t) U atTop
  mem (g) : ∀ᶠ x in U, g ∈ K x
  small (n : ℕ) : ∀ᶠ t : ℝ in atTop, Small a b (t ^ n) t

namespace Chain
variable (C : Chain S m n a b a' b')

def tiny : Submodule ℂ (C.Ω → ℂ) where
  carrier := {f | f =O[C.U] fun x => ((C.o x).t ^ 2)⁻¹}
  add_mem' := .add
  zero_mem' := isBigO_zero ..
  smul_mem' c _ h := h.const_smul_left c

theorem eq_zero {f : C.Ω → ℂ} (c : ℝ) (h : ∀ᶠ x in C.U, ‖f x‖ ≤ c / (C.o x).t ^ 2) : C.tiny.mkQ f = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (.of_bound c (by simpa [div_eq_mul_inv] using h))

theorem le_log (R : ℝ) : ∀ᶠ x in C.U, R ≤ ((C.o x).t ^ 50).log :=
  (Real.tendsto_log_atTop.comp ((tendsto_pow_atTop (by norm_num)).comp C.tendsto)).eventually_ge_atTop R

theorem near (g : (Place F → ℤ) × ℝ) : ∀ᶠ x in C.U, ∀ y ∈ Set.Icc 0 1, letI o := C.o x
    o.Mirrors a' o.ε o.κ (o.t ^ n) (o.u + g.2 + y - shift S g.1) ∧ o.Mirrors b' o.ε' o.κ' (o.t ^ n) (o.u + g.2 + y) := by
  filter_upwards [C.le_log (|g.2| + |shift S g.1| + 4)] with x l y m
  exact ⟨((C.fits x).near (l.trans' (by grind))).1, ((C.fits x).near (l.trans' (by grind))).2⟩

theorem same (g) : C.tiny.mkQ (fun x => (C.o x).long a' b' g) = C.tiny.mkQ fun x => (C.o x).short a' b' g := by
  rw [← sub_eq_zero, ← map_sub]; exact C.eq_zero 8 ((C.near g).mono fun x h => (C.o x).pair_sub fun y m => (h y m).imp (·.2) (·.2))

theorem zero (two : 2 ≤ m) (y) : C.tiny.mkQ (fun x => (C.o x).long a b (0, y)) = (ramp 1 : ℂ) • C.tiny.mkQ fun x => inner a b ((C.o x).u + y) (C.o x).h := by
  rw [← sub_eq_zero, ← map_smul, ← map_sub]
  refine C.eq_zero (1 + 4 * ramp 1) ?_
  filter_upwards [C.mem (0, y), C.le_log (|y| + 2), C.tendsto.eventually (C.small (50 * (m + 1)))] with x mem l small
  have := abs_le.1 (le_refl |y|); have := small.one; have two : (2 : ℝ) ≤ m := mod_cast two
  refine ((C.o x).long_zero small ?_ ?_).trans (by grw [(C.fits x).error _ mem, add_div])
  · rw [(C.fits x).eq]; nlinarith [abs_nonneg y]
  · rw [← Real.le_log_iff_exp_le (by positivity), pow_mul, Real.log_pow, (C.fits x).eq]; push_cast; linarith

theorem degree (prime : p.Prime) (za : ∀ 𝔫 ≠ ⊥, p ∣ 𝔫.absNorm → a 𝔫 = 0) (zb : ∀ 𝔫 ≠ ⊥, p ∣ 𝔫.absNorm → b 𝔫 = 0) (g h : _ × ℝ)
    (ne : form S (fun w => ((pnorm w).factorization p : ℤ)) g.1 ≠ form S (fun w => ((pnorm w).factorization p : ℤ)) h.1) :
    C.tiny.mkQ (fun x => (C.o x).short a b g) = 0 ∨ C.tiny.mkQ (fun x => (C.o x).short a b h) = 0 := by
  have far (g : _ × ℝ) (h : ∀ᶠ x in C.U, Far p ((C.o x).t ^ 20) (2 / (C.o x).t ^ 50) ((C.o x).κ' - (C.o x).κ - shift S g.1)) :
      C.tiny.mkQ (fun x => (C.o x).short a b g) = 0 := C.eq_zero 11 <| by
    filter_upwards [h, C.near g, C.tendsto.eventually (C.small n), C.tendsto.eventually_ge_atTop 2] with x far near small two
    exact (C.o x).short_le small (one_le_pow₀ small.one) (C.fits x).big two za zb (fun y m => (near y m).imp (·.1) (·.1)) far
  refine (Ultrafilter.eventually_or.1 ?_).imp (far g) (far h)
  have nz {𝔫 : Ideal (𝓞 F)} := mt (Ideal.absNorm_eq_zero_iff (I := 𝔫)).1
  rw [← sub_ne_zero, ← map_sub, form_eq (fun 𝔫 => (𝔫.absNorm.factorization p : ℤ)) fun n m => by simp [Nat.factorization_mul (nz n) (nz m)],
    sub_ne_zero, Ne, Nat.cast_inj] at ne
  filter_upwards [C.tendsto.eventually_gt_atTop (4 * ((numerator S (g.1 - h.1)).absNorm + (numerator S (-(g.1 - h.1))).absNorm))] with x l
  have one := (C.o x).one
  convert far_or prime (nz (numerator_ne _)) (nz (numerator_ne _)) ne _ using 2
  · rw [add_sub_assoc, ← lg, ← lg, ← form_eq lg logAbsNorm_mul, map_sub]; ring
  · field_simp; linarith [le_self_pow₀ one (show 10 ≠ 0 by norm_num)]

end Chain

theorem exists_saving {y z : ℂ} {r : ℝ} (two : 2 ≤ m) (small : ∀ n : ℕ, ∀ᶠ t : ℝ in atTop, Small a b (t ^ n) t)
    (fits : ∀ K, ∀ᶠ t in atTop, ∀ h ∈ Set.Icc 0 1, ∃ o : Setup S, o.t = t ∧ o.h = h ∧ o.Fits a b a' b' m n K)
    (h : ∀ C : Chain S m n a b a' b', y • C.tiny.mkQ (fun x => (C.o x).long a b (0, 0)) = z • C.tiny.mkQ fun x => (C.o x).long a b (0, r)) :
    ∃ δ > 0, ∀ᶠ u in atTop, ∀ h ∈ Set.Icc 0 1, ‖y * inner a b u h - z * inner a b (u + r) h‖ ≤ (-δ * u).exp := by
  have pos : 0 < (m * 50 : ℝ)⁻¹ := by positivity
  refine ⟨_, pos, ?_⟩
  by_contra! bad
  have tend := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop pos)
  have (x : _ × ℝ) : ∃ o : Setup S, o.Fits a b a' b' m n x.1 ∧ x.2 ≤ o.t ∧ o.t⁻¹ < ‖y * inner a b o.u o.h - z * inner a b (o.u + r) o.h‖ := by
    obtain ⟨u, ⟨h, mem, lt⟩, fits, le⟩ := (bad.and_eventually (tend.eventually ((fits x.1).and (eventually_ge_atTop x.2)))).exists
    obtain ⟨o, (e : _ = Real.exp (_ * u)), rfl, fits⟩ := fits h mem
    refine ⟨o, fits, e ▸ le, ?_⟩
    rwa [show o.u = u by rw [fits.eq, Real.log_pow, e, Real.log_exp]; push_cast; field_simp, e, ← Real.exp_neg, ← neg_mul]
  choose o fits le lt using this
  have U := Ultrafilter.of_le (atTop ×ˢ atTop : Filter (Finset ((Place F → ℤ) × ℝ) × ℝ))
  let C : Chain S m n a b a' b' := ⟨_, _, o, _, fits, tendsto_atTop_mono le (tendsto_snd.mono_left U),
    fun g => ((tendsto_fst.mono_left U).eventually_ge_atTop {g}).mono fun _ => singleton_subset_iff.1, small⟩
  have e := h C
  rw [C.zero two, C.zero two, smul_comm y, smul_comm z, (smul_right_injective _ (Complex.ofReal_ne_zero.2 ramp_one_pos.ne')).eq_iff, ← map_smul, ← map_smul] at e
  obtain ⟨c, e⟩ := IsBigO.bound ((Submodule.Quotient.eq _).1 e)
  obtain ⟨x, e, l⟩ := (e.and (C.tendsto.eventually_ge_atTop c)).exists
  have := (o x).one
  refine (lt x).not_ge (le_trans (b := c / (o x).t ^ 2) (by simpa [div_eq_mul_inv] using e) ?_)
  field_simp; exact l

theorem continues_convolution {y z : ℂ} {r : ℝ} (ma : Moment a' 2) (mb : Moment b 2) (same : ∀ 𝔫 ≠ ⊥, a 𝔫 * conj (b 𝔫) = a' 𝔫 * conj (b 𝔫))
    (h : ∃ δ > 0, ∀ᶠ u in atTop, ∀ h ∈ Set.Icc 0 1, ‖y * inner a b u h - z * inner a b (u + r) h‖ ≤ (-δ * u).exp) :
    Continues fun s => (y - z * Complex.exp ((s - 1) * r)) * convolution a' b s := by
  obtain ⟨δ, p, h⟩ := h
  have e {w : ℂ} (p : 0 < w.re) (𝔫) : a 𝔫 * conj (b 𝔫) * wt 𝔫 * Complex.exp (-w * lg 𝔫) = a' 𝔫 * conj (b 𝔫) / (𝔫.absNorm : ℂ) ^ (w + 1) := by
    obtain rfl | n := eq_or_ne 𝔫 ⊥
    · simp [wt, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re (s := w + 1) (by simpa))]
    rw [same _ n]
    have n : (𝔫.absNorm : ℂ) ≠ 0 := mod_cast (norm_pos n).ne'
    rw [Complex.cpow_add _ _ n, Complex.cpow_one, Complex.cpow_def_of_ne_zero n, neg_mul, Complex.exp_neg, mul_comm w]; simp [wt, lg]; ring
  obtain ⟨σ, l, G, d, eq⟩ := continues (e := fun 𝔫 => a 𝔫 * conj (b 𝔫) * wt 𝔫) (by simp [wt]) (fun w p => by
    simp only [e p]; exact (Moment.mul (j := 1) ma (mb.mono (a := fun 𝔫 => conj (b 𝔫)) (by simp))).summable le_rfl (by simpa)) p h
  exact ⟨σ, l, G, d, fun s l => by simp only [eq s l, e (w := s - 1) (by simpa), sub_add_cancel, convolution]⟩

theorem unitary_of {α β : ℂ} (n : ‖α * β‖ = 1) (h : conj (α + β) = α⁻¹ + β⁻¹) : Unitary (α + β) (α * β) := by
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (norm_ne_zero_iff.1 (n.trans_ne one_ne_zero))
  rw [Unitary, ← Complex.inv_eq_conj n, h]; constructor <;> field

theorem norm_det (f : Eigenform F) (h : ¬v.asIdeal ∣ f.level) : ‖f.α v * f.β v‖ = 1 := by
  obtain ⟨x, e⟩ := v.valuedAdicCompletion_surjective F (WithZero.exp (-1))
  rw [f.det v (.mk0 x (by rintro rfl; exact WithZero.exp_ne_zero (e.symm.trans (map_zero _)))) h e, Circle.norm_coe]

variable [HasUnitarity] [HasFourth] [HasWiltonBound] [HasFamilies]

theorem convolves {f : Eigenform F} (whole : Moment (euler fun v => sym (f.α v) (f.β v)) 2) (smooth : SmoothTwists (euler fun v => sym (f.α v) (f.β v)))
    (A : Tempered F) : RankinSelbergContinues A f := by
  obtain ⟨E, good⟩ := (eventually_outside (A.roots.and (eventually_not_dvd f.level_ne_bot))).exists
  have finite {p : ℕ} (prime : p.Prime) : {w : Place F | p ∣ pnorm w}.Finite := by
    refine (eventually_cofinite.1 (eventually_not_dvd (𝔫 := .span {(p : 𝓞 F)}) (by simpa using prime.ne_zero))).subset fun w d => not_not.2 ?_
    obtain ⟨P, max, e, d⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' prime w.asIdeal d
    rw [w.isMaximal.eq_of_le max.ne_top (Ideal.le_of_dvd d), Ideal.dvd_span_singleton]
    simpa using e.ge (Ideal.mem_span_singleton_self _)
  filter_upwards [E.eventually_all.2 fun w _ => (pnorm w).primeFactors.eventually_all.2 fun p m => (finite (Nat.prime_of_mem_primeFactors m)).eventually_cofinite_notMem]
    with v apart
  obtain ⟨p, prime, dvd⟩ := Nat.exists_prime_and_dvd (one_lt_pnorm v).ne'
  obtain ⟨P, (hP : ∀ w, _ ↔ p ∣ pnorm w)⟩ := (finite prime).exists_finset
  have good (w) (m : w ∈ P) := good w fun e => apart w e p (prime.mem_primeFactors ((hP w).1 m) (one_lt_pnorm w).ne_bot) dvd
  filter_upwards [eventually_ge_atTop P, HasWiltonBound.out f, HasFourth.moment f] with S sub wilton fourth
  rw [coeff_eq] at wilton fourth ⊢
  have second := fourth.of_le (i := 2) (by norm_num)
  have small := eventually_small A.one A.le P fourth
  have mem := (hP v).2 dvd
  have one (v) : sym (f.α v) (f.β v) 0 = 1 := sym_zero
  obtain ⟨m, two, n, fits⟩ := exists_fits (HasFamilies.out wilton second) small A.twists smooth (A.moment 2) whole S
  set a := euler (without P A.c)
  set b := euler (without S fun v => sym (f.α v) (f.β v))
  set b' := euler fun v => sym (f.α v) (f.β v)
  have same (𝔫) (n : 𝔫 ≠ ⊥) : a 𝔫 * conj (b 𝔫) = euler A.c 𝔫 * conj (b 𝔫) := by
    simp only [a, euler_without A.one n]; split_ifs with h; rfl
    push Not at h; obtain ⟨w, m, d⟩ := h
    simp [b, without_dvd one n (sub m) d]
  have transfer (C : Chain S m n a b (euler A.c) b') {r} {L l : C.Ω → (Place F → ℤ) × ℝ → ℂ} (e : ∀ x, L x = act r (l x)) :
      (fun g => C.tiny.mkQ (L · g)) = act r fun g => C.tiny.mkQ (l · g) := funext fun g => by
    rw [← map_act]; exact congrArg _ (funext fun x => (congrFun (e x) g).trans (map_act (LinearMap.proj x) r (fun g => (l · g)) g).symm)
  have key (C : Chain S m n a b (euler A.c) b') := relations (deg := form S fun w => ((pnorm w).factorization p : ℤ)) sub mem
    (fun w m => by rw [form_single (sub m)]; exact mod_cast prime.factorization_pos_of_dvd (one_lt_pnorm w).ne_bot ((hP w).1 m))
    (fun w m => by rw [Finset.mem_sdiff, hP] at m; rw [form_single m.1, Nat.factorization_eq_zero_of_not_dvd m.2]; rfl)
    (fun k h => by contrapose! h; exact sum_nonpos fun w m => mul_nonpos_of_nonpos_of_nonneg (h w m) (Nat.cast_nonneg _))
    (r := fun w => √(wt w.asIdeal)) (fun w => ⟨Real.sqrt_pos.2 (inv_pos.2 (pnorm_pos w)),
      (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact inv_lt_one_of_one_lt₀ (mod_cast one_lt_pnorm w))⟩)
    (fun w _ => unitary_of (α := A.α w) (β := A.β w) (by simp [A.unit w]) (by simp [Complex.inv_eq_conj, A.unit w]))
    (fun w m => unitary_of (norm_det f (good w m).2) (HasUnitarity.out f w (good w m).2))
    (transfer C fun x => (C.o x).long_eq sub A.one one (fun w m => (good w m).1) fun _ => rfl)
    ((transfer C fun x => (C.o x).short_eq sub A.one one (fun w m => (good w m).1) fun _ => rfl).trans (congrArg _ (funext C.same).symm))
    (fun g h => C.eq_zero (√(wt (numerator S g.1)))⁻¹ ((C.mem g).mono fun x m => by
      grw [(C.o x).norm_long (sub mem) (fun _ n => without_dvd A.one n mem) (fun _ n _ => without_dvd one n) h, (C.fits x).error g m, mul_one_div]))
    (C.degree prime (without_norm A.one prime fun w => (hP w).2) (without_norm one prime fun w d => sub ((hP w).2 d)))
  have power (s : ℂ) : (pnorm v : ℂ) ^ s = Complex.exp (s * lg v.asIdeal) := by
    rw [Complex.cpow_def_of_ne_zero (mod_cast (pnorm_pos v).ne'), mul_comm, lg, Complex.natCast_log]
  simp only [power, ← Complex.exp_nat_mul]
  refine ⟨continues_convolution (A.moment 2) second same (exists_saving two small fits fun C => (key C).1), ?_⟩
  simpa [mul_left_comm] using continues_convolution (A.moment 2) second same (exists_saving two small fits fun C => (key C).2)

theorem exists_rankinSelbergContinues [HasStandard] [HasSaving] (f : Eigenform F) : ∃ (ψ : Hecke F) (g : Eigenform F),
    (∀ v, g.α v = ψ.χ v.asIdeal * f.α v ∧ g.β v = ψ.χ v.asIdeal * f.β v) ∧ ∀ A, RankinSelbergContinues A g := by
  obtain ⟨ψ, z, smooth⟩ := HasStandard.pure f
  obtain ⟨g, e⟩ := Opposite.exists_twist f ψ
  have mem (v) := mem_primeFactors (v := v) f.level_ne_bot
  refine ⟨ψ, g, e, convolves (((HasSaving.second f fun v => mt (mem v).2).twist ψ).mono fun 𝔫 n => ?_) (by simpa only [e, mul_comm] using smooth)⟩
  rw [coeff_eq, ← euler_twist (without_zero fun _ => sym_zero) _ n]
  refine le_of_eq congr(‖euler $(funext₂ fun v k => ?_) 𝔫‖)
  rw [(e v).1, (e v).2, mul_comm, mul_comm _ (f.β v), sym_mul]
  by_cases d : v.asIdeal ∣ f.level <;> cases k <;> simp [mem, d, z]

end Automorphic.Reflection
