import Gln.PadicHodgeTheory.DeRham.PeriodRings.Defs
import Gln.PadicHodgeTheory.DeRham.Cyclotomic.AlgebraicIntegersLemmas

noncomputable section

namespace DeRhamLocal

open Polynomial Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable (p) in
def toC : PadicAlgClIntegers₃ p →+* ℂ_[p] := (algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap (PadicAlgClIntegers₃ p) (PadicAlgCl p))

theorem PadicAlgClosureIntegers.norm_toC (a : PadicAlgClIntegers₃ p) : ‖toC p a‖ = ‖(a : PadicAlgCl p)‖ :=
  PadicComplex.norm_extends p (a : PadicAlgCl p)

theorem toPadicComplex_injective : Function.Injective (toC p) := fun _ _ e =>
  Subtype.val_injective ((algebraMap (PadicAlgCl p) ℂ_[p]).injective e)

theorem norm_p_C : ‖(p : ℂ_[p])‖ = 𝐪 := by
  rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends]
  exact PadicAlgClosureIntegers.norm_p

theorem toC_algebraMap (c : ℤ_[p]) : toC p (algebraMap ℤ_[p] (PadicAlgClIntegers₃ p) c) = algebraMap ℚ_[p] ℂ_[p] c := rfl

theorem mem_integralClosure_padicAlgCl_iff {x : PadicAlgCl p} : x ∈ integralClosure ℤ_[p] (PadicAlgCl p) ↔ ‖x‖ ≤ 1 := PadicAlgClosureIntegers.mem_iff

theorem norm_toPadicComplex_le_one (a : PadicAlgClIntegers₃ p) : ‖toC p a‖ ≤ 1 := by
  rw [PadicAlgClosureIntegers.norm_toC]; exact mem_integralClosure_padicAlgCl_iff.1 a.2

theorem padicAlgInt_dvd_iff_norm_le {a b : PadicAlgClIntegers₃ p} : a ∣ b ↔ ‖toC p b‖ ≤ ‖toC p a‖ := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_toPadicComplex_le_one c)
  · intro h
    rw [PadicAlgClosureIntegers.norm_toC, PadicAlgClosureIntegers.norm_toC] at h
    by_cases ha : (a : PadicAlgCl p) = 0
    · rw [ha, norm_zero] at h
      have hb : b = 0 := Subtype.ext (norm_le_zero_iff.1 h)
      rw [hb]; exact dvd_zero a
    · have hm : ‖(b : PadicAlgCl p) / a‖ ≤ 1 := by
        rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
      refine ⟨⟨_, mem_integralClosure_padicAlgCl_iff.2 hm⟩, Subtype.ext ?_⟩
      change (b : PadicAlgCl p) = a * (b / a)
      rw [mul_div_cancel₀ _ ha]

theorem padicAlgInt_isUnit_iff_norm_eq_one {a : PadicAlgClIntegers₃ p} : IsUnit a ↔ ‖toC p a‖ = 1 := by
  rw [isUnit_iff_dvd_one, padicAlgInt_dvd_iff_norm_le, map_one, norm_one]
  exact ⟨fun h => le_antisymm (norm_toPadicComplex_le_one a) h, fun h => h.ge⟩

theorem norm_toPadicComplex_smul (g : PadicAbsoluteGaloisGroup₃ p) (a : PadicAlgClIntegers₃ p) : ‖toC p (g • a)‖ = ‖toC p a‖ := by
  rw [PadicAlgClosureIntegers.norm_toC, PadicAlgClosureIntegers.norm_toC]
  exact PadicAlgClosureIntegers.norm_gal g a

theorem exists_norm_sub_toPadicComplex_le {c : ℂ_[p]} (h : ‖c‖ ≤ 1) {η : ℝ} (pos : 0 < η) : ∃ a, ‖c - toC p a‖ ≤ η := by
  obtain ⟨x, hx⟩ := PadicAlgClosureIntegers.exists_near c (lt_min pos one_pos)
  have h1 : ‖x‖ ≤ 1 := by
    rw [← PadicComplex.norm_extends]
    have e : (x : ℂ_[p]) = c + -(c - x) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ?_)
    rw [norm_neg]; exact hx.le.trans (min_le_right _ _)
  exact ⟨⟨x, mem_integralClosure_padicAlgCl_iff.2 h1⟩, hx.le.trans (min_le_left _ _)⟩

theorem exists_norm_eq_rpow {c : ℂ_[p]} (h : c ≠ 0) : ∃ a : ℚ, ‖c‖ = 𝐪 ^ (a : ℝ) := by
  obtain ⟨x, hx⟩ := PadicAlgClosureIntegers.exists_near c (norm_pos_iff.2 h)
  have e : ‖(x : ℂ_[p])‖ = ‖c‖ := by
    have e : (x : ℂ_[p]) = c + -(c - x) := by ring
    have hn : ‖-(c - (x : ℂ_[p]))‖ < ‖c‖ := by rwa [norm_neg]
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hn.ne', max_eq_left hn.le]
  rw [PadicComplex.norm_extends] at e
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero] at e
    exact h (norm_eq_zero.1 e.symm)
  rw [← e]
  exact PadicAlgClosureIntegers.exists_norm_eq hx0

theorem exists_padicAlgInt_norm_eq {a : ℚ} (h : 0 ≤ a) : ∃ z : PadicAlgClIntegers₃ p, ‖toC p z‖ = 𝐪 ^ (a : ℝ) := by
  obtain ⟨z, hz⟩ := PadicAlgClosureIntegers.exists_root ((p : PadicAlgClIntegers₃ p) ^ a.num.natAbs) a.den_pos
  refine ⟨z, ?_⟩
  have hq : (0 : ℝ) ≤ 𝐪 := by positivity
  have e : ‖toC p z‖ ^ a.den = 𝐪 ^ a.num.natAbs := by
    rw [← norm_pow, ← map_pow, hz, map_pow, map_natCast, norm_pow, norm_p_C]
  have ha : (a : ℝ) = (a.num.natAbs : ℝ) * ((a.den : ℝ))⁻¹ := by
    have h1 : ((a.num.natAbs : ℕ) : ℤ) = a.num := Int.natAbs_of_nonneg (Rat.num_nonneg.2 h)
    have h2 : ((a.num.natAbs : ℕ) : ℝ) = (a.num : ℝ) :=
      (Int.cast_natCast _).symm.trans (congrArg (Int.cast (R := ℝ)) h1)
    rw [h2, ← div_eq_mul_inv]
    exact Rat.cast_def a
  rw [ha, Real.rpow_mul hq, Real.rpow_natCast, ← e, Real.pow_rpow_inv_natCast (norm_nonneg _) a.den_nz]

instance : IsLocalRing (PadicAlgClIntegers₃ p) := .of_isUnit_or_isUnit_one_sub_self fun a => by
  by_cases h : ‖toC p a‖ = 1
  · exact .inl (padicAlgInt_isUnit_iff_norm_eq_one.2 h)
  · refine .inr (padicAlgInt_isUnit_iff_norm_eq_one.2 ?_)
    have hl : ‖-toC p a‖ < ‖(1 : ℂ_[p])‖ := by
      rw [norm_neg, norm_one]; exact lt_of_le_of_ne (norm_toPadicComplex_le_one a) h
    rw [map_sub, map_one, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hl.ne',
      max_eq_left hl.le, norm_one]

theorem padicAlgInt_splits_of_monic {P : (PadicAlgClIntegers₃ p)[X]} (h : P.Monic) : P.Splits := PadicAlgClosureIntegers.splits h

theorem mem_inertia {g : PadicAbsoluteGaloisGroup₃ p} : g ∈ inertia p ↔ ∀ a : PadicAlgClIntegers₃ p, ¬ IsUnit (g • a - a) := by
  refine forall_congr' fun a => ?_
  change g • a - a ∈ (Ideal.span {(p : PadicAlgClIntegers₃ p)}).radical ↔ _
  generalize g • a - a = b
  constructor
  · rintro ⟨n, hn⟩ hb
    exact (factNotIsUnit p).out (isUnit_of_dvd_unit (Ideal.mem_span_singleton.1 hn) (hb.pow n))
  · intro hb
    have hl : ‖toC p b‖ < 1 := lt_of_le_of_ne (norm_toPadicComplex_le_one b) fun e => hb (padicAlgInt_isUnit_iff_norm_eq_one.2 e)
    have hq : (0 : ℝ) < 𝐪 := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hq hl
    refine ⟨n, Ideal.mem_span_singleton.2 (padicAlgInt_dvd_iff_norm_le.2 ?_)⟩
    rw [map_pow, norm_pow, map_natCast, norm_p_C]
    exact hn.le

theorem finite_orbit_padicAlgClIntegers (a : PadicAlgClIntegers₃ p) : (MulAction.orbit (PadicAbsoluteGaloisGroup₃ p) a).Finite := PadicAlgClosureIntegers.finite_orbit a

theorem stabilizer_mem_nhds (S : Finset (PadicAlgClIntegers₃ p)) : {g : PadicAbsoluteGaloisGroup₃ p | ∀ a ∈ S, g • a = a} ∈ 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p) := PadicAlgClosureIntegers.stab_nhds S

theorem exists_stabilizer_subset {U : Set (PadicAbsoluteGaloisGroup₃ p)} (h : U ∈ 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p)) :
    ∃ S : Finset (PadicAlgClIntegers₃ p), ∀ g : PadicAbsoluteGaloisGroup₃ p, (∀ a ∈ S, g • a = a) → g ∈ U := PadicAlgClosureIntegers.stab_subset h

theorem exists_gal_eq (f : PadicAlgClIntegers₃ p →ₐ[ℤ_[p]] PadicAlgClIntegers₃ p) : ∃ g : PadicAbsoluteGaloisGroup₃ p, ∀ a, g • a = f a := PadicAlgClosureIntegers.gal_eq f

theorem exists_galoisPadicComplex (g : PadicAbsoluteGaloisGroup₃ p) :
    ∃ f : ℂ_[p] →+* ℂ_[p], (∀ c, ‖f c‖ = ‖c‖) ∧ ∀ a, f (toC p a) = toC p (g • a) := by
  have hi : Isometry (g : PadicAlgCl p →+* PadicAlgCl p) :=
    AddMonoidHomClass.isometry_of_norm _ (PadicAlgClosureIntegers.norm_gal g)
  refine ⟨hi.mapRingHom, fun c => ?_, fun a => hi.mapRingHom_coe _⟩
  exact hi.isometry_mapRingHom.norm_map_of_map_zero (map_zero _) c

def galoisPadicComplex (g : PadicAbsoluteGaloisGroup₃ p) : ℂ_[p] →+* ℂ_[p] := (exists_galoisPadicComplex g).choose
theorem norm_galoisPadicComplex (g : PadicAbsoluteGaloisGroup₃ p) (c : ℂ_[p]) : ‖galoisPadicComplex g c‖ = ‖c‖ := (exists_galoisPadicComplex g).choose_spec.1 c
theorem galoisPadicComplex_toPadicComplex (g : PadicAbsoluteGaloisGroup₃ p) (a : PadicAlgClIntegers₃ p) : galoisPadicComplex g (toC p a) = toC p (g • a) := (exists_galoisPadicComplex g).choose_spec.2 a

variable (p) in
theorem exists_eps : ∃ e : Perfection (PadicAlgClIntegers₃ p) p, ∀ n, IsPrimitiveRoot (e.1 n) (p ^ n) := PadicAlgClosureIntegers.eps_exists

theorem exists_roots (a : PadicAlgClIntegers₃ p) : ∃ e : Perfection (PadicAlgClIntegers₃ p) p, e.1 0 = a := PadicAlgClosureIntegers.roots_exists a

variable (p) in
def eps : Perfection (PadicAlgClIntegers₃ p) p := (exists_eps p).choose
theorem eps_prim (n : ℕ) : IsPrimitiveRoot ((eps p).1 n) (p ^ n) := (exists_eps p).choose_spec n

variable (p) in
def pRoots : Perfection (PadicAlgClIntegers₃ p) p := (exists_roots (p : PadicAlgClIntegers₃ p)).choose
theorem pRoots_zero : (pRoots p).1 0 = p := (exists_roots (p : PadicAlgClIntegers₃ p)).choose_spec

theorem norm_primitiveRoot_sub_one {n : ℕ} {ζ : PadicAlgClIntegers₃ p} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖toC p ζ - 1‖ = 𝐪 ^ (1 / (((p : ℝ) - 1) * (p : ℝ) ^ n)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have e := eval_one_cyclotomic_prime_pow (R := PadicAlgClIntegers₃ p) (p := p) n
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots h, eval_prod] at e
  have e2 := congrArg (fun z => ‖toC p z‖) e
  simp only [map_prod, norm_prod, map_natCast, norm_p_C] at e2
  have e3 : ∀ μ ∈ primitiveRoots (p ^ (n + 1)) (PadicAlgClIntegers₃ p),
      ‖toC p (eval 1 (X - C μ))‖ = ‖toC p ζ - 1‖ := by
    intro μ hμ
    obtain ⟨i, -, hi, rfl⟩ := h.isPrimitiveRoot_iff.1 ((mem_primitiveRoots (NeZero.pos _)).1 hμ)
    have ha := h.associated_sub_one_pow_sub_one_of_coprime hi
    have hn := le_antisymm (padicAlgInt_dvd_iff_norm_le.1 ha.dvd) (padicAlgInt_dvd_iff_norm_le.1 ha.symm.dvd)
    rw [eval_sub, eval_X, eval_C, ← neg_sub, map_neg, norm_neg, hn, map_sub, map_one]
  rw [Finset.prod_congr rfl e3, Finset.prod_const, h.card_primitiveRoots,
    Nat.totient_prime_pow_succ hp] at e2
  have hN : p ^ n * (p - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Nat.sub_ne_zero_of_lt hp.one_lt)
  have hc : 1 / (((p : ℝ) - 1) * (p : ℝ) ^ n) = ((p ^ n * (p - 1) : ℕ) : ℝ)⁻¹ := by
    rw [one_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one, mul_comm]
  rw [hc, ← e2, Real.pow_rpow_inv_natCast (norm_nonneg _) hN]

variable (p) in
def chi : PadicAbsoluteGaloisGroup₃ p →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (PadicAlgCl p) p).comp (MulSemiringAction.toRingAut _ (PadicAlgCl p))

def cyclotomicCharSubOne (g : PadicAbsoluteGaloisGroup₃ p) : ℚ_[p] := ((chi p g : ℤ_[p]) : ℚ_[p]) - 1

end DeRhamLocal
