import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.FrobeniusFixedRingMaps
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline

set_option maxHeartbeats 400000

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace CrisAux

variable (p) in
def toPadicComplexInt : PadicAlgClIntegers₃ p →+* PadicHodge.PadicComplexIntegers₃ p := (toC p).codRestrict (PadicComplexInt p) fun a => (PadicHodge.mem_padicComplexInt_iff_norm_le_one₃ _).2 (norm_toPadicComplex_le_one a)

variable (p) in
def tilt : Flat p →+* PadicHodge.Fl p := tiltMap (modMap p (toPadicComplexInt p))

theorem toPadicComplexInt_smul (g : PadicAbsoluteGaloisGroup₃ p) (a : PadicAlgClIntegers₃ p) : toPadicComplexInt p (g • a) = PadicHodge.σO g (toPadicComplexInt p a) := Subtype.ext (PadicHodge.σC_coe g a).symm

theorem tilt_flatMap (g : PadicAbsoluteGaloisGroup₃ p) (x : Flat p) : tilt p (flatMap g x) = PadicHodge.σF g (tilt p x) := Perfection.ext fun n => by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
  change modMap p (toPadicComplexInt p) (modMap p (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (PadicAlgClIntegers₃ p) g) (PreTilt.coeff n x)) =
    PadicHodge.σP g (modMap p (toPadicComplexInt p) (PreTilt.coeff n x))
  rw [← ha]
  exact congrArg (Ideal.Quotient.mk _) (toPadicComplexInt_smul g a)

theorem untilt_tilt_root_flat (y : Perfection (PadicAlgClIntegers₃ p) p) (m : ℕ) : (tilt p (rt m (flat y))).untilt = toPadicComplexInt p (y.1 m) := by
  refine Perfection.teichmuller_spec (I := Ideal.span {(p : PadicHodge.PadicComplexIntegers₃ p)}) fun n => ⟨toPadicComplexInt p (y.1 (m + n)), ?_, ?_⟩
  · change _ = modMap p (toPadicComplexInt p) (PreTilt.coeff n (rt m (flat y)))
    rw [coeff_root₂, coeff_flat, add_comm n m]
    rfl
  · have e : y.1 (m + n) ^ p ^ n = y.1 m := Perfection.coeffMonoidHom_pow_p_pow' y m n
    rw [← map_pow, e]

theorem untilt_tilt_primeFlat : (tilt p (pF p)).untilt = p := by
  have := untilt_tilt_root_flat (pRoots p) 0
  rwa [TiltAux.root_zero₅, pRoots_zero, map_natCast] at this

theorem mem_muSet (n : ℕ) : WittVector.map (tilt p) (WittVector.teichmuller p (epsF p) ^ p ^ n - 1) ∈ PadicHodge.muSet p := by
  refine ⟨tilt p (epsF p) ^ p ^ n, ?_, fun h => ?_, ?_⟩
  · have := untilt_tilt_root_flat (eps p) 0
    rw [TiltAux.root_zero₅, PeriodAux.eps_zero, map_one] at this
    rw [map_pow, epsF, this, one_pow]
  · have one := congrArg (rt n) h
    rw [map_pow, root_pow₂, map_one] at one
    have := untilt_tilt_root_flat (eps p) 1
    rw [map_root₂, ← epsF, one, map_one, map_one] at this
    have e : toC p ((eps p).1 1) = toC p 1 := by rw [map_one]; exact congrArg Subtype.val this.symm
    exact (eps_prim (p := p) 1).ne_one (by simpa using (Fact.out : p.Prime).one_lt) (toPadicComplex_injective e)
  · rw [map_sub, map_one, map_pow, WittVector.map_teichmuller, PadicHodge.tm, map_pow]

theorem dvd_pow {x : PadicHodge.Ainf p} (h : PadicHodge.θ p x = 0) : (p : PadicHodge.Acris p) ∣ PadicHodge.W.aC x ^ p := by
  obtain ⟨y, hy⟩ := (PadicHodge.isUnit_factorial (p := p) p).dvd (a := algebraMap _ _ x ^ p)
  have mem : y ∈ PadicHodge.Acris0 p := Algebra.subset_adjoin ⟨x, h, p, hy.symm⟩
  have e : algebraMap _ (PadicHodge.Acris0 p) x ^ p = p.factorial * ⟨y, mem⟩ := Subtype.ext hy
  have := congrArg (algebraMap _ (PadicHodge.Acris p)) e
  rw [map_pow, map_mul, map_natCast] at this
  exact ((Nat.cast_dvd_cast (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl)).mul_right _).trans (dvd_of_eq this.symm)

theorem isUnit_p : IsUnit (p : PadicHodge.Bcris p) := by
  have mem := mem_muSet (p := p) 0
  have unit := (PadicHodge.W.mu_unit mem).pow p
  obtain ⟨e, he, -, eq⟩ := mem
  have := map_dvd PadicHodge.W.cB (dvd_pow (PadicHodge.theta_teichmuller_sub_one he))
  rw [map_natCast, map_pow, ← eq] at this
  exact isUnit_of_dvd_unit this unit

theorem prime_dvd_frobenius_teichmuller_primeFlat : (p : PadicHodge.Acris p) ∣ PadicHodge.W.aC (PadicHodge.φA (WittVector.map (tilt p) (WittVector.teichmuller p (pF p)))) := by
  obtain ⟨w, hw⟩ := PadicHodge.φA_sub (PadicHodge.tm (tilt p (pF p)) - (p : PadicHodge.Ainf p))
  have := dvd_pow (x := PadicHodge.tm (tilt p (pF p)) - (p : PadicHodge.Ainf p)) (by
    rw [map_sub, map_natCast, WittVector.fontaineTheta_teichmuller, untilt_tilt_primeFlat, sub_self])
  rw [map_sub, map_natCast, sub_eq_iff_eq_add] at hw
  rw [WittVector.map_teichmuller, hw, map_add, map_add, map_mul, map_pow, map_natCast]
  exact dvd_add (dvd_add this (dvd_mul_right _ _)) dvd_rfl

end CrisAux

open CrisAux in
theorem exists_toCris : ∃ α : FrobeniusFixedRing p →+* PadicHodge.Bcris p, (∀ c : ℤ_[p], α (algebraMap ℚ_[p] _ c) = algebraMap ℤ_[p] _ c) ∧
    (∀ (g : PadicAbsoluteGaloisGroup₃ p) (z z' : FrobeniusFixedRing p), (z' : ExtendedRobbaField p) = g • (z : ExtendedRobbaField p) → α z' = PadicHodge.σB g (α z)) ∧ ∀ z, PadicHodge.φB (α z) = α z := by
  have := PadicHodge.acris_isAdicComplete_span_p (p := p)
  obtain ⟨f, hf⟩ : ∃ f : Ainf p →+* PadicHodge.Acris p, ∀ a, f a = PadicHodge.W.aC (PadicHodge.φA (WittVector.map (tilt p) a)) :=
    ⟨PadicHodge.W.aC.toRingHom.comp (PadicHodge.φA.toRingHom.comp (WittVector.map (tilt p))), fun _ => rfl⟩
  obtain ⟨α, int, gal, fr⟩ := exists_lift (PadicHodge.W.acris_eq_zero_of_p_mul_eq_zero₂ (p := p)) (fun _ => PadicHodge.C_haus) (PadicHodge.prec_dvd _) f (by rw [hf]; exact prime_dvd_frobenius_teichmuller_primeFlat)
    PadicHodge.W.cB.toRingHom isUnit_p fun n => by rw [hf]; exact PadicHodge.W.mu_unit (PadicHodge.good_φ.mu _ (mem_muSet n))
  refine ⟨α, fun c => ?_, fun g => gal g (PadicHodge.W.eA (PadicHodge.good_σ g)).toRingHom (PadicHodge.σB g).toRingHom (fun a => ?_) (PadicHodge.W.extendBcris_acrisToBcris _),
    fr (PadicHodge.W.eA PadicHodge.good_φ).toRingHom PadicHodge.φB.toRingHom (fun a => ?_) (PadicHodge.W.extendBcris_acrisToBcris _)⟩
  · have e : WittVector.map (tilt p) (zW p c) = algebraMap ℤ_[p] (PadicHodge.Ainf p) c := PadicHodge.wittVector_map_padicInt (tilt p) c
    rw [int, hf, e, AlgHom.commutes]
    rfl
  · rw [hf, hf]
    refine (congrArg PadicHodge.W.aC (WittVector.ext fun n => ?_)).trans (PadicHodge.W.eA_aC_eq_aC_map _ _).symm
    change tilt p (flatMap g (a.coeff n)) ^ p = PadicHodge.σF g (tilt p (a.coeff n) ^ p)
    rw [tilt_flatMap, map_pow]
  · rw [hf, hf]
    refine (congrArg PadicHodge.W.aC (congrArg PadicHodge.φA (WittVector.ext fun n => ?_))).trans (PadicHodge.W.eA_aC_eq_aC_map _ _).symm
    change tilt p ((WittVector.frobenius a).coeff n) = tilt p (a.coeff n) ^ p
    rw [WittVector.coeff_frobenius_charP, map_pow]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
