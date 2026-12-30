import Gln.GaussianModel.MaassForms.Line.Sites.Discs

noncomputable section
namespace Maass.Line.Quadratic
open Adelic Filter Topology Matrix
attribute [-simp] Matrix.GeneralLinearGroup.fin_two_smul
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] (F : Quadratic ℓ E) {R : Type*} [CommRing R]

def times (a : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R := !![a 0, -F.nm * a 1; a 1, a 0 - F.tr * a 1]

theorem commute_matrix_iff {t : Matrix (Fin 2) (Fin 2) R} : Commute t (F.matrix R) ↔ ∃ a, t = F.times a := by
  refine ⟨fun h => ⟨(t · 0), ?_⟩, fun ⟨a, e⟩ => ?_⟩
  · have a := congr($h.eq 0 0); have b := congr($h.eq 1 0)
    simp [Matrix.mul_apply, matrix, -cons_mul] at a b
    ext i j; fin_cases i <;> fin_cases j <;> simp [times] <;> grind
  · rw [e]; ext i j; fin_cases i <;> fin_cases j <;> simp [times, matrix] <;> ring

theorem commute_of_commute {s t : Matrix (Fin 2) (Fin 2) R} (h : Commute s (F.matrix R)) (k : Commute t (F.matrix R)) : Commute s t := by
  obtain ⟨a, rfl⟩ := F.commute_matrix_iff.1 h
  obtain ⟨b, rfl⟩ := F.commute_matrix_iff.1 k
  ext i j; fin_cases i <;> fin_cases j <;> simp [times] <;> ring

theorem commute_times (a : Fin 2 → R) : Commute (F.times a) (F.matrix R) := F.commute_matrix_iff.2 ⟨a, rfl⟩
@[simp] theorem times_mulVec_one (a : Fin 2 → R) : F.times a *ᵥ ![1, 0] = a := by ext i; fin_cases i <;> simp [times]
theorem times_comm (a b : Fin 2 → R) : F.times a *ᵥ b = F.times b *ᵥ a := by ext i; fin_cases i <;> simp [times, mulVec, dotProduct] <;> ring

theorem map_matrix {S : Type*} [CommRing S] (φ : R →+* S) : (F.matrix R).map φ = F.matrix S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matrix]

theorem map_times {S : Type*} [CommRing S] (φ : R →+* S) (a) : (F.times a).map φ = F.times (φ ∘ a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [times]

theorem pos_times [CharZero E] (a b) : F.pos (F.times a *ᵥ b) = F.pos a * F.pos b := by
  simp [pos_apply, times, mulVec, dotProduct]; linear_combination (-a 1 * b 1 : E) * F.root

theorem isUnit_times [CharZero E] {a : Fin 2 → ℚ} (h : a ≠ 0) : IsUnit (F.times a) :=
  mulVec_injective_iff_isUnit.1 fun b c e => F.pos_injective (mul_left_cancel₀ (F.pos_eq_zero.not.2 h) (by rw [← pos_times, e, pos_times]))

theorem commute_ideles {s t} (h : s ∈ F.ideles) (k : t ∈ F.ideles) : Commute s t := Units.ext (F.commute_of_commute h k)

theorem ratGL_mem_ideles {γ} : rationalAdelicGL γ ∈ F.ideles ↔ Commute γ.1 (F.matrix ℚ) := by
  rw [← commute_map_iff (f := (algebraMap ℚ (𝔸 ℓ)).mapMatrix) (Matrix.map_injective (RingHom.injective _)), RingHom.mapMatrix_apply _ (F.matrix _), map_matrix]; rfl

theorem mem_ideles_of_scalar {t : GL (Fin 2) (𝔸 ℓ)} {x : 𝔸 ℓ} (e : t.1 = x • 1) : t ∈ F.ideles := show Commute _ _ from e ▸ (Commute.one_left _).smul_left x
theorem mem_ideles_of_natCast {t : GL (Fin 2) (𝔸 ℓ)} {n : ℕ} (e : t.1 = n) : t ∈ F.ideles := show Commute _ _ from e ▸ n.cast_commute _
theorem scalar_mem_ideles (x) : GeneralLinearGroup.scalar _ x ∈ F.ideles := F.mem_ideles_of_scalar (smul_one_eq_diagonal _).symm

def circle : Subgroup (GL (Fin 2) ℚ) :=
  Subgroup.mk ⟨⟨{t | Commute t.1 (F.matrix _)}, .mul_left⟩, .one_left _⟩ Commute.units_inv_left ⊓ GeneralLinearGroup.det.ker

def Circle : Type := F.circle

instance : CommGroup F.Circle :=
  { (inferInstance : Group F.circle) with mul_comm f g := Subtype.ext (Units.ext (F.commute_of_commute f.2.1 g.2.1)) }
instance : TopologicalSpace F.Circle := ⊥
instance : DiscreteTopology F.Circle := ⟨rfl⟩
instance : DecidableEq F.Circle := Classical.decEq _

variable {F}

def Circle.rat : F.Circle →* GL (Fin 2) ℚ := F.circle.subtype
def Circle.idele : F.Circle →* GL (Fin 2) (𝔸 ℓ) := rationalAdelicGL.comp Circle.rat

instance : Countable F.Circle := Function.Injective.countable (β := Fin 2 → Fin 2 → ℚ) (f := fun f : F.Circle => f.rat.1) fun _ _ h => Subtype.ext (Units.ext h)
instance : DistribMulAction F.Circle (Plane ℓ) := .compHom _ Circle.idele
instance : SMul F.Circle (Plane ℓ) := (inferInstance : DistribMulAction F.Circle (Plane ℓ)).toSMul
instance : DistribMulAction F.Circle (Fin 2 → ℚ) := .compHom _ Circle.rat
instance : SMul F.Circle (Fin 2 → ℚ) := (inferInstance : DistribMulAction F.Circle (Fin 2 → ℚ)).toSMul
instance : ContinuousSMul F.Circle (Plane ℓ) := ⟨((continuous_of_discreteTopology (f := Circle.idele)).comp continuous_fst).smul continuous_snd⟩

namespace Circle
variable (f : F.Circle) {r : ℤ} {a : Fin 2 → ℚ}

theorem smul_def (u : Plane ℓ) : f • u = f.idele • u := rfl
theorem smul_site (a : Fin 2 → ℚ) : f • a = f.rat.1 *ᵥ a := rfl
theorem addr_smul (a) : addr ℓ (f • a) = f • addr ℓ a := addr_mulVec _ _
theorem idele_mem : f.idele ∈ F.ideles := F.ratGL_mem_ideles.2 f.2.1
theorem det_idele : f.idele.1.det = 1 := (RingHom.map_det ..).symm.trans ((congrArg _ (congrArg Units.val f.2.2)).trans (map_one _))

theorem idele_smul_comm {t} (h : t ∈ F.ideles) (u : Plane ℓ) : t • f • u = f • t • u := by
  simp only [smul_def, smul_smul, (F.commute_ideles h f.idele_mem).eq]

theorem coe_rat : f.rat.1 = F.times (f • ![1, 0]) := by
  obtain ⟨a, (e : f.rat.1 = _)⟩ := F.commute_matrix_iff.1 f.2.1
  rw [smul_site, e, times_mulVec_one]

theorem ext {f g : F.Circle} (h : f • (![1, 0] : Fin 2 → ℚ) = g • ![1, 0]) : f = g := Subtype.ext (Units.ext (f.coe_rat.trans (h ▸ g.coe_rat.symm)))

instance : FaithfulSMul F.Circle (Plane ℓ) := ⟨fun h => ext (addr_injective (ℓ := ℓ) (by rw [addr_smul, addr_smul, h]))⟩

variable [CharZero E]

def mult : F.Circle →* E where
  toFun f := F.pos (f • ![1, 0])
  map_one' := by rw [one_smul]; simp [pos_apply]
  map_mul' f g := by rw [mul_smul, smul_site f, coe_rat, pos_times]

theorem pos_smul (a) : F.pos (f • a) = f.mult * F.pos a := by rw [smul_site, coe_rat, pos_times]; rfl

@[simp] theorem norm_mult : ‖f.mult‖ = 1 := by
  have (f : F.Circle) : ‖f⁻¹.mult‖ ≤ ‖f.mult‖ := by
    obtain ⟨a, (e : f.rat.1 = _)⟩ := F.commute_matrix_iff.1 f.2.1
    change ‖F.pos (f.rat⁻¹.1 *ᵥ _)‖ ≤ ‖F.pos (f.rat.1 *ᵥ _)‖
    rw [coe_units_inv, inv_def, show f.rat.1.det = 1 from congrArg Units.val f.2.2, e, times_mulVec_one, norm_pos, norm_pos]
    have : ‖(a 0 - F.tr * a 1 : ℚ_[ℓ])‖ ≤ max ‖(a 0 : ℚ_[ℓ])‖ ‖(a 1 : ℚ_[ℓ])‖ := by
      grw [sub_eq_add_neg, Padic.nonarchimedean, norm_neg, norm_mul, Padic.norm_int_le_one, one_mul]
    exact max_le (by simpa [times, -Padic.eq_padicNorm] using this) (by simp [times, -Padic.eq_padicNorm])
  have := (this f).antisymm (by simpa using this f⁻¹)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [sq]; nth_rw 1 [← this]; rw [← norm_mul, ← map_mul]; simp)

theorem mult_injective : Function.Injective (mult (F := F)) := fun _ _ h => ext (F.pos_injective h)
@[simp] theorem smul_mem_disc : f • a ∈ disc ℓ r ↔ a ∈ disc ℓ r := by simp [← F.norm_pos_le, pos_smul]

variable {f} in
theorem exists_crossing (h : f ≠ 1) : ∃ (γ : GL (Fin 2) ℚ) (e : ℕ), ‖1 - f.mult‖ = (ℓ : ℝ) ^ (-e : ℤ) ∧ (∀ a, γ.1 *ᵥ a - f • γ.1 *ᵥ a = a) ∧
    (∀ a, γ.1 *ᵥ (a - f • a) = a) ∧ (∀ u : Plane ℓ, rationalAdelicGL (ℓ := ℓ) γ • (u - f • u) = u) ∧ ∀ r a, γ.1 *ᵥ a ∈ disc ℓ (r + e) ↔ a ∈ disc ℓ r := by
  set b : Fin 2 → ℚ := ![1, 0] - f • ![1, 0]
  have p : F.pos b = 1 - f.mult := by rw [map_sub]; exact congrArg (· - _) (by simp [pos_apply])
  have z : b ≠ 0 := fun e => h (ext (by rw [one_smul]; exact (sub_eq_zero.1 e).symm))
  have d : ![1, 0] ∈ disc ℓ 0 := by simp [mem_disc]
  obtain ⟨j, n⟩ := F.exists_norm_pos z
  obtain ⟨e, rfl⟩ := Int.exists_eq_neg_ofNat ((zpow_le_zpow_iff_right₀ one_lt_prime).1 (n ▸ F.norm_pos_le.2 (sub_mem d (f.smul_mem_disc.2 d))))
  obtain ⟨γ, g⟩ := F.isUnit_times z
  have k a : a - f • a = γ.1 *ᵥ a := F.pos_injective (by rw [g, pos_times, p, map_sub, pos_smul]; ring)
  have m : (rationalAdelicGL (ℓ := ℓ) γ).1 = 1 - f.idele.1 := by
    rw [coe_rationalAdelicGL, show γ.1 = 1 - f.rat.1 from mulVec_injective (funext fun a => by rw [← k, sub_mulVec, one_mulVec]; rfl)]
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]; rfl
  have i a : γ.1 *ᵥ γ⁻¹.1 *ᵥ a = a := smul_inv_smul γ a
  refine ⟨γ⁻¹, e, p ▸ n, fun a => by rw [k, i], fun a => k a ▸ inv_smul_smul γ a, fun u => ?_, fun r a => ?_⟩
  · rw [map_inv, inv_smul_eq_iff, matrix_smul, m, sub_mulVec, one_mulVec]; rfl
  · conv_rhs => rw [← i a, ← F.norm_pos_le, g, pos_times, norm_mul, n, _root_.zpow_neg, inv_mul_le_iff₀' (zpow_pos prime_pos _)]
    rw [← zpow_add₀ prime_pos.ne', norm_pos_le]

variable (F) in
theorem exists_infinite_order : ∃ f : F.Circle, ¬IsOfFinOrder f := by
  obtain ⟨d, e⟩ : ∃ d, d = 9 * (F.tr ^ 2 - 4 * F.nm) - 1 := ⟨_, rfl⟩
  have n : F.tr ^ 2 - 4 * F.nm ≠ 0 := fun h => by
    have : (F.tr ^ 2 - 4 * F.nm : E) = 0 := mod_cast h
    have : F.pos ![F.tr, 2] ^ 2 = 0 := by simp only [pos_apply]; simp [-pow_eq_zero_iff, -pow_eq_zero_iff']; linear_combination this + 4 * F.root
    simp at this
  have z : (d : ℚ) ≠ 0 := mod_cast (by omega : d ≠ 0)
  have e : (d : ℚ) = 9 * (F.tr ^ 2 - 4 * F.nm) - 1 := mod_cast e
  obtain ⟨x, y, det, tr⟩ : ∃ x y : ℚ, x * (x - F.tr * y) + F.nm * y * y = 1 ∧ 2 * x - F.tr * y = 2 + 4 / d :=
    ⟨(d + 2 + 6 * F.tr) / d, 12 / d, by field_simp; linear_combination 4 * e, by field_simp; ring⟩
  have det' : (F.times ![x, y]).det = 1 := by simpa [times] using det
  let f : F.Circle := ⟨.mkOfDetNeZero _ (det'.trans_ne one_ne_zero), F.commute_times _, Units.ext det'⟩
  have m : f.mult = x - F.z * y := congrArg F.pos (F.times_mulVec_one _)
  refine ⟨f, fun h => ?_⟩
  have i {f : F.Circle} (h : IsOfFinOrder f) : IsIntegral ℤ f.mult :=
    let ⟨n, p, e⟩ := (mult.isOfFinOrder h).exists_pow_eq_one; .of_pow p (e ▸ isIntegral_one)
  have s : f.mult + f⁻¹.mult = algebraMap ℚ E (2 + 4 / d) := by
    have : (x * (x - F.tr * y) + F.nm * y * y : E) = 1 := mod_cast det
    rw [map_inv, ← eq_sub_iff_add_eq', ← tr, m, eq_ratCast]; refine inv_eq_of_mul_eq_one_right ?_
    push_cast; linear_combination this - y ^ 2 * F.root
  obtain ⟨k, (s : (k : ℚ) = _)⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (A := ℚ)).1 (s ▸ (i h).add (i h.inv)))
  have s : 4 = d * (k - 2) := Int.cast_injective (α := ℚ) (by push_cast; rw [s]; field_simp; ring)
  have := Int.natAbs_le_of_dvd_ne_zero ⟨_, s⟩ (by simp)
  omega

end Circle
end Maass.Line.Quadratic
