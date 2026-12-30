import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)

namespace Ideals
variable {g : ℕ}

theorem inv_mem (S : Subalgebra ℚ (Mx g ℚ)) {a : Mx g ℚ} (ha : a ∈ S) (u : IsUnit a) : a⁻¹ ∈ S := by
  have inj : Function.Injective (LinearMap.mulLeft ℚ (⟨a, ha⟩ : S)) := fun x y h =>
    Subtype.ext (u.mul_left_cancel (congrArg Subtype.val h))
  obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.1 inj 1
  rw [Matrix.inv_eq_right_inv (congrArg Subtype.val hb : a * b = 1)]
  exact b.2

theorem denominator (R : Subalgebra ℤ (Mx g ℚ)) {x a : Mx g ℚ} (hx : x ∈ R) (ha : a ∈ Algebra.adjoin ℚ {x}) :
    ∃ D : ℕ, 0 < D ∧ D • a ∈ R := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy => exact ⟨1, one_pos, by rw [one_smul, Set.mem_singleton_iff.1 hy]; exact hx⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    rw [← map_nsmul, nsmul_eq_mul, Rat.den_mul_eq_num, map_intCast]
    exact intCast_mem R _
  | add y z _ _ hy hz =>
    obtain ⟨D, hD, h⟩ := hy
    obtain ⟨D', hD', h'⟩ := hz
    refine ⟨D * D', Nat.mul_pos hD hD', ?_⟩
    rw [smul_add]
    exact add_mem (by rw [mul_comm, mul_smul]; exact nsmul_mem h _) (by rw [mul_smul]; exact nsmul_mem h' _)
  | mul y z _ _ hy hz =>
    obtain ⟨D, hD, h⟩ := hy
    obtain ⟨D', hD', h'⟩ := hz
    refine ⟨D * D', Nat.mul_pos hD hD', ?_⟩
    rw [← smul_mul_smul_comm]
    exact mul_mem h h'

theorem split (N : ℕ) {D : ℕ} (hD : 0 < D) : ∃ m k : ℕ, m.Coprime N ∧ D ∣ m * N ^ k := by
  induction D using induction_on_primes with
  | zero => exact absurd hD (lt_irrefl 0)
  | one => exact ⟨1, 0, Nat.coprime_one_left _, one_dvd _⟩
  | prime_mul q D hq ih =>
    obtain ⟨m, k, hm, h⟩ := ih (Nat.pos_of_mul_pos_left hD)
    by_cases hN : q ∣ N
    · exact ⟨m, k + 1, hm, by rw [pow_succ, ← mul_assoc, mul_comm q]; exact mul_dvd_mul h hN⟩
    · exact ⟨q * m, k, Nat.Coprime.mul_left (hq.coprime_iff_not_dvd.2 hN) hm, by rw [mul_assoc]; exact mul_dvd_mul_left q h⟩

theorem commute_of_mem {x a b : Mx g ℚ} (ha : a ∈ Algebra.adjoin ℚ {x}) (hb : b ∈ Algebra.adjoin ℚ {x}) : a * b = b * a := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha hb
  obtain ⟨P, rfl⟩ := ha
  obtain ⟨Q, rfl⟩ := hb
  rw [← map_mul, ← map_mul, mul_comm]

def φ (g : ℕ) : Mx g ℤ →+* Mx g ℚ := (Int.castRingHom ℚ).mapMatrix

theorem intMat_eq (w : Mx g ℤ) : intMat ℚ w = φ g w := rfl

theorem isUnit_φ {u : Mx g ℤ} (h : u.det ≠ 0) : IsUnit (φ g u) := by
  rw [Matrix.isUnit_iff_isUnit_det, φ, ← RingHom.map_det]
  exact IsUnit.mk0 _ (Int.cast_ne_zero.2 h)

end Ideals
open Ideals

theorem aIdeal : AIdeal := by
  intro g p N F V u θ hp hN hFV uθ hθ hθ' hu cu ha
  simp only [intMat_eq] at hθ hθ' ha ⊢
  obtain ⟨w, hw⟩ := hθ
  obtain ⟨w', hw'⟩ := hθ'
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hF : φ g F * ((p : ℚ)⁻¹ • φ g V) = 1 := by
    rw [mul_smul_comm, ← map_mul, hFV, map_nsmul, map_one, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hp', one_smul]
  have hV : p • (φ g F)⁻¹ = φ g V := by
    rw [Matrix.inv_eq_right_inv hF, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hp', one_smul]
  have hFE : φ g F ∈ Algebra.adjoin ℚ {φ g F} := Algebra.subset_adjoin rfl
  have hVE : φ g V ∈ Algebra.adjoin ℚ {φ g F} := hV ▸ nsmul_mem (inv_mem _ hFE (IsUnit.of_mul_eq_one _ hF)) p
  rw [hV]
  have hFR : φ g F ∈ Algebra.adjoin ℤ {φ g F, φ g V} := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hR : ∀ r ∈ Algebra.adjoin ℤ {φ g F, φ g V}, r ∈ Algebra.adjoin ℚ {φ g F} ∧ r ∈ (φ g).range := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      exacts [⟨hFE, F, rfl⟩, ⟨hVE, V, rfl⟩]
    | algebraMap q => rw [eq_intCast]; exact ⟨intCast_mem _ _, intCast_mem _ _⟩
    | add y z _ _ hy hz => exact ⟨add_mem hy.1 hz.1, add_mem hy.2 hz.2⟩
    | mul y z _ _ hy hz => exact ⟨mul_mem hy.1 hz.1, mul_mem hy.2 hz.2⟩
  generalize Algebra.adjoin ℤ {φ g F, φ g V} = R at hFR hR ⊢
  have dθ := (Matrix.isUnit_iff_isUnit_det θ).1 uθ
  have ua : IsUnit (θ⁻¹ * φ g u) := (Matrix.isUnit_nonsing_inv_iff.2 uθ).mul (isUnit_φ hu)
  have hb := inv_mem _ ha ua
  have hba := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 ua)
  have hθa : θ * (θ⁻¹ * φ g u) = φ g u := Matrix.mul_nonsing_inv_cancel_left _ _ dθ
  generalize (θ⁻¹ * φ g u)⁻¹ = b at hb hba
  have hbθ : u.det • (b * θ⁻¹) = φ g u.adjugate := by
    calc _ = b * θ⁻¹ * φ g (u * u.adjugate) := by rw [Matrix.mul_adjugate, map_zsmul, map_one, mul_smul_comm, mul_one]
      _ = _ := by rw [map_mul, ← mul_assoc, mul_assoc b, hba, one_mul]
  generalize θ⁻¹ * φ g u = a at ha hba hθa
  obtain ⟨D, hD, hDa⟩ := denominator R hFR ha
  obtain ⟨D', hD', hDb⟩ := denominator R hFR hb
  obtain ⟨m₀, k, hm₀, c, hc⟩ := split N (Nat.mul_pos hD hD')
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = m₀ * u.det := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = N ^ k * N := ⟨_, rfl⟩
  have hc' : (m₀ : ℤ) * N ^ k = D * D' * c := by exact_mod_cast hc
  have hMa : (m * M) • a ∈ R := by
    rw [show m * M = (u.det * N * D' * c) * D by rw [hm, hM]; linear_combination (u.det * N) * hc', mul_smul, natCast_zsmul]
    exact zsmul_mem hDa _
  have hMb : (M * m) • b ∈ R := by
    rw [show M * m = (u.det * N * D * c) * D' by rw [hm, hM]; linear_combination (u.det * N) * hc', mul_smul, natCast_zsmul]
    exact zsmul_mem hDb _
  have cop : IsCoprime m M := by
    rw [hm, hM, ← pow_succ]
    exact ((Nat.isCoprime_iff_coprime.2 hm₀).mul_left cu).pow_right
  obtain ⟨α, β, e⟩ : IsCoprime (m * m) (M * M) := (cop.mul_left cop).mul_right (cop.mul_left cop)
  have hab : ∀ r ∈ R, a * r * b = r := fun r hr => by
    rw [commute_of_mem ha (hR r hr).1, mul_assoc, commute_of_mem ha hb, hba, mul_one]
  refine ⟨Submodule.span ℤ {z | ∃ r ∈ R, z = m • (a * r) ∨ z = M • r}, Submodule.span ℤ {z | ∃ r ∈ R, z = m • (r * b) ∨ z = M • r},
    fun z hz => ?_, fun z hz => ?_, le_antisymm ?_ fun r hr => ?_⟩
  · induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, hr, h⟩ := hy
      obtain ⟨hE, s, rfl⟩ := hR r hr
      rcases h with rfl | rfl
      · exact ⟨zsmul_mem (mul_mem ha hE) _, m • (u * s), by rw [mul_smul_comm, ← mul_assoc, hθa, map_zsmul, map_mul]⟩
      · exact ⟨zsmul_mem hE _, (N ^ k : ℤ) • (w * s), by
          rw [mul_smul_comm, map_zsmul, map_mul, ← hw, hM, mul_smul, natCast_zsmul, smul_mul_assoc]⟩
    | zero => exact ⟨zero_mem _, 0, by rw [mul_zero, map_zero]⟩
    | add y z _ _ hy hz =>
      obtain ⟨h, s, hs⟩ := hy
      obtain ⟨h', s', hs'⟩ := hz
      exact ⟨add_mem h h', s + s', by rw [mul_add, map_add, hs, hs']⟩
    | smul n y _ hy =>
      obtain ⟨h, s, hs⟩ := hy
      exact ⟨zsmul_mem h _, n • s, by rw [mul_smul_comm, map_zsmul, hs]⟩
  · induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, hr, h⟩ := hy
      obtain ⟨hE, s, rfl⟩ := hR r hr
      rcases h with rfl | rfl
      · exact ⟨zsmul_mem (mul_mem hE hb) _, (m₀ : ℤ) • (s * u.adjugate), by
          rw [smul_mul_assoc, mul_assoc, map_zsmul, map_mul, ← hbθ, hm, mul_smul, mul_smul_comm]⟩
      · exact ⟨zsmul_mem hE _, (N ^ k : ℤ) • (s * w'), by
          rw [smul_mul_assoc, map_zsmul, map_mul, ← hw', hM, mul_smul, natCast_zsmul, mul_smul_comm]⟩
    | zero => exact ⟨zero_mem _, 0, by rw [zero_mul, map_zero]⟩
    | add y z _ _ hy hz =>
      obtain ⟨h, s, hs⟩ := hy
      obtain ⟨h', s', hs'⟩ := hz
      exact ⟨add_mem h h', s + s', by rw [add_mul, map_add, hs, hs']⟩
    | smul n y _ hy =>
      obtain ⟨h, s, hs⟩ := hy
      exact ⟨zsmul_mem h _, n • s, by rw [smul_mul_assoc, map_zsmul, hs]⟩
  · rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨r, hr, h⟩, _, ⟨s, hs, h'⟩, rfl⟩
    have hrs := mul_mem hr hs
    show _ * _ ∈ R
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> rw [smul_mul_smul_comm]
    · rw [← mul_assoc, mul_assoc a, hab _ hrs]
      exact zsmul_mem hrs _
    · rw [mul_assoc, ← smul_mul_assoc]
      exact mul_mem hMa hrs
    · rw [← mul_assoc, ← mul_smul_comm]
      exact mul_mem hrs hMb
    · exact zsmul_mem hrs _
  · have : r = α • (m • (a * r) * m • (1 * b)) + β • (M • r * M • (1 : Mx g ℚ)) := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, hab r hr, smul_smul, smul_smul, ← add_smul, e, one_smul]
    rw [this]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.subset_span ⟨r, hr, .inl rfl⟩) (Submodule.subset_span ⟨1, one_mem _, .inl rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.subset_span ⟨r, hr, .inr rfl⟩) (Submodule.subset_span ⟨1, one_mem _, .inr rfl⟩)))

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
