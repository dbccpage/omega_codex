import Gln.GaussianModel.TensorProducts.CuspForms.PoincareSeriesKernels
import Gln.GaussianModel.TensorProducts.CuspForms.FrequencyDeletion
import Gln.GaussianModel.TensorProducts.CuspForms.TruncatedWeights
import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.HeckeOperators

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Cusp
open Grand Grand.𝔸
open Matrix hiding vec comp
open RamanujanBound.Cusp (GA comp)
open RamanujanBound.Statement (matrixAt maximalCompact)
open RamanujanBound.Change (upper)
open GaussianFoundations.Ideles (Place ev)
open scoped ComplexConjugate Classical

variable {n N q : ℕ} {α : Place ℚ → Fin (n + 1) → ℂ} {F : GL (Fin (n + 1)) 𝔸 → ℂ} {p : Place ℚ}

def primeTo (prime : q.Prime) : Submonoid ℕ := ⟨⟨{d | ¬q ∣ d}, prime.not_dvd_mul⟩, prime.not_dvd_one⟩

theorem saturated_primeTo (prime : q.Prime) : Saturated (primeTo prime) := ⟨(· (dvd_zero q)), fun d m o => m (o.trans d)⟩

theorem exists_primeTo (prime : q.Prime) {x : 𝔸} (le : ‖ev (place q) (toAdele x)‖ ≤ 1) : ∃ d ∈ primeTo prime, d * x.2 ∈ Zhat := by
  obtain ⟨D, ne, m⟩ := exists_denominator x.2
  obtain ⟨e, d, no, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ne q prime.ne_one
  refine ⟨d, no, (toAdele_mem_integral (x := d * x)).1 fun w => ?_⟩
  have := (toAdele_mem_integral (x := (q ^ e * d : ℕ) * x)).2 m w
  simp only [map_mul, map_natCast] at this ⊢
  obtain ⟨l, pl, rfl⟩ : ∃ l, l.Prime ∧ place l = w := ⟨_, (Rat.HeightOneSpectrum.primesEquiv w).2, by simp [place, (Rat.HeightOneSpectrum.primesEquiv w).2]⟩
  rcases eq_or_ne l q with rfl | ne
  · exact (norm_mul_le_of_le (IsUltrametricDist.norm_natCast_le_one _ d) le).trans (by simp)
  have one := FormsAsCovers.Tests.Cusp.norm_eq_one (mt (Smooth.mem_place pl).1 (mt (Nat.prime_dvd_prime_iff_eq pl prime).1 ne))
  simp only [map_natCast] at one
  simpa [one] using this

theorem IsBasic.mul {g : GA n ℚ} (b : IsBasic p g) {u k : GA n ℚ} (a : u ∈ unipotents n _) (m : comp p k ∈ maximalCompact n p) : IsBasic p (u * g * k) := by
  obtain ⟨y, l, c, e⟩ := b
  obtain ⟨z, o⟩ := exists_upper (mul_mem (show comp p u ∈ _ from map_mem _ a) (upper_mem y))
  exact ⟨z, _, mul_mem c m, by simp [e, o, mul_assoc]⟩

def mask (p : Place ℚ) (κ : ℂ) (h : GL (Fin n) 𝔸) : ℂ := if IsBasic p (toGL h⁻¹) then κ else 0

theorem mask_eq {κ} (h : GL (Fin n) 𝔸) {u k} (a : u ∈ unipotents n 𝔸) (m : comp p (toGL k) ∈ maximalCompact n p) : mask p κ (k * h * u) = mask p κ h := by
  have a : toGL u ∈ unipotents n _ := map_mem toAdele.toRingHom a
  refine if_congr ⟨fun b => by simpa using b.mul a m, fun b => ?_⟩ rfl rfl
  simpa [mul_assoc] using b.mul (k := (toGL k)⁻¹) (inv_mem a) (by simpa using m)

theorem isMask_mask (prime : q.Prime) (κ : ℂ) : IsMask (n := n) (primeTo prime) ‖κ‖ (mask (place q) κ) where
  le h := by unfold mask; split_ifs <;> simp
  left g k h := by simpa using mask_eq h (one_mem _) (Grand.Cusp.mem_unitsOff.1 (Smooth.join_mem g k) (place q) (by simp))
  right h u m := by simpa using mask_eq (k := 1) h m (by simp)
  den {h} z := by
    obtain ⟨y, k, ⟨k, rfl⟩, e⟩ := (ite_ne_right_iff.1 z).1
    rw [map_inv, map_inv, inv_eq_iff_eq_inv, _root_.mul_inv_rev, ← map_inv, ← RamanujanBound.Change.upper_unipotentInv] at e
    refine exists_primeTo prime ?_
    have : ev (place q) (toAdele h.1.det) = (comp (place q) (toGL h)).1.det := ((ev (place q)).comp toAdele.toRingHom).map_det h.1
    rw [this, e, Units.val_mul, det_mul, RamanujanBound.Change.det_coe_upper, mul_one, ← GeneralLinearGroup.val_det_apply, GeneralLinearGroup.map_det]
    exact Valued.toNormedField.norm_le_one_iff.2 k⁻¹.det.1.2

theorem bump_eq (Ψ u r) (g : GA (n + 1) ℚ) :
    bump Ψ u r (last (toGL.symm g)⁻¹) = if ∀ w, LastIntegral w g then Ψ (r⁻¹ • (WithLp.toLp 2 (toMixed.symm ∘ (RamanujanBound.Cusp.compArch g).1 (.last n)) - u)) else 0 := by
  obtain ⟨g, rfl⟩ : ∃ x, toGL x = g := toGL.surjective g
  rw [bump, last, inv_inv, toGL.symm_apply_apply]
  refine if_congr ((mem_lattice_one.trans (forall_congr' fun j => toAdele_mem_integral.symm)).trans forall_comm) (congrArg (fun x => Ψ (r⁻¹ • (x - u))) ?_) rfl
  exact PiLp.ext fun j => toMixed.eq_symm_apply.2 (arch_toAdele _).symm

theorem _root_.GaussianTensorProducts.IsVector.delete (v : IsVector N α F) (out : ↑N ∉ p.asIdeal) :
    ∃ (X : Type) (s : Finset X) (c : X → ℂ) (t : X → GL (Fin (n + 1)) 𝔸) (κ : ℂ),
      (∀ Ψ u r h, ∑ a ∈ s, c a * (bump Ψ u r (last (t a * h)) * whittakerFunction₂ F (t a * h)) = mask p κ h * (bump Ψ u r (last h) * whittakerFunction₂ F h)) ∧
      ∀ h, ∑ a ∈ s, c a * (absDet (t a) * F (t a * h)) = F h := by
  obtain ⟨S, form, mem⟩ := v.exists_isForm
  obtain ⟨s, c, κ, one, two⟩ := exists_delete v.cusp.conjugate (form.conjugate.satake p (by rwa [mem])) (selfDual_rat p)
  refine ⟨_, s, conj c, fun a => (toGL.symm (matrixAt p a))⁻¹, conj κ, fun Ψ u r h => ?_, fun h => ?_⟩
  · obtain ⟨g, rfl⟩ : ∃ g, (toGL.symm g)⁻¹ = h := ⟨toGL h⁻¹, by simp⟩
    have split (g : GA (n + 1) ℚ) : (∀ w, LastIntegral w g) ↔ (∀ w ≠ p, LastIntegral w g) ∧ LastIntegral p g := by grind
    have same (a) : (∀ w ≠ p, LastIntegral w (g * matrixAt p a)) ↔ ∀ w ≠ p, LastIntegral w g :=
      forall₂_congr fun w ne => by simp only [LastIntegral, map_mul, RamanujanBound.Cusp.comp_matrixAt_ne ne, mul_one]
    have imp (b : IsBasic p g) : LastIntegral p g := by simp [Delete.lastIntegral_iff, Delete.isBasic_iff.1 b]
    simp only [← _root_.mul_inv_rev, ← map_mul toGL.symm, bump_eq, mask, whittakerFunction₂, inv_inv, ContinuousMulEquiv.apply_symm_apply, split, same,
      map_mul RamanujanBound.Cusp.compArch, RamanujanBound.Cusp.compArch_matrixAt, mul_one]
    generalize Ψ _ = x
    by_cases o : ∀ w ≠ p, LastIntegral w g
    · have := congrArg (x * conj ·) (one g)
      simp only [map_sum, Finset.mul_sum, ← whittaker_neg, and_iff_right o] at this ⊢
      refine (Finset.sum_congr rfl fun a _ => ?_).trans (this.trans ?_)
      · split_ifs <;> simp [mul_left_comm]
      by_cases b : IsBasic p g <;> simp [b, imp, mul_left_comm]
    simp only [o, false_and, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
  have det (g : GA (n + 1) ℚ) : absDet (toGL.symm g) = Grand.Cusp.detNorm g := by rw [← inorm_det_toGL, toGL.apply_symm_apply]; rfl
  simpa [old, det, div_eq_inv_mul] using congrArg conj (two (toGL h⁻¹))

end GaussianTensorProducts.Cusp
