import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes
import Mathlib.RingTheory.DedekindDomain.Dvr

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations.Motives (Qbar)

def LocalRingAtPrime (p : RayPrime) : Type := Localization.AtPrime p.ideal.asIdeal
deriving CommRing, IsDomain, IsLocalRing

namespace LocalRingAtPrime
variable {p : RayPrime} {a : FldInt}

instance : Algebra FldInt (LocalRingAtPrime p) := inferInstanceAs (Algebra FldInt (Localization.AtPrime p.ideal.asIdeal))

instance : IsLocalization.AtPrime (LocalRingAtPrime p) p.ideal.asIdeal := Localization.isLocalization (M := p.ideal.asIdeal.primeCompl)

instance : IsDiscreteValuationRing (LocalRingAtPrime p) := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain FldInt p.ideal.ne_bot _

instance instCharZero : CharZero (LocalRingAtPrime p) := charZero_of_injective_algebraMap (IsLocalization.injective (LocalRingAtPrime p) p.ideal.asIdeal.primeCompl_le_nonZeroDivisors)

theorem isUnit_iff : IsUnit (algebraMap FldInt (LocalRingAtPrime p) a) ↔ p.residue a ≠ 0 :=
  (IsLocalization.AtPrime.isUnit_to_map_iff (LocalRingAtPrime p) p.ideal.asIdeal a).trans p.mem_ideal.not

theorem isUnit_int {m : ℤ} (h : (m : ZMod p) ≠ 0) : IsUnit (m : LocalRingAtPrime p) := by simpa using (isUnit_iff (p := p) (a := m)).2 (by simpa)

theorem exists_fraction (x : LocalRingAtPrime p) : ∃ m u : FldInt, u ∉ p.asIdeal ∧ x * algebraMap _ _ u = algebraMap _ _ m :=
  let ⟨⟨m, u⟩, e⟩ := IsLocalization.surj p.ideal.asIdeal.primeCompl x; ⟨m, u, u.2, e⟩

variable (p) in
abbrev gen : LocalRingAtPrime p := algebraMap _ _ p.gen

theorem gen_pow_dvd {k} (m : a ∈ p.asIdeal ^ k) : gen p ^ k ∣ algebraMap _ _ a :=
  ((isUnit_iff (p := p) (a := p.nu)).2 (by simp) |>.pow k).dvd_mul_right.1 (by simpa using map_dvd (algebraMap _ (LocalRingAtPrime p)) (p.pow_dvd_mul_nu.2 m))

variable (p) in
theorem associated_gen : Associated (gen p) (p : ℕ) := by
  obtain ⟨u, e⟩ := p.dvd_mul_nu.2 (p.natCast_mem.2 dvd_rfl)
  have n : ‖p.toPadic u‖ = 1 := by simpa [p.2.ne_zero] using congr(‖p.toPadic (algebraMap _ _ $e)‖)
  replace e := congr(algebraMap _ (LocalRingAtPrime p) $e)
  simp only [map_mul, map_natCast] at e
  exact (associated_mul_unit_right _ _ (isUnit_iff.2 (mt p.mem_ideal.2 (p.notMem_iff_norm.2 n)))).trans (e ▸ associated_mul_unit_left _ _ (isUnit_iff.2 (by simp)))

variable (p) in
def muInv : (LocalRingAtPrime p)ˣ := (isUnit_iff.2 p.residue_mu).unit⁻¹

variable (p) in
def dir : LocalRingAtPrime p := gen p * muInv p

variable (p) in
theorem associated_dir : Associated (dir p) (p : ℕ) := (associated_mul_unit_left _ _ (muInv p).isUnit).trans (associated_gen p)

theorem not_isUnit_prime : ¬IsUnit ((p : ℕ) : LocalRingAtPrime p) := fun h => isUnit_iff.1 ((associated_gen p).isUnit_iff.2 h) p.residue_gen

theorem exists_nat (k : ℕ) (x : LocalRingAtPrime p) : ∃ m < p.1 ^ k, (p.1 : LocalRingAtPrime p) ^ k ∣ x - (m : ℕ) := by
  obtain ⟨m, u, n, e⟩ := exists_fraction x
  obtain ⟨t, y, o, h⟩ := Ideal.IsMaximal.exists_inv_pow p.asIdeal n k
  obtain ⟨j, l, d⟩ := p.exists_nat_mem k (t * m)
  refine ⟨j, l, (associated_gen p).pow_pow.dvd_iff_dvd_left.1 ((((gen_pow_dvd o).mul_right x).add (gen_pow_dvd d)).trans (dvd_of_eq ?_))⟩
  apply_fun algebraMap _ (LocalRingAtPrime p) at h
  simp only [map_add, map_mul, map_sub, map_one, map_natCast] at h ⊢
  linear_combination x * h - algebraMap _ (LocalRingAtPrime p) t * e

variable (p) in
def toQbar : LocalRingAtPrime p →+* Qbar := IsLocalization.lift (M := p.ideal.asIdeal.primeCompl) (g := intEmb)
  fun m => Ne.isUnit (by simpa [intEmb] using fun e : m.1 = 0 => m.2 (e ▸ zero_mem _))

@[simp] theorem toQbar_algebraMap : toQbar p (algebraMap _ _ a) = intEmb a := IsLocalization.lift_eq ..

@[simp] theorem toQbar_muInv : toQbar p (muInv p) = (intEmb auxMu)⁻¹ := by simp [muInv]

@[simp] theorem toQbar_dir : toQbar p (dir p) = intEmb p.gen / intEmb auxMu := by simp [dir, div_eq_mul_inv]

theorem exists_toQbar (x : LocalRingAtPrime p) : ∃ y : Fld, ‖p.toPadic y‖ ≤ 1 ∧ toQbar p x = datum.emb y := by
  obtain ⟨m, u, n, e⟩ := exists_fraction x
  refine ⟨m / u, by simpa [p.notMem_iff_norm.1 n] using p.norm_int_le m, ?_⟩
  rw [map_div₀, eq_div_iff (by rintro e; simp_all)]
  simpa using! congr(toQbar p $e)

end LocalRingAtPrime
end RankTwoForms.Points.Grid
