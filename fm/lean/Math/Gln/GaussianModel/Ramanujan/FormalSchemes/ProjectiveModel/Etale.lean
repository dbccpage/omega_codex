import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Basic
import Gln.GaussianModel.Ramanujan.Variety.Smooth.LaurentChart

namespace RamanujanBound.Formal
open TopologicalSpace Filter Variety IsLocalRing
variable {k : Type} [Field k] {p : ℕ}

section
variable {X : Variety k} (s : X.Form) {B : Type} [CommRing B] [Algebra k B] (φ : X.A →ₐ[k] B) (u : IsUnit (φ s.val))

noncomputable def chartLift : s.Chart →ₐ[k] B := (IsLocalization.Away.liftAlgHom s.val u).comp s.Chart.val

theorem chartLift_frac {n : ℕ} {a : X.A} (h : a ∈ X.deg (n • s.deg)) : φ s.val ^ n * chartLift s φ u (s.frac n a) = φ a := by
  simpa [chartLift, mul_comm] using congrArg (IsLocalization.Away.liftAlgHom (S := s.Away) s.val u) (s.frac_spec h)

end

namespace Space.Premodel
variable [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} (M : 𝔛.Premodel) {x : 𝔛.Z} {s : M.X.Form} {n : ℕ} {a : M.X.A}

noncomputable def expand (h : s.val ∉ (M.pt x).ideal) : s.Chart →ₐ[k] 𝔛.Series := chartLift s _ (M.isUnit_taylor h)

theorem expand_frac (h : s.val ∉ (M.pt x).ideal) (ha : a ∈ M.X.deg (n • s.deg)) :
    M.taylor x s.val ^ n * M.expand h (s.frac n a) = M.taylor x a := chartLift_frac _ _ _ ha

theorem associated_frac (h : s.val ∉ (M.pt x).ideal) (ha : a ∈ M.X.deg (n • s.deg)) : Associated (M.expand h (s.frac n a)) (M.taylor x a) :=
  M.expand_frac h ha ▸ associated_unit_mul_right _ _ ((M.isUnit_taylor h).pow n)

theorem isUnit_taylor_iff {g : M.X.G} (ha : a ∈ M.X.deg g) : IsUnit (M.taylor x a) ↔ a ∉ (M.pt x).ideal := by
  simp [MvPowerSeries.isUnit_iff_constantCoeff, M.mem_pt_iff ha]

theorem exists_associated (pos : 0 < M.weight s.deg) (h : s.val ∉ (M.pt x).ideal) (a : M.X.Form) : ∃ n : ℕ, ∃ b ∉ (M.pt x).ideal,
    b * a.val ∈ M.X.deg (n • s.deg) ∧ Associated (M.expand h (s.frac n (b * a.val))) (M.taylor x a.val) := by
  obtain ⟨n, b, hb, u⟩ := ((M.polarises pos).ample (M.pt x) (-a.deg)).exists
  have m : b * a.val ∈ M.X.deg (n • s.deg) := M.X.mul_mem hb a.mem
  refine ⟨n, b, u, m, (M.associated_frac h m).trans ?_⟩
  rw [map_mul]
  exact associated_unit_mul_left _ _ ((M.isUnit_taylor_iff hb).2 u)

def IsEtale : Prop := ∀ x, ∃ (s : M.X.Form) (h : s.val ∉ (M.pt x).ideal), 0 < M.weight s.deg ∧ IsTaylor (M.expand h)

variable {M}

theorem IsEtale.exists_mul_mem (E : M.IsEtale) {J : Ideal M.X.A} [M.X.Homog J] {a : M.X.Form} (m : M.taylor x a.val ∈ J.map (M.taylor x)) :
    ∃ c ∉ (M.pt x).ideal, c * a.val ∈ J := by
  obtain ⟨s, h, pos, T⟩ := E x
  have le : J.map (M.taylor x) ≤ (s.chartIdeal J).map (M.expand h) := Ideal.map_le_iff_le_comap.2 <| le_of_forms fun a m => by
    obtain ⟨n, b, -, hb, e⟩ := M.exists_associated pos h a
    exact Ideal.mem_of_dvd (.map _ _) e.dvd <| Ideal.mem_map_of_mem _ <| (s.frac_mem_chartIdeal hb).2 ⟨0, J.mul_mem_left _ (J.mul_mem_left _ m)⟩
  obtain ⟨n, b, nb, hb, e⟩ := M.exists_associated pos h a
  obtain ⟨z, u, H⟩ := T.exists_mul_mem fun _ => Ideal.mem_sup_left (Ideal.mem_of_dvd _ e.symm.dvd (le m))
  obtain ⟨i, c, hc, rfl⟩ := s.exists_frac z
  rw [s.frac_mul hc, s.frac_mem_chartIdeal (M.X.mul_mem hc hb (add_smul ..).symm)] at H
  obtain ⟨j, H⟩ := H
  rw [← isUnit_iff_ne_zero, ← MvPowerSeries.isUnit_iff_constantCoeff, (M.associated_frac h hc).isUnit_iff, M.isUnit_taylor_iff hc] at u
  have P := (M.pt x).isPrime
  exact ⟨s.val ^ j * c * b, P.mul_notMem (P.mul_notMem (mt (P.mem_of_pow_mem j) h) u) nb, by simpa only [mul_assoc] using H⟩

theorem IsEtale.exists_jet (E : M.IsEtale) (pos : 0 < M.weight s.deg) (h : s.val ∉ (M.pt x).ideal) (φ : 𝔛.Series) :
    ∃ z, φ - M.expand h z ∈ maximalIdeal _ ^ 2 := by
  obtain ⟨t, ht, -, T⟩ := E x
  obtain ⟨z, H⟩ := T.dense (φ - algebraMap k _ φ.constantCoeff) 2
  obtain ⟨i, a, ha, rfl⟩ := t.exists_frac z
  obtain ⟨n, b, -, -, e⟩ := M.exists_associated pos h ⟨_, a, ha⟩
  obtain ⟨u, e⟩ := (M.associated_frac ht ha).trans e.symm
  have u₀ : u.1.constantCoeff ≠ 0 := (u.isUnit.map _).ne_zero
  have : (1 - algebraMap k _ u.1.constantCoeff⁻¹ * u.1) * (φ - algebraMap k _ φ.constantCoeff) ∈ maximalIdeal _ ^ 2 := by
    rw [sq]
    apply Ideal.mul_mem_mul <;> simp [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.algebraMap_apply, u₀]
  refine ⟨algebraMap k _ φ.constantCoeff + algebraMap k _ u.1.constantCoeff⁻¹ * s.frac n (b * a), ?_⟩
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, ← e]
  convert sub_mem this (Ideal.mul_mem_left _ (algebraMap k _ u.1.constantCoeff⁻¹ * u.1) H) using 1
  ring

end Space.Premodel
end RamanujanBound.Formal
