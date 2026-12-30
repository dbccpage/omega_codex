import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Statements
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UnitriangularElimination
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section

open scoped Matrix
open PadicHodge Matrix

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.Y
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace RepresentationReindexing

section
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def reindexMatrixFin (e : ι ≃ Fin n) (X : Matrix ι ι R) : Matrix (Fin n) (Fin n) R := reindexAlgEquiv ℤ R e X

def unix (e : ι ≃ Fin n) (X : Matrix (Fin n) (Fin n) R) : Matrix ι ι R := reindexAlgEquiv ℤ R e.symm X

theorem unix_apply (e : ι ≃ Fin n) (X : Matrix (Fin n) (Fin n) R) (i j : ι) :
    unix e X i j = X (e i) (e j) := rfl

theorem reindex_reix_map {S : Type} [CommRing S] (e : ι ≃ Fin n) (f : R →+* S) (X : Matrix ι ι R) :
    (reindexMatrixFin e X).map f = reindexMatrixFin e (X.map f) := rfl

theorem unix_map {S : Type} [CommRing S] (e : ι ≃ Fin n) (f : R →+* S) (X : Matrix (Fin n) (Fin n) R) :
    (unix e X).map f = unix e (X.map f) := rfl

theorem unix_reix_eq_self (e : ι ≃ Fin n) (X : Matrix ι ι R) : unix e (reindexMatrixFin e X) = X := by
  ext i j
  simp [unix, reindexMatrixFin, coe_reindexAlgEquiv]

theorem unix_mul (e : ι ≃ Fin n) (X Y : Matrix (Fin n) (Fin n) R) :
    unix e (X * Y) = unix e X * unix e Y := map_mul _ _ _

theorem unix_one (e : ι ≃ Fin n) : unix e (1 : Matrix (Fin n) (Fin n) R) = 1 := map_one _

def reindexUnitSymm (e : ι ≃ Fin n) (M : GL (Fin n) R) : GL ι R :=
  Units.map (reindexAlgEquiv ℤ R e.symm : Matrix (Fin n) (Fin n) R →* Matrix ι ι R) M

theorem reindexUnitSymm_val (e : ι ≃ Fin n) (M : GL (Fin n) R) : (reindexUnitSymm e M).val = unix e M.val := rfl

theorem eq_back {S : Type} [CommRing S] (e : ι ≃ Fin n) (f : R →+* S) (h : S →+* S) (V : Matrix ι ι R)
    (M : GL (Fin n) S) (Y : Matrix (Fin n) (Fin n) S)
    (hq : (reindexMatrixFin e V).map f * M.val.map h = M.val * Y) :
    V.map f * (reindexUnitSymm e M).val.map h = (reindexUnitSymm e M).val * unix e Y := by
  have := congrArg (unix e) hq
  rwa [unix_mul, unix_mul, ← unix_map, ← unix_map, unix_reix_eq_self, ← reindexUnitSymm_val] at this
end

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

open Classical in
def reindexedGLRep (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι A) (e : ι ≃ Fin n) (g : Γ p) : GL (Fin n) A :=
  if h : IsUnit (reindexMatrixFin e (V g)) ∧ g ∈ H then h.1.unit else 1

variable {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι A} (e : ι ≃ Fin n)

theorem reindexedGLRep_val (hR : PeriodModule.Rp H V) {g : Γ p} (hg : g ∈ H) : (reindexedGLRep H V e g).val = reindexMatrixFin e (V g) := by
  have h1 : reindexMatrixFin e (V g) * reindexMatrixFin e (V g⁻¹) = 1 := by
    rw [reindexMatrixFin, reindexMatrixFin, ← map_mul, ← hR.mul g hg _ (H.inv_mem hg), mul_inv_cancel, hR.one, map_one]
  have hu : IsUnit (reindexMatrixFin e (V g)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h1)
  simp only [reindexedGLRep, dif_pos (And.intro hu hg), IsUnit.unit_spec]

theorem reindexedGLRep_isHom (hR : PeriodModule.Rp H V) : BreuilKisin.Hom H (reindexedGLRep H V e) := fun a ha b hb => by
  ext : 1
  rw [Units.val_mul, reindexedGLRep_val e hR (H.mul_mem ha hb), reindexedGLRep_val e hR ha, reindexedGLRep_val e hR hb,
    hR.mul a ha b hb, reindexMatrixFin, reindexMatrixFin, reindexMatrixFin, map_mul]

theorem rhoV_Cts_of_Rp (hR : PeriodModule.Rp H V) : BreuilKisin.IsPadicContinuousAtOne H (reindexedGLRep H V e) := fun k => by
  obtain ⟨U, hU, h⟩ := hR.cts k
  refine ⟨U, hU, fun g hgU hgH i j => ?_⟩
  rw [reindexedGLRep_val e hR hgH]
  have e1 : reindexMatrixFin e (V g) - 1 = reindexMatrixFin e (V g - 1) := by rw [reindexMatrixFin, reindexMatrixFin, map_sub, map_one]
  rw [e1]
  exact h g hgU hgH _ _
end

end RepresentationReindexing
end
end PhiModuleTheory.Y
end
section

open Ideal
open scoped TensorProduct

namespace PhiModuleTheory.Y
noncomputable section
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

namespace CommonDenominator₂
open TensorFunctional

section
variable {C : Type} [CommRing C] [Algebra ℤ_[p] C]

theorem divC (hC : BreuilKisin.FF p C) {κ : ℕ} {J : Type} {lam : J → Ainf p →ₗ[ℤ_[p]] ℤ_[p]}
    (hlam : ∀ b, (∀ j, lam j b = 0) ↔ xi p ^ κ ∣ b) {G : J → AinfWithCoefficients p C →+ C}
    (hG : ∀ j, IsLam C (lam j) (G j)) (S : AinfWithCoefficients p C) : xR p C ^ κ ∣ S ↔ ∀ j, G j S = 0 := by
  obtain ⟨-, hF⟩ := BreuilKisin.fn p C hC
  have := hC.1
  have := hC.2
  let e := Module.finBasis ℤ_[p] C
  have hR := (hF _ e).R
  obtain ⟨b, rfl⟩ := hR.2 S
  have hGS : ∀ j, G j (∑ i, aR p C (e i) * iR p C (b i)) = ∑ i, lam j (b i) • e i := fun j => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [lam_val (hG j), Algebra.smul_def]
  have key : (∀ j, G j (∑ i, aR p C (e i) * iR p C (b i)) = 0) ↔ ∀ i j, lam j (b i) = 0 := by
    simp only [hGS]
    refine ⟨fun h i j => Fintype.linearIndependent_iff.1 e.linearIndependent _ (h j) i,
      fun h j => by simp [h]⟩
  rw [key]
  simp only [hlam]
  constructor
  · rintro ⟨c, hc⟩ i
    obtain ⟨b', rfl⟩ := hR.2 c
    have : (fun i => b i) = fun i => xi p ^ κ * b' i := hR.1 (by
      simp only
      rw [hc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]; ring)
    exact ⟨b' i, congrFun this i⟩
  · intro h
    choose c hc using h
    refine ⟨∑ i, aR p C (e i) * iR p C (c i), ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hc, map_mul, map_pow]; ring
end

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem common (hA : Coef p A) (κ : ℕ) {r : ℕ} (z : Fin r → BdRPlusWithCoefficients p A) :
    ∃ (c : ℕ) (s : Fin r → AinfWithCoefficients p A) (d : Fin r → BdRPlusWithCoefficients p A),
      ∀ l, (p : BdRPlusWithCoefficients p A) ^ c * z l = coeffAinfToBdRPlus p A (s l) + xiD p A ^ κ * d l := by
  have hD := PadicHodge.drs (p := p) A hA
  choose c0 hc0 using fun l => hD.bdd κ (z l)
  choose s0 d0 h0 using hc0
  have key : ∀ l m, c0 l ≤ m → (p : BdRPlusWithCoefficients p A) ^ m * z l =
      coeffAinfToBdRPlus p A ((p : AinfWithCoefficients p A) ^ (m - c0 l) * s0 l) + xiD p A ^ κ * ((p : BdRPlusWithCoefficients p A) ^ (m - c0 l) * d0 l) := by
    intro l m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left, pow_add, mul_comm ((p : BdRPlusWithCoefficients p A) ^ c0 l), mul_assoc, h0 l, map_mul,
      map_pow, map_natCast]
    ring
  exact ⟨∑ l, c0 l, _, _, fun l =>
    key l _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))⟩
end

end CommonDenominator₂
end
end PhiModuleTheory.Y
end
section

namespace PhiModuleTheory.Y
noncomputable section
open PadicHodge PeriodModule XiPowerQuotient TensorFunctional CommonDenominator₂

theorem deRham_separated (p : ℕ) [Fact p.Prime] : XiDivisibilityByLinearForms p := by
  intro A _ _ κ r z hA
  obtain ⟨J, lam, hl, hlam⟩ := lam_ex (p := p) κ
  choose G hG using fun j => lam_ext hA (lam j) (hl j)
  obtain ⟨c, s, d, hs⟩ := common hA κ z
  refine ⟨J, fun j l => G j (s l), fun C _ _ y v hC => ?_⟩
  obtain ⟨hCo, -⟩ := BreuilKisin.fn p C hC
  choose GC hGC using fun j => lam_ext hCo (lam j) (hl j)
  have hD := PadicHodge.drs (p := p) C hCo
  have e1 : (p : BdRPlusWithCoefficients p C) ^ c * ∑ l, coeffAinfToBdRPlus p C (aR p C (v l)) * xD y (z l) =
      coeffAinfToBdRPlus p C (∑ l, aR p C (v l) * (mx y).R (s l)) +
        xiD p C ^ κ * ∑ l, coeffAinfToBdRPlus p C (aR p C (v l)) * xD y (d l) := by
    rw [Finset.mul_sum, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := congrArg (xD y) (hs l)
    rw [map_mul, map_pow, map_natCast, map_add, map_mul, map_pow, xD_rD_eq_rD_mx, xD_xiD] at this
    rw [map_mul (coeffAinfToBdRPlus p C), mul_left_comm, this]
    ring
  have e2 : ∀ j, GC j (∑ l, aR p C (v l) * (mx y).R (s l)) = ∑ l, v l * y (G j (s l)) := fun j => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [lam_lin hCo (hGC j), lam_nat hCo (hG j) (hGC j)]
  rw [← (hD.p_unit.pow c).dvd_mul_left, e1, dvd_add_left (dvd_mul_right _ _)]
  rw [← funext e2 |> congrArg (fun f => ∀ j, f j = 0), ← divC hC hlam hGC]
  exact ⟨D_int hCo, fun ⟨t, ht⟩ => ⟨coeffAinfToBdRPlus p C t, by rw [ht, map_mul, map_pow]; rfl⟩⟩

end
end PhiModuleTheory.Y
end
section

open scoped Matrix
open PadicHodge

namespace PhiModuleTheory.Y
namespace PeriodRingInclusion₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {A C : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing C] [Algebra ℤ_[p] C]

theorem frobenius_bmax_coefficient (a : A) : BreuilKisin.fB (p := p) A (BreuilKisin.aB (p := p) A a) = BreuilKisin.aB (p := p) A a := by
  simp [BreuilKisin.fB, BreuilKisin.aB, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mφ]

theorem galois_bmax_coefficient (g : Γ p) (a : A) : BreuilKisin.gB (p := p) A g (BreuilKisin.aB (p := p) A a) = BreuilKisin.aB (p := p) A a := by
  simp [BreuilKisin.gB, BreuilKisin.aB, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]

theorem bmaxMap_coefficient (y : A →ₐ[ℤ_[p]] C) (a : A) : (mx y).B (BreuilKisin.aB (p := p) A a) = BreuilKisin.aB (p := p) C (y a) := by
  simp [BreuilKisin.aB, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mx]

theorem bmaxMap_padicInt (y : A →ₐ[ℤ_[p]] C) (z : ℤ_[p]) : (mx y).B (W.zB p A z) = W.zB p C z := by
  simp [W.zB, Mor.morphism_map_toBmax, Mor.morphism_map_ainf, mx]

theorem gB_apply_zB (g : Γ p) (z : ℤ_[p]) : BreuilKisin.gB (p := p) A g (W.zB p A z) = W.zB p A z := W.σ_z g z

theorem frobenius_bmax_padicInt (z : ℤ_[p]) : BreuilKisin.fB (p := p) A (W.zB p A z) = W.zB p A z := by
  simp [BreuilKisin.fB, W.zB, Mor.morphism_map_toBmax, Mor.morphism_map_ainf, mφ]

theorem xD_rD_aR (y : A →ₐ[ℤ_[p]] C) (a : A) : xD y (coeffAinfToBdRPlus p A (aR p A a)) = coeffAinfToBdRPlus p C (aR p C (y a)) := by
  rw [xD_rD_eq_rD_mx, Mor.morphism_map_coeff]; rfl

theorem gD_rD_aR (g : Γ p) (a : A) : gD A g (coeffAinfToBdRPlus p A (aR p A a)) = coeffAinfToBdRPlus p A (aR p A a) := by
  rw [gD_rD_eq_rD_galois, Mor.morphism_map_coeff]; rfl

theorem iota_bmax_coefficient (hA : Coef p A) (a : A) : iota p A (BreuilKisin.aB (p := p) A a) = coeffAinfToBdRPlus p A (aR p A a) := by
  rw [← ιH_eq ((PadicHodge.drs (p := p)) A hA)]; exact deRhamEmbedding_toBmax _ _

theorem iota_zB (hA : Coef p A) (z : ℤ_[p]) :
    iota p A (W.zB p A z) = coeffAinfToBdRPlus p A (aR p A (algebraMap ℤ_[p] A z)) := by
  rw [← ιH_eq ((PadicHodge.drs (p := p)) A hA), W.zB, RingHom.comp_apply, deRhamEmbedding_toBmax, aR_alg]; rfl

theorem iota_bmaxMap (hA : Coef p A) (hC : Coef p C) (y : A →ₐ[ℤ_[p]] C) (b : BmaxPlusWithCoefficients p A) :
    iota p C ((mx y).B b) = xD y (iota p A b) := PadicHodge.nat.iota_x A C y hA hC b

end
end
end PeriodRingInclusion₂
end PhiModuleTheory.Y
end
section

open scoped Matrix
open PadicHodge PeriodModule

namespace PhiModuleTheory.Y
namespace LinearCombinationAssembly
open PeriodRingInclusion₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {A C : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing C] [Algebra ℤ_[p] C]
  {ι : Type} [Fintype ι]

def dH (V : Γ p → Matrix ι ι A) (g : ℕ) (h : Γ p) (x : ι → BmaxPlusWithCoefficients p A) (i : ι) : BmaxPlusWithCoefficients p A :=
  ((V h).map (BreuilKisin.aB (p := p) A) *ᵥ fun k => BreuilKisin.gB (p := p) A h (x k)) i - W.zB p A (chi h) ^ g * x i

theorem dH_lc_eq_sum (V : Γ p → Matrix ι ι A) (g : ℕ) (h : Γ p) (y : A →ₐ[ℤ_[p]] C) {r : ℕ}
    (x : Fin r → ι → BmaxPlusWithCoefficients p A) (v : Fin r → C) (i : ι) :
    dH (bcR y V) g h (lc y x v) i = ∑ l, BreuilKisin.aB (p := p) C (v l) * (mx y).B (dH V g h (x l) i) := by
  simp only [dH, lc, bcR, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, map_sub, map_pow,
    galois_bmax_coefficient, bmaxMap_coefficient, bmaxMap_padicInt, coeffMap_galois_comm, RingHom.coe_coe, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  congr 1
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · refine Finset.sum_congr rfl fun _ _ => ?_
    ring


theorem iota_sum_fin (hA : Coef p A) (hC : Coef p C) (y : A →ₐ[ℤ_[p]] C) {r : ℕ} (v : Fin r → C)
    (b : Fin r → BmaxPlusWithCoefficients p A) : iota p C (∑ l, BreuilKisin.aB (p := p) C (v l) * (mx y).B (b l)) =
      ∑ l, coeffAinfToBdRPlus p C (aR p C (v l)) * xD y (iota p A (b l)) := by
  have hD := (PadicHodge.drs (p := p)) C hC
  rw [← ιH_eq hD, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, ιH_eq hD, iota_bmax_coefficient hC, iota_bmaxMap hA hC]

theorem zero_iff (hC : Coef p C) (w : BmaxPlusWithCoefficients p C) : w = 0 ↔ ∀ κ, xiD p C ^ κ ∣ iota p C w := by
  have hD := (PadicHodge.drs (p := p)) C hC
  have := hD.complete
  refine ⟨fun h κ => ?_, fun h => hD.iota_inj ?_⟩
  · rw [h, ← ιH_eq hD, map_zero]; exact dvd_zero _
  · rw [← ιH_eq hD, map_zero, ιH_eq hD]; exact haus_dvd _ h

omit [Fintype ι] in
theorem fB_lc_of_forall (y : A →ₐ[ℤ_[p]] C) {r : ℕ} (x : Fin r → ι → BmaxPlusWithCoefficients p A) (g : ℕ)
    (hx : ∀ l i, BreuilKisin.fB (p := p) A (x l i) = (p : BmaxPlusWithCoefficients p A) ^ g * x l i) (v : Fin r → C) (i : ι) :
    BreuilKisin.fB (p := p) C (lc y x v i) = (p : BmaxPlusWithCoefficients p C) ^ g * lc y x v i := by
  simp only [lc, map_sum, map_mul, frobenius_bmax_coefficient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← coeffMap_frobenius_comm, hx, map_mul, map_pow, map_natCast]; ring


theorem vec_iff (hC : Coef p C) (V : Γ p → Matrix ι ι C) (g : ℕ) (h : Γ p) (z : ι → BmaxPlusWithCoefficients p C) :
    ((V h).map (BreuilKisin.aB (p := p) C) *ᵥ (fun i => BreuilKisin.gB (p := p) C h (z i)) = (W.zB p C (chi h) ^ g) • z) ↔
    ∀ i κ, xiD p C ^ κ ∣ iota p C (dH V g h z i) := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [← zero_iff hC, dH, sub_eq_zero, Pi.smul_apply, smul_eq_mul]

omit [Fintype ι] in
theorem xD_eS_mul_iota_lc {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (o : OE E →ₐ[ℤ_[p]] A) (σ : Sg E) (hA : Coef p A)
    (hC : Coef p C) (y : A →ₐ[ℤ_[p]] C) {r : ℕ} (x : Fin r → ι → BmaxPlusWithCoefficients p A) (v : Fin r → C) (i : ι) :
    xD (y.comp o) (eS E σ) * iota p C (lc y x v i) =
      ∑ l, coeffAinfToBdRPlus p C (aR p C (v l)) * xD y (xD o (eS E σ) * iota p A (x l i)) := by
  rw [show lc y x v i = ∑ l, BreuilKisin.aB (p := p) C (v l) * (mx y).B (x l i) from rfl, iota_sum_fin hA hC,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, xD_xD_eq_comp]; ring

end

theorem assemble (hS : XiDivisibilityByLinearForms p) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (E : PadicCoeffField p)
    [FiniteDimensional ℚ_[p] E] (o : OE E →ₐ[ℤ_[p]] A) (ι : Type) [Fintype ι] (H : Subgroup (Γ p))
    (V : Γ p → Matrix ι ι A) (g : ℕ) (k : Sg E → ℕ) (hA : Coef p A) {r : ℕ} (x : Fin r → ι → BmaxPlusWithCoefficients p A)
    (hx : ∀ l i, BreuilKisin.fB (p := p) A (x l i) = (p : BmaxPlusWithCoefficients p A) ^ g * x l i) :
    ∃ (J : Type) (a : J → Fin r → A), ∀ (C : Type) [CommRing C] [Algebra ℤ_[p] C] (y : A →ₐ[ℤ_[p]] C),
      BreuilKisin.FF p C → ∀ v : Fin r → C,
        (Per H (bcR y V) (y.comp o) g k (lc y x v) ↔ ∀ j, ∑ l, v l * y (a j l) = 0) := by
  choose J1 a1 h1 using fun q : H × ι × ℕ =>
    hS A q.2.2 r (fun l => iota p A (dH V g q.1 (x l) q.2.1)) hA
  choose J2 a2 h2 using fun q : Sg E × ι =>
    hS A (k q.1) r (fun l => xD o (eS E q.1) * iota p A (x l q.2)) hA
  refine ⟨(Σ q, J1 q) ⊕ (Σ q, J2 q), Sum.elim (fun j => a1 j.1 j.2) (fun j => a2 j.1 j.2),
    fun C _ _ y hF v => ?_⟩
  have hC := (BreuilKisin.fn p C hF).1
  constructor
  · rintro ⟨-, h2', h3'⟩ j
    rcases j with ⟨⟨⟨h, hh⟩, i, κ⟩, j⟩ | ⟨⟨σ, i⟩, j⟩
    · refine (h1 (⟨h, hh⟩, i, κ) C y v hF).1 ?_ j
      rw [← iota_sum_fin hA hC, ← dH_lc_eq_sum]; exact (vec_iff hC _ g h _).1 (h2' h hh) i κ
    · refine (h2 (σ, i) C y v hF).1 ?_ j
      rw [← xD_eS_mul_iota_lc o σ hA hC]; exact h3' σ i
  · intro e
    refine ⟨fB_lc_of_forall y x g hx v, fun h hh => (vec_iff hC _ g h _).2 fun i κ => ?_, fun σ i => ?_⟩
    · rw [dH_lc_eq_sum, iota_sum_fin hA hC]; exact (h1 (⟨h, hh⟩, i, κ) C y v hF).2 fun j => e (Sum.inl ⟨_, j⟩)
    · rw [xD_eS_mul_iota_lc o σ hA hC]; exact (h2 (σ, i) C y v hF).2 fun j => e (Sum.inr ⟨_, j⟩)

end
end LinearCombinationAssembly
end PhiModuleTheory.Y
end
section

open PadicHodge PadicHodge.G

namespace PhiModuleTheory.Y
namespace PeriodIntegralityBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem th_zero_of {x : BdRPlus p} (h : xiBdRPlus p ∣ x) : thD p x = 0 := by
  obtain ⟨c, rfl⟩ := h; rw [map_mul, thetaBdR_xi, zero_mul]

theorem bd_ind : ∀ (g : ℕ) (α : ℕ → Qp p),
    xiBdRPlus p ^ g ∣ ∑ j ∈ Finset.range g, fD p (α j) * W.tD p ^ j → ∀ j < g, α j = 0
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | g + 1, α, h, j, hj => by
    have ht : thD p (W.tD p) = 0 := th_zero_of W.tBdRPlus_associated_xi.symm.dvd
    rw [Finset.sum_range_succ'] at h
    have h0 : α 0 = 0 := by
      have := th_zero_of ((dvd_pow_self _ g.succ_ne_zero).trans h)
      rw [map_add, map_sum, Finset.sum_eq_zero (fun j _ => by
        rw [map_mul, map_pow, ht, zero_pow j.succ_ne_zero, mul_zero]), zero_add, pow_zero, mul_one,
        thetaBdR_algClosureToBdRPlus] at this
      exact (algebraMap (PadicAlgCl p) ℂ_[p]).injective (by rw [map_zero]; exact this)
    obtain ⟨u, hu⟩ := W.tBdRPlus_associated_xi (p := p)
    have e : ∑ j ∈ Finset.range g, fD p (α (j + 1)) * W.tD p ^ (j + 1) + fD p (α 0) * W.tD p ^ 0 =
        xiBdRPlus p * ((u⁻¹ : (BdRPlus p)ˣ) * ∑ j ∈ Finset.range g, fD p (α (j + 1)) * W.tD p ^ j) := by
      rw [h0, map_zero, zero_mul, add_zero, ← hu, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      have : ((u : BdRPlus p) * (u⁻¹ : (BdRPlus p)ˣ)) = 1 := Units.mul_inv u
      linear_combination (-(fD p (α (j + 1)) * W.tD p ^ j * W.tD p)) * this
    rw [e, pow_succ', mul_dvd_mul_iff_left xB_ne_zero, Units.dvd_mul_left] at h
    rcases j with _ | j
    · exact h0
    · exact bd_ind g (fun j => α (j + 1)) h j (by omega)

section
variable {C : Type} [CommRing C] [Algebra ℤ_[p] C]

theorem co_dvd {n : ℕ} {e : Module.Basis (Fin n) ℤ_[p] C} (hF : BreuilKisin.T.FiniteFlatCoefficientCoordinates p C e) (g : ℕ)
    (β : Fin n → BdRPlus p) (h : xiD p C ^ g ∣ ∑ i, coeffAinfToBdRPlus p C (aR p C (e i)) * jD p C (β i)) :
    ∀ i, xiBdRPlus p ^ g ∣ β i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨δ, hδ⟩ := hF.D.2 c
  have e1 : (fun b : Fin n → BdRPlus p => ∑ i, coeffAinfToBdRPlus p C (aR p C (e i)) * jD p C (b i)) β =
      (fun b : Fin n → BdRPlus p => ∑ i, coeffAinfToBdRPlus p C (aR p C (e i)) * jD p C (b i)) fun i => xiBdRPlus p ^ g * δ i := by
    simp only [hc, ← hδ, Finset.mul_sum, map_mul, map_pow, jD_xB_eq_xiD]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact fun i => ⟨δ i, congrFun (hF.D.1 e1) i⟩

theorem zq (c : ℤ_[p]) : algebraMap ℤ_[p] (Qp p) c = algebraMap ℚ_[p] (Qp p) (c : ℚ_[p]) :=
  IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p) c

theorem rD_aR_eq_sum_repr {n : ℕ} (e : Module.Basis (Fin n) ℤ_[p] C) (c : C) :
    coeffAinfToBdRPlus p C (aR p C c) = ∑ i, jD p C (fD p (algebraMap ℤ_[p] (Qp p) (e.repr c i))) * coeffAinfToBdRPlus p C (aR p C (e i)) := by
  conv_lhs => rw [← e.sum_repr c]
  simp only [map_sum, map_mul, Algebra.smul_def, aR_alg, algClosureToBdRPlus_padicInt, jD_aD_eq_rD_iR]

theorem L_ind (hF : BreuilKisin.FF p C) {d : ℕ} (κ : Fin d → Qp p) (hκ : LinearIndependent ℚ_[p] κ) (g : ℕ)
    (v : Fin d → ℕ → C) (h : xiD p C ^ g ∣ ∑ j ∈ Finset.range g, ∑ m,
      coeffAinfToBdRPlus p C (aR p C (v m j)) * jD p C (fD p (κ m) * W.tD p ^ j)) :
    ∀ m, ∀ j < g, v m j = 0 := by
  have := hF.1; have := hF.2
  set e := Module.finBasis ℤ_[p] C
  have hB := (BreuilKisin.fn p C hF).2 _ e
  have key : ∑ j ∈ Finset.range g, ∑ m, coeffAinfToBdRPlus p C (aR p C (v m j)) * jD p C (fD p (κ m) * W.tD p ^ j) =
      ∑ i, coeffAinfToBdRPlus p C (aR p C (e i)) * jD p C (∑ j ∈ Finset.range g,
        fD p (∑ m, algebraMap ℤ_[p] (Qp p) (e.repr (v m j) i) * κ m) * W.tD p ^ j) := by
    have hv : ∀ m j, coeffAinfToBdRPlus p C (aR p C (v m j)) = _ := fun m j => rD_aR_eq_sum_repr e (v m j)
    simp only [hv, map_sum, map_mul, map_pow, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => by ring
  rw [key] at h
  have h2 := co_dvd hB g _ h
  intro m j hj
  have h3 : ∀ i, ∑ m, ((e.repr (v m j) i : ℚ_[p])) • κ m = 0 := fun i => by
    have := bd_ind g _ (h2 i) j hj
    simpa [zq, Algebra.smul_def] using this
  have h4 : ∀ i, e.repr (v m j) i = 0 := fun i =>
    PadicInt.coe_eq_zero.1 (Fintype.linearIndependent_iff.1 hκ _ (h3 i) m)
  exact e.repr.map_eq_zero_iff.1 (Finsupp.ext h4)

theorem exists_pow_int {T : Type} [Fintype T] (q : T → ℚ_[p]) :
    ∃ n : ℕ, ∀ t, ‖(p : ℚ_[p]) ^ n * q t‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ t, ‖q t‖)
    (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  refine ⟨n, fun t => ?_⟩
  have h1 : ‖q t‖ ≤ (p : ℝ) ^ n :=
    (Finset.single_le_sum (fun t _ => norm_nonneg (q t)) (Finset.mem_univ t)).trans hn.le
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n), mul_one]
  exact h1

theorem L_rat {K : PadicCoeffField p} {d : ℕ} (b : Module.Basis (Fin d) ℚ_[p] K) (w : BdRPlusWithCoefficients p C) (h : PeriodModule.IsRationalOverField K w) :
    ∃ (c : ℕ) (a : Fin d → C), (p : BdRPlusWithCoefficients p C) ^ c * w = ∑ m, coeffAinfToBdRPlus p C (aR p C (a m)) * jD p C (fD p (b m)) := by
  obtain ⟨d', c, κ, a, hκ, e⟩ := h
  obtain ⟨n, hn⟩ := exists_pow_int fun lm : Fin d' × Fin d => b.repr ⟨κ lm.1, hκ lm.1⟩ lm.2
  let z : Fin d' → Fin d → ℤ_[p] := fun l m => ⟨_, hn (l, m)⟩
  have hz : ∀ l, (p : Qp p) ^ n * κ l = ∑ m, algebraMap ℤ_[p] (Qp p) (z l m) * (b m : Qp p) := fun l => by
    have e1 : κ l = ((∑ m, b.repr ⟨κ l, hκ l⟩ m • b m : K) : Qp p) := by rw [b.sum_repr]
    rw [e1, IntermediateField.coe_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [zq, IntermediateField.coe_smul, Algebra.smul_def, ← mul_assoc,
      ← map_natCast (algebraMap ℚ_[p] (Qp p)) p, ← map_pow, ← map_mul]
  refine ⟨n + c, fun m => ∑ l, algebraMap ℤ_[p] C (z l m) * a l, ?_⟩
  have h2 : ∀ l, (p : BdRPlusWithCoefficients p C) ^ n * jD p C (fD p (κ l)) =
      ∑ m, coeffAinfToBdRPlus p C (aR p C (algebraMap ℤ_[p] C (z l m))) * jD p C (fD p (b m)) := fun l => by
    rw [← map_natCast (jD p C) p, ← map_pow, ← map_mul, ← map_natCast (fD p) p, ← map_pow, ← map_mul, hz]
    simp only [map_sum, map_mul, algClosureToBdRPlus_padicInt, jD_aD_eq_rD_iR, aR_alg]
  rw [pow_add, mul_assoc, e, Finset.mul_sum]
  simp only [← mul_assoc, h2, Finset.sum_mul, map_sum, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring

end
end
end PeriodIntegralityBound
end PhiModuleTheory.Y
end
section

open scoped Matrix
open PadicHodge PadicHodge.G

namespace PhiModuleTheory.Y
namespace PeriodLinearIndependence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev dK (K : PadicCoeffField p) : ℕ := Module.finrank ℚ_[p] K
def bt (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (m : Fin (dK K)) (j : ℕ) : BdRPlus p :=
  fD p ((Module.finBasis ℚ_[p] K m : K) : Qp p) * W.tD p ^ j
abbrev LiftIndexSet (K : PadicCoeffField p) (g : ℕ) (ι : Type) : Type := (Fin (dK K) × Fin g × ι) ⊕ ι

theorem unif {T : Type} [Fintype T] (P : ℕ → T → Prop) (hm : ∀ t c c', c ≤ c' → P c t → P c' t)
    (h : ∀ t, ∃ c, P c t) : ∃ c, ∀ t, P c t := by
  choose f hf using h
  exact ⟨∑ t, f t, fun t => hm t _ _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ t)) (hf t)⟩

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] [DecidableEq ι]

def liftFamily₂ {K : PadicCoeffField p} {g : ℕ} (X : Fin (dK K) × Fin g × ι → ι → BmaxPlusWithCoefficients p A) : LiftIndexSet K g ι → ι → BmaxPlusWithCoefficients p A :=
  Sum.elim X fun i k => if i = k then tB p A ^ g else 0

omit [DecidableEq ι] in
theorem ex_X (hA : Coef p A) (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (M : Matrix ι ι (BdRPlusWithCoefficients p A)) (g : ℕ) :
    ∃ (c : ℕ) (X : Fin (dK K) × Fin g × ι → ι → BmaxPlusWithCoefficients p A),
      (∀ q k, BreuilKisin.fB (p := p) A (X q k) = (p : BmaxPlusWithCoefficients p A) ^ g * X q k) ∧
      ∀ q k, xiD p A ^ g ∣ iota p A (X q k) - (p : BdRPlusWithCoefficients p A) ^ c * (M k q.2.2 * jD p A (bt K q.1 q.2.1)) := by
  have hD := (PadicHodge.drs (p := p)) A hA
  obtain ⟨c, hc⟩ := unif (T := (Fin (dK K) × Fin g × ι) × ι)
    (fun c t => IsSmallInDeRham p A g 0 ((p : BdRPlusWithCoefficients p A) ^ c * (M t.2 t.1.2.2 * jD p A (bt K t.1.1 t.1.2.1))))
    (fun t c c' hcc h => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hcc
      obtain ⟨r, dd, e⟩ := h
      refine ⟨(p : AinfWithCoefficients p A) ^ k * r, (p : BdRPlusWithCoefficients p A) ^ k * dd, ?_⟩
      rw [pow_zero, one_mul] at e ⊢
      rw [map_mul, map_pow, map_natCast, pow_add, mul_comm ((p : BdRPlusWithCoefficients p A) ^ c), mul_assoc, e]; ring)
    (fun t => hD.bdd g _)
  choose r dd hr using hc
  obtain ⟨c2, h2⟩ := ((PadicHodge.fs (p := p)) A hA).fs1 g
  choose X hX0 hX1 hX2 using fun t : (Fin (dK K) × Fin g × ι) × ι => h2 (r t)
  refine ⟨c, fun q k => X (q, k), fun q k => hX1 (q, k), fun q k => ?_⟩
  have e1 := hr (q, k)
  rw [pow_zero, one_mul] at e1
  rw [e1]
  obtain ⟨e, he⟩ := hX2 (q, k)
  exact ⟨e - dd (q, k), by rw [mul_sub, ← he]; ring⟩

def wv {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {g : ℕ} {C : Type} [CommRing C] [Algebra ℤ_[p] C]
    (u : Fin (dK K) × Fin g × ι → C) (i : ι) : BdRPlusWithCoefficients p C :=
  ∑ m, ∑ j : Fin g, coeffAinfToBdRPlus p C (aR p C (u (m, j, i))) * jD p C (bt K m j)

variable {C : Type} [CommRing C] [Algebra ℤ_[p] C]

omit [Fintype ι] in
theorem lcT_eq {K : PadicCoeffField p} {g : ℕ} (y : A →ₐ[ℤ_[p]] C) (X : Fin (dK K) × Fin g × ι → ι → BmaxPlusWithCoefficients p A)
    [Fintype ι] (v : LiftIndexSet K g ι → C) (k : ι) :
    ∑ t, BreuilKisin.aB (p := p) C (v t) * (mx y).B (liftFamily₂ X t k) =
      ∑ q, BreuilKisin.aB (p := p) C (v (Sum.inl q)) * (mx y).B (X q k) + BreuilKisin.aB (p := p) C (v (Sum.inr k)) * tB p C ^ g := by
  rw [Fintype.sum_sum_type]
  congr 1
  simp [liftFamily₂, apply_ite, coeffMap_period_t]

omit [DecidableEq ι] in
theorem sum_eq_map_mulVec_weightVector {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {g : ℕ} (y : A →ₐ[ℤ_[p]] C)
    (M : Matrix ι ι (BdRPlusWithCoefficients p A)) (u : Fin (dK K) × Fin g × ι → C) (k : ι) :
    ∑ q, coeffAinfToBdRPlus p C (aR p C (u q)) * xD y (M k q.2.2 * jD p A (bt K q.1 q.2.1)) =
      (M.map (xD y) *ᵥ wv u) k := by
  simp only [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Matrix.map_apply, wv, map_mul, xD_jD_eq_jD,
    Finset.mul_sum]
  refine (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem wv_eq_sum_range {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {g : ℕ} (u : Fin (dK K) × Fin g × ι → C) (i : ι) :
    wv u i = ∑ j ∈ Finset.range g, ∑ m, coeffAinfToBdRPlus p C (aR p C (if h : j < g then u (m, ⟨j, h⟩, i) else 0)) *
      jD p C (fD p ((Module.finBasis ℚ_[p] K m : K) : Qp p) * W.tD p ^ j) := by
  rw [wv, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  rw [dif_pos j.2]; rfl

omit [DecidableEq ι] in
theorem vec_dvd {R : Type} [CommRing R] (N : Matrix ι ι R) (u : ι → R) (a : R) (h : ∀ k, a ∣ u k) (i : ι) :
    a ∣ (N *ᵥ u) i := Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (h k) _

theorem gl_dvd {R : Type} [CommRing R] (N : GL ι R) (u : ι → R) (a : R) (h : ∀ k, a ∣ (N.val *ᵥ u) k)
    (i : ι) : a ∣ u i := by
  have : u = (N⁻¹ : GL ι R).val *ᵥ (N.val *ᵥ u) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [this]; exact vec_dvd _ _ a h i


theorem iota_sum_fintype {T : Type} [Fintype T] (hA : Coef p A) (hC : Coef p C) (y : A →ₐ[ℤ_[p]] C) (v : T → C)
    (b : T → BmaxPlusWithCoefficients p A) : iota p C (∑ t, BreuilKisin.aB (p := p) C (v t) * (mx y).B (b t)) =
      ∑ t, coeffAinfToBdRPlus p C (aR p C (v t)) * xD y (iota p A (b t)) := by
  have hD := (PadicHodge.drs (p := p)) C hC
  rw [← ιH_eq hD, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, ιH_eq hD, PeriodRingInclusion₂.iota_bmax_coefficient hC, PeriodRingInclusion₂.iota_bmaxMap hA hC]

omit [DecidableEq ι] in
theorem key_dvd (hA : Coef p A) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] (M : Matrix ι ι (BdRPlusWithCoefficients p A)) {g c : ℕ}
    {X : Fin (dK K) × Fin g × ι → ι → BmaxPlusWithCoefficients p A}
    (hX : ∀ q k, xiD p A ^ g ∣ iota p A (X q k) - (p : BdRPlusWithCoefficients p A) ^ c * (M k q.2.2 * jD p A (bt K q.1 q.2.1)))
    (hC : Coef p C) (y : A →ₐ[ℤ_[p]] C) (u : Fin (dK K) × Fin g × ι → C) (k : ι) (D : BdRPlusWithCoefficients p C)
    :
    xiD p C ^ g ∣ (p : BdRPlusWithCoefficients p C) ^ c * (M.map (xD y) *ᵥ wv u) k - D ↔
      xiD p C ^ g ∣ iota p C (∑ q, BreuilKisin.aB (p := p) C (u q) * (mx y).B (X q k)) - D := by
  have e1 : (p : BdRPlusWithCoefficients p C) ^ c * (M.map (xD y) *ᵥ wv u) k - D =
      (iota p C (∑ q, BreuilKisin.aB (p := p) C (u q) * (mx y).B (X q k)) - D) -
      ∑ q, coeffAinfToBdRPlus p C (aR p C (u q)) * xD y (iota p A (X q k) - (p : BdRPlusWithCoefficients p A) ^ c * (M k q.2.2 * jD p A (bt K q.1 q.2.1))) := by
    rw [iota_sum_fintype hA hC, ← sum_eq_map_mulVec_weightVector]
    simp only [map_sub, map_mul, map_pow, map_natCast, mul_sub, Finset.sum_sub_distrib,
      mul_left_comm _ ((p : BdRPlusWithCoefficients p C) ^ c), ← Finset.mul_sum]
    ring
  rw [e1]
  refine dvd_sub_left (Finset.dvd_sum fun q _ => dvd_mul_of_dvd_right ?_ _)
  obtain ⟨e, he⟩ := hX q k
  exact ⟨xD y e, by rw [he, map_mul, map_pow, xD_xiD]⟩


theorem lin_ind (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] :
    LinearIndependent ℚ_[p] fun m => ((Module.finBasis ℚ_[p] K m : K) : Qp p) :=
  (Module.finBasis ℚ_[p] K).linearIndependent.map' K.val.toLinearMap
    (LinearMap.ker_eq_bot_of_injective K.val.injective)

theorem indep (hA : Coef p A) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] (M : GL ι (BdRPlusWithCoefficients p A)) {g c : ℕ}
    {X : Fin (dK K) × Fin g × ι → ι → BmaxPlusWithCoefficients p A}
    (hX : ∀ q k, xiD p A ^ g ∣ iota p A (X q k) - (p : BdRPlusWithCoefficients p A) ^ c * (M.val k q.2.2 * jD p A (bt K q.1 q.2.1)))
    (y : A →ₐ[ℤ_[p]] C) (hF : BreuilKisin.FF p C) (v : LiftIndexSet K g ι → C)
    (h : ∀ k, ∑ t, BreuilKisin.aB (p := p) C (v t) * (mx y).B (liftFamily₂ X t k) = 0) : v = 0 := by
  have hC := (BreuilKisin.fn p C hF).1
  have hD := (PadicHodge.drs (p := p)) C hC
  have hM := (PadicHodge.max (p := p)) C hC
  have h1 : ∀ k, xiD p C ^ g ∣ (p : BdRPlusWithCoefficients p C) ^ c *
      (M.val.map (xD y) *ᵥ wv fun q => v (Sum.inl q)) k - 0 := fun k => by
    refine (key_dvd hA M.val hX hC y _ k 0).2 ?_
    have e := congrArg (iota p C) (h k)
    rw [lcT_eq, ← ιH_eq hD, map_add, map_zero, map_mul, map_pow, ιH_eq hD, add_eq_zero_iff_eq_neg] at e
    rw [sub_zero, e]
    exact (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hD.iota_t.symm.dvd g) _).neg_right
  have h2 : ∀ i, xiD p C ^ g ∣ wv (fun q => v (Sum.inl q)) i := fun i => by
    refine ((hD.p_unit.pow c).dvd_mul_left).1 (gl_dvd (Matrix.GeneralLinearGroup.map (xD y) M)
      (fun i => (p : BdRPlusWithCoefficients p C) ^ c * wv (fun q => v (Sum.inl q)) i) _ (fun k => ?_) i)
    have := h1 k
    rw [sub_zero] at this
    rw [show (fun i => (p : BdRPlusWithCoefficients p C) ^ c * wv (fun q => v (Sum.inl q)) i) =
      (p : BdRPlusWithCoefficients p C) ^ c • wv (fun q => v (Sum.inl q)) from rfl, Matrix.mulVec_smul]
    exact this
  have h3 : ∀ q, v (Sum.inl q) = 0 := by
    rintro ⟨m, j, i⟩
    have := PeriodIntegralityBound.L_ind hF (fun m => ((Module.finBasis ℚ_[p] K m : K) : Qp p)) (lin_ind K) g
      (fun m j => if h : j < g then v (Sum.inl (m, ⟨j, h⟩, i)) else 0)
      (by have := h2 i; rw [wv_eq_sum_range] at this; exact this) m j j.2
    simpa [dif_pos j.2] using this
  funext t
  rcases t with q | k
  · exact h3 q
  · have e := h k
    rw [lcT_eq] at e
    simp only [h3, map_zero, zero_mul, Finset.sum_const_zero, zero_add] at e
    have e2 := (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hM.t_nzd g)).1 e
    show v (Sum.inr k) = 0
    exact coeffToCompletedAinf_injective hC (completedAinf_to_bmaxPlus_injective hC (by rw [map_zero, map_zero]; exact e2))

end
end
end PeriodLinearIndependence
end PhiModuleTheory.Y
end
section

open scoped Matrix
open PadicHodge PeriodModule

namespace PhiModuleTheory.Y
namespace PeriodPushforward
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem twist (f : R →+* R) (Vc Uc : Matrix ι ι R) (N : GL ι R) (s : R) (Z : ι → R)
    (hE : Vc * N.val.map f = N.val * Uc) (hP : Vc *ᵥ (fun i => f (Z i)) = s • Z) :
    Uc *ᵥ (fun i => f (((N⁻¹ : GL ι R).val *ᵥ Z) i)) = s • ((N⁻¹ : GL ι R).val *ᵥ Z) := by
  set w := (N⁻¹ : GL ι R).val *ᵥ Z
  have hZ : Z = N.val *ᵥ w := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have h1 : (fun i => f (Z i)) = N.val.map f *ᵥ fun i => f (w i) := by
    rw [hZ]; funext i; exact RingHom.map_mulVec f _ _ i
  rw [h1, Matrix.mulVec_mulVec, hE, ← Matrix.mulVec_mulVec, hZ, ← Matrix.mulVec_smul] at hP
  have := congrArg (fun u => (N⁻¹ : GL ι R).val *ᵥ u) hP
  simp only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec] at this
  rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at this

theorem cocyc (fa fb fab : R →+* R) (hf : ∀ z, fab z = fa (fb z)) (Va Vb Vab Ua Ub Uab : Matrix ι ι R)
    (N : GL ι R) (hV : Vab = Va * Vb) (hVb : Vb.map fa = Vb) (ha : Va * N.val.map fa = N.val * Ua)
    (hb : Vb * N.val.map fb = N.val * Ub) (hab : Vab * N.val.map fab = N.val * Uab) :
    Uab = Ua * Ub.map fa := by
  have e : N.val * Uab = N.val * (Ua * Ub.map fa) := by
    rw [← hab, hV, show N.val.map fab = (N.val.map fb).map fa from by
      ext i j; simp [hf], Matrix.mul_assoc, ← hVb, ← Matrix.map_mul, hb, Matrix.map_mul,
      ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  have := congrArg (fun u => (N⁻¹ : GL ι R).val * u) e
  simpa only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] using this

end

section
variable {A C : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing C] [Algebra ℤ_[p] C]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rationalElement_map {K : PadicCoeffField p} (y : A →ₐ[ℤ_[p]] C) {z : BdRPlusWithCoefficients p A} (h : IsRationalOverField K z) : IsRationalOverField K (xD y z) := by
  obtain ⟨d, c, κ, a, hκ, e⟩ := h
  refine ⟨d, c, κ, fun l => y (a l), hκ, ?_⟩
  have := congrArg (xD y) e
  simpa [map_sum, xD_jD_eq_jD, PeriodRingInclusion₂.xD_rD_aR] using this

theorem rationalPolynomial_map {K : PadicCoeffField p} (y : A →ₐ[ℤ_[p]] C) {z : BdRPlusWithCoefficients p A} (h : IsRationalSeriesInT K z) : IsRationalSeriesInT K (xD y z) := fun N => by
  obtain ⟨w, hw, q, hq⟩ := h N
  refine ⟨fun j => xD y (w j), fun j => rationalElement_map y (hw j), xD y q, ?_⟩
  have := congrArg (xD y) hq
  simpa [map_sum, xD_jD_eq_jD, xD_xiD] using this

theorem map_xD_cocycle_conditions {H H' : Subgroup (Γ p)} {V : Γ p → Matrix ι ι A} (hV : Rp H V) (hH : H' ≤ H)
    {K : PadicCoeffField p} {M : GL ι (BdRPlusWithCoefficients p A)} {U : Γ p → Matrix ι ι (BdRPlusWithCoefficients p A)} {c : ℕ}
    (hE : ∀ g ∈ H', (V g).map ((coeffAinfToBdRPlus p A).comp (aR p A)) * M.val.map (gD A g) = M.val * U g)
    (hR : ∀ g ∈ H', ∀ i j, IsRationalSeriesInT K (U g i j)) (h1 : ∀ g ∈ H', chi g = 1 → U g = 1)
    (hS : ∀ g ∈ H', ∀ i j, IsSmallInDeRham p A 1 c ((U g - 1) i j)) (y : A →ₐ[ℤ_[p]] C) :
    (∀ a ∈ H', ∀ b ∈ H', (U (a * b)).map (xD y) = (U a).map (xD y) * ((U b).map (xD y)).map (gD C a)) ∧
    (∀ h ∈ H', ∀ i j, IsRationalSeriesInT K ((U h).map (xD y) i j)) ∧ (∀ h ∈ H', chi h = 1 → (U h).map (xD y) = 1) ∧
    (∀ h ∈ H', ∀ i j, IsSmallInDeRham p C 1 c (((U h).map (xD y) - 1) i j)) := by
  refine ⟨fun a ha b hb => ?_, fun h hh i j => rationalPolynomial_map y (hR h hh i j), fun h hh e => ?_,
    fun h hh i j => ?_⟩
  · have e := cocyc (gD A a) (gD A b) (gD A (a * b)) (fun z => gD_mul_apply a b z) _ _ _ _ _ _ M
      (by rw [hV.mul a (hH ha) b (hH hb), Matrix.map_mul]) (by ext i j; simp [PeriodRingInclusion₂.gD_rD_aR])
      (hE a ha) (hE b hb) (hE (a * b) (H'.mul_mem ha hb))
    rw [e, Matrix.map_mul]
    congr 1
    ext i j; simp [xD_gD_comm]
  · rw [h1 h hh e, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_one (xD y) (map_zero _) (map_one _), ← Matrix.map_sub _ (map_sub _)]
    exact IsSmallInDeRham.map y (hS h hh i j)


theorem eq_push {H' : Subgroup (Γ p)} {V : Γ p → Matrix ι ι A} {M : GL ι (BdRPlusWithCoefficients p A)}
    {U : Γ p → Matrix ι ι (BdRPlusWithCoefficients p A)}
    (hE : ∀ g ∈ H', (V g).map ((coeffAinfToBdRPlus p A).comp (aR p A)) * M.val.map (gD A g) = M.val * U g)
    (y : A →ₐ[ℤ_[p]] C) (h : Γ p) (hh : h ∈ H') :
    (V h).map (fun a => coeffAinfToBdRPlus p C (aR p C (y a))) * (Matrix.GeneralLinearGroup.map (xD y) M).val.map (gD C h) =
      (Matrix.GeneralLinearGroup.map (xD y) M).val * (U h).map (xD y) := by
  have e1 : (V h).map (fun a => coeffAinfToBdRPlus p C (aR p C (y a))) = ((V h).map ((coeffAinfToBdRPlus p A).comp (aR p A))).map (xD y) := by
    ext i j; simp [PeriodRingInclusion₂.xD_rD_aR]
  have e2 : (Matrix.GeneralLinearGroup.map (xD y) M).val.map (gD C h) = (M.val.map (gD A h)).map (xD y) := by
    show (M.val.map (xD y)).map (gD C h) = _
    ext i j; simp [xD_gD_comm]
  rw [e1, e2, ← Matrix.map_mul, hE h hh, Matrix.map_mul]; rfl

omit [DecidableEq ι] in
theorem per_eq (hC : Coef p C) (V : Γ p → Matrix ι ι C) (g : ℕ) (h : Γ p) (z : ι → BmaxPlusWithCoefficients p C)
    (hz : (V h).map (BreuilKisin.aB (p := p) C) *ᵥ (fun i => BreuilKisin.gB (p := p) C h (z i)) = (W.zB p C (chi h) ^ g) • z) :
    (V h).map (fun a => coeffAinfToBdRPlus p C (aR p C a)) *ᵥ (fun i => gD C h (iota p C (z i))) =
      chD C h ^ g • fun i => iota p C (z i) := by
  have hD := (PadicHodge.drs (p := p)) C hC
  funext i
  have := congrArg (fun u => ιH hD (u i)) hz
  simp only [RingHom.map_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, map_pow] at this
  have e1 : ((V h).map (BreuilKisin.aB (p := p) C)).map (ιH hD) = (V h).map (fun a => coeffAinfToBdRPlus p C (aR p C a)) := by
    ext i j; simp [deRhamEmbedding_toBmax]
  have e2 : (ιH hD ∘ fun i => BreuilKisin.gB (p := p) C h (z i)) = fun i => gD C h (ιH hD (z i)) := by
    funext i; simp only [Function.comp, ιH_eq]; exact hD.iota_σ h (z i)
  have e3 : ιH hD (W.zB p C (chi h)) = chD C h := by rw [ιH_eq]; exact PeriodRingInclusion₂.iota_zB hC _
  rw [e1, e2, e3] at this
  rw [Pi.smul_apply, smul_eq_mul, ← ιH_eq hD]; exact this

end
end
end PeriodPushforward
end PhiModuleTheory.Y
end
