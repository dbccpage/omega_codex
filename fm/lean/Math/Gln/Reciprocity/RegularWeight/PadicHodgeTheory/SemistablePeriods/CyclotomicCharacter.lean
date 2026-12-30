import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
section

open PadicHodge

namespace SemistableCompatibility
namespace CyclotomicCharacterNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev ch (g : Γ p) : ℂ_[p] := G.eC g

theorem cyclotomicCp_eq_algebraMap (g : Γ p) : ch g = ((algebraMap ℤ_[p] (Qp p) (chi g) : Qp p) : ℂ_[p]) := rfl
theorem norm_padicInt_algebraMap_cp (a : ℤ_[p]) : ‖((algebraMap ℤ_[p] (Qp p) a : Qp p) : ℂ_[p])‖ = ‖a‖ := by
  rw [PadicComplex.norm_extends, norm_algebraMap_padicInt₆]
theorem galoisAction_cyclotomicCp (g h : Γ p) : σC g (ch h) = ch h := by
  rw [cyclotomicCp_eq_algebraMap, σC_coe, galois_apply_algebraMap_padicInt]
theorem galoisAction_cyclotomicCp_pow (g h : Γ p) (j : ℕ) : σC g (ch h ^ j) = ch h ^ j := by
  rw [map_pow, galoisAction_cyclotomicCp]
theorem norm_cyclotomicCp (g : Γ p) : ‖ch g‖ = 1 := by
  rw [cyclotomicCp_eq_algebraMap, norm_padicInt_algebraMap_cp]
  exact (PadicInt.isUnit_iff.1 (cyclotomicCharacter (Qp p) p g.toRingEquiv).isUnit)
theorem ch_pow_sub_one (g : Γ p) (j : ℕ) :
    ch g ^ j - 1 = ((algebraMap ℤ_[p] (Qp p) (chi g ^ j - 1) : Qp p) : ℂ_[p]) := by
  rw [cyclotomicCp_eq_algebraMap, PadicComplex.coe_eq, PadicComplex.coe_eq]; simp

theorem norm_sub_le_max_cp (a b : ℂ_[p]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])
theorem nm_add (a b : ℂ_[p]) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max _ _

theorem norm_prime_cp : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h1 : ((p : PadicAlgCl p) : ℂ_[p]) = (p : ℂ_[p]) := by simp
  have h2 : (((p : ℚ_[p]) : PadicAlgCl p)) = (p : PadicAlgCl p) := by simp
  rw [← h1, PadicComplex.norm_extends, ← h2, PadicAlgCl.norm_extends, Padic.norm_p]
theorem lift {x : ℂ_[p]} {s : ℕ} (h : ‖x‖ ≤ ‖(p : ℂ_[p])‖ ^ s) :
    ∃ r : Ainf p, x = (p : ℂ_[p]) ^ s * (θ p r : ℂ_[p]) := by
  have hp : (p : ℂ_[p]) ^ s ≠ 0 := pow_ne_zero _ p_ne_zero
  have h1 : ‖x / (p : ℂ_[p]) ^ s‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one (by rw [← norm_pow]; exact norm_pos_iff.2 hp)]; exact h
  obtain ⟨r, hr⟩ := θ_surj (p := p) ⟨_, (mem_padicComplexInt_iff_norm_le_one₃ _).2 h1⟩
  exact ⟨r, by rw [hr]; field_simp⟩
theorem norm_sum_le_of_forall_le_cp {ι : Type} (S : Finset ι) (f : ι → ℂ_[p]) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ S, ‖f i‖ ≤ r) :
    ‖∑ i ∈ S, f i‖ ≤ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hr
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (nm_add _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem norm_dvd {z : ℤ_[p]} {L : ℕ} (h : (p : ℤ_[p]) ^ L ∣ z) :
    ‖((algebraMap ℤ_[p] (Qp p) z : Qp p) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ L := by
  obtain ⟨w, rfl⟩ := h
  rw [norm_padicInt_algebraMap_cp, norm_mul, norm_pow, PadicInt.norm_p, norm_prime_cp]
  exact mul_le_of_le_one_right (by positivity) w.norm_le_one
end
end CyclotomicCharacterNorm
end SemistableCompatibility
end
section

open PadicHodge PadicHodge.G

namespace SemistableCompatibility
namespace PXiAdicSmallness
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def MemPowAinfAddFiltration (κ m : ℕ) (y : BdRPlus p) : Prop := ∃ r d, y = (p : BdRPlus p) ^ m * aD p r + xiBdRPlus p ^ κ * d

variable {κ m : ℕ} {x y : BdRPlus p}
theorem smallModXi_add (h : MemPowAinfAddFiltration κ m x) (h' : MemPowAinfAddFiltration κ m y) : MemPowAinfAddFiltration κ m (x + y) := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨s, e, rfl⟩ := h'
  exact ⟨r + s, d + e, by rw [map_add]; ring⟩
theorem smallModXi_neg (h : MemPowAinfAddFiltration κ m x) : MemPowAinfAddFiltration κ m (-x) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨-r, -d, by rw [map_neg]; ring⟩
theorem smallModXi_sub (h : MemPowAinfAddFiltration κ m x) (h' : MemPowAinfAddFiltration κ m y) : MemPowAinfAddFiltration κ m (x - y) := by
  rw [sub_eq_add_neg]; exact smallModXi_add h (smallModXi_neg h')
theorem smallModXi_zero : MemPowAinfAddFiltration (p := p) κ m 0 := ⟨0, 0, by simp⟩
theorem smallModXi_mono {j : ℕ} (h : MemPowAinfAddFiltration κ m x) (hj : j ≤ m) : MemPowAinfAddFiltration κ j x := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact ⟨p ^ e * r, d, by simp only [map_mul, map_pow, map_natCast]; ring⟩
theorem smallModXi_mono_filtration {κ' : ℕ} (h : MemPowAinfAddFiltration κ m x) (hk : κ' ≤ κ) : MemPowAinfAddFiltration κ' m x := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact ⟨r, xiBdRPlus p ^ e * d, by ring⟩
theorem smallModXi_ainf (r : Ainf p) : MemPowAinfAddFiltration (p := p) κ 0 (aD p r) := ⟨r, 0, by simp⟩
theorem smallModXi_mul (h : MemPowAinfAddFiltration κ 0 x) (h' : MemPowAinfAddFiltration κ m y) : MemPowAinfAddFiltration κ m (x * y) := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨s, e, rfl⟩ := h'
  exact ⟨r * s, aD p r * e + d * ((p : BdRPlus p) ^ m * aD p s) + d * xiBdRPlus p ^ κ * e, by
    rw [map_mul]; ring⟩
theorem smallModXi_prime_pow_mul (j : ℕ) (h : MemPowAinfAddFiltration κ m x) : MemPowAinfAddFiltration κ (m + j) ((p : BdRPlus p) ^ j * x) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨r, p ^ j * d, by ring⟩
theorem smallModXi_of_prime_pow_mul {j : ℕ} (h : MemPowAinfAddFiltration κ (m + j) ((p : BdRPlus p) ^ j * x)) : MemPowAinfAddFiltration κ m x := by
  obtain ⟨r, d, e⟩ := h
  obtain ⟨u, hu⟩ := (G.isUnit_p_bdRPlus (p := p)).pow j
  refine ⟨r, ↑u⁻¹ * d, (G.isUnit_p_bdRPlus.pow j).mul_left_cancel ?_⟩
  have : (u : BdRPlus p) * ↑u⁻¹ = 1 := u.mul_inv
  linear_combination e - (xiBdRPlus p ^ κ * d) * this + (xiBdRPlus p ^ κ * d * ↑u⁻¹) * hu
theorem sm_xB_pow_mul (d : BdRPlus p) : MemPowAinfAddFiltration κ m (xiBdRPlus p ^ κ * d) := ⟨0, d, by simp⟩
theorem exists_smallModXi_prime_pow_mul (κ : ℕ) (z : BdRPlus p) : ∃ c, MemPowAinfAddFiltration κ 0 ((p : BdRPlus p) ^ c * z) := by
  obtain ⟨c, r, d, e⟩ := D_bdd z κ
  exact ⟨c, r, d, by rw [e]; ring⟩
theorem xB_dvd_galois_xB (g : Γ p) : xiBdRPlus p ∣ σDp g (xiBdRPlus p) := by
  rw [← thetaBdR_eq_zero_iff_xi_dvd, thetaBdR_galois, thetaBdR_xi, map_zero]
theorem smallModXi_galoisAction (g : Γ p) (h : MemPowAinfAddFiltration κ m x) : MemPowAinfAddFiltration κ m (σDp g x) := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨v, hv⟩ := pow_dvd_pow_of_dvd (xB_dvd_galois_xB (p := p) g) κ
  refine ⟨σA g r, v * σDp g d, ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, galois_ainfToBdRPlus, hv]; ring
theorem smallModXi_of_xi_mul (h : MemPowAinfAddFiltration (κ + 1) m (xiBdRPlus p * y)) : MemPowAinfAddFiltration κ m y := by
  obtain ⟨r, d, e⟩ := h
  have h1 : thD p ((p : BdRPlus p) ^ m * aD p r) = 0 := by
    have := congrArg (thD p) e
    rw [map_mul, thetaBdR_xi, zero_mul, map_add, map_mul (thD p) (xiBdRPlus p ^ (κ + 1)), map_pow, thetaBdR_xi,
      zero_pow (Nat.succ_ne_zero κ), zero_mul, add_zero] at this
    exact this.symm
  rw [map_mul, map_pow, map_natCast] at h1
  have h2 : thD p (aD p r) = 0 := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ p_ne_zero)
  obtain ⟨r1, rfl⟩ := xi_dvd_of_xi_dvd_ainfToBdRPlus ((thetaBdR_eq_zero_iff_xi_dvd _).1 h2)
  refine ⟨r1, d, mul_left_cancel₀ xB_ne_zero ?_⟩
  rw [e, map_mul]; ring
theorem theta_eq_prime_pow_mul_of_smallModXi (h : MemPowAinfAddFiltration (κ + 1) m x) : ∃ r : Ainf p, thD p x = (p : ℂ_[p]) ^ m * (θ p r : ℂ_[p]) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨r, by rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, thetaBdR_xi, thetaBdR_ainfToBdRPlus,
    zero_pow (Nat.succ_ne_zero κ), zero_mul, add_zero]⟩
theorem peel {s : ℕ} (hy : MemPowAinfAddFiltration (κ + 1) 0 y) (r0 : Ainf p)
    (h0 : thD p y = (p : ℂ_[p]) ^ s * (θ p r0 : ℂ_[p])) :
    ∃ z, MemPowAinfAddFiltration κ 0 z ∧ y = (p : BdRPlus p) ^ s * aD p r0 + xiBdRPlus p * z := by
  obtain ⟨r, d, rfl⟩ := hy
  have h1 : θ p (r - p ^ s * r0) = 0 := by
    apply Subtype.ext
    have := h0
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, thetaBdR_xi, thetaBdR_ainfToBdRPlus,
      zero_pow (Nat.succ_ne_zero κ), zero_mul, add_zero, pow_zero, one_mul] at this
    rw [map_sub, map_mul, map_pow, map_natCast]
    simp only [ZeroMemClass.coe_zero, AddSubgroupClass.coe_sub, MulMemClass.coe_mul,
      SubmonoidClass.coe_pow]
    rw [this]; simp
  obtain ⟨r1, hr1⟩ := (xi_dvd _).2 h1
  refine ⟨aD p r1 + xiBdRPlus p ^ κ * d, smallModXi_add (smallModXi_ainf r1) (sm_xB_pow_mul d), ?_⟩
  have : r = p ^ s * r0 + xi p * r1 := by rw [← hr1]; ring
  rw [this]; simp only [map_add, map_mul, map_pow, map_natCast, pow_zero, one_mul]; ring
end
end PXiAdicSmallness
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.G SemistableCompatibility.PXiAdicSmallness SemistableCompatibility.CyclotomicCharacterNorm

namespace SemistableCompatibility
namespace CyclotomicTwistedAction₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def tw (j : ℕ) (g : Γ p) (y : BdRPlus p) : BdRPlus p := fD p (epsL g : Qp p) ^ j * σDp g y
def TA (U : Subgroup (Γ p)) (κ j n : ℕ) (y : BdRPlus p) : Prop := ∀ g ∈ U, MemPowAinfAddFiltration κ n (tw j g y - y)

theorem deRham_cyclotomic_eq_ainf (g : Γ p) : fD p (epsL g : Qp p) = aD p (algebraMap ℤ_[p] (Ainf p) (chi g)) := by
  rw [cyclotomicCharacter_val_eq_algebraMap, algClosureToBdRPlus_padicInt]
theorem theta_deRham_cyclotomic (g : Γ p) : thD p (fD p (epsL g : Qp p)) = ch g := by rw [thetaBdR_algClosureToBdRPlus]; rfl
theorem th_tw (j : ℕ) (g : Γ p) (y : BdRPlus p) : thD p (tw j g y) = ch g ^ j * σC g (thD p y) := by
  rw [tw, map_mul, map_pow, theta_deRham_cyclotomic, thetaBdR_galois]
theorem smallModXi_twist {κ m j : ℕ} (g : Γ p) {y : BdRPlus p} (h : MemPowAinfAddFiltration κ m y) : MemPowAinfAddFiltration κ m (tw j g y) := by
  rw [tw, deRham_cyclotomic_eq_ainf, ← map_pow]; exact smallModXi_mul (smallModXi_ainf _) (smallModXi_galoisAction g h)
theorem tw_add (j : ℕ) (g : Γ p) (x y : BdRPlus p) : tw j g (x + y) = tw j g x + tw j g y := by
  simp only [tw, map_add]; ring
theorem tw_sub (j : ℕ) (g : Γ p) (x y : BdRPlus p) : tw j g (x - y) = tw j g x - tw j g y := by
  simp only [tw, map_sub]; ring
theorem tw_pmul (j : ℕ) (g : Γ p) (c : ℕ) (x : BdRPlus p) :
    tw j g ((p : BdRPlus p) ^ c * x) = (p : BdRPlus p) ^ c * tw j g x := by
  simp only [tw, map_mul, map_pow, map_natCast]; ring
theorem twistedAlmostInvariant_sub {U : Subgroup (Γ p)} {κ j n : ℕ} {x y : BdRPlus p} (hx : TA U κ j n x) (hy : TA U κ j n y) :
    TA U κ j n (x - y) := fun g hg => by
  rw [tw_sub, show tw j g x - tw j g y - (x - y) = (tw j g x - x) - (tw j g y - y) by ring]
  exact smallModXi_sub (hx g hg) (hy g hg)
theorem twistedAlmostInvariant_mono {U : Subgroup (Γ p)} {κ j n n' : ℕ} {y : BdRPlus p} (h : TA U κ j n y) (hn : n' ≤ n) :
    TA U κ j n' y := fun g hg => smallModXi_mono (h g hg) hn

theorem ex_t : ∃ (t : BdRPlus p) (u : (BdRPlus p)ˣ), t * u = xiBdRPlus p ∧ ∀ g, σDp g t = fD p (epsL g : Qp p) * t := by
  obtain ⟨t, ht, hσ, -⟩ := (PadicHodge.bdRPlusProperties_of_max_deRham (p := p) PadicHodge.max PadicHodge.drs).t
  obtain ⟨u, hu⟩ := ht
  exact ⟨t, u, hu, fun g => by rw [hσ g, coe_algClosureToBdRPlus]⟩
theorem tw_t {t : BdRPlus p} (ht : ∀ g, σDp g t = fD p (epsL g : Qp p) * t) (j : ℕ) (g : Γ p) (z : BdRPlus p) :
    tw j g (t * z) = t * tw (j + 1) g z := by
  simp only [tw, map_mul, ht]; ring

theorem sm_succ_xB_mul {κ m : ℕ} {v : BdRPlus p} (h : MemPowAinfAddFiltration κ m v) : MemPowAinfAddFiltration (κ + 1) m (xiBdRPlus p * v) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨xi p * r, d, by rw [map_mul]; ring⟩

theorem reps (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (ε : ℝ) (hε : 0 < ε) :
    ∃ T0 : Finset (Qp p), ∀ β : Qp p, (∀ g ∈ U, g β = β) → ‖β‖ ≤ 1 → ∃ β0 ∈ T0, ‖β - β0‖ ≤ ε := by
  classical
  let V : Submodule ℚ_[p] (Qp p) := (IntermediateField.fixedField U).toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[p] V := fin_fixed U hU
  have : ProperSpace V := FiniteDimensional.proper ℚ_[p] V
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 (isCompact_closedBall (0 : V) 1).totallyBounded ε hε
  refine ⟨ht.toFinset.image Subtype.val, fun β hβ h1 => ?_⟩
  have hmem : β ∈ V := (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => hβ g hg
  obtain ⟨y, hy, hd⟩ := Set.mem_iUnion₂.1 (hcov (show (⟨β, hmem⟩ : V) ∈ Metric.closedBall 0 1 by
    rw [Metric.mem_closedBall, dist_zero_right]; exact h1))
  refine ⟨y, Finset.mem_image.2 ⟨y, ht.mem_toFinset.2 hy, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hd
  exact hd.le

theorem tw_zero (g : Γ p) (y : BdRPlus p) : tw 0 g y = σDp g y := by simp [tw]


theorem smallModXi_sum {κ m : ℕ} {α : Type} (S : Finset α) (f : α → BdRPlus p) (h : ∀ i ∈ S, MemPowAinfAddFiltration κ m (f i)) :
    MemPowAinfAddFiltration κ m (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (smallModXi_zero : MemPowAinfAddFiltration (p := p) κ m 0)
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact smallModXi_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

abbrev zD : ℤ_[p] →+* BdRPlus p := (aD p).comp (algebraMap ℤ_[p] (Ainf p))
abbrev zC : ℤ_[p] →+* ℂ_[p] := algebraMap ℤ_[p] ℂ_[p]
theorem padicIntToCp_eq_algebraMap₂ (z : ℤ_[p]) : zC z = ((algebraMap ℤ_[p] (Qp p) z : Qp p) : ℂ_[p]) := by
  rw [PadicComplex.coe_eq]; rfl
theorem theta_padicIntToDeRham (z : ℤ_[p]) : thD p (zD z) = zC z := by
  rw [RingHom.comp_apply, thetaBdR_ainfToBdRPlus, θ_alg]
theorem galoisAction_padicIntToCp (g : Γ p) (z : ℤ_[p]) : σC g (zC z) = zC z := by rw [padicIntToCp_eq_algebraMap₂, σC_coe, galois_apply_algebraMap_padicInt]
theorem ch_eq_zC_chi (g : Γ p) : ch g = zC (chi g) := (padicIntToCp_eq_algebraMap₂ _).symm
theorem norm_padicIntToCp_le_one (z : ℤ_[p]) : ‖zC z‖ ≤ 1 := by rw [padicIntToCp_eq_algebraMap₂, norm_padicInt_algebraMap_cp]; exact z.norm_le_one

section vec
variable {ι : Type} [Fintype ι]
def act (ρ : Γ p → Matrix ι ι ℤ_[p]) (j : ℕ) (g : Γ p) (y : ι → BdRPlus p) : ι → BdRPlus p :=
  (ρ g).map zD *ᵥ fun i => tw j g (y i)
def SmV (κ m : ℕ) (y : ι → BdRPlus p) : Prop := ∀ i, MemPowAinfAddFiltration κ m (y i)
def TAv (H : Subgroup (Γ p)) (ρ : Γ p → Matrix ι ι ℤ_[p]) (κ j n : ℕ) (y : ι → BdRPlus p) : Prop :=
  ∀ g ∈ H, SmV κ n (act ρ j g y - y)

variable {ρ : Γ p → Matrix ι ι ℤ_[p]}
theorem act_apply (j : ℕ) (g : Γ p) (y : ι → BdRPlus p) (i : ι) :
    act ρ j g y i = ∑ k, zD (ρ g i k) * tw j g (y k) := by
  simp [act, Matrix.mulVec, dotProduct]
theorem smallVector_act {κ m j : ℕ} (g : Γ p) {y : ι → BdRPlus p} (h : SmV κ m y) : SmV κ m (act ρ j g y) :=
  fun i => by rw [act_apply]; exact smallModXi_sum _ _ fun k _ => smallModXi_mul (smallModXi_ainf _) (smallModXi_twist g (h k))
theorem act_sub (j : ℕ) (g : Γ p) (y y' : ι → BdRPlus p) :
    act ρ j g (y - y') = act ρ j g y - act ρ j g y' := by
  funext i; simp only [act_apply, Pi.sub_apply, tw_sub, mul_sub, Finset.sum_sub_distrib]
theorem act_add (j : ℕ) (g : Γ p) (y y' : ι → BdRPlus p) :
    act ρ j g (y + y') = act ρ j g y + act ρ j g y' := by
  funext i; simp only [act_apply, Pi.add_apply, tw_add, mul_add, Finset.sum_add_distrib]
theorem act_mul {t : BdRPlus p} (ht : ∀ g, σDp g t = fD p (epsL g : Qp p) * t) (j : ℕ) (g : Γ p)
    (w : ι → BdRPlus p) : act ρ j g (fun i => t * w i) = fun i => t * act ρ (j + 1) g w i := by
  funext i; simp only [act_apply, tw_t ht, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
theorem act_pmul (j : ℕ) (g : Γ p) (c : ℕ) (w : ι → BdRPlus p) :
    act ρ j g (fun i => (p : BdRPlus p) ^ c * w i) = fun i => (p : BdRPlus p) ^ c * act ρ j g w i := by
  funext i; simp only [act_apply, tw_pmul, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
theorem th_act (j : ℕ) (g : Γ p) (y : ι → BdRPlus p) (i : ι) :
    thD p (act ρ j g y i) = ∑ k, zC (ρ g i k) * (ch g ^ j * σC g (thD p (y k))) := by
  simp only [act_apply, map_sum, map_mul, theta_padicIntToDeRham, th_tw]
end vec
end
end CyclotomicTwistedAction₂
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.G SemistableCompatibility.CyclotomicCharacterNorm SemistableCompatibility.PXiAdicSmallness SemistableCompatibility.CyclotomicTwistedAction₂

namespace SemistableCompatibility
namespace TwistedAlmostInvariantFiniteness
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

theorem cyclotomicCp_one : ch (1 : Γ p) = 1 := by rw [ch_eq_zC_chi, chi_one, map_one]

theorem th_near {H U : Subgroup (Γ p)} {ρ : Γ p → Matrix ι ι ℤ_[p]} {κ j L : ℕ} {y : ι → BdRPlus p}
    (h1 : (1 : Γ p) ∈ H) (hUH : U ≤ H)
    (hU : ∀ g ∈ U, (p : ℤ_[p]) ^ L ∣ chi g - 1 ∧ ∀ i k, (p : ℤ_[p]) ^ L ∣ ρ g i k - ρ 1 i k)
    (hy : SmV (κ + 1) 0 y) (hta : TAv H ρ (κ + 1) j L y) (g : Γ p) (hg : g ∈ U) (i : ι) :
    ‖σC g (thD p (y i)) - thD p (y i)‖ ≤ ‖(p : ℂ_[p])‖ ^ L := by
  set q := ‖(p : ℂ_[p])‖ ^ L with hqdef
  have hq : 0 ≤ q := by positivity
  set Y := fun k => thD p (y k) with hYdef
  have hY : ∀ k, ‖Y k‖ ≤ 1 := fun k => by
    obtain ⟨r, hr⟩ := theta_eq_prime_pow_mul_of_smallModXi (hy k); simp only [Y]; rw [hr, pow_zero, one_mul]; exact (mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p r).2
  have hA : ∀ g' ∈ H, ‖∑ k, zC (ρ g' i k) * (ch g' ^ j * σC g' (Y k)) - Y i‖ ≤ q := fun g' hg' => by
    obtain ⟨r, hr⟩ := theta_eq_prime_pow_mul_of_smallModXi (hta g' hg' i)
    rw [Pi.sub_apply, map_sub, th_act] at hr
    rw [hr, norm_mul, norm_pow]; exact mul_le_of_le_one_right hq ((mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p r).2)
  have hA1 := hA 1 h1
  simp only [cyclotomicCp_one, one_pow, one_mul, σC_one] at hA1
  have hAg := hA g (hUH hg)
  obtain ⟨hc, hρ⟩ := hU g hg
  have e : σC g (Y i) - Y i = -σC g (∑ k, zC (ρ 1 i k) * Y k - Y i) +
      ∑ k, (zC (ρ 1 i k - ρ g i k) + zC (ρ g i k) * zC (1 - chi g ^ j)) * σC g (Y k) +
      (∑ k, zC (ρ g i k) * (ch g ^ j * σC g (Y k)) - Y i) := by
    simp only [map_sub, map_sum, map_mul, galoisAction_padicIntToCp, map_one, map_pow, ← ch_eq_zC_chi, add_mul, sub_mul, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, one_mul]
    ring
  rw [e]
  refine (nm_add _ _).trans (max_le ((nm_add _ _).trans (max_le ?_ ?_)) hAg)
  · rw [norm_neg, norm_σC]; exact hA1
  · refine norm_sum_le_of_forall_le_cp _ _ hq fun k _ => ?_
    have h1' : ‖zC (ρ 1 i k - ρ g i k)‖ ≤ q := by rw [padicIntToCp_eq_algebraMap₂]; exact norm_dvd ((dvd_sub_comm).1 (hρ i k))
    have h2 : ‖zC (1 - chi g ^ j)‖ ≤ q := by
      rw [padicIntToCp_eq_algebraMap₂]; refine norm_dvd ?_
      have h3 : chi g - 1 ∣ chi g ^ j - 1 := by simpa using sub_dvd_pow_sub_pow (chi g) 1 j
      exact (dvd_sub_comm).1 (hc.trans h3)
    calc ‖(zC (ρ 1 i k - ρ g i k) + zC (ρ g i k) * zC (1 - chi g ^ j)) * σC g (Y k)‖ ≤ q * 1 := by
          rw [norm_mul]
          refine mul_le_mul ((nm_add _ _).trans (max_le h1' ?_)) (by rw [norm_σC]; exact hY k)
            (norm_nonneg _) hq
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_padicIntToCp_le_one _)).trans h2
      _ = q := mul_one q

theorem twistedAlmostInvariantVec_sub {H : Subgroup (Γ p)} {ρ : Γ p → Matrix ι ι ℤ_[p]} {κ j n : ℕ} {x y : ι → BdRPlus p}
    (hx : TAv H ρ κ j n x) (hy : TAv H ρ κ j n y) : TAv H ρ κ j n (x - y) := fun g hg i => by
  rw [act_sub, show (act ρ j g x - act ρ j g y - (x - y)) i = (act ρ j g x - x) i - (act ρ j g y - y) i by
    simp only [Pi.sub_apply]; ring]
  exact smallModXi_sub (hx g hg i) (hy g hg i)
theorem twistedAlmostInvariantVec_mono {H : Subgroup (Γ p)} {ρ : Γ p → Matrix ι ι ℤ_[p]} {κ j n n' : ℕ} {y : ι → BdRPlus p}
    (h : TAv H ρ κ j n y) (hn : n' ≤ n) : TAv H ρ κ j n' y := fun g hg i => smallModXi_mono (h g hg i) hn

theorem twistedAlmostInvariantVec_succ_twist {H : Subgroup (Γ p)} {ρ : Γ p → Matrix ι ι ℤ_[p]} {κ j s c1 : ℕ} {t : BdRPlus p}
    {u : (BdRPlus p)ˣ} (htu : t * u = xiBdRPlus p) (hσt : ∀ g, σDp g t = fD p (epsL g : Qp p) * t)
    (hc1 : MemPowAinfAddFiltration κ 0 ((p : BdRPlus p) ^ c1 * (u : BdRPlus p))) {δ : ι → BdRPlus p} (hδ : SmV (κ + 1) 0 δ)
    (hta : TAv H ρ (κ + 1) j s δ) (hth : ∀ i, ‖thD p (δ i)‖ ≤ ‖(p : ℂ_[p])‖ ^ s) :
    ∃ (r0 : ι → Ainf p) (z : ι → BdRPlus p), (∀ i, δ i = (p : BdRPlus p) ^ s * aD p (r0 i) + xiBdRPlus p * z i) ∧
      SmV κ 0 (fun i => (p : BdRPlus p) ^ c1 * (u : BdRPlus p) * z i) ∧
      TAv H ρ κ (j + 1) s (fun i => (p : BdRPlus p) ^ c1 * (u : BdRPlus p) * z i) := by
  choose r0 hr0 using fun i => lift (hth i)
  choose z hz hdz using fun i => peel (hδ i) (r0 i) (hr0 i)
  refine ⟨r0, z, hdz, fun i => smallModXi_mul hc1 (hz i), fun g hg i => ?_⟩
  set w : ι → BdRPlus p := fun i => (u : BdRPlus p) * z i with hw
  have huu : (u : BdRPlus p) * ↑u⁻¹ = 1 := u.mul_inv
  set P : ι → BdRPlus p := fun i => (p : BdRPlus p) ^ s * aD p (r0 i) with hP
  have hδPw : δ = P + fun i => t * w i := by
    funext i; rw [hdz i, hP, hw, ← htu]; simp only [Pi.add_apply]; ring
  have hPs : SmV (κ + 1) s (act ρ j g P - P) := by
    rw [hP, act_pmul]
    intro i
    have h0 : SmV (κ + 1) 0 (fun i => aD p (r0 i)) := fun i => smallModXi_ainf _
    have := smallModXi_prime_pow_mul s (smallModXi_sub (smallVector_act (ρ := ρ) (j := j) g h0 i) (h0 i))
    simpa [mul_sub] using this
  have hv : MemPowAinfAddFiltration (κ + 1) s (t * (act ρ (j + 1) g w i - w i)) := by
    have e1 : t * (act ρ (j + 1) g w i - w i) = (act ρ j g δ - δ) i - (act ρ j g P - P) i := by
      rw [hδPw, act_add, act_mul hσt]; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [e1]; exact smallModXi_sub (hta g hg i) (hPs i)
  have e2 : t * (act ρ (j + 1) g w i - w i) = xiBdRPlus p * (↑u⁻¹ * (act ρ (j + 1) g w i - w i)) := by
    rw [← htu]; linear_combination (-(t * (act ρ (j + 1) g w i - w i))) * huu
  rw [e2] at hv
  have h3 := smallModXi_mul hc1 (smallModXi_of_xi_mul hv)
  have e3 : (fun i => (p : BdRPlus p) ^ c1 * (u : BdRPlus p) * z i) = fun i => (p : BdRPlus p) ^ c1 * w i := by
    funext i; rw [hw]; ring
  rw [e3, act_pmul]
  simp only [Pi.sub_apply]
  convert h3 using 1
  linear_combination (-((p : BdRPlus p) ^ c1 * (act ρ (j + 1) g w i - w i))) * huu

theorem fv (H : Subgroup (Γ p)) (h1 : (1 : Γ p) ∈ H) (ρ : Γ p → Matrix ι ι ℤ_[p])
    (hc : ∀ L, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
      ∀ g ∈ U, (p : ℤ_[p]) ^ L ∣ chi g - 1 ∧ ∀ i k, (p : ℤ_[p]) ^ L ∣ ρ g i k - ρ 1 i k) :
    ∀ κ j m, ∃ (C : ℕ) (T : Finset (ι → BdRPlus p)), ∀ y, SmV κ 0 y → TAv H ρ κ j (m + C) y →
      ∃ t ∈ T, SmV κ m (y - t) := by
  classical
  obtain ⟨t, u, htu, hσt⟩ := CyclotomicTwistedAction₂.ex_t (p := p)
  have huu : (u : BdRPlus p) * ↑u⁻¹ = 1 := u.mul_inv
  intro κ
  induction κ with
  | zero => intro j m; exact ⟨0, {0}, fun y _ _ => ⟨0, by simp, fun i => ⟨0, (y - 0) i, by simp⟩⟩⟩
  | succ κ ih =>
    intro j m
    obtain ⟨c1, hc1⟩ := exists_smallModXi_prime_pow_mul (p := p) κ (u : BdRPlus p)
    obtain ⟨c2, hc2⟩ := exists_smallModXi_prime_pow_mul (p := p) κ (↑u⁻¹ : BdRPlus p)
    obtain ⟨C1, T1, hT1⟩ := ih (j + 1) (m + c1 + c2)
    set s := m + c1 + c2 + C1 with hs
    set L := s + p with hLdef
    obtain ⟨U, hUo, hUH, hU⟩ := hc L
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hq : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := norm_prime_cp
    have hq0 : (0 : ℝ) < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 p_ne_zero
    have hq1' : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have hq1 : ‖(p : ℂ_[p])‖ ^ s ≤ 1 := pow_le_one₀ hq0.le (by rw [hq]; exact hq1')
    obtain ⟨T0, hT0⟩ := reps U hUo (‖(p : ℂ_[p])‖ ^ s) (pow_pos hq0 _)
    let cls : (ι → Qp p) → (ι → BdRPlus p) → Prop := fun β y => SmV (κ + 1) 0 y ∧ TAv H ρ (κ + 1) j L y ∧
      ∀ i, ‖thD p (y i) - (β i : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ s
    let ref : (ι → Qp p) → (ι → BdRPlus p) := fun β => if h : ∃ y, cls β y then h.choose else 0
    let sec : (ι → Qp p) → (ι → BdRPlus p) → (ι → BdRPlus p) → Prop := fun β t1 y => cls β y ∧
      ∃ (r0 : ι → Ainf p) (z : ι → BdRPlus p),
        (∀ i, (y - ref β) i = (p : BdRPlus p) ^ s * aD p (r0 i) + xiBdRPlus p * z i) ∧
        SmV κ (m + c1 + c2) ((fun i => (p : BdRPlus p) ^ c1 * (u : BdRPlus p) * z i) - t1)
    let rep : (ι → Qp p) × (ι → BdRPlus p) → (ι → BdRPlus p) := fun c =>
      if h : ∃ y, sec c.1 c.2 y then h.choose else 0
    refine ⟨c1 + c2 + C1 + p, ((Fintype.piFinset fun _ : ι => T0) ×ˢ T1).image rep, fun y hy hta => ?_⟩
    have hL : m + (c1 + c2 + C1 + p) = L := by simp only [hLdef, hs]; ring
    rw [hL] at hta
    have hβ : ∀ i, ∃ β ∈ T0, ‖thD p (y i) - (β : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ s := fun i => by
      have hn := th_near h1 hUH hU hy hta
      obtain ⟨b, hb1, hb2⟩ := axC U (thD p (y i)) _ (pow_pos hq0 L) fun g hg => hn g hg i
      have hpq : (p : ℝ) ^ p * ‖(p : ℂ_[p])‖ ^ L = ‖(p : ℂ_[p])‖ ^ s := by
        rw [hLdef, pow_add, hq, inv_pow, inv_pow]; field_simp
      rw [hpq] at hb2
      have hy1 : ‖thD p (y i)‖ ≤ 1 := by
        obtain ⟨r, hr⟩ := theta_eq_prime_pow_mul_of_smallModXi (hy i)
        rw [hr, pow_zero, one_mul]; exact (mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p r).2
      have hb3 : ‖b‖ ≤ 1 := by
        rw [← PadicComplex.norm_extends]
        have := norm_sub_le_max_cp (thD p (y i)) (thD p (y i) - b)
        rw [sub_sub_cancel] at this
        exact this.trans (max_le hy1 (hb2.trans hq1))
      obtain ⟨β0, hβ0, hβ⟩ := hT0 b hb1 hb3
      refine ⟨β0, hβ0, ?_⟩
      have e : thD p (y i) - (β0 : ℂ_[p]) = (thD p (y i) - b) + ((b - β0 : Qp p) : ℂ_[p]) := by
        rw [PadicComplex.coe_eq, PadicComplex.coe_eq, PadicComplex.coe_eq, map_sub]; ring
      rw [e]
      exact (nm_add _ _).trans (max_le hb2 (by rw [PadicComplex.norm_extends]; exact hβ))
    choose β hβT hβy using hβ
    have hcls : cls β y := ⟨hy, hta, hβy⟩
    have hex : ∃ y', cls β y' := ⟨y, hcls⟩
    have href : cls β (ref β) := by simp only [ref, dif_pos hex]; exact hex.choose_spec
    have hth : ∀ i, ‖thD p ((y - ref β) i)‖ ≤ ‖(p : ℂ_[p])‖ ^ s := fun i => by
      rw [Pi.sub_apply, map_sub, show thD p (y i) - thD p (ref β i) =
        (thD p (y i) - β i) - (thD p (ref β i) - β i) by ring]
      exact (norm_sub_le_max_cp _ _).trans (max_le (hcls.2.2 i) (href.2.2 i))
    obtain ⟨r0, z, hdz, hz0, hzta⟩ := twistedAlmostInvariantVec_succ_twist htu hσt hc1 (fun i => smallModXi_sub (hy i) (href.1 i))
      (twistedAlmostInvariantVec_mono (twistedAlmostInvariantVec_sub hta href.2.1) (by omega)) hth
    obtain ⟨t1, ht1, hzt⟩ := hT1 _ hz0 hzta
    have hsec : sec β t1 y := ⟨hcls, r0, z, hdz, hzt⟩
    have hex2 : ∃ y', sec β t1 y' := ⟨y, hsec⟩
    have hy' : sec β t1 (rep (β, t1)) := by simp only [rep, dif_pos hex2]; exact hex2.choose_spec
    refine ⟨rep (β, t1), Finset.mem_image.2 ⟨(β, t1), Finset.mem_product.2
      ⟨Fintype.mem_piFinset.2 hβT, ht1⟩, rfl⟩, ?_⟩
    obtain ⟨-, r0', z', hdz', hzt'⟩ := hy'
    intro i
    have e : (y - rep (β, t1)) i = (p : BdRPlus p) ^ s * aD p (r0 i - r0' i) + xiBdRPlus p * (z i - z' i) := by
      have h1 := hdz i; have h2 := hdz' i
      simp only [Pi.sub_apply] at h1 h2 ⊢
      rw [map_sub]; linear_combination h1 - h2
    rw [e]
    refine smallModXi_add (smallModXi_mono (by simpa using smallModXi_prime_pow_mul s (smallModXi_ainf (κ := κ + 1) (r0 i - r0' i))) (by omega))
      (sm_succ_xB_mul ?_)
    have h4 : MemPowAinfAddFiltration κ (m + c1 + c2) ((p : BdRPlus p) ^ c1 * (u : BdRPlus p) * (z i - z' i)) := by
      have := smallModXi_sub (hzt i) (hzt' i)
      simp only [Pi.sub_apply] at this
      convert this using 1; ring
    have h5 := smallModXi_mul hc2 h4
    have e5 : (p : BdRPlus p) ^ c2 * ↑u⁻¹ * ((p : BdRPlus p) ^ c1 * (u : BdRPlus p) * (z i - z' i)) =
        (p : BdRPlus p) ^ (c1 + c2) * (z i - z' i) := by
      linear_combination ((p : BdRPlus p) ^ (c1 + c2) * (z i - z' i)) * huu
    rw [e5, show m + c1 + c2 = m + (c1 + c2) by ring] at h5
    exact smallModXi_of_prime_pow_mul h5
end
end TwistedAlmostInvariantFiniteness
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.G SemistableCompatibility.PXiAdicSmallness SemistableCompatibility.CyclotomicTwistedAction₂ SemistableCompatibility.TwistedAlmostInvariantFiniteness

namespace SemistableCompatibility
namespace AlmostInvariantApproximation₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d : ℕ}
  (e : Module.Basis (Fin d) ℤ_[p] A)

def cd (b : Fin d → BdRPlus p) : BdRPlusWithCoefficients p A := ∑ i, coeffAinfToBdRPlus p A (aR p A (e i)) * jD p A (b i)

theorem ofCoords_add (b b' : Fin d → BdRPlus p) : cd e (b + b') = cd e b + cd e b' := by
  simp [cd, mul_add, Finset.sum_add_distrib]
theorem ofCoords_sub (b b' : Fin d → BdRPlus p) : cd e (b - b') = cd e b - cd e b' := by
  simp [cd, mul_sub, Finset.sum_sub_distrib]
theorem ofCoords_smul (x : BdRPlus p) (b : Fin d → BdRPlus p) : cd e (fun i => x * b i) = jD p A x * cd e b := by
  simp [cd, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
theorem cd_aD_eq_rD_sum (r : Fin d → Ainf p) : cd e (fun i => aD p (r i)) = coeffAinfToBdRPlus p A (∑ i, aR p A (e i) * iR p A (r i)) := by
  simp [cd, jD_aD_eq_rD_iR]
theorem gD_cd_eq_cd_galois (g : Γ p) (b : Fin d → BdRPlus p) : gD A g (cd e b) = cd e (fun i => σDp g (b i)) := by
  simp only [cd, map_sum, map_mul, gD_rD_eq_rD_galois, Mor.morphism_map_coeff, jσ]; rfl

theorem ofCoords_sum {τ : Type} (S : Finset τ) (b : τ → Fin d → BdRPlus p) :
    cd e (∑ t ∈ S, b t) = ∑ t ∈ S, cd e (b t) := by
  simp only [cd, Finset.sum_apply, map_sum, Finset.mul_sum]; exact Finset.sum_comm
def mm (a : A) (k i : Fin d) : ℤ_[p] := e.repr (a * e i) k
theorem mulMatrix_sub (a a' : A) (k i : Fin d) : mm e (a - a') k i = mm e a k i - mm e a' k i := by
  simp [mm, sub_mul]
theorem p_pow_dvd_mm {L : ℕ} {a : A} (h : (p : A) ^ L ∣ a) (k i : Fin d) : (p : ℤ_[p]) ^ L ∣ mm e a k i := by
  obtain ⟨a', rfl⟩ := h
  refine ⟨mm e a' k i, ?_⟩
  simp only [mm, mul_assoc]
  rw [show ((p : A) ^ L * (a' * e i)) = ((p : ℤ_[p]) ^ L) • (a' * e i) by
    rw [Algebra.smul_def, map_pow, map_natCast], map_smul]; rfl
theorem rD_aR_mul_cd (hA : Coef p A) (a : A) (b : Fin d → BdRPlus p) :
    coeffAinfToBdRPlus p A (aR p A a) * cd e b = cd e (fun k => ∑ i, zD (mm e a k i) * b i) := by
  have halg := (PadicHodge.coord A hA).alg
  have h1 : ∀ i, aR p A (a * e i) = ∑ k, iR p A (algebraMap ℤ_[p] (Ainf p) (mm e a k i)) * aR p A (e k) :=
    fun i => by
      conv_lhs => rw [← e.sum_repr (a * e i)]
      simp only [map_sum, Algebra.smul_def, map_mul, halg]; rfl
  have h2 : ∀ i, coeffAinfToBdRPlus p A (aR p A a) * coeffAinfToBdRPlus p A (aR p A (e i)) =
      ∑ k, jD p A (zD (mm e a k i)) * coeffAinfToBdRPlus p A (aR p A (e k)) := fun i => by
    rw [← map_mul, ← map_mul, h1 i, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, RingHom.comp_apply, jD_aD_eq_rD_iR]
  simp only [cd, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, h2 i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {σ : Type} [Fintype σ]
def rt (ρ : Γ p → Matrix σ σ A) (g : Γ p) : Matrix (σ × Fin d) (σ × Fin d) ℤ_[p] :=
  fun x y => mm e (ρ g x.1 y.1) x.2 y.2

variable {e} (hF : BreuilKisin.T.FiniteFlatCoefficientCoordinates p A e)
include hF
theorem smallDeRham_ofCoords_iff {κ m : ℕ} (b : Fin d → BdRPlus p) : IsSmallInDeRham p A κ m (cd e b) ↔ ∀ i, MemPowAinfAddFiltration κ m (b i) := by
  constructor
  · rintro ⟨r, y, hry⟩
    obtain ⟨rr, hrr⟩ := hF.R.2 r
    obtain ⟨yy, hyy⟩ := hF.D.2 y
    have : b = fun i => (p : BdRPlus p) ^ m * aD p (rr i) + xiBdRPlus p ^ κ * yy i := hF.D.1 (by
      change cd e b = cd e _
      rw [hry, ← hrr, ← hyy, show (fun i => (p : BdRPlus p) ^ m * aD p (rr i) + xiBdRPlus p ^ κ * yy i) =
        (fun i => (p : BdRPlus p) ^ m * aD p (rr i)) + fun i => xiBdRPlus p ^ κ * yy i from rfl, ofCoords_add, ofCoords_smul,
        ofCoords_smul, cd_aD_eq_rD_sum, map_pow, map_natCast, map_pow, jD_xB_eq_xiD]
      rfl)
    exact fun i => ⟨rr i, yy i, congrFun this i⟩
  · intro h
    choose rr yy hb using h
    have : b = (fun i => (p : BdRPlus p) ^ m * aD p (rr i)) + fun i => xiBdRPlus p ^ κ * yy i := funext hb
    rw [this, ofCoords_add, ofCoords_smul, ofCoords_smul, cd_aD_eq_rD_sum, map_pow, map_natCast, map_pow, jD_xB_eq_xiD]
    exact ⟨_, _, rfl⟩


theorem exists_near_of_almost_invariant (hA : Coef p A) {H : Subgroup (Γ p)} (h1 : (1 : Γ p) ∈ H) (ρ : Γ p → Matrix σ σ A)
    (hc : ∀ L, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
      ∀ g ∈ U, (p : ℤ_[p]) ^ L ∣ chi g - 1 ∧ ∀ s t, (p : A) ^ L ∣ ρ g s t - ρ 1 s t) (κ m : ℕ) :
    ∃ (C : ℕ) (T : Finset (σ → BdRPlusWithCoefficients p A)), ∀ Y : σ → BdRPlusWithCoefficients p A, (∀ s, IsSmallInDeRham p A κ 0 (Y s)) →
      (∀ g ∈ H, ∀ s, IsSmallInDeRham p A κ (m + C)
        (((ρ g).map (fun a => coeffAinfToBdRPlus p A (aR p A a)) *ᵥ fun t => gD A g (Y t)) s - Y s)) →
      ∃ τ ∈ T, ∀ s, IsSmallInDeRham p A κ m (Y s - τ s) := by
  classical
  have hc' : ∀ L, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
      ∀ g ∈ U, (p : ℤ_[p]) ^ L ∣ chi g - 1 ∧ ∀ x y, (p : ℤ_[p]) ^ L ∣ rt e ρ g x y - rt e ρ 1 x y :=
    fun L => by
      obtain ⟨U, hU, hUH, h⟩ := hc L
      exact ⟨U, hU, hUH, fun g hg => ⟨(h g hg).1, fun x y => by
        rw [rt, rt, ← mulMatrix_sub]; exact p_pow_dvd_mm e ((h g hg).2 _ _) _ _⟩⟩
  obtain ⟨C, T, hT⟩ := fv H h1 (rt e ρ) hc' κ 0 m
  refine ⟨C, T.image (fun bb s => cd e fun k => bb (s, k)), fun Y hY hg => ?_⟩
  choose b hb using fun s => hF.D.2 (Y s)
  have hb' : ∀ s, Y s = cd e (b s) := fun s => (hb s).symm
  set bb : σ × Fin d → BdRPlus p := fun x => b x.1 x.2 with hbbdef
  have hbb : SmV κ 0 bb := fun x => by
    have := hY x.1; rw [hb' x.1] at this; exact (smallDeRham_ofCoords_iff hF _).1 this x.2
  have key : ∀ g s, ((ρ g).map (fun a => coeffAinfToBdRPlus p A (aR p A a)) *ᵥ fun t => gD A g (Y t)) s =
      cd e fun k => act (rt e ρ) 0 g bb (s, k) := fun g s => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hb', gD_cd_eq_cd_galois, rD_aR_mul_cd e hA, ← ofCoords_sum]
    congr 1; funext k
    rw [act_apply, Fintype.sum_prod_type]
    simp only [rt, tw_zero, Finset.sum_apply, hbbdef]
  have hta : TAv H (rt e ρ) κ 0 (m + C) bb := fun g hgH x => by
    have := hg g hgH x.1
    rw [key, hb' x.1, ← ofCoords_sub, smallDeRham_ofCoords_iff hF] at this
    simpa using this x.2
  obtain ⟨bt, hbt, hd⟩ := hT bb hbb hta
  refine ⟨_, Finset.mem_image.2 ⟨bt, hbt, rfl⟩, fun s => ?_⟩
  rw [hb' s, ← ofCoords_sub, smallDeRham_ofCoords_iff hF]
  exact fun k => hd (s, k)
end
end AlmostInvariantApproximation₂
end SemistableCompatibility
end
section

open PadicHodge Ideal

namespace SemistableCompatibility
namespace UniformSmallnessBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem primePowDivisible_mono {k j : ℕ} {y : BmaxPlusWithCoefficients p A} (h : IsPowMultipleOfAmax p A k y) (hj : j ≤ k) : IsPowMultipleOfAmax p A j y := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact ⟨p ^ d * z, by simp only [map_mul, map_pow, map_natCast]; ring⟩
theorem primePowDivisible_add {k : ℕ} {y z : BmaxPlusWithCoefficients p A} (h : IsPowMultipleOfAmax p A k y) (h' : IsPowMultipleOfAmax p A k z) : IsPowMultipleOfAmax p A k (y + z) := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  exact ⟨u + v, by rw [map_add]; ring⟩
theorem primePowDivisible_neg {k : ℕ} {y : BmaxPlusWithCoefficients p A} (h : IsPowMultipleOfAmax p A k y) : IsPowMultipleOfAmax p A k (-y) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨-u, by rw [map_neg]; ring⟩
theorem primePowDivisible_sub {k : ℕ} {y z : BmaxPlusWithCoefficients p A} (h : IsPowMultipleOfAmax p A k y) (h' : IsPowMultipleOfAmax p A k z) : IsPowMultipleOfAmax p A k (y - z) := by
  rw [sub_eq_add_neg]; exact primePowDivisible_add h (primePowDivisible_neg h')
theorem primePowDivisible_zero (k : ℕ) : IsPowMultipleOfAmax p A k 0 := ⟨0, by simp⟩
theorem primePowDivisible_prime_pow_mul {k : ℕ} (j : ℕ) {y : BmaxPlusWithCoefficients p A} (h : IsPowMultipleOfAmax p A k y) : IsPowMultipleOfAmax p A (k + j) ((p : BmaxPlusWithCoefficients p A) ^ j * y) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u, by ring⟩
theorem primePowDivisible_of_prime_pow_mul {k j : ℕ} {y : BmaxPlusWithCoefficients p A} (h : IsPowMultipleOfAmax p A (k + j) ((p : BmaxPlusWithCoefficients p A) ^ j * y)) : IsPowMultipleOfAmax p A k y := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, BreuilKisin.CoefficientPeriodRings.eq_of_prime_pow_mul_eq (n := j) (by rw [hu]; ring)⟩
theorem primePowDivisible_integral_mul {k : ℕ} {y : BmaxPlusWithCoefficients p A} (h : IsPowMultipleOfAmax p A k y) (z : AmaxWithCoefficients p A) : IsPowMultipleOfAmax p A k (mB p A z * y) :=
  BreuilKisin.CoefficientPeriodRings.SmB.mul h z
theorem primePowDivisible_frobenius {k : ℕ} {y : BmaxPlusWithCoefficients p A} (h : IsPowMultipleOfAmax p A k y) : IsPowMultipleOfAmax p A k (BreuilKisin.fB A y) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨(mφ p A).M u, by rw [map_mul, map_pow, map_natCast, Mor.B_alg]⟩
theorem frobenius_apply_coeff (a : A) : BreuilKisin.fB (p := p) A (BreuilKisin.aB A a) = BreuilKisin.aB A a := by
  simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mφ]
theorem coeff_eq_integral_image (a : A) : BreuilKisin.aB (p := p) A a = mB p A (aM p A (aR p A a)) := rfl

theorem smallDeRham_add₂ {κ m : ℕ} {y z : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) (h' : IsSmallInDeRham p A κ m z) :
    IsSmallInDeRham p A κ m (y + z) := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨s, e, rfl⟩ := h'
  exact ⟨r + s, d + e, by rw [map_add]; ring⟩
theorem smallDeRham_neg₂ {κ m : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) : IsSmallInDeRham p A κ m (-y) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨-r, -d, by rw [map_neg]; ring⟩
theorem smallDeRham_sub {κ m : ℕ} {y z : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) (h' : IsSmallInDeRham p A κ m z) :
    IsSmallInDeRham p A κ m (y - z) := by
  rw [sub_eq_add_neg]; exact smallDeRham_add₂ h (smallDeRham_neg₂ h')
theorem smallDeRham_mono₂ {κ m j : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) (hj : j ≤ m) : IsSmallInDeRham p A κ j y := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact ⟨p ^ e * r, d, by simp only [map_mul, map_pow, map_natCast]; ring⟩
theorem smallDeRham_integral_mul {κ m : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) (s : AinfWithCoefficients p A) : IsSmallInDeRham p A κ m (coeffAinfToBdRPlus p A s * y) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨s * r, coeffAinfToBdRPlus p A s * d, by rw [map_mul]; ring⟩
theorem smallDeRham_prime_pow_mul {κ m : ℕ} (j : ℕ) {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) :
    IsSmallInDeRham p A κ (m + j) ((p : BdRPlusWithCoefficients p A) ^ j * y) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨r, p ^ j * d, by ring⟩
theorem smallDeRham_of_prime_pow_mul (hD : T.DeRhamRingEmbedding p A) {κ m j : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ (m + j) ((p : BdRPlusWithCoefficients p A) ^ j * y)) :
    IsSmallInDeRham p A κ m y := by
  obtain ⟨r, d, e⟩ := h
  obtain ⟨u, hu⟩ := hD.p_unit.pow j
  refine ⟨r, ↑u⁻¹ * d, (hD.p_unit.pow j).mul_left_cancel ?_⟩
  have : (u : BdRPlusWithCoefficients p A) * ↑u⁻¹ = 1 := u.mul_inv
  linear_combination e - (xiD p A ^ κ * d) * this + (xiD p A ^ κ * d * ↑u⁻¹) * hu

theorem phi_dec (n : ℕ) (z : AmaxWithCoefficients p A) :
    ∃ r w, ((mφ p A).M ^ n) z = aM p A r + (p : AmaxWithCoefficients p A) ^ (p ^ n - 1) * w := by
  obtain ⟨X, hX⟩ := BreuilKisin.CoefficientPeriodRings.ex_X (A := A) (tm_pb_mem_J0 (p := p))
  obtain ⟨r, w, rfl⟩ := BreuilKisin.CoefficientPeriodRings.exists_eq_add_dividedTeichmuller_mul hX z
  have e := congrArg ((mφ p A).M ^ n) hX
  rw [φM_a, φR_i, iterFrobenius_teichmuller, tiltTeichmuller_pow, map_pow, map_pow, ← hX, map_mul, map_natCast] at e
  have hX' : ((mφ p A).M ^ n) X = (p : AmaxWithCoefficients p A) ^ (p ^ n - 1) * X ^ p ^ n := by
    obtain ⟨d, hd⟩ : ∃ d, p ^ n = d + 1 :=
      ⟨p ^ n - 1, (Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).symm⟩
    refine amax_p_pow_mul_cancel (n := 1) ?_
    rw [pow_one, e, mul_pow, hd, Nat.add_sub_cancel]; ring
  exact ⟨((mφ p A).R ^ n) r, X ^ p ^ n * ((mφ p A).M ^ n) w, by
    rw [map_add, φM_a, map_mul, hX']; ring⟩

theorem int_pow (hD : T.DeRhamRingEmbedding p A) (κ : ℕ) :
    ∀ (u : AinfWithCoefficients p A) (d : BdRPlusWithCoefficients p A), coeffAinfToBdRPlus p A u = xiD p A ^ κ * d → xR p A ^ κ ∣ u := by
  induction κ with
  | zero => intro u d _; simp
  | succ κ ih =>
    intro u d e
    obtain ⟨u1, rfl⟩ := hD.int u ⟨xiD p A ^ κ * d, by rw [e]; ring⟩
    have e' : xiD p A * coeffAinfToBdRPlus p A u1 = xiD p A * (xiD p A ^ κ * d) := by
      have hx : xiD p A = coeffAinfToBdRPlus p A (iR p A (xi p)) := rfl
      rw [map_mul, ← hx] at e; rw [e]; ring
    obtain ⟨u2, rfl⟩ := ih u1 d ((mul_cancel_left_mem_nonZeroDivisors hD.nzd).1 e')
    exact ⟨u2, by ring⟩

theorem smB_rB_of_smD_rD (hD : T.DeRhamRingEmbedding p A) {κ s : ℕ} {r : AinfWithCoefficients p A} (h : IsSmallInDeRham p A κ s (coeffAinfToBdRPlus p A r)) :
    IsPowMultipleOfAmax p A (min s κ) (rB p A r) := by
  obtain ⟨r', d, e⟩ := h
  obtain ⟨u, hu⟩ := int_pow hD κ (r - p ^ s * r') d (by rw [map_sub, e]; simp)
  have : r = p ^ s * r' + xR p A ^ κ * u := by rw [← hu]; ring
  rw [this, map_add]
  refine primePowDivisible_add (primePowDivisible_mono ⟨aM p A r', ?_⟩ (min_le_left _ _))
    (primePowDivisible_mono ⟨TM p A ^ κ * aM p A u, ?_⟩ (min_le_right _ _))
  · change mB p A (aM p A _) = _
    simp only [map_mul, map_pow, map_natCast]
  · change mB p A (aM p A _) = _
    rw [map_mul, map_pow, ← p_mul_TM_eq_aM_xR]
    simp only [map_mul, map_pow, map_natCast]; ring

theorem iter_sub {K : ℕ} (a : A) (y : BmaxPlusWithCoefficients p A) (h : IsPowMultipleOfAmax p A K (BreuilKisin.fB A y - BreuilKisin.aB A a * y)) (n : ℕ) :
    IsPowMultipleOfAmax p A K ((BreuilKisin.fB A)^[n] y - BreuilKisin.aB A a ^ n * y) := by
  induction n with
  | zero => simpa using primePowDivisible_zero (p := p) (A := A) K
  | succ n ih =>
    have : (BreuilKisin.fB A)^[n + 1] y - BreuilKisin.aB A a ^ (n + 1) * y =
        BreuilKisin.fB A ((BreuilKisin.fB A)^[n] y - BreuilKisin.aB A a ^ n * y) + BreuilKisin.aB A a ^ n * (BreuilKisin.fB A y - BreuilKisin.aB A a * y) := by
      rw [Function.iterate_succ_apply', map_sub, map_mul, map_pow, frobenius_apply_coeff]; ring
    rw [this]
    exact primePowDivisible_add (primePowDivisible_frobenius ih) (by rw [coeff_eq_integral_image, ← map_pow]; exact primePowDivisible_integral_mul h _)

theorem ex_n (e : ℕ) : 2 * (e * (2 * (4 * e + 2)) + 1) + 1 ≤ p ^ (2 * (4 * e + 2)) := by
  set n := 4 * e + 2
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ n ≤ p ^ n := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n
  have h3 : (n + 1) ^ 2 ≤ p ^ (2 * n) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (h1.trans h2) 2
  refine le_trans ?_ h3
  simp only [n]; nlinarith

theorem smD_io_pow_mul_mB (hA : Coef p A) (κ j : ℕ) (hj : κ ≤ j) (w : AmaxWithCoefficients p A) :
    IsSmallInDeRham p A κ (j - κ) (io hA ((p : BmaxPlusWithCoefficients p A) ^ j * mB p A w)) := by
  have := smD_io_mB_p_pow_mul hA κ (j - κ) w
  rwa [Nat.add_sub_cancel' hj, map_mul, map_pow, map_natCast] at this

theorem step (hA : Coef p A) {a b : A} {e : ℕ} (hab : a * b = (p : A) ^ e) :
    ∃ κ c : ℕ, ∀ y : BmaxPlusWithCoefficients p A, IsPowMultipleOfAmax p A 0 y → IsPowMultipleOfAmax p A c (BreuilKisin.fB A y - BreuilKisin.aB A a * y) →
      IsSmallInDeRham p A κ c (io hA y) → IsPowMultipleOfAmax p A 1 y := by
  have hD : T.DeRhamRingEmbedding p A := drs A hA
  have hn := ex_n (p := p) e
  set n := 2 * (4 * e + 2)
  set N := e * n + 1
  refine ⟨N, 2 * N, fun y hy h1 h2 => ?_⟩
  obtain ⟨z, hz⟩ := hy
  rw [pow_zero, one_mul] at hz
  obtain ⟨r, w, hrw⟩ := phi_dec (A := A) n z
  have hDf := iter_sub a y h1 n
  set D := (BreuilKisin.fB A)^[n] y - BreuilKisin.aB A a ^ n * y with hDdef
  have hφ : (BreuilKisin.fB A)^[n] y = rB p A r + (p : BmaxPlusWithCoefficients p A) ^ (p ^ n - 1) * mB p A w := by
    rw [hz]; change (mφ p A).B^[n] _ = _; rw [φB_m, hrw, map_add, map_mul, map_pow, map_natCast]; rfl
  have hay : BreuilKisin.aB A a ^ n * y = rB p A r + (p : BmaxPlusWithCoefficients p A) ^ (p ^ n - 1) * mB p A w - D := by
    rw [hDdef, ← hφ]; ring
  obtain ⟨v, hv⟩ := hDf
  have i1 : IsSmallInDeRham p A N (2 * N) (io hA (BreuilKisin.aB A a ^ n * y)) := by
    rw [map_mul, map_pow, show io hA (BreuilKisin.aB A a) = coeffAinfToBdRPlus p A (aR p A a) from io_rB_eq_rD hA _, ← map_pow]
    exact smallDeRham_integral_mul h2 _
  have i2 : IsSmallInDeRham p A N N (io hA ((p : BmaxPlusWithCoefficients p A) ^ (p ^ n - 1) * mB p A w)) :=
    smallDeRham_mono₂ (smD_io_pow_mul_mB hA N _ (by omega) w) (by omega)
  have i3 : IsSmallInDeRham p A N N (io hA D) := by
    rw [hv]; have := smD_io_pow_mul_mB hA N (2 * N) (by omega) v; rwa [show 2 * N - N = N by omega] at this
  have i4 : IsSmallInDeRham p A N N (coeffAinfToBdRPlus p A r) := by
    have : coeffAinfToBdRPlus p A r = io hA (BreuilKisin.aB A a ^ n * y) - io hA ((p : BmaxPlusWithCoefficients p A) ^ (p ^ n - 1) * mB p A w) +
        io hA D := by
      rw [hay, map_sub, map_add, io_rB_eq_rD]; ring
    rw [this]
    exact smallDeRham_add₂ (smallDeRham_sub (smallDeRham_mono₂ i1 (by omega)) i2) i3
  have r1 := smB_rB_of_smD_rD hD i4
  rw [min_self] at r1
  have a1 : IsPowMultipleOfAmax p A N (BreuilKisin.aB A a ^ n * y) := by
    rw [hay]
    refine primePowDivisible_sub (primePowDivisible_add r1 (primePowDivisible_mono (primePowDivisible_prime_pow_mul (k := 0) _ ⟨w, by simp⟩) (by omega))) ?_
    rw [hv]; exact primePowDivisible_mono (primePowDivisible_prime_pow_mul (k := 0) _ ⟨v, by simp⟩) (by omega)
  have hb : mB p A (aM p A (aR p A b) ^ n) * (BreuilKisin.aB A a ^ n * y) = (p : BmaxPlusWithCoefficients p A) ^ (e * n) * y := by
    rw [map_pow, ← coeff_eq_integral_image, ← mul_assoc, ← mul_pow, ← map_mul, mul_comm b a, hab, map_pow, map_natCast,
      ← pow_mul]
  have a2 := primePowDivisible_integral_mul a1 (aM p A (aR p A b) ^ n)
  rw [hb, show N = 1 + e * n by omega] at a2
  exact primePowDivisible_of_prime_pow_mul a2

theorem unif (hA : Coef p A) {a b : A} {e : ℕ} (hab : a * b = (p : A) ^ e) :
    ∃ κ c : ℕ, ∀ (k : ℕ) (y : BmaxPlusWithCoefficients p A), IsPowMultipleOfAmax p A 0 y → IsPowMultipleOfAmax p A (k + c) (BreuilKisin.fB A y - BreuilKisin.aB A a * y) →
      IsSmallInDeRham p A κ (k + c) (io hA y) → IsPowMultipleOfAmax p A k y := by
  obtain ⟨κ, c, hs⟩ := step hA hab
  refine ⟨κ, c, fun k => ?_⟩
  induction k with
  | zero => intro y hy _ _; exact hy
  | succ k ih =>
    intro y hy h1 h2
    obtain ⟨z, hz⟩ := hs y hy (primePowDivisible_mono h1 (by omega)) (smallDeRham_mono₂ h2 (by omega))
    set y' := mB p A z
    have e1 : BreuilKisin.fB A y - BreuilKisin.aB A a * y = (p : BmaxPlusWithCoefficients p A) ^ 1 * (BreuilKisin.fB A y' - BreuilKisin.aB A a * y') := by
      rw [hz, map_mul, map_pow, map_natCast]; ring
    have e2 : io hA y = (p : BdRPlusWithCoefficients p A) ^ 1 * io hA y' := by
      rw [hz, map_mul, map_pow, map_natCast]
    rw [e1, show k + 1 + c = k + c + 1 by omega] at h1
    rw [e2, show k + 1 + c = k + c + 1 by omega] at h2
    have := ih y' ⟨z, by simp [y']⟩ (primePowDivisible_of_prime_pow_mul h1) (smallDeRham_of_prime_pow_mul (drs A hA) h2)
    rw [hz]; exact primePowDivisible_prime_pow_mul 1 this
end
end UniformSmallnessBound
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.G SemistableCompatibility.UniformSmallnessBound SemistableCompatibility.AlmostInvariantApproximation₂

namespace SemistableCompatibility
namespace ApproximateSolutionFiniteness
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
  {σ : Type} [Fintype σ]

def IsApproximateSolution (H : Subgroup (Γ p)) (ρ : Γ p → Matrix σ σ A) (a : A) (m : ℕ) (y : σ → BmaxPlusWithCoefficients p A) : Prop :=
  (∀ s, IsPowMultipleOfAmax p A 0 (y s)) ∧
  (∀ g ∈ H, ∀ s, IsPowMultipleOfAmax p A m (((ρ g).map (BreuilKisin.aB A) *ᵥ fun t => BreuilKisin.gB A g (y t)) s - y s)) ∧
  ∀ s, IsPowMultipleOfAmax p A m (BreuilKisin.fB A (y s) - BreuilKisin.aB A a * y s)

theorem primePowDivisible_sum {k : ℕ} {ι : Type} (S : Finset ι) (f : ι → BmaxPlusWithCoefficients p A) (h : ∀ i ∈ S, IsPowMultipleOfAmax p A k (f i)) :
    IsPowMultipleOfAmax p A k (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using primePowDivisible_zero (p := p) (A := A) k
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact primePowDivisible_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem primePowDivisible_coeff_mul {k : ℕ} (a : A) {v : BmaxPlusWithCoefficients p A} (h : IsPowMultipleOfAmax p A k v) : IsPowMultipleOfAmax p A k (BreuilKisin.aB A a * v) := by
  rw [coeff_eq_integral_image]; exact primePowDivisible_integral_mul h _
theorem primePowDivisible_coeff_mul_of_dvd {k : ℕ} {a : A} (ha : (p : A) ^ k ∣ a) {v : BmaxPlusWithCoefficients p A} (h : IsPowMultipleOfAmax p A 0 v) :
    IsPowMultipleOfAmax p A k (BreuilKisin.aB A a * v) := by
  obtain ⟨a', rfl⟩ := ha
  rw [map_mul, map_pow, map_natCast, mul_assoc]
  simpa using primePowDivisible_prime_pow_mul k (primePowDivisible_coeff_mul a' h)
theorem primePowDivisible_mulVec {k : ℕ} (M : Matrix σ σ A) {v : σ → BmaxPlusWithCoefficients p A} (h : ∀ t, IsPowMultipleOfAmax p A k (v t)) (s : σ) :
    IsPowMultipleOfAmax p A k ((M.map (BreuilKisin.aB A) *ᵥ v) s) :=
  primePowDivisible_sum _ _ fun t _ => primePowDivisible_coeff_mul _ (h t)
theorem primePowDivisible_galoisAction {k : ℕ} (g : Γ p) {v : BmaxPlusWithCoefficients p A} (h : IsPowMultipleOfAmax p A k v) : IsPowMultipleOfAmax p A k (BreuilKisin.gB A g v) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨(mσ A g).M z, by rw [map_mul, map_pow, map_natCast, Mor.B_alg]⟩
theorem galoisAction_apply_coeff (g : Γ p) (a : A) : BreuilKisin.gB (p := p) A g (BreuilKisin.aB A a) = BreuilKisin.aB A a := by
  simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]

theorem smB_gB_sub_self {H : Subgroup (Γ p)} {ρ : Γ p → Matrix σ σ A} {a : A} {m k' : ℕ} {y : σ → BmaxPlusWithCoefficients p A}
    (hy : IsApproximateSolution H ρ a m y) (h1 : (1 : Γ p) ∈ H) {g : Γ p} (hg : g ∈ H)
    (hρ : ∀ s t, (p : A) ^ k' ∣ ρ g s t - ρ 1 s t) (s : σ) :
    IsPowMultipleOfAmax p A (min m k') (BreuilKisin.gB A g (y s) - y s) := by
  have hv := hy.2.1 g hg s
  have hw := hy.2.1 1 h1 s
  have e1 : (fun t => BreuilKisin.gB A (1 : Γ p) (y t)) = y := funext fun t => σB_one (y t)
  rw [e1] at hw
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hv hw
  have e : BreuilKisin.gB A g (y s) - y s = -BreuilKisin.gB A g (∑ t, BreuilKisin.aB A (ρ 1 s t) * y t - y s) +
      ∑ t, BreuilKisin.aB A (ρ 1 s t - ρ g s t) * BreuilKisin.gB A g (y t) +
      (∑ t, BreuilKisin.aB A (ρ g s t) * BreuilKisin.gB A g (y t) - y s) := by
    simp only [map_sub, map_sum, map_mul, galoisAction_apply_coeff, sub_mul, Finset.sum_sub_distrib]; ring
  rw [e]
  refine primePowDivisible_add (primePowDivisible_add (primePowDivisible_neg (primePowDivisible_mono (primePowDivisible_galoisAction g hw) (min_le_left _ _)))
    (primePowDivisible_mono (primePowDivisible_sum _ _ fun t _ => primePowDivisible_coeff_mul_of_dvd ?_ (primePowDivisible_galoisAction g (hy.1 t))) (min_le_right _ _)))
    (primePowDivisible_mono hv (min_le_left _ _))
  exact (dvd_sub_comm).1 (hρ s t)

theorem io_gB_eq_gD_io (hA : Coef p A) (g : Γ p) (y : BmaxPlusWithCoefficients p A) : io hA (BreuilKisin.gB A g y) = gD A g (io hA y) := by
  have := (drs A hA).iota_σ g y
  rwa [← coe_bmaxToDeRham_eq_iota hA] at this
theorem smD_io_pow_mul_of_smB (hA : Coef p A) (κ : ℕ) {L : ℕ} {v : BmaxPlusWithCoefficients p A} (h : IsPowMultipleOfAmax p A L v) :
    IsSmallInDeRham p A κ L (io hA ((p : BmaxPlusWithCoefficients p A) ^ κ * v)) := by
  obtain ⟨z, rfl⟩ := h
  have := smD_io_pow_mul_mB hA κ (κ + L) (by omega) z
  rwa [Nat.add_sub_cancel_left, pow_add, mul_assoc] at this

theorem approxSolution_finite_mod_prime_pow (hA : Coef p A) {d : ℕ} {e : Module.Basis (Fin d) ℤ_[p] A} (hF : BreuilKisin.T.FiniteFlatCoefficientCoordinates p A e)
    {H : Subgroup (Γ p)} (h1 : (1 : Γ p) ∈ H) {ρ : Γ p → Matrix σ σ A} {a b : A} {e' : ℕ}
    (hab : a * b = (p : A) ^ e')
    (hc : ∀ L, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
      ∀ g ∈ U, (p : ℤ_[p]) ^ L ∣ chi g - 1 ∧ ∀ s t, (p : A) ^ L ∣ ρ g s t - ρ 1 s t) (k : ℕ) :
    ∃ (m : ℕ) (T : Finset (σ → BmaxPlusWithCoefficients p A)), ∀ y, IsApproximateSolution H ρ a m y →
      ∃ t ∈ T, IsApproximateSolution H ρ a m t ∧ ∀ s, IsPowMultipleOfAmax p A k (y s - t s) := by
  classical
  obtain ⟨κ, c, hU⟩ := unif hA hab
  obtain ⟨C, TD, hTD⟩ := exists_near_of_almost_invariant hF hA h1 ρ hc κ (k + c + κ)
  set m := k + c + κ + C with hm
  let Y : (σ → BmaxPlusWithCoefficients p A) → σ → BdRPlusWithCoefficients p A := fun y s => io hA ((p : BmaxPlusWithCoefficients p A) ^ κ * y s)
  have hY0 : ∀ y, IsApproximateSolution H ρ a m y → ∀ s, IsSmallInDeRham p A κ 0 (Y y s) := fun y hy s => smD_io_pow_mul_of_smB hA κ (hy.1 s)
  have hYt : ∀ y, IsApproximateSolution H ρ a m y → ∀ g ∈ H, ∀ s, IsSmallInDeRham p A κ (k + c + κ + C)
      (((ρ g).map (fun a => coeffAinfToBdRPlus p A (aR p A a)) *ᵥ fun t => gD A g (Y y t)) s - Y y s) := fun y hy g hg s => by
    have e1 : ((ρ g).map (fun a => coeffAinfToBdRPlus p A (aR p A a)) *ᵥ fun t => gD A g (Y y t)) s - Y y s =
        io hA ((p : BmaxPlusWithCoefficients p A) ^ κ * ((((ρ g).map (BreuilKisin.aB A)) *ᵥ fun t => BreuilKisin.gB A g (y t)) s - y s)) := by
      simp only [Y, Matrix.mulVec, dotProduct, Matrix.map_apply, map_mul, map_sub, map_sum, io_gB_eq_gD_io,
        map_pow, map_natCast, Finset.mul_sum, mul_sub]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show io hA (BreuilKisin.aB A (ρ g s t)) = coeffAinfToBdRPlus p A (aR p A (ρ g s t)) from io_rB_eq_rD hA _]; ring
    rw [e1]; exact smD_io_pow_mul_of_smB hA κ (hy.2.1 g hg s)
  let good : (σ → BdRPlusWithCoefficients p A) → (σ → BmaxPlusWithCoefficients p A) → Prop := fun τ y => IsApproximateSolution H ρ a m y ∧
    ∀ s, IsSmallInDeRham p A κ (k + c + κ) (Y y s - τ s)
  let rep : (σ → BdRPlusWithCoefficients p A) → (σ → BmaxPlusWithCoefficients p A) := fun τ => if h : ∃ y, good τ y then h.choose else 0
  refine ⟨m, TD.image rep, fun y hy => ?_⟩
  obtain ⟨τ, hτ, hyτ⟩ := hTD (Y y) (hY0 y hy) (hYt y hy)
  have hex : ∃ y', good τ y' := ⟨y, hy, hyτ⟩
  have hg0 : good τ (rep τ) := by simp only [rep, dif_pos hex]; exact hex.choose_spec
  refine ⟨rep τ, Finset.mem_image.2 ⟨τ, hτ, rfl⟩, hg0.1, fun s => ?_⟩
  have h2 : IsSmallInDeRham p A κ (k + c + κ) (Y y s - Y (rep τ) s) := by
    have := smallDeRham_sub (hyτ s) (hg0.2 s); rwa [sub_sub_sub_cancel_right] at this
  have e2 : Y y s - Y (rep τ) s = (p : BdRPlusWithCoefficients p A) ^ κ * io hA (y s - rep τ s) := by
    simp only [Y, map_mul, map_pow, map_natCast, map_sub]; ring
  rw [e2] at h2
  refine hU k _ (primePowDivisible_sub (hy.1 s) (hg0.1.1 s)) ?_ (smallDeRham_of_prime_pow_mul (drs A hA) h2)
  have e3 : BreuilKisin.fB A (y s - rep τ s) - BreuilKisin.aB A a * (y s - rep τ s) =
      (BreuilKisin.fB A (y s) - BreuilKisin.aB A a * y s) - (BreuilKisin.fB A (rep τ s) - BreuilKisin.aB A a * rep τ s) := by
    rw [map_sub]; ring
  rw [e3]
  exact primePowDivisible_mono (primePowDivisible_sub (hy.2.2 s) (hg0.1.2.2 s)) (by omega)
end
end ApproximateSolutionFiniteness
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility.UniformSmallnessBound SemistableCompatibility.ApproximateSolutionFiniteness

namespace SemistableCompatibility
namespace ApproximateSolutionLimit
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {σ : Type} [Fintype σ]
  {H : Subgroup (Γ p)} {ρ : Γ p → Matrix σ σ A} {a : A}

theorem approxSolution_mono {m m' : ℕ} {y : σ → BmaxPlusWithCoefficients p A} (h : IsApproximateSolution H ρ a m y) (hm : m' ≤ m) : IsApproximateSolution H ρ a m' y :=
  ⟨h.1, fun g hg s => primePowDivisible_mono (h.2.1 g hg s) hm, fun s => primePowDivisible_mono (h.2.2 s) hm⟩
theorem approxSolution_of_sub_divisible {m : ℕ} {x y : σ → BmaxPlusWithCoefficients p A} (hy : IsApproximateSolution H ρ a m y) (hx : ∀ s, IsPowMultipleOfAmax p A 0 (x s))
    (hxy : ∀ s, IsPowMultipleOfAmax p A m (x s - y s)) : IsApproximateSolution H ρ a m x := by
  refine ⟨hx, fun g hg s => ?_, fun s => ?_⟩
  · have e : ((ρ g).map (BreuilKisin.aB A) *ᵥ fun t => BreuilKisin.gB A g (x t)) s - x s =
        (((ρ g).map (BreuilKisin.aB A) *ᵥ fun t => BreuilKisin.gB A g (y t)) s - y s) +
        (((ρ g).map (BreuilKisin.aB A) *ᵥ fun t => BreuilKisin.gB A g (x t - y t)) s - (x s - y s)) := by
      simp only [Matrix.mulVec, dotProduct, map_sub, mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]
    exact primePowDivisible_add (hy.2.1 g hg s) (primePowDivisible_sub (primePowDivisible_mulVec _ (fun t => primePowDivisible_galoisAction g (hxy t)) s) (hxy s))
  · have e : BreuilKisin.fB A (x s) - BreuilKisin.aB A a * x s = (BreuilKisin.fB A (y s) - BreuilKisin.aB A a * y s) +
        (BreuilKisin.fB A (x s - y s) - BreuilKisin.aB A a * (x s - y s)) := by rw [map_sub]; ring
    rw [e]
    exact primePowDivisible_add (hy.2.2 s) (primePowDivisible_sub (primePowDivisible_frobenius (hxy s)) (primePowDivisible_coeff_mul a (hxy s)))

theorem primePowDivisible_sub_iff_dvd {k : ℕ} (z w : AmaxWithCoefficients p A) : IsPowMultipleOfAmax p A k (mB p A z - mB p A w) ↔ (p : AmaxWithCoefficients p A) ^ k ∣ z - w := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, amax_to_bmaxPlus_injective (by rw [map_sub] at *; rw [hc, map_mul, map_pow, map_natCast])⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← map_sub, hc, map_mul, map_pow, map_natCast]⟩

variable (hA : Coef p A) {d : ℕ} {e : Module.Basis (Fin d) ℤ_[p] A} (hF : BreuilKisin.T.FiniteFlatCoefficientCoordinates p A e)
  (h1 : (1 : Γ p) ∈ H) {b : A} {e' : ℕ} (hab : a * b = (p : A) ^ e')
  (hc : ∀ L, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
      ∀ g ∈ U, (p : ℤ_[p]) ^ L ∣ chi g - 1 ∧ ∀ s t, (p : A) ^ L ∣ ρ g s t - ρ 1 s t)
include hA hF h1 hab hc

theorem stab : ∃ M : ℕ → ℕ, (∀ k, k ≤ M k) ∧ ∀ k y, IsApproximateSolution H ρ a (M k) y → ∀ m',
    ∃ y', IsApproximateSolution H ρ a m' y' ∧ ∀ s, IsPowMultipleOfAmax p A k (y s - y' s) := by
  classical
  choose m0 T hT using fun k => approxSolution_finite_mod_prime_pow hA hF h1 hab hc k
  let Good : ℕ → (σ → BmaxPlusWithCoefficients p A) → ℕ → Prop := fun k t m' =>
    ∃ y, IsApproximateSolution H ρ a m' y ∧ ∀ s, IsPowMultipleOfAmax p A k (y s - t s)
  let B : ℕ → (σ → BmaxPlusWithCoefficients p A) → ℕ := fun k t => if h : ∃ m', ¬ Good k t m' then Nat.find h else 0
  refine ⟨fun k => k + m0 k + (T k).sup (B k) + 1, fun k => by simp only; omega, fun k y hy m' => ?_⟩
  simp only at hy
  obtain ⟨t, ht, -, hyt⟩ := hT k y (approxSolution_mono hy (by omega))
  have hg : ∀ m', Good k t m' := by
    by_contra hn
    simp only [not_forall] at hn
    have hB : B k t = Nat.find hn := by simp only [B, dif_pos hn]
    have hle : B k t ≤ (T k).sup (B k) := Finset.le_sup (f := B k) ht
    have hfind := Nat.find_spec hn
    rw [← hB] at hfind
    exact hfind ⟨y, approxSolution_mono hy (by omega), hyt⟩
  obtain ⟨y', hy', hy't⟩ := hg m'
  refine ⟨y', hy', fun s => ?_⟩
  have := primePowDivisible_sub (hyt s) (hy't s)
  rwa [sub_sub_sub_cancel_right] at this

theorem exists_exact_solution_near_approxSolution : ∀ k, ∃ m, ∀ y, IsApproximateSolution H ρ a m y →
    ∃ x, (∀ m', IsApproximateSolution H ρ a m' x) ∧ ∀ s, IsPowMultipleOfAmax p A k (y s - x s) := by
  classical
  obtain ⟨M, hM, hS⟩ := stab hA hF h1 hab hc
  intro k
  refine ⟨M k, fun y hy => ?_⟩
  let nx : ℕ → (σ → BmaxPlusWithCoefficients p A) → (σ → BmaxPlusWithCoefficients p A) := fun n yn =>
    if h : ∃ y', IsApproximateSolution H ρ a (M (k + n + 1)) y' ∧ ∀ s, IsPowMultipleOfAmax p A (k + n) (yn s - y' s) then h.choose else yn
  let f : ℕ → (σ → BmaxPlusWithCoefficients p A) := fun n => Nat.rec y nx n
  have hf : ∀ n, IsApproximateSolution H ρ a (M (k + n)) (f n) ∧ ∀ s, IsPowMultipleOfAmax p A (k + n) (f n s - f (n + 1) s) := by
    intro n
    induction n with
    | zero =>
      have hex := hS (k + 0) (f 0) (by simpa [f] using hy) (M (k + 0 + 1))
      refine ⟨by simpa [f] using hy, ?_⟩
      show ∀ s, IsPowMultipleOfAmax p A (k + 0) (f 0 s - nx 0 (f 0) s)
      simp only [nx, dif_pos hex]; exact hex.choose_spec.2
    | succ n ih =>
      have hex := hS (k + n) (f n) ih.1 (M (k + n + 1))
      have hfn1 : f (n + 1) = hex.choose := by
        show nx n (f n) = _; simp only [nx, dif_pos hex]
      have hA1 : IsApproximateSolution H ρ a (M (k + (n + 1))) (f (n + 1)) := by
        rw [hfn1]; simpa [add_assoc] using hex.choose_spec.1
      have hex2 := hS (k + (n + 1)) (f (n + 1)) hA1 (M (k + (n + 1) + 1))
      refine ⟨hA1, ?_⟩
      show ∀ s, IsPowMultipleOfAmax p A (k + (n + 1)) (f (n + 1) s - nx (n + 1) (f (n + 1)) s)
      simp only [nx, dif_pos hex2]; exact hex2.choose_spec.2
  choose z hz using fun n s => (hf n).1.1 s
  simp only [pow_zero, one_mul] at hz
  have hstep : ∀ n s, (p : AmaxWithCoefficients p A) ^ (k + n) ∣ z n s - z (n + 1) s := fun n s => by
    have := (hf n).2 s; rw [hz n s, hz (n + 1) s] at this; exact (primePowDivisible_sub_iff_dvd _ _).1 this
  have := isAdicComplete_MA_span_p (p := p) (A := A)
  choose Z hZ using fun s => prec_dvd (p : AmaxWithCoefficients p A) (fun n => z n s) fun n =>
    (pow_dvd_pow _ (by omega)).trans ((dvd_sub_comm).1 (hstep n s))
  have h0 : ∀ n s, (p : AmaxWithCoefficients p A) ^ k ∣ z 0 s - z n s := fun n s => by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : z 0 s - z (n + 1) s = (z 0 s - z n s) + (z n s - z (n + 1) s) := by ring
      rw [e]; exact dvd_add ih ((pow_dvd_pow _ (by omega)).trans (hstep n s))
  refine ⟨fun s => mB p A (Z s), fun m' => ?_, fun s => ?_⟩
  · have hA' := approxSolution_mono (hf m').1 (show m' ≤ M (k + m') from (by omega : m' ≤ k + m').trans (hM _))
    refine approxSolution_of_sub_divisible hA' (fun s => ⟨Z s, by simp⟩) fun s => ?_
    rw [hz m' s]; exact (primePowDivisible_sub_iff_dvd _ _).2 (hZ s m')
  · have hy0 : y s = mB p A (z 0 s) := hz 0 s
    rw [hy0]; refine (primePowDivisible_sub_iff_dvd _ _).2 ?_
    have e : z 0 s - Z s = (z 0 s - z k s) - (Z s - z k s) := by ring
    rw [e]; exact dvd_sub (h0 k s) (hZ s k)
end
end ApproximateSolutionLimit
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility.UniformSmallnessBound SemistableCompatibility.ApproximateSolutionFiniteness SemistableCompatibility.ApproximateSolutionLimit

namespace SemistableCompatibility
namespace SolutionLatticeBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dvd_of_norm_le_ringOfIntegers (E : PadicCoeffField p) {a b : OE E} (h : ‖(b : Qp p)‖ ≤ ‖(a : Qp p)‖) : a ∣ b := by
  by_cases h0 : (a : Qp p) = 0
  · rw [h0, norm_zero, norm_le_zero_iff] at h
    exact ⟨0, Subtype.ext (by simpa using h)⟩
  refine ⟨⟨(b : Qp p) / a, div_mem b.2.1 a.2.1, ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
  · change (b : Qp p) = a * (b / a); field_simp

theorem integers_isDiscreteValuationRing₂ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : IsDiscreteValuationRing (OE E) := by
  have hv : ValuationRing (OE E) := ValuationRing.iff_dvd_total.2 ⟨fun a b =>
    (le_total ‖(b : Qp p)‖ ‖(a : Qp p)‖).imp (dvd_of_norm_le_ringOfIntegers E) (dvd_of_norm_le_ringOfIntegers E)⟩
  have : IsNoetherianRing (OE E) := isNoetherian_of_tower ℤ_[p] inferInstance
  have hf : ¬ IsField (OE E) := fun hF => by
    obtain ⟨u, hu⟩ := hF.mul_inv_cancel (a := (p : OE E)) (fun e => by
      have := congrArg (fun x : OE E => ‖(x : Qp p)‖) e
      simp [npQ, norm_eq_zero] at this
      exact (Fact.out : p.Prime).ne_zero this)
    have := congrArg (fun x : OE E => ‖(x : Qp p)‖) hu
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one, norm_mul, norm_one] at this
    have h1 : ‖((p : OE E) : Qp p)‖ < 1 := by push_cast; rw [npQ]; exact norm_p_lt
    nlinarith [u.2.2, norm_nonneg ((u : OE E) : Qp p), norm_nonneg (((p : OE E)) : Qp p)]
  exact ((IsDiscreteValuationRing.TFAE (OE E) hf).out 1 2).2 hv

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
abbrev modA (A : Type) [CommRing A] [Algebra ℤ_[p] A] : Module A (BmaxPlusWithCoefficients p A) := (BreuilKisin.aB A).toModule

theorem zero_primePowDivisible (k : ℕ) : IsPowMultipleOfAmax p A k 0 := primePowDivisible_zero k
theorem integral_zero {v : BmaxPlusWithCoefficients p A} (h0 : IsPowMultipleOfAmax p A 0 v) (h : ∀ n, IsPowMultipleOfAmax p A n v) : v = 0 := by
  obtain ⟨z, hz⟩ := h0
  rw [pow_zero, one_mul] at hz
  have hd : ∀ n, (p : AmaxWithCoefficients p A) ^ n ∣ z := fun n => by
    have := (primePowDivisible_sub_iff_dvd (p := p) (A := A) (k := n) z 0).1 (by rw [map_zero, sub_zero, ← hz]; exact h n)
    simpa using this
  rw [hz, M_haus hd, map_zero]

section sol
attribute [local instance] modA
variable {σ : Type} [Fintype σ] {H : Subgroup (Γ p)} {ρ : Γ p → Matrix σ σ A} {a : A}

theorem smul_ap (c : A) (x : σ → BmaxPlusWithCoefficients p A) (s : σ) : (c • x) s = BreuilKisin.aB A c * x s := rfl

theorem approxSolution_add {m : ℕ} {x y : σ → BmaxPlusWithCoefficients p A} (hx : IsApproximateSolution H ρ a m x) (hy : IsApproximateSolution H ρ a m y) :
    IsApproximateSolution H ρ a m (x + y) := by
  refine ⟨fun s => primePowDivisible_add (hx.1 s) (hy.1 s), fun g hg s => ?_, fun s => ?_⟩
  · have e : ((ρ g).map (BreuilKisin.aB A) *ᵥ fun t => BreuilKisin.gB A g ((x + y) t)) s - (x + y) s =
        (((ρ g).map (BreuilKisin.aB A) *ᵥ fun t => BreuilKisin.gB A g (x t)) s - x s) +
        (((ρ g).map (BreuilKisin.aB A) *ᵥ fun t => BreuilKisin.gB A g (y t)) s - y s) := by
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]; ring
    rw [e]; exact primePowDivisible_add (hx.2.1 g hg s) (hy.2.1 g hg s)
  · have e : BreuilKisin.fB A ((x + y) s) - BreuilKisin.aB A a * (x + y) s =
        (BreuilKisin.fB A (x s) - BreuilKisin.aB A a * x s) + (BreuilKisin.fB A (y s) - BreuilKisin.aB A a * y s) := by
      simp only [Pi.add_apply, map_add]; ring
    rw [e]; exact primePowDivisible_add (hx.2.2 s) (hy.2.2 s)
theorem approxSolution_smul {m : ℕ} (c : A) {x : σ → BmaxPlusWithCoefficients p A} (hx : IsApproximateSolution H ρ a m x) : IsApproximateSolution H ρ a m (c • x) := by
  refine ⟨fun s => primePowDivisible_coeff_mul c (hx.1 s), fun g hg s => ?_, fun s => ?_⟩
  · have e : ((ρ g).map (BreuilKisin.aB A) *ᵥ fun t => BreuilKisin.gB A g ((c • x) t)) s - (c • x) s =
        BreuilKisin.aB A c * (((ρ g).map (BreuilKisin.aB A) *ᵥ fun t => BreuilKisin.gB A g (x t)) s - x s) := by
      simp only [Matrix.mulVec, dotProduct, smul_ap, map_mul, galoisAction_apply_coeff, Finset.mul_sum, mul_sub]
      congr 1; exact Finset.sum_congr rfl fun t _ => by ring
    rw [e]; exact primePowDivisible_coeff_mul c (hx.2.1 g hg s)
  · have e : BreuilKisin.fB A ((c • x) s) - BreuilKisin.aB A a * (c • x) s = BreuilKisin.aB A c * (BreuilKisin.fB A (x s) - BreuilKisin.aB A a * x s) := by
      simp only [smul_ap, map_mul, frobenius_apply_coeff]; ring
    rw [e]; exact primePowDivisible_coeff_mul c (hx.2.2 s)
theorem approxSolution_zero (m : ℕ) : IsApproximateSolution H ρ a m (0 : σ → BmaxPlusWithCoefficients p A) := by
  refine ⟨fun s => primePowDivisible_zero 0, fun g hg s => ?_, fun s => ?_⟩
  · simpa [Matrix.mulVec, dotProduct] using primePowDivisible_zero (p := p) (A := A) m
  · simpa using primePowDivisible_zero (p := p) (A := A) m

variable (H ρ a) in
def ExactSolutions : Submodule A (σ → BmaxPlusWithCoefficients p A) where
  carrier := {x | ∀ m, IsApproximateSolution H ρ a m x}
  add_mem' := fun hx hy m => approxSolution_add (hx m) (hy m)
  zero_mem' := fun m => approxSolution_zero m
  smul_mem' := fun c _ hx m => approxSolution_smul c (hx m)

theorem sat {x : σ → BmaxPlusWithCoefficients p A} (hx : x ∈ ExactSolutions H ρ a) (h1 : ∀ s, IsPowMultipleOfAmax p A 1 (x s)) :
    ∃ x' ∈ ExactSolutions H ρ a, x = (p : A) • x' := by
  obtain ⟨u, hu⟩ := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := A))
  have hpu : (p : BmaxPlusWithCoefficients p A) * ↑u⁻¹ = 1 := by rw [← hu]; exact u.mul_inv
  set x' : σ → BmaxPlusWithCoefficients p A := fun s => ↑u⁻¹ * x s
  have hxx : x = (p : A) • x' := funext fun s => by
    rw [smul_ap, map_natCast]; simp only [x']; rw [← mul_assoc, hpu, one_mul]
  refine ⟨x', fun m => ?_, hxx⟩
  have hx1 := hx (m + 1)
  rw [hxx] at hx1
  refine ⟨fun s => ?_, fun g hg s => ?_, fun s => ?_⟩
  · have := h1 s; rw [hxx, smul_ap, map_natCast] at this; exact primePowDivisible_of_prime_pow_mul (j := 1) (by simpa using this)
  · have := hx1.2.1 g hg s
    rw [show (p : A) • x' = fun s => (p : BmaxPlusWithCoefficients p A) ^ 1 * x' s from funext fun s => by
      rw [smul_ap, map_natCast, pow_one]] at this
    refine primePowDivisible_of_prime_pow_mul (j := 1) ?_
    convert this using 1
    simp only [Matrix.mulVec, dotProduct, map_mul, map_pow, map_natCast, Finset.mul_sum, mul_sub,
      Matrix.map_apply]
    congr 1; exact Finset.sum_congr rfl fun t _ => by ring
  · have := hx1.2.2 s
    rw [smul_ap, map_natCast, map_mul, map_natCast] at this
    refine primePowDivisible_of_prime_pow_mul (j := 1) ?_
    convert this using 1; ring

theorem primePowDivisible_smul_of_dvd {n : ℕ} {c : A} (hc : (p : A) ^ n ∣ c) {x : σ → BmaxPlusWithCoefficients p A} (hx : ∀ s, IsPowMultipleOfAmax p A 0 (x s))
    (s : σ) : IsPowMultipleOfAmax p A n ((c • x) s) := by
  rw [smul_ap]; exact primePowDivisible_coeff_mul_of_dvd hc (hx s)

theorem fg_L (hA : Coef p A) {d : ℕ} {e : Module.Basis (Fin d) ℤ_[p] A} (hF : BreuilKisin.T.FiniteFlatCoefficientCoordinates p A e)
    (h1 : (1 : Γ p) ∈ H) {b : A} {e' : ℕ} (hab : a * b = (p : A) ^ e')
    (hc : ∀ L, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
      ∀ g ∈ U, (p : ℤ_[p]) ^ L ∣ chi g - 1 ∧ ∀ s t, (p : A) ^ L ∣ ρ g s t - ρ 1 s t) :
    (ExactSolutions H ρ a).FG := by
  classical
  obtain ⟨m1, T1, hT1⟩ := approxSolution_finite_mod_prime_pow hA hF h1 hab hc 1
  let ℓ : (σ → BmaxPlusWithCoefficients p A) → (σ → BmaxPlusWithCoefficients p A) := fun t =>
    if h : ∃ x ∈ ExactSolutions H ρ a, ∀ s, IsPowMultipleOfAmax p A 1 (x s - t s) then h.choose else 0
  have hℓL : ∀ t, ℓ t ∈ ExactSolutions H ρ a := fun t => by
    by_cases h : ∃ x ∈ ExactSolutions H ρ a, ∀ s, IsPowMultipleOfAmax p A 1 (x s - t s)
    · simp only [ℓ, dif_pos h]; exact h.choose_spec.1
    · simp only [ℓ, dif_neg h]; exact (ExactSolutions H ρ a).zero_mem
  set S := T1.image ℓ with hSdef
  have hdec : ∀ x : ExactSolutions H ρ a, ∃ g ∈ S, ∃ x' : ExactSolutions H ρ a, (x : σ → BmaxPlusWithCoefficients p A) = g + (p : A) • (x' : σ → BmaxPlusWithCoefficients p A) :=
    fun x => by
      obtain ⟨t, ht, -, hxt⟩ := hT1 x (x.2 m1)
      have h : ∃ x' ∈ ExactSolutions H ρ a, ∀ s, IsPowMultipleOfAmax p A 1 (x' s - t s) := ⟨x, x.2, hxt⟩
      have hℓ : ∀ s, IsPowMultipleOfAmax p A 1 (ℓ t s - t s) := by simp only [ℓ, dif_pos h]; exact h.choose_spec.2
      obtain ⟨x', hx', e⟩ := sat (sub_mem x.2 (hℓL t)) fun s => by
        have := primePowDivisible_sub (hxt s) (hℓ s); simp only [Pi.sub_apply]; rwa [sub_sub_sub_cancel_right] at this
      exact ⟨ℓ t, Finset.mem_image.2 ⟨t, ht, rfl⟩, ⟨x', hx'⟩, by simp only; rw [← e]; abel⟩
  choose G hG X hX using hdec
  have hint : ∀ y ∈ ExactSolutions H ρ a, ∀ s, IsPowMultipleOfAmax p A 0 (y s) := fun y hy => (hy 0).1
  refine ⟨S, le_antisymm (Submodule.span_le.2 fun g hg => ?_) fun x hx => ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hg; exact hℓL t
  let R : ℕ → ExactSolutions H ρ a := fun n => Nat.rec ⟨x, hx⟩ (fun _ r => X r) n
  let Cf : ℕ → (σ → BmaxPlusWithCoefficients p A) → A := fun n g =>
    ∑ i ∈ Finset.range n, if G (R i) = g then (p : A) ^ i else 0
  have hinv : ∀ n, x = ∑ g ∈ S, Cf n g • g + ((p : A) ^ n) • (R n).1 := by
    intro n
    induction n with
    | zero => simp [Cf, R]
    | succ n ih =>
      have e1 : (R (n + 1)).1 = (X (R n)).1 := rfl
      have e2 := hX (R n)
      have e3 : ∑ g ∈ S, Cf (n + 1) g • g = ∑ g ∈ S, Cf n g • g + (p : A) ^ n • G (R n) := by
        simp only [Cf, Finset.sum_range_succ, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
        rw [Finset.sum_ite_eq, if_pos (hG (R n))]
      rw [e3, e1, ih]
      conv_lhs => rw [e2]
      rw [smul_add, smul_smul, ← pow_succ]; abel
  have hcpl := hA.2
  choose c hcf using fun g => prec_dvd (p : A) (fun n => Cf n g) fun n => by
    simp only [Cf, Finset.sum_range_succ, add_sub_cancel_left]
    split_ifs <;> simp
  have hw : ∀ n s, IsPowMultipleOfAmax p A n ((x - ∑ g ∈ S, c g • g) s) := fun n s => by
    have e : x - ∑ g ∈ S, c g • g = ∑ g ∈ S, (Cf n g - c g) • g + ((p : A) ^ n) • (R n).1 := by
      conv_lhs => rw [hinv n]
      simp only [sub_smul, Finset.sum_sub_distrib]; abel
    rw [e, Pi.add_apply, Finset.sum_apply]
    refine primePowDivisible_add (primePowDivisible_sum _ _ fun g hg => primePowDivisible_smul_of_dvd ((dvd_sub_comm).1 (hcf g n)) ?_ s)
      (primePowDivisible_smul_of_dvd (x := (R n).1) (dvd_refl _) (hint _ (R n).2) s)
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hg; exact hint _ (hℓL t)
  have hw0 : x - ∑ g ∈ S, c g • g = 0 := funext fun s => integral_zero (by
    rw [Pi.sub_apply, Finset.sum_apply]
    refine primePowDivisible_sub (hint x hx s) (primePowDivisible_sum _ _ fun g hg => primePowDivisible_smul_of_dvd (by rw [pow_zero]; exact one_dvd _) ?_ s)
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hg; exact hint _ (hℓL t)) fun n => hw n s
  rw [sub_eq_zero.1 hw0]
  exact Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (Submodule.subset_span hg)
end sol

theorem dvd_pow_of_ne {E : PadicCoeffField p} {c : OE E} (hc : c ≠ 0) : ∃ k : ℕ, c ∣ (p : OE E) ^ k := by
  have h0 : 0 < ‖(c : Qp p)‖ := norm_pos_iff.2 fun e => hc (Subtype.ext e)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h0 (show ‖(p : Qp p)‖ < 1 by rw [npQ]; exact norm_p_lt)
  exact ⟨k, dvd_of_norm_le_ringOfIntegers E (by push_cast; rw [norm_pow]; exact hk.le)⟩

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_basis_periodRing_coordinates (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] :
    Coef p (OE E) ∧ ∃ (d : ℕ) (e : Module.Basis (Fin d) ℤ_[p] (OE E)), BreuilKisin.T.FiniteFlatCoefficientCoordinates p (OE E) e :=
  ⟨((PadicHodge.nat (p := p)).fin E inferInstance).1, _, Module.finBasis ℤ_[p] (OE E),
    (BreuilKisin.fn p (OE E) ⟨inferInstance, inferInstance⟩).2 _ _⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem basis_L (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {σ : Type} [Fintype σ] {H : Subgroup (Γ p)}
    (h1 : (1 : Γ p) ∈ H) (ρ : Γ p → Matrix σ σ (OE E)) {a : OE E} (ha : a ≠ 0)
    (hc : ∀ L, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
      ∀ g ∈ U, (p : ℤ_[p]) ^ L ∣ chi g - 1 ∧ ∀ s t, (p : OE E) ^ L ∣ ρ g s t - ρ 1 s t) :
    ∃ (J : Type) (_ : Fintype J) (y : J → σ → BmaxPlusWithCoefficients p (OE E)), (∀ j m, IsApproximateSolution H ρ a m (y j)) ∧
      (∀ x, (∀ m, IsApproximateSolution H ρ a m x) → ∃ c : J → OE E, x = ∑ j, fun s => BreuilKisin.aB _ (c j) * y j s) ∧
      ∀ c : J → OE E, (∑ j, fun s => BreuilKisin.aB _ (c j) * y j s) = 0 → c = 0 := by
  let _ := modA (p := p) (OE E)
  have hA : Coef p (OE E) := ((PadicHodge.nat (p := p)).fin E inferInstance).1
  let e := Module.finBasis ℤ_[p] (OE E)
  have hF : BreuilKisin.T.FiniteFlatCoefficientCoordinates p (OE E) e := (BreuilKisin.fn p (OE E) ⟨inferInstance, inferInstance⟩).2 _ e
  obtain ⟨k, b, hb⟩ := dvd_pow_of_ne ha
  have hfg := fg_L hA hF h1 (a := a) (b := b) (e' := k) hb.symm hc
  have hD := integers_isDiscreteValuationRing₂ E
  have : Module.Finite (OE E) (ExactSolutions H ρ a) := Module.Finite.iff_fg.2 hfg
  have : Module.IsTorsionFree (OE E) (ExactSolutions H ρ a) := ⟨fun c hc x y hxy => by
    have hc0 : c ≠ 0 := hc.ne_zero
    have h : c • (x - y) = 0 := by rw [smul_sub]; exact sub_eq_zero.2 hxy
    refine sub_eq_zero.1 (Subtype.ext (funext fun s => ?_))
    obtain ⟨n, c', hc'⟩ := dvd_pow_of_ne hc0
    have h2 := congrFun (congrArg Subtype.val h) s
    change BreuilKisin.aB _ c * (x - y).1 s = 0 at h2
    have h3 : (p : BmaxPlusWithCoefficients p (OE E)) ^ n * (x - y).1 s = 0 := by
      rw [← map_natCast (BreuilKisin.aB (p := p) (OE E)), ← map_pow, hc', map_mul, mul_comm (BreuilKisin.aB _ c), mul_assoc,
        h2, mul_zero]
    simpa using ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := OE E)).pow n).mul_right_eq_zero.1 h3⟩
  have : Module.Free (OE E) (ExactSolutions H ρ a) := Module.free_of_finite_type_torsion_free'
  let B := Module.Free.chooseBasis (OE E) (ExactSolutions H ρ a)
  refine ⟨Module.Free.ChooseBasisIndex (OE E) (ExactSolutions H ρ a), inferInstance, fun j => (B j).1,
    fun j m => (B j).2 m, fun x hx => ⟨B.repr ⟨x, hx⟩, ?_⟩, fun c hc0 => ?_⟩
  · have := congrArg Subtype.val (B.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at this
    exact this.symm.trans (Finset.sum_congr rfl fun j _ => rfl)
  · have hli : LinearIndependent (OE E) (fun j => (B j : σ → BmaxPlusWithCoefficients p (OE E))) :=
      B.linearIndependent.map' (ExactSolutions H ρ a).subtype (Submodule.ker_subtype _)
    have h2 : ∑ j, c j • (B j : σ → BmaxPlusWithCoefficients p (OE E)) = 0 :=
      (Finset.sum_congr rfl fun j _ => rfl).trans hc0
    exact funext fun j => (Fintype.linearIndependent_iff.1 hli) c h2 j
end
end SolutionLatticeBasis
end SemistableCompatibility
end
section

open PadicHodge SemistableCompatibility.SolutionLatticeBasis

namespace SemistableCompatibility
namespace RelativeIntegralBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem integralMap_inc_ofId {E E' : PadicCoeffField p} (h : E ≤ E') (b : AmaxWithCoefficients p ℤ_[p]) :
    (mx (inc h)).M ((mx (Algebra.ofId ℤ_[p] (OE E))).M b) = (mx (Algebra.ofId ℤ_[p] (OE E'))).M b :=
  Mor.M_comp _ _ _ (fun a => (inc h).commutes a) (fun _ => rfl) b
theorem M_aM {E E' : PadicCoeffField p} (h : E ≤ E') (a : OE E) :
    (mx (inc h)).M (aM p _ (aR p _ a)) = aM p _ (aR p _ (inc h a)) := by
  rw [Mor.M_alg, Mor.morphism_map_coeff]; rfl

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem rel (E E' : PadicCoeffField p) (h : E ≤ E') [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] :
    ∃ (r : ℕ) (f : Fin r → OE E'),
      (∀ c : OE E', ∃ w : Fin r → OE E, c = ∑ j, inc h (w j) * f j) ∧
      (∀ w : Fin r → OE E, ∑ j, inc h (w j) * f j = 0 → w = 0) ∧
      (∀ z : AmaxWithCoefficients p (OE E'), ∃ w : Fin r → AmaxWithCoefficients p (OE E), z = ∑ j, aM p _ (aR p _ (f j)) * (mx (inc h)).M (w j)) ∧
      ∀ w : Fin r → AmaxWithCoefficients p (OE E), ∑ j, aM p _ (aR p _ (f j)) * (mx (inc h)).M (w j) = 0 → w = 0 := by
  classical
  let e := Module.finBasis ℤ_[p] (OE E)
  have hFE : BreuilKisin.T.FiniteFlatCoefficientCoordinates p (OE E) e := (BreuilKisin.fn p (OE E) ⟨inferInstance, inferInstance⟩).2 _ e
  have fin' : Module.Finite ℤ_[p] (OE E') := inferInstance
  have fr' : Module.Free ℤ_[p] (OE E') := inferInstance
  let alg : Algebra (OE E) (OE E') := (inc h).toRingHom.toAlgebra
  have hsm : ∀ (c : OE E) (x : OE E'), c • x = inc h c * x := fun c x => rfl
  have tower : IsScalarTower ℤ_[p] (OE E) (OE E') :=
    IsScalarTower.of_algebraMap_eq fun z => ((inc h).commutes z).symm
  have : Module.Finite (OE E) (OE E') := Module.Finite.of_restrictScalars_finite ℤ_[p] (OE E) (OE E')
  have hinj : Function.Injective (inc h) := Subalgebra.inclusion_injective _
  have : Module.IsTorsionFree (OE E) (OE E') := ⟨fun c hc x y hxy => by
    have hc0 : inc h c ≠ 0 := fun e => hc.ne_zero (hinj (by rw [e, map_zero]))
    exact mul_left_cancel₀ hc0 hxy⟩
  have := integers_isDiscreteValuationRing₂ E
  have : Module.Free (OE E) (OE E') := Module.free_of_finite_type_torsion_free'
  let f := Module.finBasis (OE E) (OE E')
  let g := (e.smulTower f).reindex finProdFinEquiv
  have hg : ∀ i j, g (finProdFinEquiv (i, j)) = inc h (e i) * f j := fun i j => by
    simp [g, Module.Basis.smulTower_apply, hsm]
  have hFE' : BreuilKisin.T.FiniteFlatCoefficientCoordinates p (OE E') g := (BreuilKisin.fn p (OE E') ⟨fin', fr'⟩).2 _ g
  have key : ∀ b : Fin (Module.finrank ℤ_[p] (OE E) * Module.finrank (OE E) (OE E')) → AmaxWithCoefficients p ℤ_[p],
      ∑ q, aM p _ (aR p _ (g q)) * (mx (Algebra.ofId ℤ_[p] (OE E'))).M (b q) =
      ∑ j, aM p _ (aR p _ (f j)) * (mx (inc h)).M
        (∑ i, aM p _ (aR p _ (e i)) * (mx (Algebra.ofId ℤ_[p] (OE E))).M (b (finProdFinEquiv (i, j)))) := by
    intro b
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg, map_mul, map_mul, map_mul, M_aM, integralMap_inc_ofId]; ring
  refine ⟨_, f, fun c => ⟨fun j => f.repr c j, ?_⟩, fun w hw => ?_, fun z => ?_, fun w hw => ?_⟩
  · conv_lhs => rw [← f.sum_repr c]
    simp [hsm]
  · have := (Fintype.linearIndependent_iff.1 f.linearIndependent) w (by simpa [hsm] using hw)
    exact funext this
  · obtain ⟨b, hb⟩ := hFE'.M.2 z
    exact ⟨_, hb.symm.trans (key b)⟩
  · choose b hb using fun j => hFE.M.2 (w j)
    have h0 := hFE'.M.1 (a₁ := fun q => b (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1)
      (a₂ := 0) (by
        simp only
        rw [key]
        simp only [Equiv.symm_apply_apply, hb, hw, Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero])
    funext j
    rw [← hb j]
    have : b j = 0 := funext fun i => by
      have := congrFun h0 (finProdFinEquiv (i, j)); simpa using this
    simp [this]
end
end RelativeIntegralBasis
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge SemistableCompatibility.UniformSmallnessBound SemistableCompatibility.ApproximateSolutionFiniteness SemistableCompatibility.ApproximateSolutionLimit SemistableCompatibility.SolutionLatticeBasis SemistableCompatibility.RelativeIntegralBasis

namespace SemistableCompatibility
namespace RelativeApproximateDecomposition
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E E' : PadicCoeffField p} (h : E ≤ E')

abbrev bx : BmaxPlusWithCoefficients p (OE E) →+* BmaxPlusWithCoefficients p (OE E') := (mx (inc h)).B
theorem bx_aB_eq_aB_inc (c : OE E) : bx h (BreuilKisin.aB _ c) = BreuilKisin.aB _ (inc h c) := by
  simp only [bx, BreuilKisin.aB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl
theorem bx_mB_eq_mB_mx (z : AmaxWithCoefficients p (OE E)) : bx h (mB p _ z) = mB p _ ((mx (inc h)).M z) := Mor.B_alg _ _
theorem primePowDivisible_baseChange {k : ℕ} {u : BmaxPlusWithCoefficients p (OE E)} (hu : IsPowMultipleOfAmax p _ k u) : IsPowMultipleOfAmax p _ k (bx h u) := by
  obtain ⟨z, rfl⟩ := hu
  exact ⟨(mx (inc h)).M z, by rw [map_mul, map_pow, map_natCast, bx_mB_eq_mB_mx]⟩
theorem gB_bx_comm (g : Γ p) (u : BmaxPlusWithCoefficients p (OE E)) : BreuilKisin.gB _ g (bx h u) = bx h (BreuilKisin.gB _ g u) := (coeffMap_galois_comm _ g u).symm
theorem fB_bx_comm (u : BmaxPlusWithCoefficients p (OE E)) : BreuilKisin.fB _ (bx h u) = bx h (BreuilKisin.fB _ u) := (coeffMap_frobenius_comm _ u).symm

variable {r : ℕ} {f : Fin r → OE E'}
  (hsurj : ∀ z : AmaxWithCoefficients p (OE E'), ∃ w : Fin r → AmaxWithCoefficients p (OE E),
    z = ∑ j, aM p _ (aR p _ (f j)) * (mx (inc h)).M (w j))
  (hinj : ∀ w : Fin r → AmaxWithCoefficients p (OE E), ∑ j, aM p _ (aR p _ (f j)) * (mx (inc h)).M (w j) = 0 → w = 0)

include hsurj hinj in
set_option maxHeartbeats 1000000 in
theorem primePowDivisible_relative_coords {m : ℕ} {u : Fin r → BmaxPlusWithCoefficients p (OE E)} (hu : ∀ j, IsPowMultipleOfAmax p _ 0 (u j))
    (hm : IsPowMultipleOfAmax p _ m (∑ j, BreuilKisin.aB _ (f j) * bx h (u j))) (j : Fin r) : IsPowMultipleOfAmax p _ m (u j) := by
  choose v hv using hu
  simp only [pow_zero, one_mul] at hv
  have e : ∑ j, BreuilKisin.aB _ (f j) * bx h (u j) = mB p _ (∑ j, aM p _ (aR p _ (f j)) * (mx (inc h)).M (v j)) := by
    simp only [map_sum, map_mul, hv, bx_mB_eq_mB_mx]; rfl
  rw [e] at hm
  set Zs := ∑ j, aM p _ (aR p _ (f j)) * (mx (inc h)).M (v j) with hZs
  obtain ⟨Z, hZ⟩ := (primePowDivisible_sub_iff_dvd (p := p) (A := OE E') (k := m) Zs 0).1 (by rw [map_zero, sub_zero]; exact hm)
  rw [sub_zero] at hZ
  obtain ⟨w, hw⟩ := hsurj Z
  obtain ⟨pm, hpm⟩ : ∃ pm : AmaxWithCoefficients p (OE E), pm = (p : AmaxWithCoefficients p (OE E)) ^ m := ⟨_, rfl⟩
  have hpm' : (mx (inc h)).M pm = (p : AmaxWithCoefficients p (OE E')) ^ m := by rw [hpm, map_pow, map_natCast]
  let u : Fin r → AmaxWithCoefficients p (OE E) := fun j => v j - pm * w j
  have hu : ∀ j, u j = v j - pm * w j := fun j => rfl
  have h0 : u = 0 := hinj u (by
    simp only [hu, map_sub, map_mul, hpm', mul_sub, Finset.sum_sub_distrib]
    rw [← hZs, hZ, hw, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by ring)
  have := congrFun h0 j
  rw [hu, Pi.zero_apply, sub_eq_zero] at this
  exact ⟨w j, by rw [hv j, this, hpm, map_mul, map_pow, map_natCast]⟩

include hsurj in
theorem rel_dec {x : BmaxPlusWithCoefficients p (OE E')} (hx : IsPowMultipleOfAmax p _ 0 x) :
    ∃ u : Fin r → BmaxPlusWithCoefficients p (OE E), (∀ j, IsPowMultipleOfAmax p _ 0 (u j)) ∧ x = ∑ j, BreuilKisin.aB _ (f j) * bx h (u j) := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, hw⟩ := hsurj z
  refine ⟨fun j => mB p _ (w j), fun j => ⟨w j, by simp⟩, ?_⟩
  rw [pow_zero, one_mul, hw]
  simp only [map_sum, map_mul, bx_mB_eq_mB_mx]; rfl

variable {σ : Type} [Fintype σ] {H : Subgroup (Γ p)} {ρ : Γ p → Matrix σ σ (OE E)} {a : OE E}

include hsurj hinj in
set_option maxHeartbeats 1000000 in
theorem approximateSolution_relativeCoordinates {m : ℕ} {u : Fin r → σ → BmaxPlusWithCoefficients p (OE E)} (hu : ∀ j s, IsPowMultipleOfAmax p _ 0 (u j s))
    (hres : ∀ g ∈ H, ∀ s, IsPowMultipleOfAmax p _ m ((((ρ g).map (inc h)).map (BreuilKisin.aB _) *ᵥ
      fun t => BreuilKisin.gB _ g (∑ j, BreuilKisin.aB _ (f j) * bx h (u j t))) s - ∑ j, BreuilKisin.aB _ (f j) * bx h (u j s)))
    (hphi : ∀ s, IsPowMultipleOfAmax p _ m (BreuilKisin.fB _ (∑ j, BreuilKisin.aB _ (f j) * bx h (u j s)) -
      BreuilKisin.aB _ (inc h a) * ∑ j, BreuilKisin.aB _ (f j) * bx h (u j s))) (j : Fin r) : IsApproximateSolution H ρ a m (u j) := by
  refine ⟨hu j, fun g hg s => ?_, fun s => ?_⟩
  · have hint : ∀ j, IsPowMultipleOfAmax p _ 0 (((ρ g).map (BreuilKisin.aB _) *ᵥ fun t => BreuilKisin.gB _ g (u j t)) s - u j s) :=
      fun j => primePowDivisible_sub (primePowDivisible_mulVec _ (fun t => primePowDivisible_galoisAction g (hu j t)) s) (hu j s)
    refine primePowDivisible_relative_coords h hsurj hinj hint ?_ j
    convert hres g hg s using 1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, map_sub, gB_bx_comm, bx_aB_eq_aB_inc,
      ApproximateSolutionFiniteness.galoisAction_apply_coeff, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring
  · have hint : ∀ j, IsPowMultipleOfAmax p _ 0 (BreuilKisin.fB _ (u j s) - BreuilKisin.aB _ a * u j s) :=
      fun j => primePowDivisible_sub (primePowDivisible_frobenius (hu j s)) (primePowDivisible_coeff_mul _ (hu j s))
    refine primePowDivisible_relative_coords h hsurj hinj hint ?_ j
    convert hphi s using 1
    simp only [map_sum, map_mul, map_sub, fB_bx_comm, bx_aB_eq_aB_inc, frobenius_apply_coeff, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
end
end RelativeApproximateDecomposition
end SemistableCompatibility
end
