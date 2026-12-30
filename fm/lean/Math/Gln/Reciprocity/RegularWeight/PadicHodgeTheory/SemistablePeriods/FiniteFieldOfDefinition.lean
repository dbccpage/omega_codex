import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisCrystallinePeriods
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Minors.OrthogonalIdempotentBasis
section

open scoped IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace SemistableCompatibility.FiniteFieldOfDefinition
variable {p : ℕ} [Fact p.Prime]

theorem fld_of {σ : Type} [Fintype σ] {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    {ρ : Γ p → Matrix σ σ (Qp p)} (hm : ∀ g ∈ H, ∀ h ∈ H, ρ (g * h) = ρ g * ρ h) (hc : ContinuousOn ρ H) :
    ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ H, ∀ s t, ρ g s t ∈ E := by
  let j : Qb →+* Qp p := (IsAlgClosed.lift : Qb →ₐ[ℚ] Qp p).toRingHom
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  have : Countable Qb := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb).trans (by simp))
  have hc' : Continuous fun g : H => ρ g := hc.domRestrict
  obtain ⟨y, h0, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun y : Qb => {g : H | ∀ a b, ρ g a b ∈ ℚ_[p]⟮j y⟯}) (fun y => by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hcl : IsClosed (ℚ_[p]⟮j y⟯ : Set (Qp p)) :=
        @Submodule.closed_of_finiteDimensional _ _ _ _ _ _ _ _ _ _ ℚ_[p]⟮j y⟯.toSubalgebra.toSubmodule
          (IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _))
      exact hcl.preimage (hc'.matrix_elem a b)) (Set.eq_univ_of_forall fun g => by
      obtain ⟨E, fd, hE⟩ := LarsenPink.fin_fld fun c : σ × σ => ρ g c.1 c.2
      obtain ⟨y, rfl⟩ := LarsenPink.cofinal j E
      exact Set.mem_iUnion.2 ⟨y, fun a b => hE (a, b)⟩)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : H => (fun g => x⁻¹ * g) ⁻¹' interior _)
    (fun x => isOpen_interior.preimage (by fun_prop))
    (fun g _ => Set.mem_iUnion.2 ⟨g * h0⁻¹, by simpa using hy⟩)
  obtain ⟨E, fd, hE⟩ := LarsenPink.fin_fld fun c : T × σ × σ => ρ c.1 c.2.1 c.2.2
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (j y))
  refine ⟨E ⊔ ℚ_[p]⟮j y⟯, inferInstance, fun g hg a b => ?_⟩
  obtain ⟨x, hx, h1⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ ⟨g, hg⟩))
  have h2 := interior_subset h1
  have e : ρ g = ρ x * ρ (x⁻¹ * ⟨g, hg⟩ : H) := by
    rw [← hm _ x.2 _ (Subtype.prop _)]; simp
  rw [e, Matrix.mul_apply]
  exact sum_mem fun c _ => mul_mem ((le_sup_left : E ≤ _) (hE (⟨x, hx⟩, a, c)))
    ((le_sup_right : _ ≤ E ⊔ _) (h2 c b))

end SemistableCompatibility.FiniteFieldOfDefinition
end
section

open Ideal
open scoped Nat
open PadicHodge PadicHodge.Z PadicHodge.G

namespace SemistableCompatibility
noncomputable section
namespace PeriodRingLogarithm
variable {p : ℕ} [Fact p.Prime]

def IsLogOnePlusAmax (x y : AmaxWithCoefficients p ℤ_[p]) : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ s : AmaxWithCoefficients p ℤ_[p], (N ! : AmaxWithCoefficients p ℤ_[p]) * s = TruncatedLogSeries N x ∧
    (p : AmaxWithCoefficients p ℤ_[p]) ^ k ∣ y - s

theorem factorial_dvd_p_pow_amax (N : ℕ) : ∃ c : AmaxWithCoefficients p ℤ_[p], (N ! : AmaxWithCoefficients p ℤ_[p]) * c = p ^ N := by
  obtain ⟨c, hc⟩ := exists_pow_div_factorial (p := p) N
  exact ⟨zM p ℤ_[p] c, by simpa using congrArg (zM p ℤ_[p]) hc⟩

theorem factorial_mul_left_cancel {N : ℕ} {a b : AmaxWithCoefficients p ℤ_[p]} (h : (N ! : AmaxWithCoefficients p ℤ_[p]) * a = N ! * b) : a = b := by
  obtain ⟨c, hc⟩ := factorial_dvd_p_pow_amax (p := p) N
  refine amax_p_pow_mul_cancel (n := N) ?_
  rw [← hc]; linear_combination c * h

theorem ex_lm {x X : AmaxWithCoefficients p ℤ_[p]} (hX : x = (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 * X) : ∃ y, IsLogOnePlusAmax x y := by
  have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
  choose c hc using exists_succ_mul_eq_p_pow (p := p)
  let s : ℕ → AmaxWithCoefficients p ℤ_[p] := fun N =>
    ∑ n ∈ Finset.range N, (-1) ^ n * zM p ℤ_[p] (c n) * (p : AmaxWithCoefficients p ℤ_[p]) ^ (n + 2) * X ^ (n + 1)
  have hs : ∀ N, (N ! : AmaxWithCoefficients p ℤ_[p]) * s N = TruncatedLogSeries N x := fun N => by
    simp only [s, TruncatedLogSeries, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h1 := congrArg (zM p ℤ_[p]) (hc n)
    have h2 := congrArg (Nat.cast : ℕ → AmaxWithCoefficients p ℤ_[p])
      (Nat.div_mul_cancel (Nat.dvd_factorial n.succ_pos (Finset.mem_range.1 hn)))
    simp only [map_mul, map_add, map_natCast, map_pow, map_one] at h1
    push_cast at h2
    rw [hX, ← h2]
    linear_combination ((N ! / (n + 1) : ℕ) : AmaxWithCoefficients p ℤ_[p]) * (-1) ^ n * (p : AmaxWithCoefficients p ℤ_[p]) ^ (n + 2) *
      X ^ (n + 1) * h1
  have d : ∀ M N, M ≤ N → (p : AmaxWithCoefficients p ℤ_[p]) ^ M ∣ s N - s M := fun M N h => by
    induction N, h using Nat.le_induction with
    | base => simp
    | succ N h ih =>
      simp only [s, Finset.sum_range_succ, add_sub_right_comm] at ih ⊢
      refine dvd_add ih ?_
      have : (p : AmaxWithCoefficients p ℤ_[p]) ^ M ∣ (p : AmaxWithCoefficients p ℤ_[p]) ^ (N + 2) := pow_dvd_pow _ (by omega)
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left this _) _
  obtain ⟨y, hy⟩ := prec_dvd (p : AmaxWithCoefficients p ℤ_[p]) s fun n => d n (n + 1) n.le_succ
  exact ⟨y, fun k => ⟨k, fun N hN => ⟨s N, hs N, by simpa using dvd_sub (hy k) (d k N hN)⟩⟩⟩

theorem lm_uniq {x y y' : AmaxWithCoefficients p ℤ_[p]} (h : IsLogOnePlusAmax x y) (h' : IsLogOnePlusAmax x y') : y = y' := by
  refine sub_eq_zero.1 (M_haus fun k => ?_)
  obtain ⟨N₀, h1⟩ := h k
  obtain ⟨N₁, h2⟩ := h' k
  obtain ⟨s, e1, d1⟩ := h1 (N₀ + N₁) (by omega)
  obtain ⟨s', e2, d2⟩ := h2 (N₀ + N₁) (by omega)
  rw [factorial_mul_left_cancel (e1.trans e2.symm)] at d1
  simpa using dvd_sub d1 d2

theorem lm_map (f : AmaxWithCoefficients p ℤ_[p] →+* AmaxWithCoefficients p ℤ_[p]) {x y : AmaxWithCoefficients p ℤ_[p]} (h : IsLogOnePlusAmax x y) : IsLogOnePlusAmax (f x) (f y) :=
  fun k => (h k).imp fun _ h1 N hN => (h1 N hN).elim fun s ⟨e1, d1⟩ =>
    ⟨f s, by rw [← map_truncatedLogSeries, ← e1, map_mul, map_natCast], by simpa using map_dvd f d1⟩

theorem lm_zero : IsLogOnePlusAmax (0 : AmaxWithCoefficients p ℤ_[p]) 0 :=
  fun _ => ⟨0, fun _ _ => ⟨0, by rw [LS_apply_zero, mul_zero], by simp⟩⟩

theorem dom_M : IsDomain (AmaxWithCoefficients p ℤ_[p]) := (amax_to_bmaxPlus_injective (p := p) (A := ℤ_[p])).isDomain _
theorem charZero_amax : CharZero (AmaxWithCoefficients p ℤ_[p]) := by
  have : CharZero (BdRPlus p) := (thD p).charZero
  have : CharZero (B0 p) := (ιp (p := p)).charZero
  exact (mB p ℤ_[p]).charZero

theorem lm_add {x x' y y' : AmaxWithCoefficients p ℤ_[p]} (h : IsLogOnePlusAmax x y) (h' : IsLogOnePlusAmax x' y')
    (hx : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ x) (hx' : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ x') :
    IsLogOnePlusAmax (x + x' + x * x') (y + y') := by
  have := dom_M (p := p)
  have := charZero_amax (p := p)
  intro k
  obtain ⟨N₀, h1⟩ := h k
  obtain ⟨N₁, h2⟩ := h' k
  refine ⟨N₀ + N₁ + k, fun N hN => ?_⟩
  obtain ⟨s, e1, d1⟩ := h1 N (by omega)
  obtain ⟨s', e2, d2⟩ := h2 N (by omega)
  have h3 := LS_add_add_mul_sub_mem_pow (span {(p : AmaxWithCoefficients p ℤ_[p]) ^ 2}) N (mem_span_singleton.2 hx) (mem_span_singleton.2 hx')
  rw [span_singleton_pow, mem_span_singleton] at h3
  obtain ⟨d, hd⟩ := h3
  obtain ⟨c, hc⟩ := factorial_dvd_p_pow_amax (p := p) N
  refine ⟨s + s' + c * (p : AmaxWithCoefficients p ℤ_[p]) ^ (N + 2) * d, ?_, ?_⟩
  · rw [mul_add, mul_add, e1, e2, ← mul_assoc, ← mul_assoc, hc]
    linear_combination -hd
  · have : (p : AmaxWithCoefficients p ℤ_[p]) ^ k ∣ c * (p : AmaxWithCoefficients p ℤ_[p]) ^ (N + 2) * d :=
      ((pow_dvd_pow _ (by omega)).mul_left c).mul_right d
    convert dvd_sub (dvd_add d1 d2) this using 1
    ring

theorem lm_pow {x y : AmaxWithCoefficients p ℤ_[p]} (h : IsLogOnePlusAmax x y) (hx : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ x) (n : ℕ) :
    IsLogOnePlusAmax ((1 + x) ^ n - 1) ((n : AmaxWithCoefficients p ℤ_[p]) * y) := by
  induction n with
  | zero => simpa using lm_zero (p := p)
  | succ n ih =>
    have h1 : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ (1 + x) ^ n - 1 := by
      exact hx.trans (by simpa using sub_dvd_pow_sub_pow (1 + x) 1 n)
    have := lm_add ih h h1 hx
    convert this using 1
    · ring
    · push_cast; ring

theorem isLogOnePlusAmax_map_teichmuller_sub_one {e : Fl p} (h : e.untilt = 1) :
    IsLogOnePlusAmax (aM p ℤ_[p] (iR p ℤ_[p] (tm e - 1))) (cM p ℤ_[p] (logT e)) := by
  intro k
  obtain ⟨s, hs, -⟩ := ex_sq (theta_teichmuller_sub_one h)
  refine ⟨p ^ k, fun N hN => ⟨cM p ℤ_[p] (cc p (s N)), ?_, ?_⟩⟩
  · have h5 := congrArg (fun y => cM p ℤ_[p] (cc p y)) (hs N)
    simp only [map_mul, map_natCast] at h5
    rw [h5, show cM p ℤ_[p] (cc p (ac p _)) = _ from cM_alg _, ← map_truncatedLogSeries, ← map_truncatedLogSeries]
  · simpa using map_dvd (cM p ℤ_[p]) ((isLog_logTeichmuller h).spec h hN (hs N))

end PeriodRingLogarithm
end
end SemistableCompatibility
end
section

open Ideal
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin

namespace SemistableCompatibility
noncomputable section
namespace TeichmullerPowerCongruence
variable {p : ℕ} [Fact p.Prime]

theorem nq (x : Qp p) : ‖((x : Qp p) : ℂ_[p])‖ = ‖x‖ := by simp

theorem norm_p_eq_norm_p_padicComplex : ‖((p : ℕ) : Qp p)‖ = ‖(p : ℂ_[p])‖ := by
  rw [← nq]; simp

theorem ex_e {K : PadicCoeffField p} {π : Qp p} (h : IsUnif K π) : ∃ e : ℕ, 0 < e ∧ ‖π‖ ^ e = ‖((p : ℕ) : Qp p)‖ := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hp0 : 0 < ‖((p : ℕ) : Qp p)‖ := by rw [norm_p_eq_norm_p_padicComplex]; exact norm_p_padicComplex_pos
  have hp1 : ‖((p : ℕ) : Qp p)‖ < 1 := by rw [norm_p_eq_norm_p_padicComplex]; exact norm_p_lt
  have hπ : 0 < ‖π‖ := norm_pos_iff.2 h1
  have hex : ∃ n : ℕ, ‖π‖ ^ n < ‖((p : ℕ) : Qp p)‖ := exists_pow_lt_of_lt_one hp0 h2
  set n := Nat.find hex with hn
  have a1 : ‖π‖ ^ n < ‖((p : ℕ) : Qp p)‖ := Nat.find_spec hex
  have n0 : n ≠ 0 := fun e => by rw [e, pow_zero] at a1; linarith
  obtain ⟨e, he⟩ : ∃ e, n = e + 1 := ⟨n - 1, by omega⟩
  have a2 : ¬ ‖π‖ ^ e < ‖((p : ℕ) : Qp p)‖ := Nat.find_min hex (show e < Nat.find hex by omega)
  rw [he] at a1
  have hK : ((p : ℕ) : Qp p) / π ^ e ∈ K :=
    div_mem (natCast_mem K p) (pow_mem h0 e)
  have hn' : ‖((p : ℕ) : Qp p) / π ^ e‖ = ‖((p : ℕ) : Qp p)‖ / ‖π‖ ^ e := by rw [norm_div, norm_pow]
  have hpe : 0 < ‖π‖ ^ e := pow_pos hπ e
  have a3 : ‖((p : ℕ) : Qp p)‖ = ‖π‖ ^ e := by
    by_contra hne
    have lt : ‖((p : ℕ) : Qp p) / π ^ e‖ < 1 := by
      rw [hn', div_lt_one hpe]; exact lt_of_le_of_ne (not_lt.1 a2) hne
    have := h3 _ hK lt
    rw [hn', div_le_iff₀ hpe, ← pow_succ'] at this
    linarith
  refine ⟨e, Nat.pos_of_ne_zero fun e0 => ?_, a3.symm⟩
  rw [e0, pow_zero] at a3; linarith

theorem ex_w {K : PadicCoeffField p} {u : Fl p} (hu : Un K u) :
    ∃ (e : ℕ) (w : Fl p), 0 < e ∧ pb p = u ^ e * w ∧ nF w = 1 ∧ u ≠ 0 := by
  obtain ⟨-, π, hπ, hu⟩ := hu
  obtain ⟨e, he, he'⟩ := ex_e hπ
  have h1 : nF u = ‖π‖ := by rw [nF, hu, nq]
  have h2 : nF (pb p) = ‖((p : ℕ) : Qp p)‖ := by rw [norm_p_eq_norm_p_padicComplex]; simp [nF, untilt_pb_eq_p]
  have h3 : nF (u ^ e) = nF (pb p) := by rw [tiltNorm_pow₃, h1, he', h2]
  obtain ⟨w, hw⟩ := (tilt_dvd_iff_nF_le (u ^ e) (pb p)).2 h3.ge
  have h4 : 0 < nF (pb p) := by rw [h2, norm_p_eq_norm_p_padicComplex]; exact norm_p_padicComplex_pos
  refine ⟨e, w, he, hw, ?_, fun h0 => ?_⟩
  · have := congrArg nF hw
    rw [tiltNorm_mul₂, h3] at this
    exact (mul_eq_left₀ h4.ne').1 this.symm
  · rw [h0, zero_pow he.ne', zero_mul] at hw
    rw [hw, tiltNorm_zero] at h4; exact lt_irrefl _ h4

theorem exists_galois_eq_mul_untilt_eq_one {K : PadicCoeffField p} {u : Fl p} (hu : Un K u) {g : Γ p} (hg : g ∈ K.fixingSubgroup) :
    ∃ k : Fl p, σF g u = k * u ∧ k.untilt = 1 := by
  obtain ⟨-, π, ⟨h0, h1, -⟩, hu⟩ := hu
  have hgπ : g π = π := hg ⟨π, h0⟩
  have e1 : ((σF g u).untilt : ℂ_[p]) = π := by
    rw [untilt_σF]; change σC g ((u.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = _; rw [hu, σC_coe, hgπ]
  obtain ⟨k, hk⟩ := (tilt_dvd_iff_nF_le u (σF g u)).2 (by rw [nF, nF, e1, hu])
  refine ⟨k, by rw [hk, mul_comm], Subtype.ext ?_⟩
  have e2 := congrArg (fun x : Fl p => ((x.untilt : PadicComplexIntegers₃ p) : ℂ_[p])) hk
  simp only [map_mul] at e2
  rw [e1] at e2
  have e3 : ((u.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) * ((k.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = π := by
    rw [← MulMemClass.coe_mul]; exact e2.symm
  rw [hu] at e3
  have hπ : ((π : Qp p) : ℂ_[p]) ≠ 0 := by simpa using h1
  rw [OneMemClass.coe_one]
  exact (mul_eq_left₀ hπ).1 e3

theorem J_pow {x : Fl p} (h : tm x - 1 ∈ J0 p) (n : ℕ) : tm (x ^ n) - 1 ∈ J0 p := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (tm x) 1 n
  rw [tiltTeichmuller_pow, show tm x ^ n - 1 = tm x ^ n - 1 ^ n by rw [one_pow], hc]
  exact mul_mem_right _ _ h

theorem p2_dvd {x : Fl p} (h : tm x - 1 ∈ J0 p) (n : ℕ) :
    (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ aM p ℤ_[p] (iR p ℤ_[p] (tm (x ^ (n * p)) - 1)) := by
  obtain ⟨α, hα⟩ := iM_dvd (A := ℤ_[p]) (J_pow h n)
  have h1 : (p : AmaxWithCoefficients p ℤ_[p]) ∣ aM p ℤ_[p] (iR p ℤ_[p] (tm (x ^ n))) - 1 := ⟨α, by simpa using hα⟩
  have := dvd_sub_pow_of_dvd_sub h1 1
  rw [pow_mul, tiltTeichmuller_pow]
  simpa using this

theorem J_one {x : Fl p} (h : x.untilt = 1) : tm x - 1 ∈ J0 p := mem_sup_right (theta_teichmuller_sub_one h)

theorem exists_tm_pow_sub_one_mem_J0 {w : Fl p} (hw : nF w = 1) : ∃ n : ℕ, 0 < n ∧ tm (w ^ n) - 1 ∈ J0 p := by
  obtain ⟨h1, f, hf, hr⟩ := pi0_spec (p := p) w
  set r := pi0 p w with hrdef
  have hr1 : nF r = 1 := by
    refine le_antisymm (tiltNorm_le_one₃ _) ?_
    have := tiltNorm_add_le_max (w - r) r
    rw [sub_add_cancel, hw] at this
    rcases le_max_iff.1 this with h | h
    · linarith
    · exact h
  have hr0 : r ≠ 0 := fun h => by rw [h, tiltNorm_zero] at hr1; exact zero_ne_one hr1
  have hq : 0 < p ^ f - 1 := by
    have := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt; omega
  have hrq : r ^ (p ^ f - 1) = 1 := by
    refine mul_right_cancel₀ hr0 ?_
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hr, one_mul]
  have hd : nF (w ^ (p ^ f - 1) - 1) < 1 := by
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow w r (p ^ f - 1)
    rw [hrq] at hc
    rw [hc, tiltNorm_mul₂]
    exact mul_lt_one_of_nonneg_of_lt_one_left (tiltNorm_nonneg₄ _) h1 (tiltNorm_le_one₃ _)
  obtain ⟨N, hN⟩ := exists_pb_dvd_pow_of_nF_lt_one hd
  refine ⟨(p ^ f - 1) * p ^ N, Nat.mul_pos hq (pow_pos (Fact.out : p.Prime).pos N), ?_⟩
  rw [mem_J, map_sub, coeffZero_teichmuller, map_one, pow_mul]
  have e : (w ^ (p ^ f - 1)) ^ p ^ N - 1 = (w ^ (p ^ f - 1) - 1) ^ p ^ N := by
    rw [sub_pow_char_pow, one_pow]
  rw [e]
  exact hN.trans (pow_dvd_pow _ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)

end TeichmullerPowerCongruence
end
end SemistableCompatibility
end
section

open Ideal
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin

namespace SemistableCompatibility
open PeriodRingLogarithm TeichmullerPowerCongruence
noncomputable section
namespace TeichmullerLogExistence
variable {p : ℕ} [Fact p.Prime]

theorem mapAmax_apply_ainf (m : Mor p ℤ_[p] ℤ_[p]) (a : Ainf p) :
    m.M (aM p ℤ_[p] (iR p ℤ_[p] a)) = aM p ℤ_[p] (iR p ℤ_[p] (m.f a)) := by
  rw [Mor.M_alg, Mor.morphism_map_ainf]

abbrev tmM (x : Fl p) : AmaxWithCoefficients p ℤ_[p] := aM p ℤ_[p] (iR p ℤ_[p] (tm x))

theorem amax_map_teichmuller_sub_one (x : Fl p) : aM p ℤ_[p] (iR p ℤ_[p] (tm x - 1)) = tmM x - 1 := by simp [tmM]

theorem isLogOnePlusAmax_teichmuller_sub_one {x : Fl p} (h : x.untilt = 1) : IsLogOnePlusAmax (tmM x - 1) (cM p ℤ_[p] (logT x)) := by
  rw [← amax_map_teichmuller_sub_one]; exact isLogOnePlusAmax_map_teichmuller_sub_one h

theorem ex_y {K : PadicCoeffField p} {u : Fl p} (hu : Un K u) : ∃ (e m : ℕ) (y : AmaxWithCoefficients p ℤ_[p]), 0 < e ∧ 0 < m ∧
    (mφ p ℤ_[p]).M y = p * y ∧ ∀ g ∈ K.fixingSubgroup, ∀ k : Fl p, σF g u = k * u → k.untilt = 1 →
      (mσ ℤ_[p] g).M y = y + m * cM p ℤ_[p] (logT (kummerCocycle₃ g)) - (e * m : ℕ) * cM p ℤ_[p] (logT k) := by
  obtain ⟨e, w, he, hpb, hw, hu0⟩ := ex_w hu
  obtain ⟨n, hn, hJ⟩ := exists_tm_pow_sub_one_mem_J0 hw
  set m := n * p with hm
  have hm0 : 0 < m := Nat.mul_pos hn (Fact.out : p.Prime).pos
  have hd : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ tmM (w ^ m) - 1 := by
    have := p2_dvd hJ 1
    rw [← pow_mul, one_mul, amax_map_teichmuller_sub_one] at this; exact this
  obtain ⟨X, hX⟩ := hd
  obtain ⟨y, hy⟩ := ex_lm hX
  have hd : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ tmM (w ^ m) - 1 := ⟨X, hX⟩
  refine ⟨e, m, y, he, hm0, ?_, fun g hg k hk hk1 => ?_⟩
  · have h1 := lm_map (mφ p ℤ_[p]).M hy
    have h2 := lm_pow hy hd p
    rw [map_sub, map_one, mapAmax_apply_ainf, show (mφ p ℤ_[p]).f (tm (w ^ m)) = tm ((w ^ m) ^ p) from frobenius_teichmuller_ainf₂ _,
      tiltTeichmuller_pow, map_pow, map_pow] at h1
    rw [add_sub_cancel] at h2
    exact lm_uniq h1 h2
  · have e1 : kummerCocycle₃ g * w = k ^ e * σF g w := by
      have h3 := (galois_pb_eq_kum_mul_and_untilt_kum g).1
      rw [hpb, map_mul, map_pow, hk] at h3
      refine mul_left_cancel₀ (pow_ne_zero e hu0) ?_
      linear_combination -h3
    have e2 : tmM ((k ^ e) ^ m) * tmM (σF g (w ^ m)) = tmM (kummerCocycle₃ g ^ m) * tmM (w ^ m) := by
      have : (k ^ e) ^ m * σF g (w ^ m) = kummerCocycle₃ g ^ m * w ^ m := by rw [map_pow, ← mul_pow, ← mul_pow, e1]
      simp only [tmM, ← map_mul, this]
    have h1 := lm_map (mσ ℤ_[p] g).M hy
    rw [map_sub, map_one, mapAmax_apply_ainf, show (mσ ℤ_[p] g).f (tm (w ^ m)) = tm (σF g (w ^ m)) from galois_teichmuller_ainf g _] at h1
    have hk' : ((k ^ e) ^ m).untilt = 1 := by simp [hk1]
    have hg' : (kummerCocycle₃ g ^ m).untilt = 1 := by simp [(galois_pb_eq_kum_mul_and_untilt_kum g).2]
    have d1 : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ tmM ((k ^ e) ^ m) - 1 := by
      have := p2_dvd (J_one (p := p) (x := k ^ e) (by simp [hk1])) n
      rwa [amax_map_teichmuller_sub_one] at this
    have d2 : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ tmM (kummerCocycle₃ g ^ m) - 1 := by
      have := p2_dvd (J_one (galois_pb_eq_kum_mul_and_untilt_kum g).2) n
      rwa [amax_map_teichmuller_sub_one] at this
    have d3 : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ tmM (σF g (w ^ m)) - 1 := by
      have := map_dvd (mσ ℤ_[p] g).M hd
      rwa [map_pow, map_natCast, map_sub, map_one, mapAmax_apply_ainf,
        show (mσ ℤ_[p] g).f (tm (w ^ m)) = tm (σF g (w ^ m)) from galois_teichmuller_ainf g _] at this
    have A1 := lm_add (isLogOnePlusAmax_teichmuller_sub_one hk') h1 d1 d3
    have A2 := lm_add (isLogOnePlusAmax_teichmuller_sub_one hg') hy d2 hd
    have E : tmM ((k ^ e) ^ m) - 1 + (tmM (σF g (w ^ m)) - 1) + (tmM ((k ^ e) ^ m) - 1) * (tmM (σF g (w ^ m)) - 1) =
        tmM (kummerCocycle₃ g ^ m) - 1 + (tmM (w ^ m) - 1) + (tmM (kummerCocycle₃ g ^ m) - 1) * (tmM (w ^ m) - 1) := by
      linear_combination e2
    rw [E] at A1
    have := lm_uniq A1 A2
    rw [logTeichmuller_pow (show (k ^ e).untilt = 1 by simp [hk1]), logTeichmuller_pow hk1, logTeichmuller_pow (galois_pb_eq_kum_mul_and_untilt_kum g).2] at this
    simp only [map_mul, map_natCast] at this
    push_cast
    linear_combination this

theorem ex_lam {K : PadicCoeffField p} {u : Fl p} (hu : Un K u) : ∃ (lam : B0 p) (e : ℕ), 0 < e ∧
    fB ℤ_[p] lam = p * lam ∧ ∀ g ∈ K.fixingSubgroup, ∀ k : Fl p, σF g u = k * u → k.untilt = 1 →
      gB ℤ_[p] g lam = lam + cK g - (e : B0 p) * mB p ℤ_[p] (cM p ℤ_[p] (logT k)) := by
  obtain ⟨e, m, y, he, hm0, h1, h2⟩ := ex_y hu
  have hq : padicToBmaxPlus ((m : ℚ_[p])⁻¹) * (m : B0 p) = 1 := by
    rw [← map_natCast padicToBmaxPlus, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hm0.ne'), map_one]
  refine ⟨padicToBmaxPlus ((m : ℚ_[p])⁻¹) * mB p ℤ_[p] y, e, he, ?_, fun g hg k hk hk1 => ?_⟩
  · rw [map_mul, mor_q, Mor.B_alg, h1, map_mul, map_natCast]; ring
  · rw [map_mul, mor_q, Mor.B_alg, h2 g hg k hk hk1, cK]
    simp only [map_sub, map_add, map_mul, map_natCast]
    push_cast
    linear_combination (mB p ℤ_[p] (cM p ℤ_[p] (logT (kummerCocycle₃ g))) - (e : B0 p) * mB p ℤ_[p] (cM p ℤ_[p] (logT k))) * hq

end TeichmullerLogExistence
end
end SemistableCompatibility
end
section

open Ideal
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin

namespace SemistableCompatibility
noncomputable section
namespace KummerCocycleNotCoboundary
open TeichmullerPowerCongruence TeichmullerLogExistence
variable {p : ℕ} [Fact p.Prime]

theorem log_t {k : Fl p} (h : k.untilt = 1) :
    ∃ a : ℤ_[p], mB p ℤ_[p] (cM p ℤ_[p] (logT k)) = W.zB p ℤ_[p] a * tB p ℤ_[p] := by
  obtain ⟨a, ha⟩ := exists_padicInt_untilt_rt_eq_ep_pow k h
  exact ⟨a, by rw [logTeichmuller_eq_padicInt_mul_t a ha, map_mul, map_mul, cM_alg, tB]; rfl⟩

theorem not_forall_gB_eq_add_cK {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] (lam : B0 p)
    (h : ∀ g ∈ K.fixingSubgroup, gB ℤ_[p] g lam = lam + cK g) : False := by
  have h0 := eq_zero_of_invariant_of_add_mul_cK_eq_via_kummer (U := K.fixingSubgroup) K.fixingSubgroup_isOpen (b := 1) (b' := W.bT p _ (-lam))
    (fun g _ => map_one _) (fun g hg => by
      rw [W.σT_b, one_mul, ← map_add, map_neg, h g hg]; congr 1; ring)
  exact one_ne_zero h0

theorem cl5 {K : PadicCoeffField p} {u : Fl p} (hu : Un K u) (lam : B0 p) (e : ℕ) (he : 0 < e)
    (hl : ∀ g ∈ K.fixingSubgroup, ∀ k : Fl p, σF g u = k * u → k.untilt = 1 →
      gB ℤ_[p] g lam = lam + cK g - (e : B0 p) * mB p ℤ_[p] (cM p ℤ_[p] (logT k))) :
    ∃ τ ∈ K.fixingSubgroup, ∃ (k : ℕ) (z : ℤ_[p]), z ≠ 0 ∧
      (p : B0 p) ^ k * (cK τ - (gB ℤ_[p] τ lam - lam)) = W.zB p ℤ_[p] z * tB p ℤ_[p] := by
  have := hu.1
  by_contra hc
  push Not at hc
  refine not_forall_gB_eq_add_cK (K := K) lam fun g hg => ?_
  obtain ⟨k, hk, hk1⟩ := exists_galois_eq_mul_untilt_eq_one hu hg
  obtain ⟨a, ha⟩ := log_t hk1
  have E : (p : B0 p) ^ 0 * (cK g - (gB ℤ_[p] g lam - lam)) = W.zB p ℤ_[p] ((e : ℤ_[p]) * a) * tB p ℤ_[p] := by
    rw [hl g hg k hk hk1, map_mul, map_natCast, mul_assoc, ← ha]; ring
  by_cases hz : (e : ℤ_[p]) * a = 0
  · have ha0 : a = 0 := (mul_eq_zero.1 hz).resolve_left (by exact_mod_cast he.ne')
    rw [hl g hg k hk hk1, ha, ha0, map_zero]; ring
  · exact absurd E (hc g hg 0 _ hz)

end KummerCocycleNotCoboundary
end
end SemistableCompatibility
end
section

open Ideal
open scoped Nat
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin

namespace SemistableCompatibility
noncomputable section
namespace UniformiserLogCocycle
variable {p : ℕ} [Fact p.Prime]

def xu (u : Fl p) (π : Qp p) : BdRPlus p := aD p (tm u) * fD p π⁻¹ - 1

theorem xB_dvd_xu {u : Fl p} {π : Qp p} (h0 : π ≠ 0) (hu : ((u.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = π) : xiBdRPlus p ∣ xu u π := by
  refine (thetaBdR_eq_zero_iff_xi_dvd _).1 ?_
  have e1 : thD p (aD p (tm u)) = π := by rw [thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂]; exact hu
  have e2 : ((π : Qp p) : ℂ_[p]) * ((π⁻¹ : Qp p) : ℂ_[p]) = 1 := by
    rw [← UniformSpace.Completion.coe_mul, mul_inv_cancel₀ h0]; rfl
  rw [xu, map_sub, map_mul, e1, thetaBdR_algClosureToBdRPlus, map_one, e2, sub_self]

theorem galois_apply_xu {K : PadicCoeffField p} {u : Fl p} {π : Qp p} (hπ : π ∈ K) {g : Γ p} (hg : g ∈ K.fixingSubgroup) {k : Fl p}
    (hk : σF g u = k * u) : σDp g (xu u π) = aD p (tm k - 1) + xu u π + aD p (tm k - 1) * xu u π := by
  have hgπ : g π⁻¹ = π⁻¹ := by rw [map_inv₀, show g π = π from hg ⟨π, hπ⟩]
  simp only [xu, map_sub, map_mul, map_one, galois_ainfToBdRPlus, galois_algClosureToBdRPlus, hgπ]
  rw [show σA g (tm u) = tm (σF g u) from galois_teichmuller_ainf g u, hk, tiltTeichmuller_mul, map_mul]
  ring

theorem exists_log_bdr_galois_eq_add_log {K : PadicCoeffField p} {u : Fl p} {π : Qp p} (hπ : π ∈ K) (h0 : π ≠ 0)
    (hu : ((u.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = π) : ∃ l : BdRPlus p, (∀ N, xiBdRPlus p ^ (N + 1) ∣ l - sL N (xu u π)) ∧
      ∀ g ∈ K.fixingSubgroup, ∀ k : Fl p, σF g u = k * u → k.untilt = 1 →
        σDp g l = l + ιp (mB p ℤ_[p] (cM p ℤ_[p] (logT k))) := by
  have hx := xB_dvd_xu h0 hu
  obtain ⟨l, hl⟩ := prec_dvd (xiBdRPlus p) (fun N => sL N (xu u π)) fun N =>
    (pow_dvd_pow _ N.le_succ).trans (sL_dvd hx N.le_succ)
  have h : ∀ N, xiBdRPlus p ^ (N + 1) ∣ l - sL N (xu u π) := fun N => by
    simpa using dvd_add (hl (N + 1)) (sL_dvd hx N.le_succ)
  refine ⟨l, h, fun g hg k hk hk1 => sub_eq_zero.1 (haus_dvd (xiBdRPlus p) fun N =>
    (pow_dvd_pow _ N.le_succ).trans ?_)⟩
  have : CharZero (BdRPlus p) := (thD p).charZero
  have h1 := (pow_dvd_pow_of_dvd (σDp_xi g) _).trans (map_pow (σDp g) _ _ ▸ map_dvd (σDp g) (h N))
  have h2 := (mem_span_singleton_pow_iff_pow_dvd.1 (LS_add_add_mul_sub_mem_pow (span {xiBdRPlus p}) N (mem_span_singleton.2 (map_dvd (aD p) ((xi_dvd _).2
    (theta_teichmuller_sub_one hk1)))) (mem_span_singleton.2 hx))).mul_left (qD p (N ! : ℚ_[p])⁻¹)
  rw [map_sub, sL, map_mul, galois_padicToBdRPlus, map_truncatedLogSeries, galois_apply_xu hπ hg hk] at h1
  have := dvd_sub (dvd_sub (dvd_add h1 h2) (h N)) (log_D hk1 N)
  convert this using 1
  simp only [sL]; ring

end UniformiserLogCocycle
end
end SemistableCompatibility
end
section

open Ideal
open scoped Nat
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin

namespace SemistableCompatibility
noncomputable section
namespace PeriodApproximation
variable {p : ℕ} [Fact p.Prime]

theorem w0 (K : PadicCoeffField p) : (0 : Ainf p) ∈ WittResidueFieldSet K := fun i => by
  rw [WittVector.zero_coeff]
  exact ⟨⟨1, one_pos, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩, fun g _ => map_zero _⟩

theorem w1 (K : PadicCoeffField p) : (1 : Ainf p) ∈ WittResidueFieldSet K := fun i => by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [WittVector.one_coeff_zero]
    exact ⟨⟨1, one_pos, one_pow _⟩, fun g _ => map_one _⟩
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hi]
    exact ⟨⟨1, one_pos, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩, fun g _ => map_zero _⟩

theorem tm_mem_Sfr (K : PadicCoeffField p) (u : Fl p) : tm u ∈ Sfr K u := by
  refine ⟨fun i => if i = 1 then 1 else 0, fun i => by dsimp only; split_ifs; exacts [w1 K, w0 K], fun N => ?_⟩
  rcases N with _ | _ | N
  · rw [pow_zero]; exact one_dvd _
  · dsimp only; rw [Finset.sum_range_one, if_neg zero_ne_one, zero_mul, sub_zero, zero_add, pow_one]
  · have e : ∑ i ∈ Finset.range (N + 2), (if i = 1 then (1 : Ainf p) else 0) * tm u ^ i = tm u := by
      rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.2 (by omega)) fun i _ hi => by rw [if_neg hi, zero_mul],
        if_pos rfl, one_mul, pow_one]
    dsimp only; rw [e, sub_self]; exact dvd_zero _

def BreuilKisinApproximable (K : PadicCoeffField p) (u : Fl p) (h : ℕ) : Set (BdRPlus p) :=
  {y | ∃ c : ℕ, ∃ s ∈ Sfr K u, xiBdRPlus p ^ h ∣ (p : BdRPlus p) ^ c * y - aD p s}

def approximableSubring {K : PadicCoeffField p} {u : Fl p} (S : Subring (Ainf p)) (hS : (S : Set (Ainf p)) = Sfr K u) (h : ℕ) :
    Subring (BdRPlus p) where
  carrier := BreuilKisinApproximable K u h
  zero_mem' := ⟨0, 0, hS ▸ S.zero_mem, by simp⟩
  one_mem' := ⟨0, 1, hS ▸ S.one_mem, by simp⟩
  add_mem' := by
    rintro y y' ⟨c, s, hs, d⟩ ⟨c', s', hs', d'⟩
    refine ⟨c + c', (p : Ainf p) ^ c' * s + (p : Ainf p) ^ c * s', ?_, ?_⟩
    · rw [← hS] at hs hs' ⊢
      exact S.add_mem (S.mul_mem (S.pow_mem (natCast_mem S p) _) hs) (S.mul_mem (S.pow_mem (natCast_mem S p) _) hs')
    · convert dvd_add (d.mul_left ((p : BdRPlus p) ^ c')) (d'.mul_left ((p : BdRPlus p) ^ c)) using 1
      simp only [map_add, map_mul, map_pow, map_natCast]; ring
  mul_mem' := by
    rintro y y' ⟨c, s, hs, d⟩ ⟨c', s', hs', d'⟩
    refine ⟨c + c', s * s', by rw [← hS] at hs hs' ⊢; exact S.mul_mem hs hs', ?_⟩
    convert dvd_add (d.mul_right ((p : BdRPlus p) ^ c' * y')) (d'.mul_left (aD p s)) using 1
    rw [map_mul]; ring
  neg_mem' := by
    rintro y ⟨c, s, hs, d⟩
    refine ⟨c, -s, by rw [← hS] at hs ⊢; exact S.neg_mem hs, ?_⟩
    convert d.neg_right using 1
    rw [map_neg]; ring

theorem mem_near {K : PadicCoeffField p} {u : Fl p} {h : ℕ} {y y' : BdRPlus p} (hy : y ∈ BreuilKisinApproximable K u h) (d : xiBdRPlus p ^ h ∣ y' - y) :
    y' ∈ BreuilKisinApproximable K u h := by
  obtain ⟨c, s, hs, d'⟩ := hy
  exact ⟨c, s, hs, by convert dvd_add (d.mul_left ((p : BdRPlus p) ^ c)) d' using 1; ring⟩

theorem approx {K : PadicCoeffField p} {u : Fl p} (hS : BreuilKisin.T.BreuilKisinRing p K u) {π : Qp p} (hπ : π ∈ K) {lu : BdRPlus p}
    (hl : ∀ N, xiBdRPlus p ^ (N + 1) ∣ lu - sL N (UniformiserLogCocycle.xu u π)) {κ : Qp p} (hκ : κ ∈ K) (e h : ℕ) :
    fD p κ + (e : BdRPlus p) * lu ∈ BreuilKisinApproximable K u h := by
  obtain ⟨S, hS'⟩ := hS.ring 1 one_pos
  rw [pow_one] at hS'
  let R := approximableSubring S hS' h
  have mF : ∀ a ∈ K, fD p a ∈ R := fun a ha => by
    obtain ⟨c, s, hs, d⟩ := hS.rat a ha h
    exact ⟨c, s, hs, by rwa [coe_algClosureToBdRPlus]⟩
  have mA : ∀ s ∈ Sfr K u, aD p s ∈ R := fun s hs => ⟨0, s, hs, by simp⟩
  have hx : UniformiserLogCocycle.xu u π ∈ R :=
    R.sub_mem (R.mul_mem (mA _ (tm_mem_Sfr K u)) (mF _ (inv_mem hπ))) R.one_mem
  have hL : TruncatedLogSeries h (UniformiserLogCocycle.xu u π) ∈ R :=
    R.sum_mem fun n _ => R.mul_mem (R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) _) (natCast_mem R _)) (R.pow_mem hx _)
  have hs : sL h (UniformiserLogCocycle.xu u π) ∈ R := by
    refine R.mul_mem ?_ hL
    rw [← algClosureToBdRPlus_padic]; exact mF _ (K.algebraMap_mem _)
  have hlu : lu ∈ BreuilKisinApproximable K u h := mem_near hs ((pow_dvd_pow _ h.le_succ).trans (hl h))
  exact R.add_mem (mF κ hκ) (R.mul_mem (natCast_mem R e) hlu)

end PeriodApproximation
end
end SemistableCompatibility
end
section

open scoped Classical TensorProduct
open Polynomial

namespace SemistableCompatibility.IdempotentFrobeniusDegree
open PadicHodge PadicHodge.Z PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem idemDeg (Z : Subgroup (Γ p)) [Z.Normal] [Fintype (Γ p ⧸ Z)] (ho : IsOpen (Z : Set (Γ p)))
    (hI : InertiaSubgroup₂ p ≤ Z) : ∃ e : Γ p ⧸ Z → Qp p ⊗[ℤ_[p]] Bcris p, CompleteOrthogonalIdempotents e ∧
      (∀ g q, algClosureTensorMap (σB g) (e q) = e (g * q)) ∧
      ∀ g a b q, Deg g a b → (algClosureTensorMap φB)^[b] (algClosureTensorMap (σB g) (e q)) = (algClosureTensorMap φB)^[a] (e q) := by
  obtain ⟨Q, ζ, h0, hb, hζ, hZ⟩ := ex_zeta ho hI
  have : NeZero Q := ⟨h0.ne'⟩
  choose a _ ha using fun g : Γ p => hζ.eq_pow_of_pow_eq_one (ξ := σF g ζ) (by
    rw [← map_pow, hζ.pow_eq_one, map_one])
  obtain ⟨ω, hω⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (a := (ζ.untilt : ℂ_[p])) (IsIntegral.of_pow h0 (by
    rw [← SubmonoidClass.coe_pow, ← map_pow, hζ.pow_eq_one, map_one]; exact isIntegral_one))
  have ωp : ∀ i, ((ω ^ i : Qp p) : ℂ_[p]) = (ζ ^ i).untilt := fun i => by
    rw [PadicComplex.coe_eq, map_pow, ← PadicComplex.coe_eq, hω, map_pow]; rfl
  have fb : ∀ i, IsFrobeniusPeriodic (ζ ^ i) := fun i => by
    obtain ⟨n, h1, h2⟩ := hb; exact ⟨n, h1, by rw [← pow_mul, mul_comm, pow_mul, h2]⟩
  have inj : ∀ i j, ω ^ i = ω ^ j ↔ ζ ^ i = ζ ^ j := fun i j =>
    ⟨fun h => IsFrobeniusPeriodic.eq (fb i) (fb j) ((tiltNorm_sub_lt_one_iff_untilt _ _).2 (by rw [← ωp, ← ωp, h]; simp)),
      fun h => coe_inj (by rw [ωp, ωp, h])⟩
  have pω : IsPrimitiveRoot ω Q := ⟨by simpa [hζ.pow_eq_one] using (inj Q 0).2,
    fun l hl => hζ.dvd_of_pow_eq_one l (by simpa [hl] using (inj l 0).1)⟩
  have gω : ∀ g : Γ p, g ω = ω ^ a g := fun g => coe_inj (by rw [ωp, ha, untilt_σF, ← σC_coe, hω]; rfl)
  have ga : ∀ (g : Γ p) η, IsPrimitiveRoot η Q → g η = η ^ a g := fun g η h => by
    obtain ⟨i, -, rfl⟩ := pω.eq_pow_of_pow_eq_one h.pow_eq_one
    rw [map_pow, gω, ← pow_mul, ← pow_mul, mul_comm]
  have st : ∀ (g : Γ p) η, IsPrimitiveRoot η Q → g η = η → g ∈ Z := fun g η h e => hZ g (by
    obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one pω.pow_eq_one
    rw [← ha, ← pow_one ζ, ← pow_mul, ← inj, one_mul, ← gω, pow_one, ← hi, map_pow, e])
  choose s hs using fun η : Qp p => show ∃ s : Γ p, s (Quotient.mk (MulAction.orbitRel (Γ p) _) η).out = η from
    (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (Γ p) _) η)).symm :)
  have hκ : ∀ (g : Γ p) η, IsPrimitiveRoot η Q → ((s (g η))⁻¹ : Γ p ⧸ Z) = (g : Γ p ⧸ Z)⁻¹ * (s η : Γ p ⧸ Z)⁻¹ :=
    fun g η h => by
      have e : Quotient.mk (MulAction.orbitRel (Γ p) _) (g η) = Quotient.mk _ η := Quotient.sound ⟨g, rfl⟩
      have h1 := hs (g η)
      have h2 := hs η
      rw [e] at h1
      generalize (Quotient.mk (MulAction.orbitRel (Γ p) _) η).out = y at h1 h2
      have py : IsPrimitiveRoot y Q := (h2 ▸ h :).of_map_of_injective (s η).injective
      rw [← mul_inv_rev, inv_inj, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      refine st _ y py ?_
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, h1]
      generalize s η = r at h2 ⊢
      rw [← h2, AlgEquiv.mul_apply, ga r y py, map_pow, ga r _ (py.map_of_injective g.injective)]
  let j : Ainf p →+* Qp p ⊗[ℤ_[p]] Bcris p :=
    (Algebra.TensorProduct.includeRight.comp (cB.comp aC)).toRingHom
  have z : ∀ f f' : (Qp p)[X], (∀ η, IsPrimitiveRoot η Q → f.eval η = f'.eval η) →
      aeval (j (tm ζ)) f = aeval (j (tm ζ)) f' := fun f f' h => by
    obtain ⟨c, hc⟩ : cyclotomic Q (Qp p) ∣ f - f' := by
      rw [cyclotomic_eq_prod_X_sub_primitiveRoots pω]
      exact Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _)
        fun η hη => dvd_iff_isRoot.2 (by simp [h η ((mem_primitiveRoots h0).1 hη)])
    have := congrArg j ((hζ.map_of_injective (f := WittVector.teichmuller p) fun a b e => by
      simpa [coeffZero_teichmuller] using congrArg c0 e).isRoot_cyclotomic h0)
    rw [← eval_map_apply, map_cyclotomic, map_zero] at this
    rw [← sub_eq_zero, ← map_sub, hc, map_mul, aeval_def, eval₂_eq_eval_map, map_cyclotomic, this, zero_mul]
  choose P hP using fun q : Γ p ⧸ Z => show ∃ P : (Qp p)[X], ∀ η, IsPrimitiveRoot η Q →
      P.eval η = if (s η : Γ p ⧸ Z)⁻¹ = q then 1 else 0 from
    ⟨Lagrange.interpolate (primitiveRoots Q _) id fun η => if (s η : Γ p ⧸ Z)⁻¹ = q then 1 else 0, fun η h =>
      Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn ((mem_primitiveRoots h0).2 h)⟩
  refine ⟨fun q => aeval (j (tm ζ)) (P q), ⟨⟨fun q => ?_, fun q q' h => ?_⟩, ?_⟩, fun g q => ?_, fun g a' b' q hg => ?_⟩
  · exact (map_mul _ _ _).symm.trans (z _ _ fun η h => by simp [hP _ η h])
  · refine (map_mul _ _ _).symm.trans ((z _ 0 fun η h' => ?_).trans (map_zero _))
    simp only [eval_mul, hP _ η h', eval_zero]
    split_ifs with a b
    · exact absurd (a.symm.trans b) h
    all_goals simp
  · exact (map_sum _ _ _).symm.trans ((z _ 1 fun η h => by simp [eval_finsetSum, hP _ η h]).trans (map_one _))
  · have : algClosureTensorMap (σB g) (j (tm ζ)) = aeval (j (tm ζ)) (X ^ a g : (Qp p)[X]) := by
      rw [map_pow, aeval_X, ← map_pow, ← tiltTeichmuller_pow, ha, ← galois_teichmuller_ainf]
      simp [j, algClosureTensorMap, σB, extendBcris_acrisToBcris, eA_aC_eq_aC_map]
    rw [← aeval_algHom_apply, this, ← aeval_comp]
    refine z _ _ fun η h => ?_
    rw [eval_comp, eval_pow, eval_X, ← ga g η h, hP _ _ h, hP _ _ (h.map_of_injective g.injective), hκ g η h]
    simp only [inv_mul_eq_iff_eq_mul]
  · have k : LocalCoefficients.Gal.fr b' (LocalCoefficients.Gal.sg g (j (tm ζ))) = LocalCoefficients.Gal.fr a' (j (tm ζ)) := by
      change LocalCoefficients.Gal.fr b' (algClosureTensorMap (extB (good_σ g)) (LocalCoefficients.Gal.iT (1 ⊗ₜ tm ζ))) = LocalCoefficients.Gal.fr a' (LocalCoefficients.Gal.iT (1 ⊗ₜ tm ζ))
      rw [LocalCoefficients.Gal.tmap_extB_iT, LocalCoefficients.Gal.fr_iT_apply, LocalCoefficients.Gal.fr_iT_apply]
      refine congrArg LocalCoefficients.Gal.iT (congrArg ((1 : Qp p) ⊗ₜ ·) (WittVector.ext fun i => ?_))
      change ((φA ^ b') (σA g (tm ζ))).coeff i = ((φA ^ a') (tm ζ)).coeff i
      rw [LocalCoefficients.Gal.frobenius_pow_coeff, LocalCoefficients.Gal.frobenius_pow_coeff, galois_teichmuller_ainf]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp only [tm, WittVector.teichmuller_coeff_zero]
        exact LocalCoefficients.Gal.galois_pow_eq_pow_of_deg hg hb
      · simp only [tm, WittVector.teichmuller_coeff_pos _ _ i hi]
        rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    rw [← LocalCoefficients.Gal.fr_eq, ← LocalCoefficients.Gal.fr_eq]
    change ((LocalCoefficients.Gal.fr b').comp (LocalCoefficients.Gal.sg g)) (aeval (j (tm ζ)) (P q)) = LocalCoefficients.Gal.fr a' (aeval (j (tm ζ)) (P q))
    rw [← aeval_algHom_apply, ← aeval_algHom_apply]
    exact congrArg (fun y => aeval y (P q)) k

end
end SemistableCompatibility.IdempotentFrobeniusDegree
end
section

open scoped Classical TensorProduct
open Polynomial

namespace SemistableCompatibility.InvariantIdempotentCycle
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem inv_B1 (y : B1 p) (h : ∀ g, σT _ g y = y) : ∃ a, y = bT p _ (padicToBmaxPlus a) := by
  obtain ⟨d, b, hb⟩ := T_rep y
  obtain ⟨a, rfl⟩ := B_inv d (x := b) fun g => bT_injective coef_padicInt₂ (by
    rw [σ_rep hb, h g, map_mul, map_pow, hb, mul_assoc])
  refine ⟨a, ((tT_unit (p := p) (A := ℤ_[p])).pow d).mul_left_cancel ?_⟩
  rw [← hb, map_mul, map_pow, mul_comm]

theorem inv_TT (x : TT p) (h : ∀ g, algClosureTensorMap (σT _ g) x = x) : ∃ a, x = algebraMap (Qp p) _ a := by
  obtain ⟨ι, s, b, l, e1⟩ := co_rep q1 x
  choose a ha using fun l => inv_B1 (co q1 l x) fun g => by rw [← co_tmap_eq_map_co, h g]
  refine ⟨∑ i ∈ s, a (l i) • b i, e1.trans ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ha]; exact ((q_tmul q1 _ _ 1).trans (by rw [mul_one]; rfl)).symm

theorem phi_zero {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {x : TT p}
    (h : ∀ g ∈ U, algClosureTensorMap (σT _ g) x = x) (h0 : algClosureTensorMap φT x = 0) : x = 0 := by
  refine co_ext q1 fun l => ?_
  rw [map_zero]
  by_contra hne
  have u := T_unit hU hne fun g hg => by rw [← co_tmap_eq_map_co, h g hg]
  have := (u.map φT).ne_zero
  rw [← co_tmap_eq_map_co, h0, map_zero] at this
  exact this rfl

theorem idem_P (Z : Subgroup (Γ p)) [Z.Normal] [Fintype (Γ p ⧸ Z)] (e : Γ p ⧸ Z → TT p)
    (he : CompleteOrthogonalIdempotents e) (hs : ∀ g q, algClosureTensorMap (σT _ g) (e q) = e (g * q))
    (x : TT p) (hx : ∀ g ∈ Z, algClosureTensorMap (σT _ g) x = x) (q : Γ p ⧸ Z) :
    ∃ a, x * e q = algebraMap (Qp p) _ a * e q := by
  have zq : ∀ z ∈ Z, ((z : Γ p) : Γ p ⧸ Z) = 1 := fun z hz => (QuotientGroup.eq_one_iff z).2 hz
  have inv : ∀ z ∈ Z, algClosureTensorMap (σT _ z) (x * e q) = x * e q := fun z hz => by
    rw [map_mul, hx z hz, hs, zq z hz, one_mul]
  let f : Γ p ⧸ Z → TT p := fun r => algClosureTensorMap (σT _ r.out) (x * e q)
  obtain ⟨a, ha⟩ := inv_TT (∑ r, f r) fun g => by
    rw [map_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft (g : Γ p ⧸ Z)) f)
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [f, Equiv.coe_mulLeft]
    have hz : ((↑g * r).out)⁻¹ * (g * r.out) ∈ Z := QuotientGroup.eq.1 (by
      rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq'])
    rw [← algClosureTensorMap_mul σT_mul, show g * r.out = (↑g * r).out * (((↑g * r).out)⁻¹ * (g * r.out)) by group,
      algClosureTensorMap_mul σT_mul, inv _ hz]
  refine ⟨a, ?_⟩
  rw [← ha, Finset.sum_mul, Finset.sum_eq_single 1]
  · have h1 : (1 : Γ p ⧸ Z).out ∈ Z := (QuotientGroup.eq_one_iff _).1 (QuotientGroup.out_eq' 1)
    simp only [f, inv _ h1, mul_assoc, (he.idem q).eq]
  · intro r _ hr
    simp only [f, map_mul, hs, QuotientGroup.out_eq', mul_assoc]
    rw [he.ortho (fun h => hr (by simpa using congrArg (· * q⁻¹) h)), mul_zero]
  · simp

theorem cycle {R Q : Type} [CommRing R] [Fintype Q] (e : Q → R) (he : CompleteOrthogonalIdempotents e)
    (hne : ∀ q, e q ≠ 0) (φ : R →+* R) (hP : ∀ q r, φ (e q) * e r = 0 ∨ φ (e q) * e r = e r)
    (hφ : ∀ q, φ (e q) ≠ 0) : ∃ π : Q → Q, Function.Injective π ∧ ∀ q, φ (e q) = e (π q) := by
  have dec : ∀ q, φ (e q) = ∑ r, φ (e q) * e r := fun q => by rw [← Finset.mul_sum, he.complete, mul_one]
  have ex : ∀ q, ∃ r, φ (e q) * e r = e r := fun q => by
    by_contra! h
    exact hφ q (by rw [dec]; exact Finset.sum_eq_zero fun r _ => (hP q r).resolve_right (h r))
  have dis : ∀ q q' r, φ (e q) * e r = e r → φ (e q') * e r = e r → q = q' := fun q q' r h h' => by
    by_contra hq
    refine hne r ?_
    rw [← h, ← h', ← mul_assoc, ← map_mul, he.ortho hq, map_zero, zero_mul]
  choose π hπ using ex
  have inj : Function.Injective π := fun q q' h => dis q q' (π q) (hπ q) (h ▸ hπ q')
  refine ⟨π, inj, fun q => ?_⟩
  rw [dec, Finset.sum_eq_single (π q), hπ q]
  · intro r _ hr
    refine (hP q r).resolve_right fun h => hr ?_
    obtain ⟨q', rfl⟩ := (Finite.injective_iff_surjective.1 inj) r
    rw [dis q q' _ h (hπ q')]
  · simp

end
end SemistableCompatibility.InvariantIdempotentCycle
end
section

open scoped Classical TensorProduct
open Polynomial

namespace SemistableCompatibility.FrobeniusIdempotentExistence
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G SemistableCompatibility.InvariantIdempotentCycle
noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure IsInvariantIdempotentCycle (U : Subgroup (Γ p)) (m : ℕ) (ε : ℕ → TT p) : Prop where
  pos : 0 < m
  succ : ∀ i, ε (i + 1) = algClosureTensorMap φT (ε i)
  per : ε m = ε 0
  ortho : ∀ i j, i < m → j < m → i ≠ j → ε i * ε j = 0
  idem : ∀ i, ε i * ε i = ε i
  sum : ∑ i ∈ Finset.range m, ε i = 1
  ne : ∀ i, ε i ≠ 0
  inv : ∀ i, ∀ g ∈ U, algClosureTensorMap (σT _ g) (ε i) = ε i
  P : ∀ x : TT p, (∀ g ∈ U, algClosureTensorMap (σT _ g) x = x) → ∀ i, ∃ a, x * ε i = algebraMap (Qp p) _ a * ε i
  deg : ∀ g a b, Deg g a b → (algClosureTensorMap φT)^[b] (algClosureTensorMap (σT _ g) (ε 0)) = ε a

theorem invariant_sup_inertia₂ {U : Subgroup (Γ p)} [U.Normal] (hU : IsOpen (U : Set (Γ p))) {x : TT p}
    (h : ∀ g ∈ U, algClosureTensorMap (σT _ g) x = x) : ∀ g ∈ U ⊔ InertiaSubgroup₂ p, algClosureTensorMap (σT _ g) x = x := fun g hg => by
  obtain ⟨u, hu, i, hi, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hg
  rw [algClosureTensorMap_mul σT_mul, inertia_fixes_tensor_of_subgroup_fixes hU h hi, h u hu]

theorem frobenius_iterate_zero_of_succ_eq (ε : ℕ → TT p) (h : ∀ i, ε (i + 1) = algClosureTensorMap φT (ε i)) (a : ℕ) : (algClosureTensorMap φT)^[a] (ε 0) = ε a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', ih, h]

theorem ex_eps {U : Subgroup (Γ p)} [U.Normal] (hU : IsOpen (U : Set (Γ p))) : ∃ m ε, IsInvariantIdempotentCycle U m ε := by
  let Z := U ⊔ InertiaSubgroup₂ p
  have ho : IsOpen (Z : Set (Γ p)) := Subgroup.isOpen_mono le_sup_left hU
  have := Subgroup.quotient_finite_of_isOpen _ ho
  have := Fintype.ofFinite (Γ p ⧸ Z)
  obtain ⟨e0, e1, e2, e3⟩ := IdempotentFrobeniusDegree.idemDeg Z ho le_sup_right
  let β : Qp p ⊗[ℤ_[p]] Bcris p →ₐ[Qp p] TT p := coeffTensorMap (Qp p) (βT ℤ_[p])
  let e : Γ p ⧸ Z → TT p := fun q => β (e0 q)
  have he : CompleteOrthogonalIdempotents e := e1.map β.toRingHom
  have hs : ∀ g q, algClosureTensorMap (σT _ g) (e q) = e (g * q) := fun g q => by
    simp only [e, ← e2]; exact (cmap_tmap_eq_tmap_cmap (fun x => βT_σ g x) _).symm
  have hφ : ∀ x, β (algClosureTensorMap φB x) = algClosureTensorMap φT (β x) := fun x => cmap_tmap_eq_tmap_cmap (fun y => βT_φ y) x
  have hφk : ∀ k x, β ((algClosureTensorMap φB)^[k] x) = (algClosureTensorMap φT)^[k] (β x) := fun k =>
    Function.Semiconj.iterate_right (f := β) hφ k
  have zq : ∀ z ∈ Z, ∀ q, (z : Γ p ⧸ Z) * q = q := fun z hz q => by
    rw [(QuotientGroup.eq_one_iff z).2 hz, one_mul]
  have einv : ∀ q, ∀ g ∈ Z, algClosureTensorMap (σT _ g) (e q) = e q := fun q g hg => by rw [hs, zq g hg]
  have hne : ∀ q, e q ≠ 0 := fun q h0 => by
    have : ∀ r, e r = 0 := fun r => by
      have := hs (r.out * q.out⁻¹) q
      rw [h0, map_zero, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq',
        QuotientGroup.out_eq', inv_mul_cancel_right] at this
      exact this.symm
    have hc := he.complete
    rw [Finset.sum_eq_zero fun r _ => this r] at hc
    exact zero_ne_one hc
  have φinv : ∀ q, ∀ g ∈ Z, algClosureTensorMap (σT _ g) (algClosureTensorMap φT (e q)) = algClosureTensorMap φT (e q) := fun q g hg => by
    rw [tmap_tmap_eq_of_comm_sq (σT_φ g), einv q g hg]
  obtain ⟨π, inj, hπ⟩ := cycle e he hne (algClosureTensorMap φT).toRingHom (fun q r => by
    obtain ⟨a, ha⟩ := idem_P Z e he hs _ (φinv q) r
    change algClosureTensorMap φT (e q) * e r = 0 ∨ algClosureTensorMap φT (e q) * e r = e r
    have i2 : (algebraMap (Qp p) (TT p) a * e r) * (algebraMap (Qp p) (TT p) a * e r) =
        algebraMap (Qp p) (TT p) a * e r := by
      rw [← ha, mul_mul_mul_comm, ← map_mul, (he.idem q).eq, (he.idem r).eq]
    by_cases a0 : a = 0
    · left; rw [ha, a0, map_zero, zero_mul]
    by_cases a1 : a = 1
    · right; rw [ha, a1, map_one, one_mul]
    exfalso
    refine hne r ?_
    have k : algebraMap (Qp p) (TT p) (a * a - a) * e r = 0 := by
      rw [map_sub, map_mul]
      linear_combination i2 - (algebraMap (Qp p) (TT p) a * algebraMap (Qp p) (TT p) a) * (he.idem r).eq
    have u : a * a - a ≠ 0 := by
      rw [show a * a - a = a * (a - 1) by ring]; exact mul_ne_zero a0 (sub_ne_zero.2 a1)
    exact ((IsUnit.mk0 _ u).map (algebraMap (Qp p) (TT p))).mul_right_eq_zero.1 k)
    (fun q h0 => hne q (phi_zero ho (einv q) h0))
  let m := Function.minimalPeriod π 1
  have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts 1)
  let ε : ℕ → TT p := fun i => e (π^[i] 1)
  have succ : ∀ i, ε (i + 1) = algClosureTensorMap φT (ε i) := fun i => by
    simp only [ε, Function.iterate_succ_apply']; exact (hπ _).symm
  have per : ε m = ε 0 := by simp only [ε, m, Function.iterate_minimalPeriod, Function.iterate_zero_apply]
  have ortho : ∀ i j, i < m → j < m → i ≠ j → ε i * ε j = 0 := fun i j hi hj hij =>
    he.ortho fun h => hij (Function.iterate_injOn_Iio_minimalPeriod hi hj h)
  have idem : ∀ i, ε i * ε i = ε i := fun i => (he.idem _).eq
  have inv : ∀ i, ∀ g ∈ U, algClosureTensorMap (σT _ g) (ε i) = ε i := fun i g hg =>
    einv _ g (le_sup_left (a := U) hg)
  have sum : ∑ i ∈ Finset.range m, ε i = 1 := by
    have hfix : algClosureTensorMap φT (∑ i ∈ Finset.range m, ε i) = ∑ i ∈ Finset.range m, ε i := by
      rw [map_sum]
      simp only [← succ]
      have h1 := Finset.sum_range_succ ε m
      rw [Finset.sum_range_succ', per] at h1
      linear_combination h1
    obtain ⟨a, ha⟩ := F0_fs _ (F0_inv hU (x := ∑ i ∈ Finset.range m, ε i) fun g hg => by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => inv i g hg) hfix
    have h2 : (∑ i ∈ Finset.range m, ε i) * ε 0 = ε 0 := by
      rw [Finset.sum_mul, Finset.sum_eq_single 0 (fun i hi h0 => ortho i 0 (Finset.mem_range.1 hi) hm h0)
        (fun h => absurd (Finset.mem_range.2 hm) h), idem]
    rw [ha] at h2 ⊢
    by_contra a1
    have u : a - 1 ≠ 0 := sub_ne_zero.2 fun h => a1 (by rw [h, map_one])
    refine hne (π^[0] 1) (((IsUnit.mk0 _ u).map (algebraMap (Qp p) (TT p))).mul_right_eq_zero.1 ?_)
    rw [map_sub, map_one, sub_mul, one_mul]; exact sub_eq_zero.2 h2
  refine ⟨m, ε, hm, succ, per, ortho, idem, sum, fun i => hne _, inv, fun x hx i => ?_, fun g a b hg => ?_⟩
  · exact idem_P Z e he hs x (invariant_sup_inertia₂ hU hx) _
  · rw [← frobenius_iterate_zero_of_succ_eq ε succ a]
    have := congrArg β (e3 g a b 1 hg)
    rw [hφk, hφk, cmap_tmap_eq_tmap_cmap (fun x => βT_σ g x)] at this
    exact this

end
end SemistableCompatibility.FrobeniusIdempotentExistence
end
section

open scoped Classical TensorProduct Matrix
open Polynomial

namespace SemistableCompatibility.InvariantMatrixCoefficients
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G SemistableCompatibility.FrobeniusIdempotentExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem deg_uniq {g : Γ p} {a b a' b' : ℕ} (h : Deg g a b) (h' : Deg g a' b') : a + b' = a' + b := by
  have hp := (Fact.out : p.Prime)
  let N := a + b' + a' + b + 2
  obtain ⟨Q, hQ⟩ : ∃ Q, p ^ N = Q + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (pow_pos hp.pos _)).symm⟩
  have h0 : 0 < Q := by have := Nat.one_lt_pow (show N ≠ 0 by omega) hp.one_lt; omega
  have : NeZero (Q : Fl p) := ⟨fun e => by
    have := congrArg (Nat.cast (R := Fl p)) hQ
    simp [e, show N ≠ 0 by omega] at this⟩
  obtain ⟨ζ, hζ⟩ := fl1.root (cyclotomic Q (Fl p)) (cyclotomic.monic _ _)
    (by rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 h0)
  rw [isRoot_cyclotomic_iff] at hζ
  have hb : IsFrobeniusPeriodic ζ := ⟨N, by omega, by rw [hQ, pow_succ, hζ.pow_eq_one, one_mul]⟩
  have e1 := LocalCoefficients.Gal.galois_pow_eq_pow_of_deg h hb
  have e2 := LocalCoefficients.Gal.galois_pow_eq_pow_of_deg h' hb
  have e3 : ζ ^ p ^ (a + b') = ζ ^ p ^ (a' + b) := by
    rw [pow_add, pow_mul, ← e1, ← pow_mul, ← pow_add, add_comm b b', pow_add, pow_mul, e2, ← pow_mul,
      ← pow_add]
  have lt : ∀ k, k < N - 1 → p ^ k < Q := fun k hk => by
    have : p ^ k * 2 ≤ p ^ (k + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hp.two_le
    have : p ^ (k + 1) ≤ p ^ (N - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have : p ^ (N - 1) * 2 ≤ p ^ N := by
      rw [show N = N - 1 + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ hp.two_le
    have : 0 < p ^ k := pow_pos hp.pos _
    omega
  exact Nat.pow_right_injective hp.two_le (hζ.pow_inj (lt _ (by omega)) (lt _ (by omega)) e3)

theorem ex_s (m : ℕ) (hm : 0 < m) :
    ∃ s : Qp p → Qp p, (∀ μ, μ ≠ 0 → s (μ / (p : Qp p) ^ m) = p * s μ) ∧ ∀ μ, s μ ≠ 0 := by
  have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have n1 : ‖(p : Qp p) ^ m‖ < 1 := by
    rw [norm_pow, npQ]; exact pow_lt_one₀ (norm_nonneg _) norm_p_lt hm.ne'
  have n0 : 0 < ‖(p : Qp p) ^ m‖ := norm_pos_iff.2 (pow_ne_zero _ hp0)
  let L := Real.log ‖(p : Qp p) ^ m‖
  have hL : L ≠ 0 := (Real.log_neg n0 n1).ne
  refine ⟨fun μ => (p : Qp p) ^ (-⌊Real.log ‖μ‖ / L⌋), fun μ hμ => ?_, fun μ => zpow_ne_zero _ hp0⟩
  have : Real.log ‖μ / (p : Qp p) ^ m‖ / L = Real.log ‖μ‖ / L - 1 := by
    rw [norm_div, Real.log_div (norm_ne_zero_iff.2 hμ) n0.ne', sub_div, div_self hL]
  simp only
  rw [this, Int.floor_sub_one, neg_sub, sub_eq_add_neg, zpow_add₀ hp0, zpow_one, mul_comm]

theorem glue {R : Type} [CommRing R] {n m : ℕ} (s : ℕ → R) (A B : ℕ → Matrix (Fin n) (Fin n) R)
    (hs : ∀ i j, i < m → j < m → i ≠ j → s i * s j = 0) (hi : ∀ i, s i * s i = s i)
    (hsum : ∑ i ∈ Finset.range m, s i = 1) (hAB : ∀ i, A i * B i = 1) :
    (∑ i ∈ Finset.range m, s i • A i) * (∑ j ∈ Finset.range m, s j • B j) = 1 := by
  rw [Finset.sum_mul]
  have : ∀ i ∈ Finset.range m, (s i • A i) * (∑ j ∈ Finset.range m, s j • B j) = s i • (1 : Matrix _ _ R) :=
    fun i hi' => by
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [Matrix.smul_mul, Matrix.mul_smul, hAB, smul_smul, hi]
    · intro j hj hji
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, hs j i (Finset.mem_range.1 hj)
        (Finset.mem_range.1 hi') hji, zero_smul]
    · intro h; exact absurd hi' h
  rw [Finset.sum_congr rfl this]
  exact (Finset.sum_smul (s := Finset.range m) (f := s) (x := (1 : Matrix (Fin n) (Fin n) R))).symm.trans
    (by rw [hsum, one_smul])

variable {n : ℕ} {ρ : LRep p n} {U : Subgroup (Γ p)} {m : ℕ} {ε : ℕ → TT p}

theorem alg_C (a : Qp p) : algebraMap (Qp p) (TT p)[X] a = C (algebraMap (Qp p) (TT p) a) := rfl

theorem keyK (hU : IsOpen (U : Set (Γ p))) (hε : IsInvariantIdempotentCycle U m ε) (i : ℕ) (V : GL (Fin n) (TT p)[X])
    (hV : ∀ g ∈ U, acT σX ρ g V.val = V.val) (V' : Matrix (Fin n) (Fin n) (TT p)[X])
    (hV' : ∀ g ∈ U, acT σX ρ g V' = V') :
    ∃ c0 : Matrix (Fin n) (Fin n) (Qp p), C (ε i) • V' = (C (ε i) • V.val) * c0.map (algebraMap _ _) := by
  obtain ⟨c, c1, c2⟩ := quot hU V V' hV hV'
  choose a ha using fun j k => hε.P (c j k) (fun g hg => congrFun (congrFun (c2 g hg) j) k) i
  refine ⟨Matrix.of a, ?_⟩
  rw [c1]
  refine Matrix.ext fun j k => ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.of_apply, alg_C]
  rw [mul_left_comm, ← C_mul, mul_comm (ε i), ha, C_mul]; ring

theorem keyU (hε : IsInvariantIdempotentCycle U m ε) (i : ℕ) (V : GL (Fin n) (TT p)[X]) (c0 c1 : Matrix (Fin n) (Fin n) (Qp p))
    (h : (C (ε i) • V.val) * c0.map (algebraMap _ _) = (C (ε i) • V.val) * c1.map (algebraMap _ _)) : c0 = c1 := by
  have h2 := congrArg (V⁻¹.val * ·) h
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, V.inv_mul, Matrix.one_mul] at h2
  ext j k
  have h3 := congrFun (congrFun h2 j) k
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, alg_C, ← C_mul] at h3
  have h4 : algebraMap (Qp p) (TT p) (c0 j k - c1 j k) * ε i = 0 := by
    rw [map_sub, sub_mul, mul_comm _ (ε i), mul_comm _ (ε i), C_inj.1 h3, sub_self]
  by_contra hne
  exact hε.ne i (((IsUnit.mk0 _ (sub_ne_zero.2 hne)).map (algebraMap (Qp p) (TT p))).mul_right_eq_zero.1 h4)

end
end SemistableCompatibility.InvariantMatrixCoefficients
end
section

open scoped Classical TensorProduct Matrix
open Polynomial

namespace SemistableCompatibility.FrobeniusIterateDerivation
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G SemistableCompatibility.FrobeniusIdempotentExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ : LRep p n}

theorem φk_C (k : ℕ) (a : TT p) : (φX ^ k) (C a) = C ((algClosureTensorMap φT)^[k] a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', AlgHom.mul_apply, ih, φX_C, Function.iterate_succ_apply']

theorem σX_φk (g : Γ p) (k : ℕ) (x : (TT p)[X]) : σX g ((φX ^ k) x) = (φX ^ k) (σX g x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ', AlgHom.mul_apply, σX_φ, ih, AlgHom.mul_apply]

theorem φk_der (k : ℕ) (x : (TT p)[X]) :
    derivative ((φX ^ k) x) = C ((p : TT p) ^ k) * (φX ^ k) (derivative x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgHom.mul_apply, φX_der, ih, map_mul, φX_C, AlgHom.mul_apply, map_pow, map_natCast, pow_succ,
      C_mul, map_natCast C]
    ring

theorem map_alg (f : (TT p)[X] →ₐ[Qp p] (TT p)[X]) (M : Matrix (Fin n) (Fin n) (TT p)[X])
    (c : Matrix (Fin n) (Fin n) (Qp p)) : (M * c.map (algebraMap _ _)).map f = M.map f * c.map (algebraMap _ _) := by
  rw [Matrix.map_mul, Matrix.map_map]
  congr 2
  exact funext fun a => f.commutes a

theorem map_sC (f : (TT p)[X] →ₐ[Qp p] (TT p)[X]) (a : (TT p)[X]) (M : Matrix (Fin n) (Fin n) (TT p)[X]) :
    (a • M).map f = f a • M.map f := by
  ext i j; simp

theorem ac_φk (g : Γ p) (k : ℕ) (M : Matrix (Fin n) (Fin n) (TT p)[X]) :
    acT σX ρ g (M.map (φX ^ k)) = (acT σX ρ g M).map (φX ^ k) := by
  simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, σX_φk, AlgHom.commutes]

theorem ac_s (g : Γ p) (a : (TT p)[X]) (M : Matrix (Fin n) (Fin n) (TT p)[X]) :
    acT σX ρ g (a • M) = σX g a • acT σX ρ g M := by
  rw [acT, acT, map_sC, Matrix.mul_smul]

theorem ac_sum (g : Γ p) (s : Finset ℕ) (F : ℕ → Matrix (Fin n) (Fin n) (TT p)[X]) :
    acT σX ρ g (∑ i ∈ s, F i) = ∑ i ∈ s, acT σX ρ g (F i) := by
  simp only [acT, ← Finset.mul_sum]
  congr 1
  exact map_sum (σX g).toRingHom.mapMatrix F s

theorem map_sum' (f : (TT p)[X] →ₐ[Qp p] (TT p)[X]) (s : Finset ℕ) (F : ℕ → Matrix (Fin n) (Fin n) (TT p)[X]) :
    (∑ i ∈ s, F i).map f = ∑ i ∈ s, (F i).map f :=
  map_sum f.toRingHom.mapMatrix F s

def DmX (M : Matrix (Fin n) (Fin n) (TT p)[X]) : Matrix (Fin n) (Fin n) (TT p)[X] := M.map fun f => -derivative f

theorem matrixDerivation_sum (s : Finset ℕ) (F : ℕ → Matrix (Fin n) (Fin n) (TT p)[X]) : DmX (∑ i ∈ s, F i) = ∑ i ∈ s, DmX (F i) :=
  map_sum (-(derivative : (TT p)[X] →ₗ[TT p] (TT p)[X])).toAddMonoidHom.mapMatrix F s

theorem matrixDerivation_mul_map_algebraMap (M : Matrix (Fin n) (Fin n) (TT p)[X]) (c : Matrix (Fin n) (Fin n) (Qp p)) :
    DmX (M * c.map (algebraMap _ _)) = DmX M * c.map (algebraMap _ _) := by
  rw [DmX, DmX, PadicHodge.Z.map_algebraMap_polynomial_eq_map_C, der_mul]

theorem matrixDerivation_C_smul (a : TT p) (M : Matrix (Fin n) (Fin n) (TT p)[X]) : DmX (C a • M) = C a • DmX M := by
  ext i j : 2; simp [DmX, derivative_mul]

theorem negDerivative_φk (k : ℕ) (M : Matrix (Fin n) (Fin n) (TT p)[X]) :
    DmX (M.map (φX ^ k)) = ((p : Qp p) ^ k) • (DmX M).map (φX ^ k) := by
  ext i j : 2
  simp only [DmX, Matrix.map_apply, Matrix.smul_apply, φk_der, map_neg, Algebra.smul_def, map_pow,
    map_natCast]
  ring

theorem galoisAction_matrixDerivation (g : Γ p) (M : Matrix (Fin n) (Fin n) (TT p)[X]) : acT σX ρ g (DmX M) = DmX (acT σX ρ g M) :=
  (ac_der g M).symm

end
end SemistableCompatibility.FrobeniusIterateDerivation
end
section

open scoped Classical TensorProduct Matrix
open Polynomial

namespace SemistableCompatibility.MonodromyMatrixExistence
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G SemistableCompatibility.FrobeniusIdempotentExistence SemistableCompatibility.InvariantMatrixCoefficients SemistableCompatibility.FrobeniusIterateDerivation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ : LRep p n} {U : Subgroup (Γ p)} {m : ℕ} {ε : ℕ → TT p}
  {V : GL (Fin n) (TT p)[X]}

def VkP (V : GL (Fin n) (TT p)[X]) (k : ℕ) : GL (Fin n) (TT p)[X] :=
  Matrix.GeneralLinearGroup.map (φX ^ k).toRingHom V
theorem VkP_val (V : GL (Fin n) (TT p)[X]) (k : ℕ) : (VkP V k).val = V.val.map (φX ^ k) := rfl
def smulFrobeniusIterate (ε : ℕ → TT p) (V : GL (Fin n) (TT p)[X]) (k : ℕ) : Matrix (Fin n) (Fin n) (TT p)[X] :=
  C (ε k) • (VkP V k).val

theorem frobenius_iterate_idempotent (hε : IsInvariantIdempotentCycle U m ε) (j k : ℕ) : (algClosureTensorMap φT)^[j] (ε k) = ε (k + j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, ← add_assoc, hε.succ]

theorem map_pow_pow (M : Matrix (Fin n) (Fin n) (TT p)[X]) (j k : ℕ) :
    (M.map (φX ^ k)).map (φX ^ j) = M.map (φX ^ (k + j)) := by
  rw [Matrix.map_map, add_comm, pow_add]; rfl

theorem smulFrobeniusIterate_map_frobenius_pow (hε : IsInvariantIdempotentCycle U m ε) (V : GL (Fin n) (TT p)[X]) (j k : ℕ) :
    (smulFrobeniusIterate ε V k).map (φX ^ j) = smulFrobeniusIterate ε V (k + j) := by
  rw [smulFrobeniusIterate, map_sC, φk_C, frobenius_iterate_idempotent hε, VkP_val, map_pow_pow]; rfl

theorem smulFrobeniusIterate_zero_map_frobenius_pow (hε : IsInvariantIdempotentCycle U m ε) (V : GL (Fin n) (TT p)[X]) (k : ℕ) : (smulFrobeniusIterate ε V 0).map (φX ^ k) = smulFrobeniusIterate ε V k := by
  rw [smulFrobeniusIterate_map_frobenius_pow hε, zero_add]

theorem acT_VkP_eq_self (hV : ∀ g ∈ U, acT σX ρ g V.val = V.val) (k : ℕ) : ∀ g ∈ U, acT σX ρ g (VkP V k).val = (VkP V k).val :=
  fun g hg => by rw [VkP_val, ac_φk, hV g hg]

theorem smulFrobeniusIterate_invariant (hε : IsInvariantIdempotentCycle U m ε) (hV : ∀ g ∈ U, acT σX ρ g V.val = V.val) (k : ℕ) :
    ∀ g ∈ U, acT σX ρ g (smulFrobeniusIterate ε V k) = smulFrobeniusIterate ε V k := fun g hg => by
  rw [smulFrobeniusIterate, ac_s, σX_C, hε.inv k g hg, acT_VkP_eq_self hV k g hg]

theorem VkP_zero_val (V : GL (Fin n) (TT p)[X]) : (VkP V 0).val = V.val := by
  rw [VkP_val, pow_zero]; ext i j : 2; rfl

theorem matrix_map_smul_algHom_polynomial (f : (TT p)[X] →ₐ[Qp p] (TT p)[X]) (a : Qp p) (M : Matrix (Fin n) (Fin n) (TT p)[X]) :
    (a • M).map f = a • M.map f := by
  ext i j : 2; simp

theorem alg_mul (c d : Matrix (Fin n) (Fin n) (Qp p)) :
    (c * d).map (algebraMap (Qp p) (TT p)[X]) = c.map (algebraMap _ _) * d.map (algebraMap _ _) :=
  Matrix.map_mul

theorem alg_smul (a : Qp p) (c : Matrix (Fin n) (Fin n) (Qp p)) :
    (a • c).map (algebraMap (Qp p) (TT p)[X]) = a • c.map (algebraMap _ _) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul,
    Algebra.smul_def]

theorem ex_N0 (hU : IsOpen (U : Set (Γ p))) (hε : IsInvariantIdempotentCycle U m ε) (hV : ∀ g ∈ U, acT σX ρ g V.val = V.val) :
    ∃ N0 : Matrix (Fin n) (Fin n) (Qp p), ∀ k, DmX (smulFrobeniusIterate ε V k) = ((p : Qp p) ^ k) • (smulFrobeniusIterate ε V k * N0.map (algebraMap _ _)) := by
  obtain ⟨N0, hN⟩ := keyK hU hε 0 V hV (DmX V.val) (fun g hg => by rw [galoisAction_matrixDerivation, hV g hg])
  refine ⟨N0, fun k => ?_⟩
  have h1 : (C (ε 0) • DmX V.val).map (φX ^ k) = C (ε k) • (DmX V.val).map (φX ^ k) := by
    rw [map_sC, φk_C, frobenius_iterate_idempotent hε, zero_add]
  have h0 : C (ε 0) • V.val = smulFrobeniusIterate ε V 0 := by rw [smulFrobeniusIterate, VkP_zero_val]
  rw [hN, map_alg, h0, smulFrobeniusIterate_zero_map_frobenius_pow hε] at h1
  conv_lhs => rw [smulFrobeniusIterate, matrixDerivation_C_smul, VkP_val, negDerivative_φk, smul_comm, ← h1]

theorem ex_T0 (hU : IsOpen (U : Set (Γ p))) (hε : IsInvariantIdempotentCycle U m ε) (hV : ∀ g ∈ U, acT σX ρ g V.val = V.val) :
    ∃ T0 : GL (Fin n) (Qp p), smulFrobeniusIterate ε V m = smulFrobeniusIterate ε V 0 * T0.val.map (algebraMap _ _) := by
  obtain ⟨T0, hT⟩ := keyK hU hε 0 V hV (VkP V m).val (acT_VkP_eq_self hV m)
  obtain ⟨S0, hS⟩ := keyK hU hε m (VkP V m) (acT_VkP_eq_self hV m) V.val hV
  have e1 : smulFrobeniusIterate ε V m = smulFrobeniusIterate ε V 0 * T0.map (algebraMap _ _) := by
    rw [smulFrobeniusIterate, hε.per, hT, smulFrobeniusIterate, VkP_zero_val]
  have e2 : T0 * S0 = 1 := by
    have h0 : C (ε 0) • V.val = smulFrobeniusIterate ε V 0 := by rw [smulFrobeniusIterate, VkP_zero_val]
    refine keyU hε 0 V _ _ ?_
    rw [h0, alg_mul, ← Matrix.mul_assoc, ← e1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
      show smulFrobeniusIterate ε V m = C (ε m) • (VkP V m).val from rfl, ← hS, hε.per, h0]
  exact ⟨⟨T0, S0, e2, mul_eq_one_comm.1 e2⟩, e1⟩

end
end SemistableCompatibility.MonodromyMatrixExistence
end
section

open scoped Classical TensorProduct Matrix
open Polynomial

namespace SemistableCompatibility.WeilActionExistence
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G SemistableCompatibility.FrobeniusIdempotentExistence SemistableCompatibility.InvariantMatrixCoefficients SemistableCompatibility.FrobeniusIterateDerivation SemistableCompatibility.MonodromyMatrixExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ : LRep p n} {H U : Subgroup (Γ p)} {m : ℕ} {ε : ℕ → TT p}
  {V : GL (Fin n) (TT p)[X]}

theorem wk0 (V : GL (Fin n) (TT p)[X]) : C (ε 0) • V.val = smulFrobeniusIterate ε V 0 := by rw [smulFrobeniusIterate, VkP_zero_val]

theorem monodromy_mul_frobenius_eq_p_pow_smul (hε : IsInvariantIdempotentCycle U m ε) {N0 : Matrix (Fin n) (Fin n) (Qp p)}
    (hN : ∀ k, DmX (smulFrobeniusIterate ε V k) = ((p : Qp p) ^ k) • (smulFrobeniusIterate ε V k * N0.map (algebraMap _ _))) {T0 : GL (Fin n) (Qp p)}
    (hT : smulFrobeniusIterate ε V m = smulFrobeniusIterate ε V 0 * T0.val.map (algebraMap _ _)) :
    N0 * T0.val = ((p : Qp p) ^ m) • (T0.val * N0) := by
  refine keyU hε 0 V _ _ ?_
  rw [wk0, alg_mul, alg_smul, alg_mul]
  calc smulFrobeniusIterate ε V 0 * (N0.map (algebraMap _ _) * T0.val.map (algebraMap _ _))
      = (smulFrobeniusIterate ε V 0 * N0.map (algebraMap _ _)) * T0.val.map (algebraMap _ _) := by rw [Matrix.mul_assoc]
    _ = DmX (smulFrobeniusIterate ε V 0) * T0.val.map (algebraMap _ _) := by rw [hN 0, pow_zero, one_smul]
    _ = DmX (smulFrobeniusIterate ε V m) := by rw [hT, matrixDerivation_mul_map_algebraMap]
    _ = ((p : Qp p) ^ m) • (smulFrobeniusIterate ε V m * N0.map (algebraMap _ _)) := hN m
    _ = smulFrobeniusIterate ε V 0 * (((p : Qp p) ^ m) • (T0.val.map (algebraMap _ _) * N0.map (algebraMap _ _))) := by
      rw [hT, Matrix.mul_smul, Matrix.mul_assoc]

theorem weil_one (hρ : IsRepL H ρ) [U.Normal] (hU : IsOpen (U : Set (Γ p))) (le : U ≤ H) (hε : IsInvariantIdempotentCycle U m ε)
    (hV : ∀ g ∈ U, acT σX ρ g V.val = V.val) {g : Γ p} (hg : g ∈ H) {a b : ℕ} (hd : Deg g a b) :
    ∃ R : Matrix (Fin n) (Fin n) (Qp p),
      (acT σX ρ g (smulFrobeniusIterate ε V 0)).map (φX ^ b) = smulFrobeniusIterate ε V a * R.map (algebraMap _ _) := by
  have inv : ∀ u ∈ U, acT σX ρ u ((acT σX ρ g V.val).map (φX ^ b)) = (acT σX ρ g V.val).map (φX ^ b) :=
    fun u hu => by
    have hu' : g⁻¹ * u * g⁻¹⁻¹ ∈ U := ‹U.Normal›.conj_mem u hu g⁻¹
    rw [ac_φk, ← semilinearAction_mul σX_mul (hρ.2.1 u (le hu) g hg), show u * g = g * (g⁻¹ * u * g⁻¹⁻¹) by group,
      semilinearAction_mul σX_mul (hρ.2.1 g hg _ (le hu')), hV _ hu']
  obtain ⟨R, hR⟩ := keyK hU hε a (VkP V a) (acT_VkP_eq_self hV a) _ inv
  refine ⟨R, ?_⟩
  rw [show smulFrobeniusIterate ε V a = C (ε a) • (VkP V a).val from rfl, ← hR, smulFrobeniusIterate, ac_s, map_sC, VkP_zero_val, σX_C, φk_C,
    hε.deg g a b hd]

theorem ex_r (hρ : IsRepL H ρ) [U.Normal] (hU : IsOpen (U : Set (Γ p))) (le : U ≤ H) (hε : IsInvariantIdempotentCycle U m ε)
    (hV : ∀ g ∈ U, acT σX ρ g V.val = V.val) : ∃ r : Γ p → Matrix (Fin n) (Fin n) (Qp p), ∀ g ∈ H, ∀ a b,
      Deg g a b → (acT σX ρ g (smulFrobeniusIterate ε V 0)).map (φX ^ b) = smulFrobeniusIterate ε V a * (r g).map (algebraMap _ _) := by
  have uq : ∀ g a b a' b' (R R' : Matrix (Fin n) (Fin n) (Qp p)), Deg g a b → Deg g a' b' →
      (acT σX ρ g (smulFrobeniusIterate ε V 0)).map (φX ^ b) = smulFrobeniusIterate ε V a * R.map (algebraMap _ _) →
      (acT σX ρ g (smulFrobeniusIterate ε V 0)).map (φX ^ b') = smulFrobeniusIterate ε V a' * R'.map (algebraMap _ _) → R = R' := by
    intro g a b a' b' R R' d d' e e'
    have e1 := congrArg (·.map (φX ^ b')) e
    have e2 := congrArg (·.map (φX ^ b)) e'
    simp only [map_pow_pow, map_alg, smulFrobeniusIterate_map_frobenius_pow hε] at e1 e2
    rw [add_comm b b', deg_uniq d d'] at e1
    exact keyU hε (a' + b) (VkP V (a' + b)) R R' (e1.symm.trans e2)
  refine ⟨fun g => if h : ∃ R : Matrix (Fin n) (Fin n) (Qp p), ∀ a b, Deg g a b →
      (acT σX ρ g (smulFrobeniusIterate ε V 0)).map (φX ^ b) = smulFrobeniusIterate ε V a * R.map (algebraMap _ _) then h.choose else 0,
    fun g hg a b d => ?_⟩
  have ex : ∃ R : Matrix (Fin n) (Fin n) (Qp p), ∀ a b, Deg g a b →
      (acT σX ρ g (smulFrobeniusIterate ε V 0)).map (φX ^ b) = smulFrobeniusIterate ε V a * R.map (algebraMap _ _) := by
    obtain ⟨R, hR⟩ := weil_one hρ hU le hε hV hg d
    refine ⟨R, fun a' b' d' => ?_⟩
    obtain ⟨R', hR'⟩ := weil_one hρ hU le hε hV hg d'
    rwa [uq g a b a' b' R R' d d' hR hR']
  simp only [dif_pos ex]
  exact ex.choose_spec a b d

theorem r_T0 (hε : IsInvariantIdempotentCycle U m ε) {T0 : GL (Fin n) (Qp p)} (hT : smulFrobeniusIterate ε V m = smulFrobeniusIterate ε V 0 * T0.val.map (algebraMap _ _))
    {g : Γ p} {a b : ℕ} {R : Matrix (Fin n) (Fin n) (Qp p)}
    (e : (acT σX ρ g (smulFrobeniusIterate ε V 0)).map (φX ^ b) = smulFrobeniusIterate ε V a * R.map (algebraMap _ _)) : R * T0.val = T0.val * R := by
  have e1 : (acT σX ρ g (smulFrobeniusIterate ε V m)).map (φX ^ b) = smulFrobeniusIterate ε V (a + m) * R.map (algebraMap _ _) := by
    rw [← smulFrobeniusIterate_zero_map_frobenius_pow hε V m, ac_φk, map_pow_pow, add_comm m b, ← map_pow_pow, e, map_alg, smulFrobeniusIterate_map_frobenius_pow hε]
  have e2 : (acT σX ρ g (smulFrobeniusIterate ε V m)).map (φX ^ b) =
      smulFrobeniusIterate ε V a * R.map (algebraMap _ _) * T0.val.map (algebraMap _ _) := by
    rw [hT, ac_alg, map_alg, e]
  have e3 : smulFrobeniusIterate ε V (a + m) = smulFrobeniusIterate ε V a * T0.val.map (algebraMap _ _) := by
    rw [add_comm a m, ← smulFrobeniusIterate_map_frobenius_pow hε V a m, hT, map_alg, smulFrobeniusIterate_zero_map_frobenius_pow hε]
  refine (keyU hε a (VkP V a) _ _ ?_).symm
  change smulFrobeniusIterate ε V a * _ = smulFrobeniusIterate ε V a * _
  rw [alg_mul, alg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e3, ← e1, e2]

end
end SemistableCompatibility.WeilActionExistence
end
section

open scoped Classical TensorProduct Matrix
open Polynomial

namespace SemistableCompatibility.WeilDeligneBasis
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G SemistableCompatibility.FrobeniusIdempotentExistence SemistableCompatibility.InvariantMatrixCoefficients SemistableCompatibility.FrobeniusIterateDerivation SemistableCompatibility.MonodromyMatrixExistence SemistableCompatibility.WeilActionExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ : LRep p n} {H U : Subgroup (Γ p)}

theorem pow_mul_eq_smul_mul_pow {k N : Matrix (Fin n) (Fin n) (Qp p)} (h : k * N = (p : Qp p) • (N * k)) (i : ℕ) :
    k ^ i * N = ((p : Qp p) ^ i) • (N * k ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.mul_assoc, ih, Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc, ← pow_succ']

theorem basis_core (hρ : IsRepL H ρ) [U.Normal] (hU : IsOpen (U : Set (Γ p))) (le : U ≤ H)
    (V : GL (Fin n) (TT p)[X]) (hV : ∀ g ∈ U, acT σX ρ g V.val = V.val) :
    ∃ (W : GL (Fin n) (TT p)[X]) (N0 : Matrix (Fin n) (Fin n) (Qp p)) (r : Γ p → Matrix (Fin n) (Fin n) (Qp p)),
      (∀ g ∈ U, acT σX ρ g W.val = W.val) ∧ DmX W.val = W.val * N0.map (algebraMap _ _) ∧
      ∀ g ∈ H, ∀ a b, Deg g a b →
        (acT σX ρ g W.val).map (φX ^ b) = W.val.map (φX ^ a) * (r g).map (algebraMap _ _) := by
  have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, ε, hε⟩ := ex_eps hU
  obtain ⟨N0, hN⟩ := ex_N0 hU hε hV
  obtain ⟨T0, hT⟩ := ex_T0 hU hε hV
  obtain ⟨r, hr⟩ := ex_r hρ hU le hε hV
  obtain ⟨s, hs1, hs2⟩ := ex_s (p := p) m hε.pos
  obtain ⟨k, hk1, hk2⟩ := GeneralisedEigenspaceScaling.scale_mat T0.val N0 T0.isUnit ((p : Qp p) ^ m) p (pow_ne_zero _ hp0)
    (monodromy_mul_frobenius_eq_p_pow_smul hε hN hT) s hs1 hs2
  let K : ℕ → Matrix (Fin n) (Fin n) (TT p)[X] := fun i => (k ^ i).val.map (algebraMap _ _)
  let Ki : ℕ → Matrix (Fin n) (Fin n) (TT p)[X] := fun i => (k ^ i)⁻¹.val.map (algebraMap _ _)
  have KK : ∀ i, K i * Ki i = 1 := fun i => by
    simp only [K, Ki, ← alg_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have KK' : ∀ i, Ki i * K i = 1 := fun i => by
    simp only [K, Ki, ← alg_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have e1 : (∑ i ∈ Finset.range m, C (ε i) • ((VkP V i).val * K i)) *
      (∑ i ∈ Finset.range m, C (ε i) • (Ki i * (VkP V i)⁻¹.val)) = 1 :=
    glue (fun i => C (ε i)) _ _ (fun i j hi hj hij => by rw [← C_mul, hε.ortho i j hi hj hij, C_0])
      (fun i => by rw [← C_mul, hε.idem]) (by rw [← map_sum, hε.sum, C_1]) fun i => by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K i), KK, Matrix.one_mul, Units.mul_inv]
  let W : GL (Fin n) (TT p)[X] := ⟨_, _, e1, mul_eq_one_comm.1 e1⟩
  have hW : W.val = ∑ i ∈ Finset.range m, smulFrobeniusIterate ε V i * K i :=
    show (∑ i ∈ Finset.range m, C (ε i) • ((VkP V i).val * K i)) = _ from Finset.sum_congr rfl fun i _ => (Matrix.smul_mul _ _ _).symm
  refine ⟨W, N0, r, fun g hg => ?_, ?_, fun g hg a b d => ?_⟩
  · rw [hW, ac_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ac_alg, smulFrobeniusIterate_invariant hε hV i g hg]
  · rw [hW, matrixDerivation_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matrixDerivation_mul_map_algebraMap, hN, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_smul, ← alg_mul,
      ← alg_mul, ← alg_smul, Units.val_pow_eq_pow_val, pow_mul_eq_smul_mul_pow hk1]
  · have hR : r g * k.val = k.val * r g := hk2 _ (r_T0 hε hT (hr g hg a b d))
    rw [hW, ac_sum, map_sum', map_sum', Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ac_alg, map_alg, map_alg, ← smulFrobeniusIterate_zero_map_frobenius_pow hε V i, ac_φk, map_pow_pow, add_comm i b, ← map_pow_pow,
      hr g hg a b d, map_alg, smulFrobeniusIterate_zero_map_frobenius_pow hε, smulFrobeniusIterate_map_frobenius_pow hε, smulFrobeniusIterate_map_frobenius_pow hε, Matrix.mul_assoc, Matrix.mul_assoc, ← alg_mul,
      ← alg_mul, add_comm a i]
    rw [Units.val_pow_eq_pow_val]
    rw [(Commute.pow_right hR i).eq]

end
end SemistableCompatibility.WeilDeligneBasis
end
