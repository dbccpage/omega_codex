import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix
open ShtukaTheory.Abelian (Qbar GalQ IsPrimeOver IsFrob)

namespace Resolvent

theorem eq_of_map_eq {O k : Type} [CommRing O] [IsDomain O] [Field k] (φ : O →+* k) {N : ℕ} (hN : (N : k) ≠ 0) {a b : O}
    (ha : a ^ N = 1) (hb : b ^ N = 1) (h : φ a = φ b) : a = b := by
  by_contra ne
  have h1 := (Commute.all a b).geom_sum₂_mul N
  rw [ha, hb, sub_self] at h1
  have h2 := congrArg φ ((mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 ne))
  simp only [map_sum, map_mul, map_pow, h, map_zero] at h2
  rw [geom_sum₂_self] at h2
  have h0 : N ≠ 0 := by
    rintro rfl
    exact hN Nat.cast_zero
  have h3 : φ b ≠ 0 := ((IsUnit.of_pow_eq_one hb h0).map φ).ne_zero
  exact mul_ne_zero hN (pow_ne_zero _ h3) h2

def res {R : Type} [CommRing R] {n : ℕ} (m : ℕ) (ξ : ℕ → R) (w : ℕ → HomogeneousSquareMatrix n R) (b : ℕ) : HomogeneousSquareMatrix n R :=
  ∑ l ∈ Finset.range m, ξ l ^ b • w l

theorem res_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ} (m : ℕ) (ξ : ℕ → R) (w : ℕ → HomogeneousSquareMatrix n R) (b : ℕ) :
    (res m ξ w b).map φ = res m (fun l => φ (ξ l)) (fun l => (w l).map φ) b := by
  ext i s
  simp [res, Matrix.sum_apply]

theorem mul_res {R : Type} [CommRing R] {n m : ℕ} {ξ ξ' : ℕ → R} {w w' : ℕ → HomogeneousSquareMatrix n R} {γ : HomogeneousSquareMatrix n R} (h1 : ∀ l, ξ' l = ξ (l + 1))
    (h2 : ∀ l, γ * w' l = w (l + 1)) (h3 : ξ m = ξ 0) (h4 : w m = w 0) (b : ℕ) : γ * res m ξ' w' b = res m ξ w b := by
  simp only [res, Finset.mul_sum, Matrix.mul_smul, h1, h2]
  have h := Finset.sum_range_succ' (fun l => ξ l ^ b • w l) m
  rw [Finset.sum_range_succ, h3, h4] at h
  exact (add_right_cancel h).symm

theorem span_eq_top {k : Type} [Field k] {n m : ℕ} {ξ : ℕ → k} {w : ℕ → HomogeneousSquareMatrix n k} (hm : 0 < m)
    (hξ : Function.Injective fun l : Fin m => ξ l) (hw : IsUnit (w 0)) :
    Submodule.span k (Set.range fun c : ℕ × Fin (n + 1) => (res m ξ w c.1).col c.2) = ⊤ := by
  by_contra ne
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
  have top := (Matrix.linearIndependent_cols_iff_isUnit.2 hw).span_eq_top_of_card_eq_finrank' (by simp)
  refine f0 (LinearMap.ext_on_range top fun s => ?_)
  have h := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun l : Fin m => f ((w l).col s)) hξ fun b => by
    have h1 : f ((res m ξ w b).col s) = 0 := hf (Submodule.subset_span ⟨(b, s), rfl⟩)
    have h2 : (res m ξ w b).col s = ∑ l : Fin m, ξ l ^ (b : ℕ) • (w l).col s := by
      funext i
      simp [res, Matrix.sum_apply, Finset.sum_range]
    rw [h2, map_sum] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, mul_comm]
  exact congrFun h ⟨0, hm⟩

theorem exists_basis {k : Type} [Field k] {n m : ℕ} {ξ : ℕ → k} {w : ℕ → HomogeneousSquareMatrix n k} (hm : 0 < m)
    (hξ : Function.Injective fun l : Fin m => ξ l) (hw : IsUnit (w 0)) :
    ∃ c : Fin (n + 1) → ℕ × Fin (n + 1), IsUnit (of fun i s => res m ξ w (c s).1 i (c s).2) := by
  have := Submodule.exists_fun_fin_finrank_span_eq k (Set.range fun c : ℕ × Fin (n + 1) => (res m ξ w c.1).col c.2)
  rw [span_eq_top hm hξ hw, finrank_top, Module.finrank_fin_fun] at this
  obtain ⟨f, hf, -, li⟩ := this
  choose c hc using hf
  refine ⟨c, Matrix.linearIndependent_cols_iff_isUnit.1 ?_⟩
  convert li using 1
  funext s
  exact hc s

variable {v : AbsoluteValue Qbar ℝ} {O : ValuationSubring Qbar}

theorem residue_eq_zero (hO : IsRing v O) {a : O} (ha : v a < 1) : IsLocalRing.residue O a = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  have h1 : (a : Qbar) * b = 1 := by exact_mod_cast congrArg Subtype.val hb
  have h2 := congrArg v h1
  rw [map_mul, map_one] at h2
  have h3 := (hO b).1 b.2
  have h4 := v.nonneg a
  nlinarith

theorem mem_of_pow (hO : IsRing v O) {N : ℕ} (hN : N ≠ 0) {a : Qbar} (ha : a ^ N = 1) : a ∈ O := by
  have h := congrArg v ha
  rw [map_pow, map_one] at h
  exact (hO a).2 ((pow_eq_one_iff_of_nonneg (v.nonneg a) hN).1 h).le

end Resolvent

open Resolvent in
theorem aResolvent : AResolvent := by
  intro p v O n m w hv hO hm hw hw'
  let φ := IsLocalRing.residue O
  have hp := hv.prime.one_lt
  obtain ⟨N, hN⟩ : ∃ N, p ^ m = N + 1 := ⟨p ^ m - 1, (Nat.sub_add_cancel (Nat.one_le_pow _ _ hv.prime.pos)).symm⟩
  have hp0 : ((p : ℕ) : IsLocalRing.ResidueField O) = 0 := by
    rw [← map_natCast φ]
    refine residue_eq_zero hO ?_
    rw [show ((p : O) : Qbar) = p from map_natCast O.subtype p, hv.apply_eq]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)
  have hN0 : ((N : ℕ) : IsLocalRing.ResidueField O) ≠ 0 := fun h => by
    have := congrArg (Nat.cast : ℕ → IsLocalRing.ResidueField O) hN
    rw [Nat.cast_pow, hp0, zero_pow hm.ne', Nat.cast_add, h, zero_add, Nat.cast_one] at this
    exact zero_ne_one this
  have hN1 : N ≠ 0 := by
    rintro rfl
    exact hN0 Nat.cast_zero
  haveI : NeZero N := ⟨hN1⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar N
  let z : O := ⟨ζ, mem_of_pow hO hN1 hζ.pow_eq_one⟩
  have hz : z ^ N = 1 := Subtype.ext hζ.pow_eq_one
  have hz' (a : ℕ) : (z ^ a) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have inj : Function.Injective fun l : Fin m => φ (z ^ p ^ (l : ℕ)) := fun l l' h => by
    have h1 : ζ ^ p ^ (l : ℕ) = ζ ^ p ^ (l' : ℕ) := congrArg Subtype.val (eq_of_map_eq φ hN0 (hz' _) (hz' _) h)
    have h2 (l : Fin m) : ∃ a < N, p ^ (l : ℕ) = a + 1 := by
      have := Nat.pow_lt_pow_right hp l.2
      have := Nat.one_le_pow l _ hv.prime.pos
      exact ⟨p ^ (l : ℕ) - 1, by omega, by omega⟩
    obtain ⟨a, ha, e⟩ := h2 l
    obtain ⟨a', ha', e'⟩ := h2 l'
    rw [e, e', pow_succ, pow_succ] at h1
    have h3 := hζ.pow_inj ha ha' (mul_right_cancel₀ (hζ.ne_zero hN1) h1)
    exact Fin.ext (Nat.pow_right_injective hp (by rw [h3, ← e'] at e; exact e))
  obtain ⟨c, hc⟩ := exists_basis (ξ := fun l => φ (z ^ p ^ l)) (w := fun l => (w l).map φ) hm inj (hw.map φ.mapMatrix)
  refine ⟨of fun i s => res m (fun l => z ^ p ^ l) w (c s).1 i (c s).2, ?_, fun σ γ hσ h => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det] at hc ⊢
    rw [← isUnit_map_iff φ, RingHom.map_det]
    convert hc using 2
    ext i s
    exact congrFun (congrFun (res_map φ m _ w (c s).1) i) (c s).2
  · have h1 : σ ζ ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    have h2 : σ ζ = ζ ^ p := congrArg Subtype.val (eq_of_map_eq φ hN0 (a := ⟨σ ζ, mem_of_pow hO hN1 h1⟩) (Subtype.ext h1) (hz' p) (by
      rw [← sub_eq_zero, ← map_sub]
      exact residue_eq_zero hO (hσ ζ ((hO ζ).1 z.2))))
    let ψ : O →+* Qbar := (σ : Qbar →+* Qbar).comp O.subtype
    have key (b : ℕ) : γ * (res m (fun l => z ^ p ^ l) w b).map ψ = (res m (fun l => z ^ p ^ l) w b).map O.subtype := by
      rw [res_map, res_map]
      refine mul_res (fun l => ?_) h ?_ ?_ b
      · rw [map_pow, map_pow, pow_succ', pow_mul]
        exact congrArg (· ^ p ^ l) h2
      · rw [hN, pow_succ, hz, one_mul, pow_zero, pow_one]
      · rw [hw']
    ext i s
    exact congrFun (congrFun (key (c s).1) i) (c s).2

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
