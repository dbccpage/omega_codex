import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.TateAlgebra

noncomputable section

open DeRhamLocal Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace Prepare

open Tate

theorem norm_sub_le (f g : Tate p) : ‖f - g‖ ≤ max ‖f‖ ‖g‖ := by
  have h := IsUltrametricDist.norm_add_le_max f (-g)
  rwa [norm_neg, ← sub_eq_add_neg] at h

theorem norm_eq_of_near {f g : Tate p} (h : ‖f - g‖ < ‖g‖) : ‖f‖ = ‖g‖ := by
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at e

theorem norm_unit {u : Tate p} (h : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have e := norm_eq_of_near (f := u) (g := 1) (by rwa [norm_one])
  rwa [norm_one] at e

theorem unit_mul {u v : Tate p} (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1) : ‖u * v - 1‖ < 1 := by
  have e : u * v - 1 = u * (v - 1) + (u - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hu)
  rwa [norm_mul, norm_unit hu, one_mul]

theorem unit_inv {u : Tate p} (hu : ‖u - 1‖ < 1) : ∃ v : Tate p, ‖v - 1‖ < 1 ∧ u * v = 1 := by
  have h : IsUnit (1 - (1 - u)) := isUnit_one_sub_of_norm_lt_one (by rwa [norm_sub_rev])
  rw [sub_sub_cancel] at h
  obtain ⟨v, hv⟩ := h.exists_right_inv
  refine ⟨v, ?_, hv⟩
  have e : u * (v - 1) = 1 - u := by rw [mul_sub, hv, mul_one]
  have n := congrArg norm e
  rw [norm_mul, norm_unit hu, one_mul, norm_sub_rev 1 u] at n
  rwa [n]

def lin (Z : Multiset ℂ_[p]) : Tate p := (Z.map fun z => T p - algebraMap ℂ_[p] _ z).prod

theorem lin_zero : lin (0 : Multiset ℂ_[p]) = 1 := by simp [lin]

theorem lin_cons (z : ℂ_[p]) (Z : Multiset ℂ_[p]) : lin (z ::ₘ Z) = (T p - algebraMap ℂ_[p] _ z) * lin Z := by simp [lin]

theorem aeval_prod (Z : Multiset ℂ_[p]) : aeval (T p) (Z.map (X - C ·)).prod = lin Z := by
  induction Z using Multiset.induction_on with
  | empty => simp [lin]
  | cons z Z ih => rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, lin_cons, map_sub, aeval_X, aeval_C]

theorem norm_lin {Z : Multiset ℂ_[p]} (h : ∀ z ∈ Z, ‖z‖ ≤ 1) : ‖lin Z‖ = 1 := by
  induction Z using Multiset.induction_on with
  | empty => rw [lin_zero, norm_one]
  | cons z Z ih =>
    rw [lin_cons, norm_mul, norm_T_sub (h z (Multiset.mem_cons_self _ _)), ih fun w hw => h w (Multiset.mem_cons_of_mem hw),
      one_mul]

def Factors (f : Tate p) : Prop := ∃ (c : ℂ_[p]) (Z : Multiset ℂ_[p]) (u : Tate p), c ≠ 0 ∧ (∀ z ∈ Z, ‖z‖ ≤ 1) ∧
    ‖u - 1‖ < 1 ∧ f = algebraMap ℂ_[p] _ c * lin Z * u

theorem Factors.scale {f v : Tate p} {a : ℂ_[p]} (h : Factors f) (ne : a ≠ 0) (hv : ‖v - 1‖ < 1) :
    Factors (algebraMap ℂ_[p] _ a * f * v) := by
  obtain ⟨c, Z, u, hc, hZ, hu, rfl⟩ := h
  exact ⟨a * c, Z, u * v, mul_ne_zero ne hc, hZ, unit_mul hu hv, by rw [map_mul]; ring⟩

theorem factors_lin (Z : Multiset ℂ_[p]) : Factors (lin Z) := by
  induction Z using Multiset.induction_on with
  | empty => exact ⟨1, 0, 1, one_ne_zero, by simp, by simp, by simp⟩
  | cons z Z ih =>
    by_cases hz : ‖z‖ ≤ 1
    · obtain ⟨c, W, u, hc, hW, hu, e⟩ := ih
      refine ⟨c, z ::ₘ W, u, hc, fun w hw => ?_, hu, by rw [lin_cons, lin_cons, e]; ring⟩
      rcases Multiset.mem_cons.1 hw with rfl | hw
      exacts [hz, hW w hw]
    · have lt : 1 < ‖z‖ := not_le.1 hz
      have ne : z ≠ 0 := norm_pos_iff.1 (one_pos.trans lt)
      have hT : ‖T p‖ = 1 := by simpa using norm_T_sub (p := p) (c := 0) (by simp)
      have hv : ‖(1 - algebraMap ℂ_[p] (Tate p) z⁻¹ * T p) - 1‖ < 1 := by
        rw [sub_sub_cancel_left, norm_neg, norm_mul, hT, mul_one, norm_algebraMap', norm_inv]
        exact inv_lt_one_of_one_lt₀ lt
      have e : algebraMap ℂ_[p] (Tate p) z * algebraMap ℂ_[p] (Tate p) z⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ ne, map_one]
      have h := ih.scale (neg_ne_zero.2 ne) hv
      have e' : lin (z ::ₘ Z) =
          algebraMap ℂ_[p] (Tate p) (-z) * lin Z * (1 - algebraMap ℂ_[p] (Tate p) z⁻¹ * T p) := by
        rw [lin_cons, map_neg]
        linear_combination (-(T p * lin Z)) * e
      rwa [e']

theorem factors_aeval {P : ℂ_[p][X]} (ne : P ≠ 0) : Factors (aeval (T p) P) := by
  have h := (factors_lin P.roots).scale (leadingCoeff_ne_zero.2 ne) (v := 1) (by simp)
  rw [(IsAlgClosed.splits P).eq_prod_roots, map_mul, aeval_prod, aeval_C]
  rwa [mul_one] at h

theorem exists_division {Z : Multiset ℂ_[p]} (h : ∀ z ∈ Z, ‖z‖ ≤ 1) : ∃ D : Tate p → Tate p, D 0 = 0 ∧
    (∀ f g, ‖D f - D g‖ ≤ ‖f - g‖) ∧ ∀ f, ∃ r : ℂ_[p][X], f = lin Z * D f + aeval (T p) r := by
  induction Z using Multiset.induction_on with
  | empty => exact ⟨id, rfl, fun _ _ => le_rfl, fun f => ⟨0, by simp [lin]⟩⟩
  | cons z Z ih =>
    obtain ⟨D, D0, Dle, Dr⟩ := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    have hz := h z (Multiset.mem_cons_self _ _)
    obtain ⟨x, hx⟩ := exists_point hz
    have dvd : ∀ f : Tate p, ∃ q, f - algebraMap ℂ_[p] _ (x f) = (T p - algebraMap ℂ_[p] _ z) * q := fun f => by
      rw [← hx]
      exact (point_eq_zero x).1 (by simp)
    choose d hd using dvd
    have d0 : d 0 = 0 := by
      have n := congrArg norm (hd 0)
      rw [norm_mul, norm_T_sub hz, one_mul, map_zero, map_zero, sub_zero, norm_zero] at n
      exact norm_eq_zero.1 n.symm
    have dle : ∀ f g, ‖d f - d g‖ ≤ ‖f - g‖ := fun f g => by
      have e : (T p - algebraMap ℂ_[p] _ z) * (d f - d g) = (f - g) - algebraMap ℂ_[p] _ (x (f - g)) := by
        rw [mul_sub, ← hd, ← hd, map_sub, map_sub]
        ring
      have n := congrArg norm e
      rw [norm_mul, norm_T_sub hz, one_mul] at n
      rw [n]
      refine (norm_sub_le _ _).trans (max_le le_rfl ?_)
      rw [norm_algebraMap']
      exact norm_point x _
    refine ⟨fun f => D (d f), by simp only [d0, D0], fun f g => (Dle _ _).trans (dle f g), fun f => ?_⟩
    obtain ⟨r, hr⟩ := Dr (d f)
    refine ⟨(X - C z) * r + C (x f), ?_⟩
    rw [lin_cons, map_add, map_mul, map_sub, aeval_X, aeval_C, aeval_C]
    linear_combination hd f + (T p - algebraMap ℂ_[p] _ z) * hr

theorem factors_near {Z : Multiset ℂ_[p]} (hZ : ∀ z ∈ Z, ‖z‖ ≤ 1) {f : Tate p} (near : ‖f - lin Z‖ < 1) : Factors f := by
  obtain ⟨D, D0, Dle, Dr⟩ := exists_division hZ
  have contr : ContractingWith ‖f - lin Z‖₊ fun q : Tate p => 1 - D ((f - lin Z) * q) := by
    refine ⟨near, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
    refine (Dle _ _).trans ?_
    rw [← mul_sub, norm_mul, coe_nnnorm]
  obtain ⟨q, hq⟩ : ∃ q : Tate p, 1 - D ((f - lin Z) * q) = q := ⟨_, contr.fixedPoint_isFixedPt⟩
  have le : ‖q - 1‖ ≤ ‖f - lin Z‖ * max ‖q - 1‖ 1 := by
    have a := Dle 0 ((f - lin Z) * q)
    rw [D0, zero_sub ((f - lin Z) * q), norm_neg, norm_mul] at a
    have e : q - 1 = 0 - D ((f - lin Z) * q) := by linear_combination -hq
    have b := IsUltrametricDist.norm_add_le_max (q - 1) 1
    rw [sub_add_cancel, norm_one] at b
    rw [← e] at a
    exact a.trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  have unit : ‖q - 1‖ < 1 := by
    by_contra hn
    have ge : 1 ≤ ‖q - 1‖ := not_lt.1 hn
    rw [max_eq_left ge] at le
    nlinarith
  obtain ⟨v, hv, inv⟩ := unit_inv unit
  obtain ⟨r, hr⟩ := Dr ((f - lin Z) * q)
  have e : f * q = aeval (T p) ((Z.map (X - C ·)).prod + r) := by
    rw [map_add, aeval_prod]
    linear_combination hr - lin Z * hq
  have nf : ‖f‖ = 1 := by
    have n := norm_eq_of_near (f := f) (g := lin Z) (by rwa [norm_lin hZ])
    rwa [norm_lin hZ] at n
  have ne : (Z.map (X - C ·)).prod + r ≠ 0 := fun z => by
    have n := congrArg norm e
    rw [z, map_zero, norm_zero, norm_mul, nf, norm_unit unit, one_mul] at n
    exact one_ne_zero n
  have h := (factors_aeval ne).scale one_ne_zero hv
  rwa [← e, map_one, one_mul, mul_assoc, inv, mul_one] at h

theorem factors {f : Tate p} (ne : f ≠ 0) : Factors f := by
  obtain ⟨P, hP⟩ := (dense (p := p)).exists_dist_lt f (norm_pos_iff.2 ne)
  rw [dist_eq_norm'] at hP
  have nP : ‖aeval (T p) P‖ = ‖f‖ := norm_eq_of_near hP
  have P0 : P ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at nP
    exact ne (norm_eq_zero.1 nP.symm)
  obtain ⟨c, Z, u, hc, hZ, hu, e⟩ := factors_aeval P0
  obtain ⟨v, hv, inv⟩ := unit_inv hu
  have ci : algebraMap ℂ_[p] (Tate p) c * algebraMap ℂ_[p] (Tate p) c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have back : algebraMap ℂ_[p] (Tate p) c * (algebraMap ℂ_[p] (Tate p) c⁻¹ * f * v) * u = f := by
    linear_combination (f * v * u) * ci + f * inv
  have near : ‖algebraMap ℂ_[p] (Tate p) c⁻¹ * f * v - lin Z‖ < 1 := by
    have e' : aeval (T p) P - f =
        -(algebraMap ℂ_[p] (Tate p) c * (algebraMap ℂ_[p] (Tate p) c⁻¹ * f * v - lin Z) * u) := by
      linear_combination e + back
    rw [e, norm_mul, norm_mul, norm_lin hZ, norm_unit hu, mul_one, mul_one] at nP
    rw [e', norm_neg, norm_mul, norm_mul, norm_unit hu, mul_one, nP] at hP
    exact (mul_lt_iff_lt_one_right (norm_pos_iff.2 ne)).1 hP
  have h := (factors_near hZ near).scale hc hu
  rwa [back] at h

end Prepare

namespace Tate

theorem exists_factors {f : Tate p} (ne : f ≠ 0) : ∃ (c : ℂ_[p]) (Z : Multiset ℂ_[p]) (u : Tate p), c ≠ 0 ∧ (∀ z ∈ Z, ‖z‖ ≤ 1) ∧
    ‖u - 1‖ < 1 ∧ f = algebraMap ℂ_[p] _ c * (Z.map fun z => T p - algebraMap ℂ_[p] _ z).prod * u := Prepare.factors ne

instance : IsPrincipalIdealRing (Tate p) := ⟨fun I => by
  obtain ⟨P, hP⟩ := (IsPrincipalIdealRing.principal (I.comap (aeval (R := ℂ_[p]) (T p)))).principal
  have mem : ∀ Q : ℂ_[p][X], aeval (T p) Q ∈ I ↔ P ∣ Q := fun Q => by
    rw [← Ideal.mem_comap, hP]
    exact Ideal.mem_span_singleton
  refine ⟨aeval (T p) P, le_antisymm (fun f hf => ?_) ?_⟩
  · by_cases ne : f = 0
    · rw [ne]
      exact zero_mem _
    obtain ⟨c, Z, u, -, -, hu, e⟩ := Prepare.factors ne
    obtain ⟨v, -, inv⟩ := Prepare.unit_inv hu
    rw [← Prepare.aeval_prod, ← aeval_C (T p), ← map_mul] at e
    have h := I.mul_mem_right v hf
    rw [e, mul_assoc, inv, mul_one, mem] at h
    rw [e]
    exact Ideal.mem_span_singleton.2 ((_root_.map_dvd _ h).mul_right u)
  · exact (Ideal.span_singleton_le_iff_mem I).2 ((mem P).2 dvd_rfl)⟩

end Tate

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
