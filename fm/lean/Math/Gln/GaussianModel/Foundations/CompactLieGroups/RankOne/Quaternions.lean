import Mathlib

noncomputable section
namespace GaussianFoundations.Lie
open Quaternion Set Topology

abbrev S3 := Metric.sphere (0 : ℍ) 1

namespace S3
variable {a b u v u' v' : S3}

instance : ConnectedSpace S3 := isConnected_iff_connectedSpace.1 (isConnected_sphere (by simp [rank_eq_four]) 0 zero_le_one)

theorem mem {q : ℍ} : q ∈ S3 ↔ q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
  rw [← normSq_def', normSq_eq_norm_mul_self, ← sq, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, mem_sphere_zero_iff_norm]

theorem sum_sq (a : S3) : a.1.re ^ 2 + a.1.imI ^ 2 + a.1.imJ ^ 2 + a.1.imK ^ 2 = 1 := mem.1 a.2

theorem inv_eq (a : S3) : a.1⁻¹ = star a.1 := inv_eq_of_mul_eq_one_right (by simp [self_mul_star, normSq_eq_norm_mul_self])

theorem ext_iff : a = b ↔ a.1.re = b.1.re ∧ a.1.imI = b.1.imI ∧ a.1.imJ = b.1.imJ ∧ a.1.imK = b.1.imK :=
  Subtype.ext_iff.trans QuaternionAlgebra.ext_iff

@[simp] protected theorem neg_mul (a b : S3) : -a * b = -(a * b) := Subtype.ext (neg_mul a.1 b.1)
@[simp] protected theorem mul_neg (a b : S3) : a * -b = -(a * b) := Subtype.ext (mul_neg a.1 b.1)
@[simp] protected theorem inv_neg (a : S3) : (-a)⁻¹ = -a⁻¹ := Subtype.ext (inv_neg (a := a.1))

@[simps] def I : S3 := ⟨⟨0, 1, 0, 0⟩, mem.2 (by simp)⟩
@[simps] def J : S3 := ⟨⟨0, 0, 1, 0⟩, mem.2 (by simp)⟩

attribute [fun_prop] continuous_re continuous_imI continuous_imJ continuous_imK

theorem re_cont {X : Type*} [TopologicalSpace X] {f : X → S3} (h : Continuous f) : Continuous fun x => (f x).1.re := by fun_prop

theorem comm_cont (a : S3) : Continuous fun g => g * a * g⁻¹ * a⁻¹ := (IsTopologicalGroup.continuous_conj' a).mul_const _

theorem re_le (a : S3) : a.1.re ≤ 1 := by nlinarith [sum_sq a]

theorem re_eq_one : a.1.re = 1 ↔ a = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := sum_sq a
  simp [ext_iff, h] at this ⊢
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem re_conj (g a : S3) : (g * a * g⁻¹).1.re = a.1.re := by
  simp [inv_eq]; linear_combination a.1.re * sum_sq g

theorem sq_eq_one (h : a * a = 1) : a = 1 ∨ a = -1 := by simpa [Subtype.ext_iff, mul_self_eq_one_iff] using h

theorem inv_pure (h : u.1.re = 0) : u⁻¹ = -u := by simp [ext_iff, inv_eq, h]

theorem central (i : Commute a I) (j : Commute a J) : a = 1 ∨ a = -1 := by
  have := sum_sq a
  simp [commute_iff_eq, ext_iff] at i j
  exact sq_eq_one (re_eq_one.1 (by simp; grind))

theorem polar (x : ℍ) : ∃ (r : ℝ) (g : S3), x = r • g.1 ∧ (x.re = 0 → g.1.re = 0) := by
  obtain rfl | n := eq_or_ne x 0
  · exact ⟨0, I, (zero_smul _ _).symm, fun _ => rfl⟩
  · exact ⟨‖x‖, ⟨‖x‖⁻¹ • x, by simp [norm_smul, n]⟩, by simp [n], fun h => by simp [h]⟩

theorem normalize {x : ℍ} (n : x ≠ 0) : ∃ g : S3, ∀ a b : S3, SemiconjBy x a b → g * a * g⁻¹ = b := by
  obtain ⟨r, g, rfl, -⟩ := polar x
  exact ⟨g, fun a b h => mul_inv_eq_of_eq_mul <| Subtype.ext <| smul_right_injective ℍ (left_ne_zero_of_smul n) (by simpa using h.eq)⟩

theorem conj_of_re (h : a.1.re = b.1.re) : ∃ g, g * a * g⁻¹ = b := by
  by_cases! z : ∀ x, b.1 * x = x * star a.1
  · have p := z 1; have i := z I; have j := z J
    simp [Quaternion.ext_iff] at p i j
    exact ⟨1, by simp [ext_iff]; grind⟩
  obtain ⟨x, n⟩ := z
  refine (normalize (sub_ne_zero.2 n)).imp fun g k => k _ _ ?_
  have := sum_sq a; have := sum_sq b
  apply Quaternion.ext <;> simp <;> grind

theorem conj_pair (hu : u.1.re = 0) (hv : v.1.re = 0) (hu' : u'.1.re = 0) (hv' : v'.1.re = 0) (h : (u * v).1.re = (u' * v').1.re) :
    ∃ g, g * u * g⁻¹ = u' ∧ g * v * g⁻¹ = v' := by
  wlog e : u = u' generalizing u v
  · obtain ⟨k, e⟩ := conj_of_re (hu.trans hu'.symm)
    obtain ⟨g, p⟩ := this ((re_conj k u).trans hu) ((re_conj k v).trans hv) (by rwa [conj_mul, re_conj]) e
    exact ⟨g * k, by simpa [mul_assoc] using p⟩
  subst e
  generalize c : (u * v').1.re = r at h
  have key {v : S3} (hv : v.1.re = 0) (h : (u * v).1.re = r) :
      ∃ w : ℍ, v.1 = w - r • u.1 ∧ SemiconjBy u.1 w (-w) ∧ w * w = (r * r - 1 : ℝ) := by
    have := sum_sq u; have := sum_sq v
    simp at h
    refine ⟨v.1 + r • u.1, by simp, ?_, ?_⟩ <;> apply Quaternion.ext <;> simp [hu, hv] <;> grind
  obtain ⟨w, e, s, q⟩ := key hv h
  obtain ⟨w', e', s', q'⟩ := key hv' c
  obtain ⟨x, n, c, s⟩ : ∃ x ≠ 0, Commute u.1 x ∧ SemiconjBy x w w' := by
    by_cases z : w + w' = 0
    · exact ⟨u, ne_zero_of_mem_unit_sphere u, rfl, neg_eq_of_add_eq_zero_right z ▸ s⟩
    refine ⟨(w + w') * w, mul_ne_zero z fun o => z ?_, ?_, .mul_left ?_ (Commute.refl w)⟩
    · simpa [o] using q'.trans q.symm
    · have := (s.add_right s').mul_right s
      rwa [← neg_add, neg_mul_neg] at this
    · rw [SemiconjBy, add_mul, mul_add, q, q', add_comm]
  exact (normalize n).imp fun g k => ⟨k _ _ c.symm, k _ _ (e ▸ e' ▸ s.sub_right (c.symm.smul_right r))⟩

theorem exists_axis (h : Commute a b) : ∃ u : S3, u.1.re = 0 ∧ Commute u a ∧ Commute u b := by
  have axis (a : S3) : ∃ (r s : ℝ) (u : S3), u.1.re = 0 ∧ a.1 = r + s • u.1 :=
    have ⟨s, u, e, h⟩ := polar a.1.im
    ⟨_, s, u, h rfl, e ▸ a.1.re_add_im.symm⟩
  obtain ⟨r, s, u, hu, e⟩ := axis a
  obtain ⟨r', s', v, hv, f⟩ := axis b
  obtain c | rfl : u.1 * b.1 = b.1 * u.1 ∨ s = 0 := or_iff_not_imp_right.2 fun n => by
    simpa [commute_iff_eq, Subtype.ext_iff, e, add_mul, mul_add, coe_commutes, n] using h
  · exact ⟨u, hu, by simp [commute_iff_eq, Subtype.ext_iff, e, add_mul, mul_add, coe_commutes, c]⟩
  · exact ⟨v, hv, by simp [commute_iff_eq, Subtype.ext_iff, e, f, add_mul, mul_add, coe_commutes]⟩

theorem exists_circle (h : u.1.re = 0) : ∃ f : Circle →* S3, Continuous f ∧ (∀ z, (f z).1.re = z.1.re) ∧ ∀ a, Commute u a → ∃ z, f z = a := by
  have s := sum_sq u
  let f := Complex.liftAux u.1 (by ext <;> simp [h] <;> grind)
  have m (z) : f z ∈ S3 ↔ z ∈ Metric.sphere 0 1 := by
    rw [mem]; simp [f, h, Complex.norm_def, Complex.normSq_apply]; grind
  refine ⟨.mk' (fun z => ⟨f z, (m z).2 z.2⟩) fun z w => Subtype.ext (map_mul f _ _),
    (f.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _, by simp [f, h], fun a c => ?_⟩
  have e : f ⟨a.1.re, -(u.1 * a.1).re⟩ = a := by
    simp [commute_iff_eq, ext_iff, h] at c
    ext <;> simp [f, h] <;> grind
  exact ⟨⟨_, (m _).1 (mem_of_eq_of_mem e a.2)⟩, Subtype.ext e⟩

theorem eq_top_of_nhds {K : Subgroup S3} (h : (K : Set S3) ∈ 𝓝 1) : K = ⊤ :=
  have o := K.isOpen_of_mem_nhds h
  SetLike.coe_injective (IsClopen.eq_univ ⟨K.isClosed_of_isOpen o, o⟩ ⟨1, K.one_mem⟩)

theorem normal (N : Subgroup S3) [n : N.Normal] (t : N ≠ ⊤) (m : a ∈ N) : a = 1 ∨ a = -1 := by
  suffices ∀ b, Commute a b from central (this _) (this _)
  refine fun b => by_contra fun c => t (eq_top_of_nhds ?_)
  let f (g : S3) := (g * a * g⁻¹ * a⁻¹).1.re
  have l : f b < 1 := (re_le _).lt_of_ne fun e => c (commutatorElement_eq_one_iff_commute.1 (re_eq_one.1 e)).symm
  filter_upwards [(isOpen_lt (g := fun q : S3 => q.1.re) continuous_const (by fun_prop)).mem_nhds (x := 1) l] with q l
  obtain ⟨g, e⟩ := intermediate_value_univ b 1 (f := f) (re_cont (comm_cont a)) ⟨l.le, (re_le q).trans (re_eq_one.2 (by simp)).ge⟩
  obtain ⟨k, rfl⟩ := conj_of_re e
  exact n.conj_mem _ (mul_mem (n.conj_mem a m g) (inv_mem m)) k

theorem perfect : commutator S3 = ⊤ := by_contra fun t => by
  have := normal (commutator S3) t (Subgroup.commutator_mem_commutator (g₁ := ⟨⟨3 / 5, 4 / 5, 0, 0⟩, mem.2 (by norm_num)⟩) (g₂ := J) trivial trivial)
  norm_num [commutatorElement_def, mul_inv_eq_iff_eq_mul] at this
  norm_num [ext_iff] at this

end S3
end GaussianFoundations.Lie
