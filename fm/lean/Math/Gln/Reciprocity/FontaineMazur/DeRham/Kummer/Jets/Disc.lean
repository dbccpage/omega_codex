import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.DenseSubring
import Gln.ForMathlib.Compatibility.ShortNames

noncomputable section

open Polynomial Finset

namespace FontaineMazurTheory.DeRham.Kummer.Jets

open Jet (orderSupportSubmodule IsSystem disc HasDifferent)

variable {L Γ : Type} [CommRing L] [Fintype Γ] [DecidableEq Γ] {ϖ r : L} {z : Γ → L} {𝔡 b : ℕ}

def expansion (z : Γ → L) (r : L) : L[X] →ₐ[L] Γ → L[X] := Pi.algHom _ _ fun γ => aeval (C (z γ) + C r * X)

omit [Fintype Γ] [DecidableEq Γ] in
theorem expansion_apply (P : L[X]) (γ : Γ) : expansion z r P γ = P.comp (C (z γ) + C r * X) := rfl

omit [Fintype Γ] [DecidableEq Γ] in
theorem isChart_id : IsChart (LinearMap.id (R := L) (M := Γ → L[X])) fun _ => X :=
  ⟨pi_dvd_iff.trans mem_slab_univ_iff.symm, fun _ g => ⟨g, by simp⟩⟩

structure IsCluster (ϖ : L) (z : Γ → L) (r : L) (𝔡 b : ℕ) : Prop where
  ne_zero : ϖ ≠ 0
  different : ∀ γ, Associated (ϖ ^ 𝔡) ((Lagrange.nodal (univ.erase γ) z).eval (z γ))
  radius : Associated (ϖ ^ b) r
  le : 𝔡 ≤ b

namespace IsCluster

variable (h : IsCluster ϖ z r 𝔡 b)
include h

theorem exists_erase (γ : Γ) :
    ∃ v : L[X], IsCoprime v X ∧ expansion z r (Lagrange.nodal (univ.erase γ) z) γ = C (ϖ ^ 𝔡) * v := by
  obtain ⟨u, hu⟩ := h.different γ
  obtain ⟨s, hs⟩ := (pow_dvd_pow ϖ h.le).trans h.radius.dvd
  obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (p := Lagrange.nodal (univ.erase γ) z) (a := z γ)
  refine ⟨C u.1 + X * (C s * Q.comp (C (z γ) + C r * X)),
    .add_mul_left_left ⟨C u⁻¹.1, 0, by simp [← C_mul]⟩ _, ?_⟩
  rw [← hu, sub_eq_iff_eq_add] at hQ
  simp only [expansion_apply, hQ, add_comp, mul_comp, sub_comp, X_comp, C_comp, hs, C_mul]
  ring

theorem exists_nodal : ∃ v : Γ → L[X], IsCoprime v (fun _ => X) ∧
    expansion z r (Lagrange.nodal univ z) = ϖ ^ (b + 𝔡) • ((fun _ => X) * v) := by
  choose v cop e using h.exists_erase
  obtain ⟨u, hu⟩ := h.radius
  choose p q one using fun γ => (isCoprime_mul_unit_left_left (u.isUnit.map C) ..).2 (cop γ)
  refine ⟨fun γ => C u.1 * v γ, ⟨p, q, funext one⟩, funext fun γ => ?_⟩
  rw [Lagrange.nodal_eq_mul_nodal_erase (mem_univ γ), map_mul, Pi.mul_apply, e]
  simp only [expansion_apply, sub_comp, X_comp, C_comp, ← hu, Pi.smul_apply, Pi.mul_apply, smul_eq_C_mul, pow_add, C_mul]
  ring

theorem bounded (n : ℕ) (g : Γ → L[X]) :
    ∃ P, (fun _ => X) ^ n ∣ ϖ ^ ((b + 𝔡) * n) • g - expansion z r P := by
  classical
  change ϖ ^ ((b + 𝔡) * n) • g ∈ jets .id (expansion z r) (fun _ => X) n
  rw [← univ_sum_single g, smul_sum]
  refine Submodule.sum_mem _ fun γ _ => ?_
  have one (f : L[X]) : ∃ P, X ^ n ∣ C (ϖ ^ b) ^ n * f - expansion z r P γ := by
    obtain ⟨s, hs⟩ := h.radius.symm.dvd
    induction n generalizing f with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨P, Q, e⟩ := ih f.divX
      refine ⟨C (ϖ ^ b) ^ (n + 1) * C (f.coeff 0) + C s * (X - C (z γ)) * P, C r * C s * Q, ?_⟩
      simp only [expansion_apply, hs, C_mul, add_comp, mul_comp, sub_comp, pow_comp, X_comp, C_comp] at e ⊢
      linear_combination C r * C s * X * e - (C r * C s) ^ (n + 1) * divX_mul_X_add f
  obtain ⟨v, cop, e⟩ := h.exists_erase γ
  obtain ⟨p, q, hp⟩ := cop.pow (m := n) (n := n)
  obtain ⟨P, Q, hP⟩ := one (p * g γ)
  refine ⟨Lagrange.nodal (univ.erase γ) z ^ n * P, pi_dvd_iff.2 fun γ' => ?_⟩
  simp only [map_mul, map_pow, LinearMap.id_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply]
  rcases eq_or_ne γ' γ with rfl | ne
  · refine ⟨C (ϖ ^ 𝔡) ^ n * (v ^ n * Q + C (ϖ ^ b) ^ n * q * g γ'), ?_⟩
    simp only [e, Pi.single_eq_same, smul_eq_C_mul, C_pow] at hP ⊢
    linear_combination (C ϖ ^ 𝔡) ^ n * (v ^ n * hP - (C ϖ ^ b) ^ n * g γ' * hp)
  rw [Pi.single_eq_of_ne ne, smul_zero, zero_sub, dvd_neg]
  refine (pow_dvd_pow_of_dvd ?_ n).mul_right _
  simpa [X_dvd_iff, coeff_zero_eq_eval_zero, expansion_apply] using
    Lagrange.eval_nodal_at_node (v := z) (mem_erase.2 ⟨ne, mem_univ _⟩)

theorem disc_eq : disc (Ideal.span {ϖ}) z r = jets .id (expansion z r) fun _ => X := by
  funext n
  have e : LinearMap.range (Jet.expand z r) ⊔ orderSupportSubmodule L .univ n = jets .id (expansion z r) (fun _ => X) n :=
    le_antisymm (sup_le (fun _ ⟨P, e⟩ => ⟨P, 0, (sub_eq_zero.2 e.symm).trans (mul_zero _).symm⟩) isChart_id.orderSupportSubmodule_le_jets)
      fun f ⟨P, hP⟩ => Submodule.mem_sup.2 ⟨_, ⟨P, rfl⟩, _, isChart_id.dvd_iff.1 hP, add_sub_cancel ..⟩
  rw [disc, e]
  exact le_antisymm (iInf_le_of_le ((b + 𝔡) * n) (sup_le le_rfl (isOpenAt_iff.1 (h.bounded n))))
    (le_iInf fun _ => le_sup_left)

variable [IsDomain L]

theorem injective : Function.Injective z := fun γ γ' e => by_contra fun ne =>
  (h.different γ').ne_zero_iff.1 (pow_ne_zero _ h.ne_zero)
    (e ▸ Lagrange.eval_nodal_at_node (mem_erase.2 ⟨ne, mem_univ _⟩))

theorem nodal_dvd {P : L[X]} (root : ∀ γ, P.eval (z γ) = 0) : Lagrange.nodal univ z ∣ P := by
  rcases eq_or_ne P 0 with rfl | ne
  · simp
  have := (Multiset.prod_X_sub_C_dvd_iff_le_roots ne (univ.val.map z)).2 <|
    (Multiset.le_iff_subset (univ.nodup.map h.injective)).2 <|
      Multiset.forall_mem_map_iff.2 fun γ _ => (mem_roots ne).2 (root γ)
  rwa [Multiset.map_map] at this

theorem isSystem : IsSystem (Ideal.span {ϖ}) (b + 𝔡) (b + 𝔡) (disc (Ideal.span {ϖ}) z r) := by
  obtain ⟨v, cop, e⟩ := h.exists_nodal
  have reg : IsLeftRegular (fun _ => X : Γ → L[X]) := Pi.isLeftRegular_iff.2 fun _ => isRegular_X.left
  rw [h.disc_eq]
  refine isChart_id.isSystem reg (fun γ => cop.map (Pi.evalRingHom _ γ)) cop (fun _ => rfl) e
    (fun n P => pow_dvd_of_pow_dvd_map reg (e.trans (mul_smul_comm ..).symm) (fun g hg => ?_) fun P hP => ?_) h.bounded
  · refine cop.symm.dvd_of_dvd_mul_left (pi_dvd_iff.2 fun γ => ?_)
    simpa [X_dvd_iff, h.ne_zero] using pi_dvd_iff.1 hg γ
  exact h.nodal_dvd fun γ => by simpa [X_dvd_iff, coeff_zero_eq_eval_zero, expansion_apply] using pi_dvd_iff.1 hP γ

end IsCluster

variable {O : Type} [CommRing O] [Algebra O L] [IsDomain L]

theorem IsLocalModel.associated [IsDiscreteValuationRing L] {𝔭 : Ideal O} (H : IsLocalModel 𝔭 ϖ)
    (irr : Irreducible ϖ) {a : O} {m : ℕ} (mem : a ∈ 𝔭 ^ m) (notMem : a ∉ 𝔭 ^ (m + 1)) :
    Associated (ϖ ^ m) (algebraMap O L a) := by
  obtain ⟨u, e⟩ := H.dvd_iff.2 mem
  refine e ▸ associated_mul_unit_right _ _ (by_contra fun h => notMem (H.dvd_iff.1 ?_))
  rw [e, pow_succ]
  exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 (irr.maximalIdeal_eq.le h))

theorem IsLocalModel.isCluster [IsDiscreteValuationRing L] {𝔭 : Ideal O} (H : IsLocalModel 𝔭 ϖ)
    (irr : Irreducible ϖ) {z : Γ → O} {r : O} (hz : HasDifferent 𝔭 z 𝔡) (mem : r ∈ 𝔭 ^ b)
    (notMem : r ∉ 𝔭 ^ (b + 1)) (le : 𝔡 ≤ b) : IsCluster ϖ (fun γ => algebraMap O L (z γ)) (algebraMap O L r) 𝔡 b :=
  ⟨irr.ne_zero, fun γ => by simpa [Lagrange.eval_nodal] using H.associated irr (hz γ).1 (hz γ).2,
    H.associated irr mem notMem, le⟩

open IsDedekindDomain

variable [IsDedekindDomain O] (𝔭 : HeightOneSpectrum O)

theorem exists_isLocalModel [IsLocalRing L] [IsNoetherianRing L] (inj : Function.Injective (algebraMap O L))
    (unit : ∀ a, IsUnit (algebraMap O L a) ↔ a ∉ 𝔭.asIdeal)
    (dense : ∀ a : L, ∃ b, a - algebraMap O L b ∈ 𝔭.asIdeal.map (algebraMap O L)) :
    IsDiscreteValuationRing L ∧ ∃ ϖ : L, Irreducible ϖ ∧ IsLocalModel 𝔭.asIdeal ϖ := by
  have key (a : O) (ne : a ≠ 0) : ∃ k, (∀ m, a ∈ 𝔭.asIdeal ^ m ↔ m ≤ k) ∧
      Ideal.span {algebraMap O L a} = 𝔭.asIdeal.map (algebraMap O L) ^ k := by
    have fin := FiniteMultiplicity.of_prime_left (b := Ideal.span {a}) 𝔭.prime (by simpa using ne)
    obtain ⟨I, e, hI⟩ := fin.exists_eq_pow_mul_and_not_dvd
    refine ⟨_, fun m => Ideal.dvd_span_singleton.symm.trans fin.pow_dvd_iff_le_multiplicity, ?_⟩
    obtain ⟨u, hu, notMem⟩ := SetLike.not_le_iff_exists.1 (Ideal.dvd_iff_le.not.1 hI)
    simpa [Ideal.map_span, Ideal.map_mul, Ideal.map_pow,
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hu) ((unit u).2 notMem)] using
      congrArg (Ideal.map (algebraMap O L)) e
  obtain ⟨π, mem, notMem⟩ := Ideal.exists_mem_pow_notMem_pow_succ _ 𝔭.ne_bot 𝔭.isPrime.ne_top 1
  have ne : π ≠ 0 := by rintro rfl; simp at notMem
  obtain ⟨k, hk, e⟩ := key π ne
  obtain rfl : k = 1 := by rw [hk] at mem notMem; omega
  rw [pow_one] at e mem
  have ne' := (map_ne_zero_iff _ inj).2 ne
  have nonunit := (unit π).not_left.2 mem
  have le := (Ideal.span_singleton_le_iff_mem (IsLocalRing.maximalIdeal L)).2 nonunit
  have max : IsLocalRing.maximalIdeal L = Ideal.span {algebraMap O L π} := le.antisymm' fun a ha => by
    obtain ⟨b, hb⟩ := dense a
    exact e.ge ((Submodule.sub_mem_iff_left _ (Ideal.mem_map_of_mem _
      ((unit b).not_left.1 ((Submodule.sub_mem_iff_right _ ha).1 (le (e.ge hb)))))).1 hb)
  refine ⟨((IsDiscreteValuationRing.TFAE L ?_).out 1 5).2 (Submodule.IsPrincipal.mk ⟨_, max⟩), _,
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ ne' max, e.symm, fun m a => ?_, fun {m a} => ?_⟩
  · simpa only [IsLocalRing.isField_iff_maximalIdeal_eq, max, Ideal.span_singleton_eq_bot] using ne'
  · induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨b, c, hc⟩ := ih
      obtain ⟨b', hb'⟩ := dense c
      obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.1 (e.ge hb')
      exact ⟨b + π ^ m * b', c', by
        rw [map_add, map_mul, map_pow]; linear_combination hc + algebraMap O L π ^ m * hc'⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  obtain ⟨k, hk, e'⟩ := key a ha
  rw [← e, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at e'
  rw [hk, e'.dvd_iff_dvd_right, pow_dvd_pow_iff ne' nonunit]

theorem isSystem_disc {z : Γ → O} {r : O} (hz : HasDifferent 𝔭.asIdeal z 𝔡) (mem : r ∈ 𝔭.asIdeal ^ b)
    (notMem : r ∉ 𝔭.asIdeal ^ (b + 1)) (le : 𝔡 ≤ b) : IsSystem 𝔭.asIdeal (b + 𝔡) (b + 𝔡) (disc 𝔭.asIdeal z r) := by
  obtain ⟨_, ϖ, irr, H⟩ := exists_isLocalModel (L := Localization.AtPrime 𝔭.asIdeal) 𝔭
      (FaithfulSMul.algebraMap_injective ..) (IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔭.asIdeal) fun a => by
    obtain ⟨b, hb⟩ := Ideal.algebraMap_residueField_surjective 𝔭.asIdeal (IsLocalRing.residue _ a)
    exact ⟨b, Localization.AtPrime.map_eq_maximalIdeal.ge (Ideal.Quotient.eq.1 hb.symm)⟩
  exact H.disc_eq z r ▸ H.isSystem (H.isCluster irr hz mem notMem le).isSystem

end FontaineMazurTheory.DeRham.Kummer.Jets
