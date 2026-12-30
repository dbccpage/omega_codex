import Gln.Reciprocity.FontaineMazur.WittVectors.IdealsOverAlgebraicClosure
import Gln.ForMathlib.Compatibility.MemLp
import Gln.PadicHodgeTheory.PeriodRings.AxTheorem

noncomputable section

open NumberField IsDedekindDomain FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods

namespace FontaineMazurTheory.Witt

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem one_le_mul_norm_choose {n m : ℕ} (lt : m < n) : 1 ≤ n * ‖(n.choose m : PadicAlgCl ℓ)‖ := by
  have pos := one_pos.trans (one_lt_ell (ℓ := ℓ))
  rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 (Nat.choose_pos lt.le).ne'), Padic.valuation_natCast, zpow_neg, zpow_natCast,
    le_mul_inv_iff₀ (by positivity), one_mul, ← Nat.factorization_def _ hℓ.out]
  exact_mod_cast Nat.pow_factorization_choose_le (by omega)

section Orbit
open Polynomial
variable {G : Type} [Group G] [MulSemiringAction G (PadicAlgCl ℓ)] {x : PadicAlgCl ℓ} {m n : ℕ}

variable (G x n) in
def OrbitLE : Prop := ∃ S : Finset (PadicAlgCl ℓ), (∀ g : G, g • x ∈ S) ∧ S.card ≤ n

theorem OrbitLE.step {r : ℝ} (hx : OrbitLE G x n) (hm : 0 < m) (h : ∀ g : G, ‖g • x - x‖ ≤ r) :
    ∃ y, OrbitLE G y m ∧ ‖x - y‖ ^ m ≤ n * r ^ m := by
  classical
  obtain ⟨S, hS, hn⟩ := hx
  have hr : 0 ≤ r := (norm_nonneg _).trans (h 1)
  set T := S.filter (· ∈ MulAction.orbit G x)
  have hT {s} : s ∈ T ↔ ∃ g : G, g • x = s := Finset.mem_filter.trans ⟨And.right, fun ⟨g, hg⟩ => ⟨hg ▸ hS g, g, hg⟩⟩
  have hTn : T.card ≤ n := (Finset.card_filter_le _ _).trans hn
  obtain le | lt := le_or_gt T.card m
  · exact ⟨x, ⟨T, fun g => hT.2 ⟨g, rfl⟩, le⟩, by simp [hm.ne']; positivity⟩
  set f : (PadicAlgCl ℓ)[X] := ∏ s ∈ T, (X - C s) with hf
  have hfm : f.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hfd : f.natDegree = T.card := by simp [hf, natDegree_prod_of_monic, monic_X_sub_C]
  have hfg (g : G) : f.map (MulSemiringAction.toRingHom G (PadicAlgCl ℓ) g) = f := by
    rw [hf, Polynomial.map_prod]
    refine Finset.prod_bijective (g • ·) (MulAction.bijective g) (fun s => ?_) (by simp)
    simp only [hT]
    exact ⟨fun ⟨k, hk⟩ => ⟨g * k, by rw [mul_smul, hk]⟩,
      fun ⟨k, hk⟩ => ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul]⟩⟩
  set D := hasseDeriv (T.card - m) f with hD
  have hDd : D.natDegree = m := by
    rw [hD, natDegree_hasseDeriv, hfd]
    omega
  have hDl : D.leadingCoeff = T.card.choose m := by
    rw [leadingCoeff, hDd, hD, hasseDeriv_coeff, Nat.add_sub_cancel' (by omega),
      Nat.choose_symm (by omega), ← hfd, hfm.coeff_natDegree, mul_one]
  have hDg (g : G) : D.map (MulSemiringAction.toRingHom G (PadicAlgCl ℓ) g) = D := by
    ext i
    rw [coeff_map, hD, hasseDeriv_coeff, map_mul, map_natCast, ← coeff_map, hfg]
  have hDx : ‖D.eval x‖ ≤ r ^ m := by
    have e : taylor x f = ∏ s ∈ T, (X + C (x - s)) := by
      simp [hf, taylor_apply, Polynomial.prod_comp, add_sub_assoc]
    rw [hD, ← taylor_coeff, e, Finset.prod_X_add_C_coeff _ _ (Nat.sub_le _ _),
      Nat.sub_sub_self (by omega)]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t ht => ?_
    obtain ⟨ht, hc⟩ := Finset.mem_powersetCard.1 ht
    rw [norm_prod, ← hc, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s hs => ?_
    obtain ⟨g, rfl⟩ := hT.1 (ht hs)
    rw [norm_sub_rev]
    exact h g
  obtain ⟨y, hy, hxy⟩ := PeriodRingTheory.exists_root_near (hDd ▸ hm) x
  refine ⟨y, ⟨D.roots.toFinset, fun g => ?_, (Multiset.toFinset_card_le _).trans (hDd ▸ card_roots' D)⟩, ?_⟩
  · rw [Multiset.mem_toFinset, mem_roots'] at *
    exact ⟨hy.1, hDg g ▸ hy.2.map⟩
  rw [hDl, hDd] at hxy
  grw [← hTn, ← hDx, ← hxy, ← mul_assoc, ← one_le_mul_norm_choose lt, one_mul]

theorem OrbitLE.descend (hG : ∀ (g : G) (x : PadicAlgCl ℓ), ‖g • x‖ = ‖x‖) {J j : ℕ} (le : J ≤ j) {a : ℝ} (hx : OrbitLE G x (4 ^ j))
    (h : ∀ g : G, ‖g • x - x‖ ≤ (ℓ : ℝ) ^ (4 / 2 ^ j - a)) : ∃ y, OrbitLE G y (4 ^ J) ∧ ‖x - y‖ ≤ (ℓ : ℝ) ^ (4 / 2 ^ J - a) := by
  have l1 := one_lt_ell (ℓ := ℓ)
  have anti {i j : ℕ} (le : i ≤ j) : (ℓ : ℝ) ^ (4 / 2 ^ j - a) ≤ (ℓ : ℝ) ^ (4 / 2 ^ i - a) := by gcongr <;> linarith
  induction j, le using Nat.le_induction generalizing x with
  | base => exact ⟨x, hx, by simp; positivity⟩
  | succ j le ih =>
    obtain ⟨y, hy, near⟩ := hx.step (m := 4 ^ j) (by positivity) h
    replace near : ‖x - y‖ ≤ (ℓ : ℝ) ^ (4 / 2 ^ j - a) := le_of_pow_le_pow_left₀ (by positivity) (by positivity) <| near.trans <| by
      have few : 4 ^ (j + 1) ≤ ℓ ^ (2 * 2 ^ j) := pow_mul ℓ .. ▸ (Nat.pow_le_pow_right (by norm_num) j.lt_two_pow_self).trans
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left hℓ.out.two_le 2) _)
      grw [few]
      rw [← Real.rpow_mul_natCast ℓ.cast_nonneg, ← Real.rpow_mul_natCast ℓ.cast_nonneg, Nat.cast_pow, ← Real.rpow_natCast,
        ← Real.rpow_add (by positivity), show 4 ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; rfl]
      exact (congrArg _ (by push_cast; field_simp; ring)).le
    have add {u v : PadicAlgCl ℓ} {r} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) : ‖u + v‖ ≤ r :=
      (IsUltrametricDist.norm_add_le_max u v).trans (max_le hu hv)
    obtain ⟨z, hz, far⟩ := ih hy fun g => by
      rw [show g • y - y = g • (y - x) + (g • x - x) + (x - y) by rw [smul_sub]; ring]
      exact add (add (by rw [hG, norm_sub_rev]; exact near) ((h g).trans (anti (j.le_add_right 1)))) near
    exact ⟨z, hz, by rw [← sub_add_sub_cancel x y z]; exact add (near.trans (anti le)) far⟩

end Orbit

theorem exists_near_of_moves (H : Subgroup (PeriodRingTheory.GalK ℚ_[ℓ])) (J : ℕ) {x : PadicAlgClosureIntegers₄ ℓ} {a : ℝ} (h : ∀ g ∈ H, g • x - x ∈ ball ℓ a) :
    ∃ y, x - y ∈ ball ℓ (a - 4 / 2 ^ J) ∧ (MulAction.stabilizer _ y).relIndex H ∈ Set.Ioc 0 (4 ^ J) := by
  classical
  have l1 := one_lt_ell (ℓ := ℓ)
  have index {y : PadicAlgClosureIntegers₄ ℓ} : OrbitLE H y.1 (4 ^ J) → (MulAction.stabilizer _ y).relIndex H ∈ Set.Ioc 0 (4 ^ J) := fun ⟨S, mem, le⟩ => by
    have sub : MulAction.orbit H y.1 ⊆ S := Set.range_subset_iff.2 mem
    rw [Subgroup.relIndex, show (MulAction.stabilizer _ y).subgroupOf H = MulAction.stabilizer H y.1 from Subgroup.ext fun _ => Subtype.ext_iff,
      MulAction.index_stabilizer]
    exact ⟨(Set.ncard_pos (S.finite_toSet.subset sub)).2 (MulAction.nonempty_orbit _), (Set.ncard_le_ncard sub).trans (by simpa)⟩
  obtain big | small := le_total 1 ((ℓ : ℝ) ^ (-(a - 4 / 2 ^ J)))
  · exact ⟨0, (isIntegral_iff_norm_le.1 (x - 0).2).trans big, index ⟨{0}, by simp, Nat.one_le_pow _ _ (by norm_num)⟩⟩
  let S := ((minpoly ℚ_[ℓ] x.1).aroots (PadicAlgCl ℓ)).toFinset
  obtain ⟨y, hy, near⟩ := OrbitLE.descend (G := H) (x := x.1) (a := a) (fun g => norm_galois g.1) (Nat.le_add_right J S.card)
    ⟨S, fun g => Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
      minpoly.aeval_algHom _ g.1.toAlgHom _⟩), (Nat.le_add_left ..).trans (Nat.lt_pow_self (by norm_num)).le⟩
    fun g => (h g g.2).out.trans (Real.rpow_le_rpow_of_exponent_le l1.le (by simp; positivity))
  rw [← neg_sub a] at near
  exact ⟨⟨y, sub_sub_cancel x.1 y ▸ sub_mem x.2 (isIntegral_iff_norm_le.2 (near.trans small))⟩, near, index hy⟩

open WittVector in
theorem exists_fixed_modEq {k J : ℕ} (hJ : 8 * k * ℓ ^ k ≤ 2 ^ J) (H : Subgroup (PeriodRingTheory.GalK ℚ_[ℓ])) {X : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)}
    (h : ∀ g ∈ H, conj g X ≡ X [SMOD vanishing k (ball ℓ 1)]) : ∃ H' ≤ H, H'.relIndex H ∈ Set.Ioc 0 (4 ^ (J * k)) ∧
      ∃ Y, (∀ g ∈ H', conj g Y = Y) ∧ X ≡ Y [SMOD vanishing k (ball ℓ 2⁻¹)] := by
  have l1 := one_lt_ell (ℓ := ℓ)
  have l0 := hℓ.out.ne_zero
  set η : ℝ := ℓ ^ k * (4 / 2 ^ J) with hη
  have η0 : 0 ≤ η := by positivity
  suffices ∀ i ≤ k, ∃ H' ≤ H, H'.relIndex H ∈ Set.Ioc 0 (4 ^ (J * i)) ∧
      ∃ Y Z, (∀ g ∈ H', conj g Y = Y) ∧ X ≡ Y + verschiebung^[i] Z [SMOD vanishing k (ball ℓ (1 - i * η))] by
    obtain ⟨H', le, index, Y, Z, fixed, eq⟩ := this k le_rfl
    refine ⟨H', le, index, Y, fixed, (eq.mono (vanishing_anti ?_)).trans (SModEq.sub_mem.2 fun i hi => ?_)⟩
    · rify at hJ
      rw [hη]; field_simp; linarith
    · simp [iterate_verschiebung_coeff_eq_zero _ hi, l0]
  intro i hi
  induction i with
  | zero => exact ⟨H, le_rfl, by simp, 0, X, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨H', le, index, Y, Z, fixed, eq⟩ := ih (by omega)
    have comm (g : PeriodRingTheory.GalK ℚ_[ℓ]) (Z : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) : conj g (verschiebung^[i] Z) = verschiebung^[i] (conj g Z) :=
      Function.Semiconj.iterate_right (map_verschiebung _) i Z
    have first (Z : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) : (verschiebung^[i] Z).coeff i = constantCoeff Z := by simpa using iterate_verschiebung_coeff Z i 0
    obtain ⟨y, near, few⟩ := exists_near_of_moves H' J (x := Z.coeff 0) (a := (1 - i * η) / (ℓ ^ (k - 1 - i) : ℕ)) fun g hg => by
      have := SModEq.sub_mem.1 (((conj_modEq g eq.symm).trans ((h g (le hg)).mono (vanishing_anti (sub_le_self _ (by positivity))))).trans eq) i hi
      rwa [map_add, fixed g hg, add_sub_add_left_eq_sub, comm, ← iterate_map_sub, first, map_sub, pow_mem_ball (NeZero.ne _)] at this
    obtain ⟨Z', hZ'⟩ : ∃ Z', Z - WittVector.teichmuller ℓ y - WittVector.teichmuller ℓ (Z.coeff 0 - y) = verschiebung Z' :=
      ⟨_, eq_iterate_verschiebung (n := 1) fun j hj => by rw [Nat.lt_one_iff.1 hj, ← constantCoeff_apply, map_sub, map_sub]; simp⟩
    refine ⟨MulAction.stabilizer _ y ⊓ H', inf_le_right.trans le, ?_, Y + verschiebung^[i] (WittVector.teichmuller ℓ y), Z', fun g hg => ?_,
      (eq.mono (vanishing_anti (by push_cast; linarith))).trans (SModEq.sub_mem.2 ?_)⟩
    · rw [← Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right le, Subgroup.inf_relIndex_right, Nat.mul_succ, add_comm, pow_add]
      exact ⟨mul_pos few.1 index.1, Nat.mul_le_mul few.2 index.2⟩
    · rw [map_add, fixed g hg.2, comm, map_teichmuller, MulSemiringAction.toRingHom_apply, hg.1.out]
    rw [Function.iterate_succ_apply, ← hZ', iterate_map_sub, iterate_map_sub]
    refine Ideal.mem_of_dvd _ (a := verschiebung^[i] (WittVector.teichmuller ℓ (Z.coeff 0 - y))) (dvd_of_eq (by ring)) fun j _ => ?_
    obtain lt | rfl | lt := lt_trichotomy j i
    · simp [iterate_verschiebung_coeff_eq_zero _ lt, l0]
    · rw [first, pow_mem_ball (NeZero.ne _)]
      refine ball_anti ?_ near
      push_cast
      rw [add_one_mul, ← sub_sub, sub_div, sub_le_sub_iff_left, le_div_iff₀' (by positivity), hη]
      gcongr
      exacts [l1.le, by omega]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
      simp [iterate_verschiebung_coeff, teichmuller_coeff_pos _ _ n (by omega), l0]

end FontaineMazurTheory.Witt
