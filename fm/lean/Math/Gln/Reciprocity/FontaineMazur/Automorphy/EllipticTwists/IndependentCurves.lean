import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Moment
import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.InnerProducts
import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Means

noncomputable section

open NumberField Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion Completion.Descent Character Character.Euler

variable {F : Type} [Field F] [NumberField F] {W W' : WeierstrassCurve (𝓞 F)} {u : Place F} {bad : Finset ℕ}

variable (F) in
def generic : Filter (WeierstrassCurve (𝓞 F)) where
  sets := {P | ∀ S : Finset ℕ, ∃ (T : Finset ℕ) (V : ∀ v : Place F, WeierstrassCurve (𝓞 F ⧸ v.asIdeal)), (∀ p ∈ T, p ∉ S) ∧
    ∀ W, (∀ v : Place F, v.residueChar ∈ T → reduction W v = V v) → W ∈ P}
  univ_sets _ := ⟨∅, fun _ => ⟨0, 0, 0, 0, 0⟩, by simp⟩
  sets_of_superset h le S := let ⟨T, V, off, force⟩ := h S; ⟨T, V, off, fun W k => le (force W k)⟩
  inter_sets h h' S := by
    obtain ⟨T, V, off, force⟩ := h S
    obtain ⟨T', V', off', force'⟩ := h' (S ∪ T)
    simp only [Finset.notMem_union] at off'
    exact ⟨T ∪ T', fun v => if v.residueChar ∈ T then V v else V' v, Finset.forall_mem_union.2 ⟨off, fun p hp => (off' p hp).1⟩, fun W k =>
      ⟨force W fun v hv => (k v (Finset.mem_union_left _ hv)).trans (if_pos hv),
        force' W fun v hv => (k v (Finset.mem_union_right _ hv)).trans (if_neg (off' _ hv).2)⟩⟩

theorem exists_of_generic {P : WeierstrassCurve (𝓞 F) → Prop} (h : ∀ᶠ W in generic F, P W) : ∃ W, W.Δ ≠ 0 ∧ P W := by
  classical
  obtain ⟨T, V, -, force⟩ := h ∅
  obtain ⟨W, ne, eq⟩ := exists_reduction_eq (T.biUnion fun p => primesAbove F {p}) V
  exact ⟨W, ne, force W fun v hv => eq v (Finset.mem_biUnion.2 ⟨_, hv, mem_primesAbove_singleton.2 rfl⟩)⟩

theorem generic_reductions (bad : Finset ℕ) (Q : Place F → ∀ v : Place F, WeierstrassCurve (𝓞 F ⧸ v.asIdeal) → Prop)
    (h : ∀ u v : Place F, v.residueChar ∉ bad → v.residueChar ≠ 2 → ∃ V, Q u v V) :
    ∀ᶠ W in generic F, ∃ u : Place F, residueDegree u = 1 ∧ u.residueChar ∉ bad ∧
      ∀ v : Place F, v.residueChar = u.residueChar → Q u v (reduction W v) := fun S => by
  obtain ⟨u, one, off⟩ := ((frequently_residueDegree_eq_one F).and_eventually
    (tendsto_residueChar.eventually (S ∪ (bad ∪ {2})).eventually_cofinite_notMem)).exists
  simp only [Finset.notMem_union, Finset.notMem_singleton] at off
  have (v : Place F) : Nonempty (WeierstrassCurve (𝓞 F ⧸ v.asIdeal)) := ⟨0, 0, 0, 0, 0⟩
  choose! V hV using h u
  exact ⟨{u.residueChar}, V, by simpa using off.1, fun W k =>
    ⟨u, one, off.2.1, fun v e => k v (Finset.mem_singleton.2 e) ▸ hV v (e ▸ off.2.1) (e ▸ off.2.2)⟩⟩

theorem traces_product_curveSystem (W W' : WeierstrassCurve (𝓞 F)) :
    traces (product (curveSystem W) (curveSystem W')) = fun v => ((curveTrace W v * curveTrace W' v : ℝ) : ℂ) := by
  ext v
  simp [traces_product, traces_curveSystem]

theorem hasInner_product_curveSystem_iff {A B C D : WeierstrassCurve (𝓞 F)} {m : ℝ} :
    HasInner (traces (product (curveSystem A) (curveSystem B))) (traces (product (curveSystem C) (curveSystem D))) m ↔
      PrimeMean (inducedTrace (curveTrace A * curveTrace B * (curveTrace C * curveTrace D))) m := by
  simp only [HasInner, traces_product_curveSystem, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]
  rfl

omit [NumberField F] in
theorem one_mem_product_curveSystem : 1 ∈ product (curveSystem W) (curveSystem W') u ↔ curveTrace W' u = curveTrace W u := by
  obtain ⟨α, β, e, sum, prod⟩ := exists_parameters (reduction W u)
  obtain ⟨α', β', e', sum', prod'⟩ := exists_parameters (reduction W' u)
  rw [← Complex.ofReal_inj, curveTrace, curveTrace, ← sum, ← sum']
  simp [product, curveSystem, e, e']
  clear e e' sum sum'
  grind

theorem hasInner_product_curveSystem (tensor : SolubleTowers.TensorProductWithTemperedFactor F) (h : IsAutomorphic bad (curveSystem W)) (h' : IsAutomorphic bad (curveSystem W'))
    (four : PrimeMean (inducedTrace (curveTrace W ^ 4)) 2) (four' : PrimeMean (inducedTrace (curveTrace W' ^ 4)) 2) (good : u.residueChar ∉ bad)
    (ne : curveTrace W' u ^ 2 ≠ curveTrace W u ^ 2) :
    HasInner (traces (product (curveSystem W) (curveSystem W'))) (traces (product (curveSystem W) (curveSystem W'))) 1 := by
  have both := h.mul tensor h'
  obtain ⟨m, inner⟩ := both.exists_inner both
  obtain e | lt := (both.one_le inner).eq_or_lt
  · rwa [e]
  have two : (2 : ℝ) ≤ m := mod_cast (show 1 < m from mod_cast lt)
  have power (f : Place F → ℝ) : f ^ 4 = f * f * (f * f) := by ring
  rw [power, ← hasInner_product_curveSystem_iff] at four four'
  rw [hasInner_product_curveSystem_iff, mul_mul_mul_comm, ← hasInner_product_curveSystem_iff] at inner
  have same : traces (product (curveSystem W) (curveSystem W)) u = traces (product (curveSystem W') (curveSystem W')) u :=
    congrArg Multiset.sum ((h.mul tensor h).apply_eq (h'.mul tensor h') four four' inner (by linarith) good)
  simp only [traces_product_curveSystem, Complex.ofReal_inj, ← sq] at same
  exact absurd same.symm ne

theorem hasInner_inducedAt_of_one_mem (induction : RamanujanSelberg.C1 ℚ F) (change : RamanujanSelberg.BaseChangeExists ℚ F) {Z : Completion.System F} (h : IsAutomorphic bad Z)
    (ramified : ramifiedPrimes F ⊆ bad) (one : HasInner (traces Z) (traces Z) 1) (good : u.residueChar ∉ bad) (degree : residueDegree u = 1)
    (mem : ∀ v : Place F, v.residueChar = u.residueChar → (1 ∈ Z v ↔ v = u)) : HasInner (traces (inducedAt Z)) (traces (inducedAt Z)) 1 := by
  have induced := h.induce induction ramified
  obtain ⟨m, inner⟩ := induced.exists_inner induced
  have le := Multiset.count_le_of_le 1 (h.nsmul_le (induced.restrict change) one (hasInner_restriction_iff.2 inner) good)
  have count : (restriction F (inducedAt Z) u).count 1 = (Z u).count 1 := by
    have above : {v : Place F | v.under (𝓞 ℚ) = u.under (𝓞 ℚ)} = ↑(primesAbove F {u.residueChar}) :=
      Set.ext fun v => by rw [Set.mem_setOf, under_eq_iff, ← under_eq_iff.1 (rfl : u.under (𝓞 ℚ) = _), Finset.mem_coe, mem_primesAbove_singleton]
    simp only [restriction, degree, pow_one, Multiset.map_id']
    rw [inducedAt, above, finsum_mem_coe_finset, Multiset.count_sum', Finset.sum_eq_single_of_mem u (mem_primesAbove_singleton.2 rfl)]
    · change ((Z u).bind fun z => Polynomial.nthRoots (residueDegree u) z).count 1 = _
      simp [degree, Polynomial.nthRoots, Multiset.bind_singleton _ fun z : ℂ => z]
    · refine fun v hv ne => Multiset.count_eq_zero.2 fun k => ne ((mem v (mem_primesAbove_singleton.1 hv)).1 ?_)
      obtain ⟨z, hz, root⟩ := Multiset.mem_bind.1 k
      rwa [← (Polynomial.mem_nthRoots (residueDegree_pos v)).1 root, one_pow] at hz
  rw [count, Multiset.count_nsmul, mul_le_iff_le_one_left (Multiset.count_pos.2 ((mem u rfl).2 rfl))] at le
  rwa [le_antisymm (induced.one_le inner) (mod_cast le)]

theorem generic_fourth_moment : ∀ᶠ W in generic F, W.Δ ≠ 0 → PrimeMean (inducedTrace (curveTrace W ^ 4)) 2 := by
  refine (generic_reductions (F := F) ∅ (fun _ _ V => V.Δ = 0 ∧ V.c₄ ≠ 0) fun _ v _ _ => ⟨⟨1, 0, 0, 0, 0⟩, ?_⟩).mono
    fun W ⟨u, _, _, node⟩ ne => primeMean_pow_four ne (node u rfl).1 (node u rfl).2
  open WeierstrassCurve in simp [Δ, c₄, b₂, b₄, b₆, b₈]

theorem exists_normalisedTrace_sq_ne (v : Place F) (odd : v.residueChar ≠ 2) (c : ℝ) :
    ∃ V : WeierstrassCurve (𝓞 F ⧸ v.asIdeal), V.Δ ≠ 0 ∧ normalisedTrace V ^ 2 ≠ c := by
  obtain ⟨V, smooth, ne⟩ := exists_reduction_ne v odd two_pos (c - 2)
  obtain ⟨α, β, e, sum, prod⟩ := exists_parameters V
  refine ⟨V, smooth, fun k => ne ?_⟩
  simp [e, ← k, ← sum]
  linear_combination -2 * prod

theorem generic_independent (induction : RamanujanSelberg.C1 ℚ F) (change : RamanujanSelberg.BaseChangeExists ℚ F) (tensor : SolubleTowers.TensorProductWithTemperedFactor F) (modular : EllipticCurvesAreModular F)
    (ne : W.Δ ≠ 0) (four : PrimeMean (inducedTrace (curveTrace W ^ 4)) 2) :
    ∀ᶠ W' in generic F, W'.Δ ≠ 0 → PrimeMean (fun p => inducedTrace (curveTrace W * curveTrace W') p ^ 2) 1 := by
  let bad := badPrimes W ∪ ramifiedPrimes F
  have differ := generic_reductions bad _ fun _ v _ odd => exists_normalisedTrace_sq_ne v odd (curveTrace W v ^ 2)
  have once := generic_reductions bad (fun u v V => V.Δ ≠ 0 ∧ (normalisedTrace V = curveTrace W v ↔ v = u)) fun u v good odd => by
    by_cases e : v = u
    · exact ⟨reduction W v, (notMem_badPrimes ne).1 (Finset.notMem_union.1 good).1 v rfl, iff_of_true rfl e⟩
    · exact (exists_normalisedTrace_sq_ne v odd (curveTrace W v ^ 2)).imp fun V k => ⟨k.1, iff_of_false (fun same => k.2 (by rw [same])) e⟩
  filter_upwards [generic_fourth_moment, differ, once] with W' four' ⟨t, _, goodt, ht⟩ ⟨u, degree, goodu, hu⟩ ne'
  have h := (isAutomorphic_curveSystem modular ne).mono (bad' := bad ∪ badPrimes W') (Finset.subset_union_left.trans Finset.subset_union_left)
  have h' := (isAutomorphic_curveSystem modular ne').mono (bad' := bad ∪ badPrimes W') Finset.subset_union_right
  have cusp := hasInner_product_curveSystem tensor h h' four (four' ne')
    (Finset.notMem_union.2 ⟨goodt, (notMem_badPrimes ne').2 fun v e => (ht v e).1⟩) (ht t rfl).2
  have induced := hasInner_inducedAt_of_one_mem induction change (h.mul tensor h') (Finset.subset_union_right.trans Finset.subset_union_left) cusp
    (Finset.notMem_union.2 ⟨goodu, (notMem_badPrimes ne').2 fun v e => (hu v e).1⟩) degree fun v e => one_mem_product_curveSystem.trans (hu v e).2
  simpa only [hasInner_inducedAt_iff, traces_product_curveSystem, inducedTrace, ← Complex.ofReal_sum, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re, sq, Pi.mul_apply] using induced

theorem exists_independent (induction : RamanujanSelberg.C1 ℚ F) (change : RamanujanSelberg.BaseChangeExists ℚ F) (tensor : SolubleTowers.TensorProductWithTemperedFactor F) (modular : EllipticCurvesAreModular F) :
    ∃ W : ℕ → WeierstrassCurve (𝓞 F), (∀ k, (W k).Δ ≠ 0) ∧
      Pairwise fun j k => PrimeMean (fun p => inducedTrace (curveTrace (W j) * curveTrace (W k)) p ^ 2) 1 := by
  obtain ⟨W, each, pairs⟩ := exists_seq_of_forall_finset_exists
    (fun W : WeierstrassCurve (𝓞 F) => W.Δ ≠ 0 ∧ PrimeMean (inducedTrace (curveTrace W ^ 4)) 2)
    (fun W W' => PrimeMean (fun p => inducedTrace (curveTrace W * curveTrace W') p ^ 2) 1) fun old h => by
      obtain ⟨W', ne, four, all⟩ := exists_of_generic (generic_fourth_moment.and (old.eventually_all.2 fun W mem =>
        generic_independent induction change tensor modular (h W mem).1 (h W mem).2))
      exact ⟨W', ⟨ne, four ne⟩, fun W mem => all W mem ne⟩
  exact ⟨W, fun k => (each k).1, fun j k ne => ne.lt_or_gt.elim (pairs j k) fun lt => by simpa only [mul_comm] using pairs k j lt⟩

end FontaineMazurTheory.Automorphy.EllipticTwists
