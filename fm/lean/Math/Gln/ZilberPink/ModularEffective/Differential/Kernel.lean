import Mathlib
import Gln.ZilberPink.ModularEffective.Relations.Defs
import Gln.ZilberPink.Modular.Reduction.Main
import Gln.ZilberPink.Modular.Reduction.NonstandardAxSchanuel
import Gln.ZilberPink.Modular.Reduction.FieldEmbeddings
import Gln.ZilberPink.Modular.MainTheorems.AxSchanuel

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.G

open ZilberPinkModularCurves ZilberPinkModular MvPolynomial ModularTori.RanksUltrapowersArcs ZilberPinkModular.Z.MainReduction₂
open ZilberPinkTori (td)

theorem consts {k : IntermediateField ℚ ℂ} (D : Derivation k ℂ ℂ) :
    ∃ (C : IntermediateField ℚ ℂ) (D' : Derivation C ℂ ℂ), ⇑D' = ⇑D ∧ (∀ u, u ∈ C ↔ D u = 0) ∧ IsAlgClosed C ∧
      ∀ u, IsAlgebraic C u → D u = 0 := by
  let C : IntermediateField ℚ ℂ :=
    { carrier := {u | D u = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D (a * b) = 0 by rw [D.leibniz, ha, hb]; simp
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => show D (a + b) = 0 by rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := fun r => D.map_algebraMap (⟨_, k.algebraMap_mem r⟩ : k)
      inv_mem' := fun a (ha : D a = 0) => show D a⁻¹ = 0 by rw [D.leibniz_inv, ha, smul_zero] }
  let D' : Derivation C ℂ ℂ := Derivation.mk' ⟨⟨D, D.map_add⟩, fun c u => by
    show D ((c : ℂ) * u) = (c : ℂ) * D u
    rw [D.leibniz, show D c = 0 from c.2]; simp⟩ fun a b => D.leibniz a b
  have ha : ∀ u, IsAlgebraic C u → D u = 0 := fun u hu => by
    have h1 := D'.map_aeval (minpoly C u) u
    rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left
      ((minpoly.irreducible hu.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
  refine ⟨C, D', rfl, fun _ => Iff.rfl, IsAlgClosed.of_exists_root _ fun p _ hp => ?_, ha⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (Polynomial.degree_pos_of_irreducible hp).ne'
  refine ⟨⟨z, ha z ⟨p, hp.ne_zero, hz⟩⟩, (algebraMap C ℂ).injective ?_⟩
  rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_zero]
  exact hz

theorem ax_schanuel_modular_j (rat : RationalStatement) {C : IntermediateField ℚ ℂ} (D : Derivation C ℂ ℂ) [IsAlgClosed C] (hC : ∀ u, D u = 0 → u ∈ C)
    {ι : Type} [Fintype ι] [Nonempty ι] (t P Q R : ι → ℂ) (h : ∀ i, D (t i) ≠ 0 ∧ Ram D (t i) (P i) (Q i) (R i))
    (hn : ∀ i k, i ≠ k → ∀ N, ¬ ModRel N (jInvariantOfEisenstein Q R i) (jInvariantOfEisenstein Q R k)) :
    Fintype.card ι + 1 ≤ td C t + td C (jInvariantOfEisenstein Q R) := by
  rcases ZilberPinkModular.Final.axSchanuelModularJ_holds C ℂ D (fun f hf => ⟨⟨f, hC f hf⟩, rfl⟩) ι t P Q R (fun i => (h i).1) (fun i => (h i).2.1)
    (fun i => (h i).2.2) with h1 | ⟨i, k, hik, h1, h2⟩
  · rw [← ZilberPinkTori.P3.coe_trdeg_eq_rank_range, ← ZilberPinkTori.P3.coe_trdeg_eq_rank_range] at h1
    exact_mod_cast h1
  obtain ⟨H, H0, Hz⟩ := ZilberPinkModular.Z.AnalyticArcRankLemmas.dep_of_rk_pair _ _ h1
  obtain ⟨G, G0, Gz⟩ := ZilberPinkModular.Z.AnalyticArcRankLemmas.dep_of_rk_pair _ _ h2
  have e : ∀ f : ι → ℂ, f ∘ ![i, k] = ![f i, f k] := fun f => funext fun j => by fin_cases j <;> rfl
  obtain ⟨N, -, hN⟩ := rat C D (t ∘ ![i, k]) (P ∘ ![i, k]) (Q ∘ ![i, k]) (R ∘ ![i, k]) H G (fun j => h _) H0 G0
    (by rwa [e]) (by rw [← e] at Gz; exact Gz)
  exact (hn i k hik N hN).elim

theorem differentialKernel_iff {k : IntermediateField ℚ ℂ} (D : Derivation k ℂ ℂ) {t P Q R : ℂ} (h : Ram D t P Q R) :
    D (1728 * Q ^ 3 / (Q ^ 3 - R ^ 2)) = 0 ↔ D t = 0 := by
  obtain ⟨h0, -, hQ, hR⟩ := h
  have hd := sub_ne_zero.2 h0
  have e := div_mul_cancel₀ (1728 * Q ^ 3) hd
  generalize 1728 * Q ^ 3 / (Q ^ 3 - R ^ 2) = x at e ⊢
  have c : D 1728 = 0 := by exact_mod_cast D.map_natCast 1728
  have e' := congrArg D (show x * (Q * Q * Q - R * R) = 1728 * (Q * Q * Q) by linear_combination e)
  simp only [D.leibniz, map_sub, smul_eq_mul, c, hQ, hR] at e'
  have key : D x * (Q ^ 3 - R ^ 2) = -20736 * Q ^ 2 * R * D t := by linear_combination e' - 12 * P * D t * e
  refine ⟨fun hx => by_contra fun ht => ?_, fun ht => (mul_eq_zero.1 (by rw [key, ht, mul_zero])).resolve_right hd⟩
  rw [hx, zero_mul] at key
  have q0 : Q ≠ 0 := fun q => by
    rw [q, map_zero] at hQ
    have : R = 0 := by have := (mul_eq_zero.1 hQ.symm).resolve_left ht; linear_combination (-1 / 4) * this
    exact h0 (by rw [q, this]; ring)
  have r0 : R ≠ 0 := fun r => by
    rw [r, map_zero] at hR
    exact pow_ne_zero 2 q0 (by have := (mul_eq_zero.1 hR.symm).resolve_left ht; linear_combination (-1 / 6) * this)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 q0)) r0) ht key.symm

theorem cl_poly {C : IntermediateField ℚ ℂ} {S : Set ℂ} {p : Polynomial ℂ} {u : ℂ} (h0 : p ≠ 0)
    (hc : ∀ d, p.coeff d ∈ clF C S) (hu : p.eval u = 0) : u ∈ clF C S := by
  let L := algebraicClosure (IntermediateField.adjoin C S) ℂ
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L ℂ) p).2
    fun d => ⟨⟨_, mem_algebraicClosure_iff.2 (mem_algClosureIn_iff.1 (hc d))⟩, rfl⟩)
  exact mem_algClosureIn_iff.2 (IsAlgebraic.restrictScalars _ (S := L)
    ⟨q, fun h => h0 (by rw [h, Polynomial.map_zero]), by rwa [Polynomial.eval_map_algebraMap] at hu⟩)

theorem basis_sub {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T : Finset (Fin n)) :
    ∃ I ⊆ T, I.card = td k (fun i : T => x i) ∧ AlgebraicIndependent k (fun i : I => x i) ∧
      ∀ a ∈ T, x a ∈ clF k (x '' (I : Set (Fin n))) := by
  obtain ⟨I, h1, h2, h3⟩ := R.basis (k := k) fun i : T => x i
  have hm : ∀ i : I.map (Function.Embedding.subtype _), ∃ j : I, j.1.1 = i.1 := fun i =>
    (Finset.mem_map.1 i.2).elim fun j e => ⟨⟨j, e.1⟩, e.2⟩
  choose f hf using hm
  refine ⟨I.map (Function.Embedding.subtype _), fun i hi => (Finset.mem_map.1 hi).elim fun j e => e.2 ▸ j.2,
    (Finset.card_map _).trans h1, ?_, fun a ha => algClosureIn_le_of_subset ?_ (mem_algClosureIn_iff.2 (h3 ⟨a, ha⟩))⟩
  · have := h2.comp f fun i i' e => Subtype.ext (by rw [← hf i, ← hf i', e])
    rwa [show (fun i : I => x i.1.1) ∘ f = fun i => x i.1 from funext fun i => congrArg x (hf i)] at this
  · rintro _ ⟨j, rfl⟩
    exact subset_algClosureIn _ ⟨j.1.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ j.2), rfl⟩

theorem core (rat : RationalStatement) {n : ℕ} (k1 : IntermediateField ℚ ℂ) (cnt : Countable k1) (hq : algebraicClosure ℚ ℂ ≤ k1)
    (D : Derivation k1 ℂ ℂ) (t P Q R : Fin n → ℂ) (g : Fin n → Fin 2 → Fin 2 → ℂ) (s c : ℂ) (T Cm : Finset (Fin n))
    (a : Fin n → Fin n) (H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ)) (a1 : ∀ i ∈ Cm, a i = i)
    (a2 : ∀ i, i ∉ Cm → a i ∈ T) (hne : ∃ i, D (t i) ≠ 0) (hR : ∀ i, Ram D (t i) (P i) (Q i) (R i)) (c1 : c ∈ k1)
    (c0 : c ≠ 0) (hH : ∀ i r r' d e, ((H i r r').coeff d).coeff e ∈ k1)
    (hg : ∀ i r r', (H i r r').map (Polynomial.evalRingHom s) ≠ 0 ∧ (H i r r').evalEval s (g i r r') = 0)
    (hd : ∀ i, g i 0 0 * g i 1 1 - g i 0 1 * g i 1 0 ≠ 0) (hc : ∀ i ∈ Cm, g i 1 0 ≠ 0)
    (hm : ∀ i, g i 0 0 * (c * t (a i)) + g i 0 1 - c * t i * (g i 1 0 * (c * t (a i)) + g i 1 1) = 0) :
    ∃ (k : IntermediateField ℚ ℂ) (J T1 I : Finset (Fin n)), k1 ≤ k ∧ Pos k (jInvariantOfEisenstein Q R) J T1 I ∧
      T1.card + ((J \ Cm).image a).card ≤ I.card + T.card := by
  classical
  obtain ⟨C, D', eD, mC, ac, hC⟩ := consts D
  have k1C : k1 ≤ C := fun u hu => (mC u).2 (D.map_algebraMap (⟨u, hu⟩ : k1))
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin n), ∀ i, i ∈ J ↔ D (t i) = 0 := ⟨Finset.univ.filter fun i => D (t i) = 0, by simp⟩
  have hx : ∀ i, D (jInvariantOfEisenstein Q R i) = 0 ↔ i ∈ J := fun i => (differentialKernel_iff D (hR i)).trans (hJ i).symm
  obtain ⟨T1, t1, t2, t3⟩ := ZilberPinkModular.Z.AnalyticArcRankLemmas.exists_reps Jᶜ (fun i k => ∃ N, ModRel N (jInvariantOfEisenstein Q R i) (jInvariantOfEisenstein Q R k))
    (fun i k ⟨N, h⟩ => ⟨N, ZilberPinkModularCurves.J.modularRelSymm_holds₂ _ _ _ h⟩) fun i => ⟨1, modRel_one_self _⟩
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨b0, hb0, -⟩ := t3 i0 (Finset.mem_compl.2 (mt (hJ i0).1 hi0))
  have : Nonempty T1 := ⟨⟨b0, hb0⟩⟩
  have h1 := ax_schanuel_modular_j rat D' (fun u hu => (mC u).2 (eD ▸ hu)) (fun i : T1 => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
    (fun i => by rw [eD]; exact ⟨mt (hJ i).2 (Finset.mem_compl.1 (t1 i.2)), hR i⟩)
    fun i k hik N hN => t2 i i.2 k k.2 (fun e => hik (Subtype.ext e)) ⟨N, hN⟩
  change _ ≤ _ + td C fun i : T1 => jInvariantOfEisenstein Q R i at h1
  generalize jInvariantOfEisenstein Q R = x at *
  let k := IntermediateField.adjoin ℚ ((k1 : Set ℂ) ∪ x '' (J : Set (Fin n)))
  have k1k : k1 ≤ k := fun u hu => IntermediateField.subset_adjoin _ _ (Or.inl hu)
  have xk : ∀ i ∈ J, x i ∈ k := fun i hi => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hi, rfl⟩)
  have kC : k ≤ C := IntermediateField.adjoin_le_iff.2 (by
    rintro _ (h | ⟨i, hi, rfl⟩)
    exacts [k1C h, (mC _).2 ((hx i).2 hi)])
  have hmem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i) := fun i => ⟨fun h => isAlgebraic_algebraMap (⟨x i, xk i h⟩ : k),
    fun h => (hx i).1 (hC _ (isAlg_of_sub k C kC h))⟩
  obtain ⟨I, i1, i2, i3, i4⟩ := basis_sub k x T1
  have h2 : td C (fun i : T1 => x i) ≤ I.card := by
    let : Algebra k C := (IntermediateField.inclusion kC).toAlgebra
    have : IsScalarTower k C ℂ := .of_algebraMap_eq fun _ => rfl
    have := ZilberPinkModular.S.R1Rank.R1d_holds k C ℂ (Set.range fun i : T1 => x i)
    rw [← ZilberPinkTori.P3.coe_trdeg_eq_rank_range, ← ZilberPinkTori.P3.coe_trdeg_eq_rank_range, ← i2] at this
    exact_mod_cast this
  have hsub : (J \ Cm).image a ⊆ T := fun b hb => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    exact a2 i (Finset.mem_sdiff.1 hi).2
  have h3 : td C (fun i : T1 => t i) ≤ Fintype.card (Option ↥(T \ (J \ Cm).image a)) := by
    let gen : Option ↥(T \ (J \ Cm).image a) → ℂ := fun o => o.elim s fun b => t b
    have gL : ∀ o, gen o ∈ clF C (Set.range gen) := fun o => subset_algClosureIn _ ⟨o, rfl⟩
    have pw : ∀ u, u ^ 2 ∈ clF C (Set.range gen) → u ∈ clF C (Set.range gen) := fun u => mem_algClosureIn_of_pow_mem two_pos
    have CL : ∀ u ∈ C, u ∈ clF C (Set.range gen) := fun u hu => (clF C _).algebraMap_mem ⟨u, hu⟩
    have gg : ∀ i r r', g i r r' ∈ clF C (Set.range gen) := fun i r r' => cl_poly (hg i r r').1 (fun d => by
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
      exact sum_mem fun e _ => mul_mem (CL _ (k1C (hH i r r' d e))) (pow_mem (gL none) _))
      ((Polynomial.map_evalRingHom_eval _ _ _).trans (hg i r r').2)
    refine trdeg_le_card_of_mem_closure _ gen fun i => ?_
    generalize clF C (Set.range gen) = L at *
    have cL := CL c (k1C c1)
    have tz : ∀ u, c * u ∈ L → u ∈ L := fun u h => mem_of_mul_eq h cL c0 (mul_comm _ _)
    have hT : ∀ b ∈ T, c * t b ∈ L := fun b hb => by
      by_cases h : b ∈ (J \ Cm).image a
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        have z := mul_mem cL (CL _ ((mC _).2 ((hJ i).1 (Finset.mem_sdiff.1 hi).1)))
        refine mem_of_mul_eq (sub_mem (mul_mem z (gg i 1 1)) (gg i 0 1)) (sub_mem (gg i 0 0) (mul_mem z (gg i 1 0)))
          (fun h0 => hd i ?_) (by linear_combination hm i)
        linear_combination (g i 1 1 + g i 1 0 * (c * t (a i))) * h0 - g i 1 0 * hm i
      · exact mul_mem cL (gL (some ⟨b, Finset.mem_sdiff.2 ⟨hb, h⟩⟩))
    refine tz _ ?_
    obtain ⟨i, -⟩ := i
    have m := hm i
    by_cases hi : i ∈ Cm
    · rw [a1 i hi] at m
      have w := sub_mem (gg i 1 1) (gg i 0 0)
      have v := add_mem (gg i 1 0) (gg i 1 0)
      have := pw (c * t i * (g i 1 0 + g i 1 0) + (g i 1 1 - g i 0 0)) (by
        convert add_mem (mul_mem w w) (mul_mem v (add_mem (gg i 0 1) (gg i 0 1))) using 1
        linear_combination (-4 * g i 1 0) * m)
      exact mem_of_mul_eq (sub_mem this w) v (fun h0 => hc i hi (by linear_combination (1 / 2) * h0)) (by ring)
    · have z := hT _ (a2 i hi)
      refine mem_of_mul_eq (add_mem (mul_mem (gg i 0 0) z) (gg i 0 1)) (add_mem (mul_mem (gg i 1 0) z) (gg i 1 1))
        (fun h0 => hd i ?_) (by linear_combination -m)
      linear_combination (g i 0 0 - g i 1 0 * (c * t i)) * h0 - g i 1 0 * m
  rw [Fintype.card_option, Fintype.card_coe, Finset.card_sdiff_of_subset hsub] at h3
  rw [Fintype.card_coe] at h1
  have h4 := Finset.card_le_card hsub
  refine ⟨k, J, T1, I, k1k, ⟨ModularEffective.R.cnt_adj ((Set.countable_coe_iff.1 cnt).union (J.finite_toSet.image x).countable),
    hq.trans k1k, hmem, i1, Finset.card_pos.1 (i2 ▸ trdeg_pos_of_not_isAlgebraic _ (i := ⟨b0, hb0⟩)
      (mt (hmem b0).2 (Finset.mem_compl.1 (t1 hb0)))), i3, fun i => ?_, fun i hi => t3 i (Finset.mem_compl.2 hi)⟩, by omega⟩
  by_cases hi : i ∈ J
  · exact ((hmem i).1 hi).tower_top _
  obtain ⟨b, hb, N, hN⟩ := t3 i (Finset.mem_compl.2 hi)
  exact mem_algClosureIn_iff.1 (algClosureIn_le_of_subset (Set.singleton_subset_iff.2 (i4 b hb)) (mem_algClosureIn_iff.2 (ZilberPinkModular.Z.AnalyticArcRankLemmas.alg_tower_k0 k (hq.trans k1k) _ _
    (ZilberPinkModular.Z.FieldEmbeddingLifts.T6_holds N _ _ (ZilberPinkModularCurves.J.modularRelSymm_holds₂ _ _ _ hN)))))

end ModularEffective.G
