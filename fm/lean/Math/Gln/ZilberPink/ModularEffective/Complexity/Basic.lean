import Mathlib
import Gln.ZilberPink.ModularEffective.Defs
import Gln.ZilberPink.Modular.Reduction.Arcs
import Gln.ZilberPink.Modular.Reduction.FieldEmbeddings
import Gln.ZilberPink.Modular.Reduction.Main
import Gln.ZilberPink.ModularCurves.GeneralField.CoreImplication

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial ZilberPinkModularCurves ZilberPinkModular ModularCurvesEffective

namespace ModularEffective.ComplexityDegreeBound

noncomputable section

theorem deg_of_poly {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have hP'0 : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', hP'0, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := ZilberPinkModularCurves.C.PairConditionAndIsogenyProducts.deg_le K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') hP'0

theorem exists_ext {F E : IntermediateField ℚ ℂ} (hFE : F ≤ E) (K₀ : IntermediateField F ℂ)
    [FiniteDimensional F K₀] : ∃ K0 : IntermediateField E ℂ, FiniteDimensional E K0 ∧
      Module.finrank E K0 ≤ Module.finrank F K₀ ∧ ∀ y ∈ K₀, y ∈ K0 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K₀
  have hFa : IsIntegral F (α : ℂ) := (IsIntegral.of_finite F α).map K₀.val
  let ι : F →+* E := (IntermediateField.inclusion hFE).toRingHom
  have hcomp : (algebraMap E ℂ).comp ι = algebraMap F ℂ := RingHom.ext fun _ => rfl
  have hpm : ((minpoly F (α : ℂ)).map ι).Monic := (minpoly.monic hFa).map ι
  have hev : Polynomial.aeval (α : ℂ) ((minpoly F (α : ℂ)).map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
    exact minpoly.aeval F _
  have hEa : IsIntegral E (α : ℂ) := ⟨_, hpm, by rw [← Polynomial.aeval_def]; exact hev⟩
  refine ⟨IntermediateField.adjoin E {(α : ℂ)}, IntermediateField.adjoin.finiteDimensional hEa, ?_, ?_⟩
  · rw [IntermediateField.adjoin.finrank hEa]
    calc (minpoly E (α : ℂ)).natDegree ≤ ((minpoly F (α : ℂ)).map ι).natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd E _ hev) hpm.ne_zero
      _ = (minpoly F (α : ℂ)).natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective _
      _ ≤ Module.finrank F K₀ := by
          rw [show minpoly F (α : ℂ) = minpoly F α from
            minpoly.algebraMap_eq (algebraMap K₀ ℂ).injective α]
          haveI : Module.Free F K₀ := Module.Free.of_divisionRing F K₀
          exact minpoly.natDegree_le α
  · intro y hy
    have h1 : (⟨y, hy⟩ : K₀) ∈ IntermediateField.adjoin F {α} := by rw [hα]; exact IntermediateField.mem_top
    have h2 : y ∈ (IntermediateField.adjoin F {α}).map K₀.val :=
      (IntermediateField.mem_map _).2 ⟨⟨y, hy⟩, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    have h4 : (IntermediateField.adjoin F {(α : ℂ)}).toSubfield ≤
        (IntermediateField.adjoin E {(α : ℂ)}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro z (⟨w, rfl⟩ | hz)
      · exact (IntermediateField.adjoin E {(α : ℂ)}).algebraMap_mem ⟨w, hFE w.2⟩
      · exact IntermediateField.subset_adjoin E _ hz
    exact h4 h2

theorem lift_mv {σ : Type} (k : IntermediateField ℚ ℂ) {F : MvPolynomial σ ℂ} (h : ∀ m, F.coeff m ∈ k) :
    ∃ F' : MvPolynomial σ k, MvPolynomial.map (algebraMap k ℂ) F' = F :=
  (mem_range_map_iff_coeffs_subset (f := algebraMap k ℂ)).2 fun _ hz =>
    (mem_coeffs_iff.1 hz).elim fun m e => ⟨⟨_, h m⟩, e.2.symm⟩

theorem exists_poly (k1 L : IntermediateField ℚ ℂ) {n : ℕ} (x : Fin n → ℂ) {SC : Type} (g : SC → Fin n)
    (hind : AlgebraicIndependent k1 fun s => x (g s)) (l : Fin n) (hl : ∀ s, g s ≠ l)
    (G : MvPolynomial (Fin n) ℂ) (hG0 : G ≠ 0) (hk : ∀ m, G.coeff m ∈ k1) (hL : ∀ m, G.coeff m ∈ L)
    (hv : ∀ j ∈ G.vars, j = l ∨ ∃ s, g s = j) (hxL : ∀ s, x (g s) ∈ L) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ G.totalDegree ∧ (∀ j, P.coeff j ∈ L) ∧
      P.eval (x l) = aeval x G := by
  classical
  obtain ⟨f, hfX, hfC, hf0⟩ : ∃ f : Fin n → Polynomial ℂ, f l = Polynomial.X ∧
      (∀ s, f (g s) = Polynomial.C (x (g s))) ∧ ∀ j, j ≠ l → (¬ ∃ s, g s = j) → f j = 0 :=
    ⟨fun j => if j = l then Polynomial.X else if ∃ s, g s = j then Polynomial.C (x j) else 0,
      by simp, fun s => by simp [hl s], fun j h1 h2 => by simp [h1, h2]⟩
  have hf1 : ∀ j, (f j).natDegree ≤ 1 := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.natDegree_X_le
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC, Polynomial.natDegree_C]; exact zero_le_one
    · rw [hf0 j h1 h2, Polynomial.natDegree_zero]; exact zero_le_one
  have hfL : ∀ j, f j ∈ Polynomial.lifts (algebraMap L ℂ) := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.X_mem_lifts _
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC]; exact Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hxL s⟩
    · rw [hf0 j h1 h2]; exact zero_mem _
  have hexp : aeval f G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i := by
    rw [aeval_def, eval₂_eq, Polynomial.algebraMap_eq]
  refine ⟨aeval f G, ?_, ?_, ?_, ?_⟩
  ·
    have hginj : Function.Injective g := Function.Injective.of_comp (f := x) hind.injective
    let y' : Option SC → Fin n := fun o => o.elim l g
    have hy' : Function.Injective y' := by
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd h.symm (hl b)
      · exact absurd h (hl a)
      · exact congrArg some (hginj h)
    have hvr : (G.vars : Set (Fin n)) ⊆ Set.range y' := fun j hj => by
      rcases hv j hj with rfl | ⟨s, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some s, rfl⟩
    obtain ⟨Q, hQ⟩ := exists_rename_eq_of_vars_subset_range G y' hy' hvr
    have hQk : ∀ m, Q.coeff m ∈ k1 := fun m => by
      rw [← coeff_rename_mapDomain y' hy' Q m, hQ]; exact hk _
    obtain ⟨Q', rfl⟩ := lift_mv k1 hQk
    let φ : MvPolynomial SC k1 →ₐ[k1] ℂ := aeval fun s => x (g s)
    have hφ : Function.Injective φ := algebraicIndependent_iff_injective_aeval.1 hind
    have hhom : (aeval (f ∘ y') : MvPolynomial (Option SC) k1 →ₐ[k1] Polynomial ℂ) =
        (Polynomial.mapAlgHom φ).comp (optionEquivLeft k1 SC).toAlgHom := by
      apply MvPolynomial.algHom_ext
      rintro (_ | s)
      · simp [y', hfX]
      · simp [y', hfC, φ]
    have key : aeval f G = Polynomial.map (φ : MvPolynomial SC k1 →+* ℂ) (optionEquivLeft k1 SC Q') := by
      rw [← hQ, aeval_rename, aeval_map_algebraMap, hhom]
      rfl
    intro h0
    rw [key] at h0
    have h1 : optionEquivLeft k1 SC Q' = 0 :=
      Polynomial.map_injective (φ : MvPolynomial SC k1 →+* ℂ) hφ (by rw [h0, Polynomial.map_zero])
    have h2 : Q' = 0 := (optionEquivLeft k1 SC).injective (by rw [h1, map_zero])
    exact hG0 (by rw [← hQ, h2, map_zero, map_zero])
  · rw [hexp]
    refine Polynomial.natDegree_sum_le_of_forall_le (s := G.support) _ fun d hd => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_prod_le (s := d.support) (f := fun i => f i ^ d i)).trans ?_)
    refine (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left (d i) (hf1 i)).trans (le_of_eq (mul_one _)))).trans ?_
    exact le_totalDegree hd
  · have hmem : aeval f G ∈ Polynomial.lifts (algebraMap L ℂ) := by
      rw [hexp]
      exact sum_mem fun d _ => mul_mem (Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hL d⟩)
        (prod_mem fun i _ => pow_mem (hfL i) _)
    intro j
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem j
    rw [← hc]; exact c.2
  · have h1 : ∀ Q : MvPolynomial (Fin n) ℂ,
        Polynomial.eval (x l) (aeval f Q) = aeval (fun j => (f j).eval (x l)) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    rw [h1, aeval_def, aeval_def]
    apply MvPolynomial.eval₂_congr
    intro i c hi hc
    have hvi : i ∈ G.vars := (mem_vars i).2 ⟨c, (mem_support_iff).2 hc, hi⟩
    rcases hv i hvi with rfl | ⟨s, rfl⟩
    · rw [hfX, Polynomial.eval_X]
    · rw [hfC, Polynomial.eval_C]

theorem complexityBound_of_largeGaloisOrbitBound (hLOK : ModularCurvesEffective.LargeGaloisOrbitBound) : PrimeComplexityBound := by
  intro A B n e D K q hA hU hFG he hq hDS
  classical
  obtain ⟨r, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have memK : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  have hG : ∀ S : Finset (Fin n), ∃ G : MvPolynomial (Fin n) ℂ, S.card = ZilberPinkModular.transcendenceDimension q + 1 →
      G ∈ q ∧ G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ (K : Set ℂ) := fun S => by
    by_cases hS : S.card = ZilberPinkModular.transcendenceDimension q + 1
    · obtain ⟨G, h1, h2, h3, h4, h5⟩ := hDS S hS
      exact ⟨G, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose Gf hGf using hG
  obtain ⟨gs, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let Cs : Finset ℂ := (gs.biUnion fun g => g.coeffs) ∪
    ((Finset.univ : Finset (Finset (Fin n))).biUnion fun S => (Gf S).coeffs) ∪ Finset.univ.image t
  let Sg : Set ℂ := (algebraicClosure ℚ ℂ : Set ℂ) ∪ (Cs : Set ℂ)
  let k1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ Sg
  have hSg : Sg.Countable :=
    ((Algebraic.countable ℚ ℂ).mono fun z hz => (mem_algebraicClosure_iff).1 hz).union Cs.countable_toSet
  have hk1 : Countable k1 := by
    have e : (k1 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ Sg) : Set ℂ) := by
      show ((k1.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ Sg)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ Sg) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union hSg)
    have h3 : ((k1 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have hSk : ∀ z ∈ Sg, z ∈ k1 := fun z hz => IntermediateField.subset_adjoin ℚ Sg hz
  have hCk : ∀ z ∈ Cs, z ∈ k1 := fun z hz => hSk z (Or.inr (Finset.mem_coe.2 hz))
  have hk : ∀ g ∈ gs, g ∈ Set.range (MvPolynomial.map (algebraMap k1 ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, hCk c (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨g, hg, hc⟩)))⟩, rfl⟩
  have hGk : ∀ S m, (Gf S).coeff m ∈ k1 := fun S m => by
    by_cases h0 : (Gf S).coeff m = 0
    · rw [h0]; exact zero_mem _
    · exact hCk _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _, coeff_mem_coeffs m h0⟩)))
  have htk : ∀ i, t i ∈ k1 := fun i =>
    hCk _ (Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i)))
  have hQk : ∀ z, IsCMValue z → z ∈ k1 := fun z hz => hSk z (Or.inl (ZilberPinkModular.Z.MainReduction₂.mem_algebraicClosure_of_isCM hz))
  obtain ⟨x, hx, ⟨SC, hSC, y, hcard, hind⟩, hrel⟩ := ZilberPinkModular.Z.ArcsAndGenericRelations.exists_point
    ZilberPinkModular.Z.FieldEmbeddingLifts.T3a_holds ZilberPinkModular.Z.FieldEmbeddingLifts.T3b_holds k1 hk1 q hq gs hgs hk
  have hyinj : Function.Injective y := Function.Injective.of_comp (f := x) hind.injective
  haveI : Fintype SC := Fintype.ofFinite SC
  let eS : SC ≃ Fin (Fintype.card SC) := Fintype.equivFin SC
  let u : Fin (Fintype.card SC) → ℂ := fun j => x (y (eS.symm j))
  let t2 : Fin (Fintype.card SC + r) → ℂ := fun j => Sum.elim u t (finSumFinEquiv.symm j)
  have hu : AlgebraicIndependent k1 u := hind.comp eS.symm eS.symm.injective
  have ht2 : AlgebraicIndependent ℚ t2 :=
    (ht.sumElim_of_tower (S := k1) (fun z ⟨i, hi⟩ => ⟨⟨t i, htk i⟩, hi⟩) hu).comp _
      finSumFinEquiv.symm.injective
  let E : IntermediateField ℚ ℂ := ZilberPinkModularCurves.C.RationalAdjoinTuple t2
  have hmemE : ∀ j, t2 j ∈ E := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hxE : ∀ s, x (y s) ∈ E := fun s => by
    have := hmemE (finSumFinEquiv (Sum.inl (eS s)))
    simpa [t2, u] using this
  have htE : ∀ i, t i ∈ E := fun i => by
    have := hmemE (finSumFinEquiv (Sum.inr i))
    simpa [t2] using this
  have hFE : ZilberPinkModularCurves.C.RationalAdjoinTuple t ≤ E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact htE i)
  obtain ⟨K0, hK0f, hK0r, hK0m⟩ := exists_ext hFE K₀
  have hEK0 : ∀ z ∈ E, z ∈ K0 := fun z hz => K0.algebraMap_mem ⟨z, hz⟩
  have hcXC : ∀ a ∈ K0, ∀ j, (Polynomial.X - Polynomial.C a).coeff j ∈ K0 := by
    intro a ha j
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine sub_mem ?_ ?_ <;> split_ifs <;> first | exact one_mem K0 | exact zero_mem K0 | exact ha
  have halg : ∀ l, IsAlgebraic E (x l) ∧ (minpoly E (x l)).natDegree ≤ D * e := by
    intro l
    by_cases hl : ∃ s, y s = l
    · obtain ⟨s, rfl⟩ := hl
      obtain ⟨h1, h2⟩ := deg_of_poly K0 (x (y s)) (Polynomial.X - Polynomial.C (x (y s)))
        (Polynomial.X_sub_C_ne_zero _) (hcXC _ (hEK0 _ (hxE s))) (by simp)
      refine ⟨h1, h2.trans ?_⟩
      rw [Polynomial.natDegree_X_sub_C, mul_one]
      exact hK0r.trans (hrank.trans (Nat.le_mul_of_pos_right D he))
    · push_neg at hl
      have hlS : l ∉ Finset.univ.image y := by simpa using hl
      have hS : (insert l (Finset.univ.image y)).card = ZilberPinkModular.transcendenceDimension q + 1 := by
        rw [Finset.card_insert_of_notMem hlS, Finset.card_image_of_injective _ hyinj,
          Finset.card_univ, ← hcard, Nat.card_eq_fintype_card]
      obtain ⟨hGq, hG0, hGd, hGv, hGK⟩ := hGf _ hS
      obtain ⟨P, hP0, hPd, hPc, hPe⟩ := exists_poly k1 (K0.restrictScalars ℚ) x y hind l hl _ hG0
        (hGk _) (fun m => (IntermediateField.mem_restrictScalars ℚ).2 (hK0m _ (memK _ (hGK m))))
        (fun j hj => by
          rcases Finset.mem_insert.1 (hGv hj) with h | h
          · exact Or.inl h
          · obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
            exact Or.inr ⟨s, hs⟩)
        (fun s => (IntermediateField.mem_restrictScalars ℚ).2 (hEK0 _ (hxE s)))
      have hz : P.eval (x l) = 0 := hPe.trans (hx _ hGq)
      obtain ⟨h1, h2⟩ := deg_of_poly K0 (x l) P hP0
        (fun j => (IntermediateField.mem_restrictScalars ℚ).1 (hPc j)) hz
      exact ⟨h1, h2.trans (Nat.mul_le_mul (hK0r.trans hrank) (hPd.trans hGd))⟩
  have hL := hLOK (A : ℝ) B (by exact_mod_cast hA) hU (Fintype.card SC + r) t2 ht2 (D * e)
  have key : (((2 * A * D * e) ^ kap B : ℕ) : ℝ) = (2 * (A : ℝ) * ((D * e : ℕ) : ℝ)) ^ kap B := by
    push_cast; ring
  refine ⟨fun i c hc hall => ?_, fun i k N ⟨z, hz, hzn⟩ hrelN => ?_⟩
  · have hxi : x i = c := hall x hx
    have h := (hL.2 (x i) (halg i).1 (halg i).2 (by rw [hxi]; exact hc)).1
    rw [hxi, ← key] at h
    exact h
  · have hM : ModRel N (x i) (x k) := hrelN x hx
    have hnc : ¬ IsCMValue (x i) := by
      intro hcm
      have hmem := hQk _ hcm
      have h0 : aeval x (X i - C (⟨x i, hmem⟩ : k1) : MvPolynomial (Fin n) k1) = 0 := by simp
      have h1 := hz _ (hrel _ h0)
      have h2 : z i = x i := by simpa [sub_eq_zero] using h1
      exact hzn (h2 ▸ hcm)
    have h := hL.1 (x i) (x k) N (halg i).1 (halg k).1 (halg i).2 (halg k).2 hnc hM
    rw [← key] at h
    exact_mod_cast h

end

end ModularEffective.ComplexityDegreeBound

namespace ModularEffective

theorem largeGaloisOrbitBound_imp_complexityBound : ModularCurvesEffective.LargeGaloisOrbitBound → PrimeComplexityBound := ModularEffective.ComplexityDegreeBound.complexityBound_of_largeGaloisOrbitBound

end ModularEffective
