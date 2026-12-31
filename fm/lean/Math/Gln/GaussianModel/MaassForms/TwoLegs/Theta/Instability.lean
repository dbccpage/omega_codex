import Gln.GaussianModel.MaassForms.TwoLegs.Theta.Values
import Gln.GaussianModel.MaassForms.Modular.Function.Defs
import Gln.GaussianModel.MaassForms.Line.Values.Count

noncomputable section
namespace Maass.Legs.Theta
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset MeasureTheory Line Adelic NumberField.mixedEmbedding Matrix
open scoped Classical MatrixGroups

variable {ℓ : ℕ} [Fact ℓ.Prime] {τ : Scale} {F E : Type} [Field F] [NumberField F] [NormedField E] {L k : Lin} [World L] [Tensor k] [Complete k] [IsRich k]
  {𝒱 : Ultrafilter ℕ} {Q : Quadratic ℓ E} {𝓦 : Wide τ F L} {hat : Point (FieldUltrapower 𝒱 L) k} {emb : SitedFieldEmbedding L k} {C : Curve k (Shift ℓ) (Plane ℓ)}

theorem height_integral : height (Line.integral ℓ) = 1 := by
  have : re ⁻¹' Legs.square ∩ Line.integral ℓ = Line.square ℓ := Set.ext fun _ =>
    ⟨fun h i m => ⟨h.1 i m, (h.2 i m).2⟩, fun h => ⟨fun i m => (h i m).1, fun i m => ⟨trivial, (h i m).2⟩⟩⟩
  simp [height, Measure.real, this]

theorem realGL_smul (r : GL (Fin 2) ℝ) (v : Plane ℓ) (i) : (realGL (ℓ := ℓ) r • v) i = ((r.1 *ᵥ re v) i, (v i).2) := by
  have (i j : Fin 2) : (realGL (ℓ := ℓ) r).1 i j = (r.1 i j, (1 : Matrix _ _ _) i j) := rfl
  simp only [matrix_smul, mulVec, dotProduct, Fin.sum_univ_two, this]
  fin_cases i <;> ext <;> simp [re, one_apply]

theorem unstable [ExactLines] [Legs.Unstable] (D : AutomorphicFormDictionary Q F) (gen : Generates Q) (le : (𝒱 : Filter ℕ) ≤ atTop)
    (br : Bridge (FieldUltraproduct.ultra 𝒱 _) hat 𝓦.toMatrices D.z C) (const : ∀ Y, (red hat fun _ => Y) = emb Y) (pat : HasPatterns L) {K : SubField k}
    (mem : ∀ Y : L.Sub Unit, Neutral Y → K (emb Y)) : Modular.Unstable C K := by
  obtain ⟨c, c0, h⟩ := Legs.Unstable.out 𝓦 D.finrank pat
  refine ⟨c, c0, fun δ d G compact => ?_⟩
  let g (r : SL(2, ℝ)) := D.real.trans (SpecialLinearGroup.toLin' r).toContinuousLinearEquiv
  obtain ⟨P, b, big⟩ := h _ (half_pos d) ((fun r => (g r).toContinuousLinearMap) '' G)
    (compact.image (continuous_clm_apply.2 fun y => continuous_subtype_val.matrix_mulVec continuous_const)) (Set.forall_mem_image.2 fun r _ => (g r).bijective)
  obtain ⟨I, φ, h, sum⟩ := exists_below b (half_pos d)
  choose half range cont supp below using h
  have int (Y : I) := (cont Y Y.2).integrable_of_hasCompactSupport (μ := volume) (supp Y Y.2)
  have apart : Pairwise fun Y Y' : I => ∀ u, φ Y u = 0 ∨ φ Y' u = 0 := fun Y Y' n u => by
    by_contra! z; exact n (Subtype.ext (((below Y Y.2 u).2 z.1).symm.trans ((below Y' Y'.2 u).2 z.2)))
  have inside (Y : I) (u) (n : φ Y u ≠ 0) : u ∈ Legs.square := by_contra fun m => by simpa [← (below Y Y.2 u).2 n, b.eq_top u m] using half Y Y.2
  refine ⟨⟨I, fun Y => ⟨⟨φ Y, cont Y Y.2⟩, supp Y Y.2⟩, fun Y => emb Y.1, fun Y => ⟨fun u => (below Y Y.2 u).1.1, fun u => (below Y Y.2 u).1.2, fun u n => ?_⟩, apart, ?_⟩,
    fun Y => (range Y Y.2).elim fun u e => mem _ (e ▸ P.neutral u), fun Z => ?_, fun r m => ?_⟩
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (abs_of_nonneg (inside Y u n i trivial).1).trans_le (inside Y u n i trivial).2.le
  · refine (integral_finsetSum _ fun Y _ => int Y).ge.trans ((integral_mono (g := Legs.square.indicator 1) (integrable_finsetSum _ fun Y _ => int Y)
      ((integrable_indicator_iff measurableSet_unit).2 (integrable_const (μ := volume.restrict Legs.square) (1 : ℝ))) fun u => ?_).trans (by simp [integral_indicator measurableSet_unit, -measureReal_restrict_apply]))
    by_cases! z : ∀ Y : I, φ Y u = 0
    · simp only [z, sum_const_zero]; exact Set.indicator_nonneg (by simp) u
    obtain ⟨Y, n⟩ := z
    exact (Fintype.sum_eq_single Y fun _ h => (apart h u).resolve_right n).trans_le (by simpa [inside Y u n] using (below Y Y.2 u).1.2)
  · have := sum (fun Y => exc Z (emb Y)) fun _ => ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (rk_le_one _)⟩
    rw [← sum_coe_sort] at this
    exact sub_le_comm.1 (le_trans (by linarith [le_integral_excess b emb Z]) this)
  choose R cR o using fun Y : L.Sub Unit => exists_on Y
  have on (u) : On (⋃ Y ∈ Set.range P, R Y) (P u) := On.mono (o _) (Set.subset_biUnion_of_mem (u := R) ⟨u, rfl⟩)
  have e := D.integral_eq gen
  have stable (v : Plane ℓ) : realGL (ℓ := ℓ) r • v ∈ D.integral ↔ v ∈ D.integral := by
    simp only [e, Line.integral, AddSubgroup.mem_pi, AddSubgroup.mem_prod, realGL_smul, AddSubgroup.mem_top]
  have one : modulus (realGL (ℓ := ℓ) r) = 1 := by simp [modulus_realGL]
  obtain ⟨T, t, w, off, S, rank, l, marks⟩ := exists_solutions (e := D.num.toEquiv) (j := 0) (ExactLines.out 𝓦) D.num_apply le br const
    (((isStrip D).marking b).pull (realGL r)) (X := fun m => (P.comap (g r)).line (D.idele 1 * D.π ^ (m + 0 : ℤ)) (D.lift 0)) (fun m a => by
      simp only [Pattern.line_toFun, Pattern.mark, LinearEquiv.coe_toEquiv, D.site_mem_integral, D.arch_site, zero_add, ite_and, stable, OneMemClass.coe_one, one_smul]
      congr 2; exact congrArg P (funext fun i => .trans (congrArg (fun x => (r.1 *ᵥ x) i) (D.real_arch_lift _)) (congrArg Prod.fst (realGL_smul r (addr ℓ a) i) :).symm))
    one_pos (fun v => by split; exacts [on _, Class.top _]) (P.finite.countable.biUnion fun Y _ => cR Y)
    (((tendsto_zpow D _ 0).eventually (big (g r) ⟨r, m, rfl⟩)).mono fun _ h => h _ 1 one_pos)
  simp only [e, height_integral, one, div_one, mul_one] at w rank
  refine le_of_mul_le_mul_left (rank.trans ?_) T.unit_pos
  rw [← w, ← rk_sol t (marksOn_range.2 fun Y => (range Y.1 Y.2).elim fun u e => emb.on (On.compl (e ▸ on u) off.symm))]
  refine rk_mono (le_sol.2 ⟨l, Set.forall_mem_range.2 fun Y => marks _ _ ?_ fun v => ?_⟩)
  · obtain ⟨u, e⟩ := range Y.1 Y.2
    exact ⟨(realGL (ℓ := ℓ) r)⁻¹ • realAddr ℓ u, by simpa only [smul_inv_smul, D.realAddr_mem, ite_true, re_realAddr]⟩
  have := below Y.1 Y.2 (re (realGL (ℓ := ℓ) r • v))
  change (max (modulus _) 0 * Set.indicator _ (fun u => max (φ Y.1 (re u)) 0) (realGL (ℓ := ℓ) r • v) ≤ 1) ∧
    (max (modulus _) 0 * Set.indicator _ (fun u => max (φ Y.1 (re u)) 0) (realGL (ℓ := ℓ) r • v) ≠ 0 → _)
  simp only [one, e, Set.indicator, SetLike.mem_coe, max_eq_left this.1.1, max_eq_left zero_le_one, one_mul]
  split; exacts [⟨this.1.2, this.2⟩, by simp]

end Maass.Legs.Theta
