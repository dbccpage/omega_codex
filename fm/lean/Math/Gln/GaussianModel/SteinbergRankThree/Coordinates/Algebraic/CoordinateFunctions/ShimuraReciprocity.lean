import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Value
import Gln.GaussianModel.SteinbergRankThree.Coordinates.SpecialPoints.Main

noncomputable section

namespace SteinbergRankThree
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Set Coordinates

variable [Datum] {σ : Scale} {K L : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] [IsRich L]

theorem Coordinates.Reader.exists_descent {J : Type*} {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] (q : Reader L)
    (j : J → SitedFieldEmbedding L K) (𝒜 : Adic σ F K) {z : Fin 3 → F} (hz : LinearIndependent ℚ_[ℓ] z) (g : J → Addrˣ) (s : J → ℝ)
    (h : ∀ w > 0, ∀ ε > 0, ∀ T : Set Site, T.Countable → ∃ (S : Set Site) (V : (Addr → ℝ) → L.Sub Unit), S.Countable ∧ Disjoint S T ∧
      (∀ A, IsThickness A → On S (V A) ∧ V A ≤ V 0) ∧ ∀ x (M : Set (Mark F K)), IsProblem M → (∀ μ ∈ M, μ.shift = 0 ∧ On Sᶜ μ.sub) →
        |w ^ 3 * rk (j x (V 0) ⊓ ⨅ μ ∈ M, j x (V μ.thick) ⊔ μ.sub) / rk (V 0) -
          count 𝒜 z w ((fun μ => ⟨0, fun u => Real.exp (s x) * μ.thick (u * g x), μ.sub⟩) '' M)| ≤ ε) :
    ∃ X : L.Sub Unit, ∀ x, Real.exp (s x) = modulus (g x) → j x X = (((q.map (j x)).pull (g x) 0).scale 0 (s x)).valueOver 𝒜 z 0 := by
  by_cases some : ∃ x, Real.exp (s x) = modulus (g x); swap; exact ⟨⊥, fun x e => (some ⟨x, e⟩).elim⟩
  let r x := ((q.map (j x)).pull (g x) 0).scale 0 (s x)
  obtain ⟨T, U, t, -, d, o, l⟩ := q.apart
  have b := q.isThickness_scaledThicknessAt
  have p := q.mass_scaledThicknessAt
  have w := q.degreeAt_pos 0
  have near (δ) (pos : 0 < δ) : ∃ X : L.Sub Unit, ∀ x, Real.exp (s x) = modulus (g x) → dist (j x X) ((r x).valueOver 𝒜 z 0) ≤ √(8 * δ) := by
    obtain ⟨S, V, cS, st, on, like⟩ := h _ w (δ * mass q.scaledThicknessAt / 2) (by positivity) T t
    obtain ⟨I, down⟩ := CoordinateFunctions.exists_down (X := V 0 ⊓ ⨅ a, V (q.thickAt 0 a) ⊔ q.sub a) cS t st (on _ b).1 (on _ .zero).1
      ((On _).inf (On.inl (on _ .zero).1) (on_iInf fun a => (On _).sup (On.inl (on _ (q.isThickness_thickAt 0 a)).1) (On.inr (o a)))) (on _ b).2 inf_le_left
    refine ⟨q.stack T (min (q.degreeAt 0 ^ 3 / rk (V 0) * (rk (V 0) - rk (V q.scaledThicknessAt)) / mass q.scaledThicknessAt) 1) I, fun x e => ?_⟩
    have probe : (r x).scaledThicknessAt = fun u => Real.exp (s x) * q.scaledThicknessAt (u * g x) := by simp [r]
    have m : mass (r x).scaledThicknessAt = mass q.scaledThicknessAt := by
      rw [probe, mass_const_mul _ (Real.exp_nonneg _), mass_comp_mul, e, mul_div_cancel₀ _ (pow_pos (modulus_pos _) 3).ne']
    rw [(Reader.stacks_of_sites l d I).map_stack]
    refine (r x).dist_stack_min 𝒜 hz 0 (fun a => (j x).on (o a)) (Reader.stacks_of_sites (fun V => (j x).on (l V)) d _) ⟨?_, ?_⟩ fun Y y => ?_
    · have := sub_nonneg.2 (rk_mono (on _ b).2); have := rk_nonneg (V 0); positivity
    · have A := le_of_abs_le (like x ∅ .empty (by simp))
      have B := neg_le_of_abs_le (like x {⟨0, q.scaledThicknessAt, ⊥⟩} ⟨by simp, by simpa⟩ (by simp))
      have C := count_sub_insert_le_mass 𝒜 hz w .empty (μ := ⟨0, (r x).scaledThicknessAt, ⊥⟩) (r x).isThickness_scaledThicknessAt
      simp only [iInf_emptyset, inf_top_eq, image_empty, iInf_singleton, sup_bot_eq, image_singleton, insert_empty_eq, rk_bot, m, ← probe,
        inf_of_le_right ((j x).mono (on _ b).2), (j x).rk_eq] at A B C
      rw [div_le_iff₀ p]; linear_combination A + B + C
    have marks : ∀ μ ∈ (q.map (j x)).problem 0 (0 : Fin 3 → F), μ.shift = 0 ∧ On Sᶜ μ.sub :=
      forall_mem_range.2 fun a => ⟨rfl, (j x).on (On.mono (o a) st.subset_compl_left)⟩
    have A := abs_le.1 (like x _ (Pattern.isProblem ..) marks)
    have B := abs_le.1 (like x (insert ⟨0, q.scaledThicknessAt, Y⟩ _) (.insert (Pattern.isProblem ..) b) (forall_mem_insert.2 ⟨⟨rfl, On.mono y st.subset_compl_left⟩, marks⟩))
    have sol : j x (V 0) ⊓ ⨅ μ ∈ (q.map (j x)).problem 0 (0 : Fin 3 → F), j x (V μ.thick) ⊔ μ.sub = j x (V 0 ⊓ ⨅ a, V (q.thickAt 0 a) ⊔ q.sub a) := by
      simp only [Pattern.problem, iInf_range, (j x).map_inf, (j x).map_iInf, (j x).map_sup]; rfl
    have problem : (fun μ => ⟨0, fun u => Real.exp (s x) * μ.thick (u * g x), μ.sub⟩) '' (q.map (j x)).problem 0 (0 : Fin 3 → F) = (r x).problem 0 (0 : Fin 3 → F) :=
      (range_comp ..).symm.trans (congrArg range (funext fun a => Mark.ext rfl
        (funext fun u => .symm ((mul_assoc ..).trans (congrArg (_ * q.thickAt _ a ·) (add_zero _)))) rfl))
    rw [sol, problem] at A
    rw [iInf_insert, inf_comm (_ ⊔ _), ← inf_assoc, sol, image_insert_eq, problem] at B
    dsimp only at B
    rw [Pattern.readingAtParameter, reading, m, div_mul_eq_mul_div, mul_assoc, ← down (j x) Y y, ← sub_div, abs_div, abs_of_pos p, div_le_iff₀ p, excess_eq_rank_sub_rank_inf₂, probe,
      show (r x).degreeAt 0 = q.degreeAt 0 by simp [r], abs_le]
    exact ⟨by linear_combination A.1 + B.2, by linear_combination A.2 + B.1⟩
  choose! X near using near
  have lim x e : Tendsto (fun δ => j x (X δ)) (𝓝[>] 0) (𝓝 ((r x).valueOver 𝒜 z 0)) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (by simp) (eventually_nhdsWithin_of_forall fun δ p => near δ p x e) ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left inf_le_left)
  obtain ⟨x₀, e₀⟩ := some
  have iso x : Isometry fun X : L.Sub Unit => j x X := .of_dist_eq (by simp)
  obtain ⟨Y, e⟩ := (iso x₀).isClosedEmbedding.isClosed_range.mem_of_tendsto (lim x₀ e₀) (.of_forall fun _ => mem_range_self _)
  have := (iso x₀).isEmbedding.tendsto_nhds_iff.2 (e ▸ lim x₀ e₀)
  exact ⟨Y, fun x e => tendsto_nhds_unique (((iso x).continuous.tendsto Y).comp this) (lim x e)⟩

open SteinbergRankThree.Line in
theorem Special.exists_coordinateFunction_reciprocity [IsRich K] [AdicAction σ K] (x : Special) {𝕜 : Coef} {Q : Line.Embedding x.prime 𝕜.field} {m : σ → ℤ}
    {C : Curve K (Shift x.prime) (Away x.prime)} {𝒰 : Set (Maass.Frame L (Shift x.prime) (Away x.prime))} (eig : ∀ a, Q.pos a = x.eig a)
    (line : IsLine Q (adic K 𝕜) m C) (full : C.IsFull) (ample : Line.Ample 𝒰) (q : Reader L) (g : Addrˣ) :
    ∃ X : L.Sub Unit, ∀ j s t, Carries C 𝒰 j (Real.exp s) t → ∀ g' h, Units.map x.away.toMonoidHom t * g' * h = g →
      Real.exp s * SteinbergRankThree.modulus (Units.map x.away.toMonoidHom t) = 1 → j X = (((q.map j).translate h).scale s s).coord g' x.pt := by
  let z (j) : 𝕜.field := ⟨_, Cube.vec_mem eig j⟩
  have vec (j) : z j = x.pt.vec j := rfl
  obtain ⟨δ, h⟩ := Cube.exists_standard eig vec
  refine ((q.translate (unitAddr δ * g)).exists_descent _ _ h.indep _ _ (h.exists_counts line full ample
    (ι := fun t => unitAddr δ * Units.map x.away.toMonoidHom t * (unitAddr δ)⁻¹) fun θ l => ?_)).imp fun X k j s t c g' h e n => ?_
  · obtain ⟨e, g, Ψ, a, n, mul⟩ := Cube.exists_aligned eig vec δ l.1 l.2
    refine ⟨e, g, Ψ, a, n, fun t u => ?_⟩
    simp only [Units.val_mul, ← mul_assoc, Units.eq_mul_inv_iff_mul_eq]; exact mul t u
  refine (k ⟨(j, s, t), c⟩ ?_).trans ?_
  · simp only [map_mul, map_inv, eq_inv_of_mul_eq_one_left n]; rw [mul_right_comm, mul_inv_cancel₀ (SteinbergRankThree.modulus_pos _).ne', one_mul]
  replace n := congrArg Real.log n
  rw [Real.log_mul (Real.exp_ne_zero _) (SteinbergRankThree.modulus_pos _).ne', Real.log_exp, Real.log_one] at n
  rw [Reader.coord, Reader.value_eq _ vec (ζ := 0) (ζ' := 0) fun _ => rfl, ← Reader.valueOver_units _ _ _ (Pattern.indep_of_coe vec) δ]
  simp only [← e, Reader.translate, Reader.map_scale, Reader.map_pull, Reader.pull_scale, Reader.pull_pull, Reader.scale_scale, map_inv,
    mul_assoc, inv_mul_cancel_left, zero_mul, add_zero, zero_add, log_modulus_mul]
  congr 2; linarith

end SteinbergRankThree
