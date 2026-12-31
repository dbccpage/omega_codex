import Gln.GaussianModel.RationalPoints.Construction.Family.GeneralPoints

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Module Submodule Variety
variable {k : Type} [Field k] {X : Type} [Variety k X]

abbrev formDim (d : Idx X →₀ ℕ) : ℕ := finrank k (forms d)

theorem formDim_pos (d : Idx X →₀ ℕ) : 0 < formDim d :=
  let ⟨p⟩ := Variety.nonempty X; let ⟨f, h, e⟩ := IsForm.exists_eq_one d p
  finrank_pos_iff_exists_ne_zero.2 ⟨⟨f, h⟩, fun z => by simp [show f = 0 from congrArg Subtype.val z] at e⟩

theorem formDim_le [Fintype (Idx X)] (d : Idx X →₀ ℕ) : formDim d ≤ ∏ j, (d j + 1) ^ 3 := by
  classical
  let v (m : ∀ j, Fin 3 → Fin (d j + 1)) (p : X) := ∏ j, coordinateMonomial (m j 0, m j 1, m j 2) (proj p j)
  have := FiniteDimensional.span_of_finite k (Set.finite_range v)
  refine (finrank_mono (t := span k (.range v)) fun f h => IsForm.mem_of_monomials h fun m e => subset_span ?_).trans ((finrank_range_le_card v).trans (by simp))
  unfold coordinateMonomialDegree at e
  exact ⟨fun j => ![⟨(m j).1, by grind⟩, ⟨(m j).2.1, by grind⟩, ⟨(m j).2.2, by grind⟩], rfl⟩

theorem exists_formDim_le (d : Idx X →₀ ℕ) {ε : ℝ} (pos : 0 < ε) : ∃ e, formDim (d + e) ≤ (1 + ε) * formDim e := by
  have := Fintype.ofFinite (Idx X)
  by_contra! h
  have a (n : ℕ) : (1 + ε) ^ n ≤ formDim (n • d) := by
    induction n with
    | zero => rw [pow_zero]; exact Nat.one_le_cast.2 (formDim_pos _)
    | succ n ih => rw [pow_succ', succ_nsmul']; exact le_trans (by gcongr) (h _).le
  obtain ⟨n, l, o⟩ := ((((tendsto_pow_const_div_const_pow_of_one_lt (3 * Fintype.card (Idx X)) (lt_add_of_pos_right 1 pos)).mul_const
    (∏ j, (d j + 1 : ℝ) ^ 3)).eventually_lt_const (u := 1) (by simp)).and (eventually_ge_atTop 1)).exists
  have b : formDim (n • d) ≤ ∏ j, (n * (d j + 1)) ^ 3 := (formDim_le _).trans (by gcongr; simpa [mul_add])
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, Finset.card_univ] at b
  rw [div_mul_eq_mul_div, div_lt_one (by positivity)] at l
  exact (l.trans_le (a n)).not_ge (mod_cast b)

theorem exists_formDim_mul_le (d : Idx X →₀ ℕ) {r ε : ℝ} (h : 0 ≤ r) (pos : 0 < ε) : ∃ e, formDim (d + e) * r ≤ formDim e * (r + ε) := by
  obtain ⟨δ, o, l⟩ := exists_pos_mul_lt pos r
  obtain ⟨e, le⟩ := exists_formDim_le d o
  exact ⟨e, by nlinarith [(formDim e).cast_nonneg (α := ℝ)]⟩

structure Nodes (d : Idx X →₀ ℕ) where
  I : Type
  [fintype : Fintype I]
  pt : I → X
  fn : I → X → k
  card : Fintype.card I = formDim d
  isForm (b) : IsForm d (fn b)
  self (b) : fn b (pt b) = 1
  other {b c} : b ≠ c → fn b (pt c) = 0
  sum {f} : IsForm d f → ∑ b, f (pt b) • fn b = f

attribute [instance] Nodes.fintype

theorem ZDense.exists_nodes {D : Set X} (h : ZDense D) (d : Idx X →₀ ℕ) : ∃ G : Nodes d, ∀ b, G.pt b ∈ D := by
  classical
  let v (q : D) : Dual k (forms d) := (LinearMap.proj q.1).comp (forms d).subtype
  have t : span k (.range v) = ⊤ := span_eq_top_of_ne_zero fun f n => by
    contrapose! n
    exact Subtype.ext (funext (h f.2 fun q m => n _ ⟨⟨q, m⟩, rfl⟩))
  obtain ⟨I, q, -, s, i⟩ := exists_linearIndependent' k v
  let B := Basis.mk i (s.trans t).ge
  have := FiniteDimensional.fintypeBasisIndex B
  let C := B.dualBasis.map (evalEquiv k (forms d)).symm
  have e (f b) : C.repr f b = f.1 (q b) := by simp [C, B, v]
  refine ⟨⟨I, (q ·), (C ·), (finrank_eq_card_basis C).symm, fun b => (C b).2, fun b => by simp [← e], fun n => by simp [← e, n], fun {f} m => ?_⟩, fun b => (q b).2⟩
  simpa only [e, coe_sum, coe_smul] using congrArg Subtype.val (C.sum_repr ⟨f, m⟩)

instance (d : Idx X →₀ ℕ) : Nonempty (Nodes d) := (ZDense.exists_nodes (D := .univ) (fun _ _ _ h q => h q trivial) d).nonempty

theorem exists_leading [Ground k] (d : Idx X →₀ ℕ) (p : X) {e} {U : Submodule k (X → k)} (l : U ≤ forms e) (n : U ≠ ⊥) :
    ∃ φ ψ : Dual k (X → k), (∃ u ∈ U, ψ u ≠ 0) ∧ ∀ a, IsForm d a → ∀ u ∈ U, φ (a * u) = ψ u * a p := by
  have := finiteDimensional_of_le l
  obtain ⟨m, v, rfl⟩ := fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 this)
  obtain ⟨b, hb, o⟩ := IsForm.exists_eq_one d p
  let W := ⨆ j, (forms d ⊓ LinearMap.ker (.proj p : Dual k (X → k))).map (LinearMap.mulRight k (v j))
  obtain ⟨i, h⟩ : ∃ i, b * v i ∉ W := by
    contrapose! n
    choose c hc s using fun i => (mem_iSup_iff_exists_finsupp _ _).1 (n i)
    choose a ha e using hc
    let A (q : X) : Matrix (Fin m) (Fin m) k := .of fun i j => (1 : Matrix _ _ k) i j * b q - a i j q
    have one : A p = 1 := by ext i j; simpa [A, o] using (ha i j).2
    refine span_eq_bot.2 (Set.forall_mem_range.2 fun i => funext (IsForm.eq_zero_of_open (l (subset_span ⟨i, rfl⟩))
      (IsForm.det (A := A) fun i j => (hb.const_mul _).sub (ha i j).1) (q := p) (by simp [one]) fun q z => ?_))
    refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero (v := (v · q)) z (funext fun i => ?_)) i
    simpa [A, Matrix.mulVec, dotProduct, sub_mul, Matrix.one_apply, sub_eq_zero, Finsupp.sum_fintype, ← e] using (congrFun (s i) q).symm
  obtain ⟨φ, z, w⟩ := W.exists_le_ker_of_notMem h
  refine ⟨φ, φ ∘ₗ .mulLeft k b, ⟨_, subset_span ⟨i, rfl⟩, z⟩, fun a ha u hu => ?_⟩
  have : span k (.range v) ≤ LinearMap.ker (φ ∘ₗ .mulLeft k (a - a p • b)) := span_le.2 (Set.range_subset_iff.2 fun j =>
    w (mem_iSup_of_mem j ⟨a - a p • b, ⟨ha.sub (hb.const_mul _), by simp [o]⟩, rfl⟩))
  simpa [sub_mul, sub_eq_zero, mul_comm (a p)] using this hu

end GaussianFoundations.Points.Construction
