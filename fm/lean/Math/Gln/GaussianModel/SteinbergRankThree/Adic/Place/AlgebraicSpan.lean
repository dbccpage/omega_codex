import Gln.GaussianModel.SteinbergRankThree.Adic.Ordinary
import Gln.GaussianModel.Foundations.Motives.NumberFields.Defs
import Mathlib.Analysis.Normed.Field.Dense

noncomputable section

namespace SteinbergRankThree.Place
open GaussianFoundations Maass Half Filter Topology Polynomial Module
open GaussianFoundations.Motives (Qbar)
open scoped IntermediateField

theorem exists_field {J : Type} [Finite J] (c : J → Qbar) : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (j : F →+* Qbar) (x : J → F), ∀ t, j (x t) = c t :=
  let F := IntermediateField.adjoin ℚ (Set.range c)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  ⟨F, inferInstance, {}, algebraMap F Qbar, fun t => ⟨c t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩, fun _ => rfl⟩

variable [Datum] (num : Qbar →+* Cl)

theorem denseRange_num : DenseRange num := fun x => Metric.mem_closure_iff.2 fun δ p => by
  have i : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  set n := (minpoly ℚ_[ℓ] x).natDegree
  have z : 0 < n := minpoly.natDegree_pos i
  have c : Continuous fun ε : ℝ => ((n + 1) * ε) ^ (n : ℝ)⁻¹ * max ‖x‖ 1 := by fun_prop (disch := positivity)
  obtain ⟨ε, q, l⟩ := ((c.tendsto 0).eventually_lt_const (u := δ) (by simpa [z.ne'])).exists_gt
  obtain ⟨g, m, d, k⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ) (Padic.denseRange_ratCast ℓ) (minpoly.monic i) q
  obtain ⟨y, r, near⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt q (minpoly.aeval ℚ_[ℓ] x) (minpoly.monic i) (m.map _) (by simp [d]) k (IsAlgClosed.splits _)
  rw [aroots_map, aroots_def, Subsingleton.elim (algebraMap ℚ Cl) (num.comp (algebraMap ℚ _)), ← Polynomial.map_map, (IsAlgClosed.splits _).roots_map] at r
  exact ⟨y, (Multiset.mem_map.1 r).imp fun _ => And.right, (dist_eq_norm ..).trans_lt (near.trans l)⟩

theorem span_num : Submodule.span ℚ_[ℓ] (Set.range num) = ⊤ := eq_top_iff.2 fun x _ => by
  have i (x : Cl) : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  have : ∀ᶠ y in 𝓝 x, ∀ x' ∈ (minpoly ℚ_[ℓ] x).rootSet Cl, x ≠ x' → ‖x - y‖ < ‖x - x'‖ := (rootSet_finite ..).eventually_all.2 fun x' _ =>
    eventually_imp_distrib_left.2 fun n => ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [sub_eq_zero])
  obtain ⟨c, h⟩ := (denseRange_num num).mem_nhds this
  have : x ∈ ℚ_[ℓ]⟮num c⟯.toSubalgebra := IsKrasner.krasner (minpoly.irreducible (i x)).separable (IsAlgClosed.splits _) (i _)
    fun x' k => h x' ((isConjRoot_iff_mem_minpoly_rootSet (i x)).1 k)
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (i _).isAlgebraic, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at this
  exact Submodule.span_mono ((Submonoid.closure_le (S := MonoidHom.mrange num)).2 (by simp)) this

theorem exists_basis : ∃ (J : Type) (b : Basis J ℚ_[ℓ] Cl) (c : J → Qbar), ∀ t, num (c t) = b t := by
  choose c e using fun t => Basis.ofSpan_subset (span_num num).ge ⟨t, rfl⟩
  exact ⟨_, _, c, e⟩

theorem exists_embedding {Z : Type} [Field Z] [Algebra ℚ_[ℓ] Z] (s : Qbar →+* Z) : ∃ (e : Cl →ₐ[ℚ_[ℓ]] Z) (num : Qbar →+* Cl), ∀ c, e (num c) = s c := by
  have := charZero_of_injective_ringHom s.injective
  let A := algebraicClosure ℚ_[ℓ] Z
  let s' : Qbar →+* A := s.codRestrict A fun c =>
    mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := ℚ) c).map s.toRatAlgHom).tower_top
  have ψ : A →ₐ[ℚ_[ℓ]] Cl := IsAlgClosed.lift
  let e := AlgEquiv.ofBijective ψ ⟨ψ.injective, ψ.toLinearMap.range_eq_top.1 <| top_unique <| (span_num (ψ.toRingHom.comp s')).ge.trans <|
    Submodule.span_le.2 (Set.range_comp_subset_range s' ψ)⟩
  exact ⟨A.val.comp e.symm, ψ.toRingHom.comp s', fun c => congrArg A.val (e.symm_apply_apply (s' c))⟩

variable {σ : Scale} {ι κ : σ → Type} {a : ∀ i, Matrix (ι i) (κ i) Cl} {J : Type} (h : Ordinary a)
include h

theorem norm_coord_le (φ : Cl →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) {ε : ℝ} (p : 0 < ε) : ∀ᶠ i in σ.𝒰, ∀ u v, ‖φ (a i u v)‖ ≤ Real.exp (ε * σ.N i) * ‖a i u v‖ := by
  obtain ⟨𝕜, m⟩ := h.coef
  have : FiniteDimensional ℚ_[ℓ] 𝕜.field.toSubmodule := 𝕜.finite
  let ψ := (φ.domRestrict 𝕜.field.toSubmodule).toContinuousLinearMap
  filter_upwards [m, (Scale.Poly.const ⌈‖ψ‖⌉₊).le_exp p] with i m l u v using ψ.le_of_opNorm_le ((Nat.le_ceil _).trans l) ⟨_, m u v⟩

theorem bounded_coord (φ : Cl →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) : Adic.Bounded fun i => (a i).map φ :=
  Adic.bounded_iff.2 ((Adic.bounded_iff.1 h.bounded).mono 1 ((norm_coord_le h φ one_pos).mono fun _ l _ _ k p => (l ..).trans (by grw [k p])))

theorem null_coord (φ : Cl →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (n : NullMatrix a) : NullMatrix fun i => (a i).map φ :=
  n.mono 1 ((norm_coord_le h φ one_pos).mono fun _ l _ _ k p => (l ..).trans (by grw [k p]))

theorem exists_support (b : Basis J ℚ_[ℓ] Cl) : ∃ s : Finset J, ∀ᶠ i in σ.𝒰, ∀ u v, (b.repr (a i u v)).support ⊆ s := by
  classical
  obtain ⟨𝕜, m⟩ := h.coef
  obtain ⟨t, e⟩ : 𝕜.field.toSubmodule.FG := Module.Finite.iff_fg.1 𝕜.finite
  refine ⟨t.biUnion fun x => (b.repr x).support, m.mono fun i m u v => Finset.coe_subset.1 (b.mem_span_image.1 ?_)⟩
  exact Submodule.span_le.2 (fun x k => b.mem_span_image.2 (t.subset_biUnion_of_mem (fun x => (b.repr x).support) k)) (e.ge (m u v))

theorem exists_sum (b : Basis J ℚ_[ℓ] Cl) : ∃ s : Finset J, ∀ᶠ i in σ.𝒰, a i = ∑ j ∈ s, b j • ((a i).map (b.coord j)).map (algebraMap ℚ_[ℓ] Cl) :=
  (exists_support h b).imp fun s k => k.mono fun i k => by
    ext u v
    conv_lhs => rw [← b.linearCombination_repr (a i u v), Finsupp.linearCombination_apply_of_mem_supported _ (s := s) (k u v)]
    simp [Matrix.sum_apply, Algebra.smul_def, mul_comm]

end SteinbergRankThree.Place
