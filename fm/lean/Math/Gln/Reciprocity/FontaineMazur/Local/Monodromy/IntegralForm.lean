import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Defs
import Gln.Reciprocity.FontaineMazur.Character.Lattice.DigitBase
import Gln.ForMathlib.Lattices.LatticeLemmas

noncomputable section

open NumberField Matrix Filter Topology Polynomial IntermediateField

namespace FontaineMazurTheory.Local

open Character

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem dense_isIntegral_rat : Dense {y : PadicAlgCl ℓ | IsIntegral ℚ y} := fun x => by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have int : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  have pos := minpoly.natDegree_pos int
  set d := (minpoly ℚ_[ℓ] x).natDegree with hd
  have small : 0 < (ε / max ‖x‖ 1) ^ d / (d + 1) := by positivity
  obtain ⟨g, monic, deg, near⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ)
    (Padic.denseRange_ratCast ℓ) (minpoly.monic int) small
  obtain ⟨y, root, lt⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt small (minpoly.aeval _ x) (minpoly.monic int)
    (monic.map _) (by simpa using deg.symm) near (IsAlgClosed.splits _)
  rw [← hd, mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) pos.ne',
    div_mul_cancel₀ _ (by positivity)] at lt
  exact ⟨y, ⟨g, monic, (aeval_map_algebraMap ℚ_[ℓ] y g).symm.trans (mem_aroots.1 root).2⟩, by rwa [dist_eq_norm]⟩

theorem exists_mem_adjoin (x : PadicAlgCl ℓ) : ∃ y, IsIntegral ℚ y ∧ x ∈ ℚ_[ℓ]⟮y⟯ := by
  have : ∀ᶠ y in 𝓝 x, ∀ x' ∈ (minpoly ℚ_[ℓ] x).rootSet (PadicAlgCl ℓ), x ≠ x' → ‖x - y‖ < ‖x - x'‖ :=
    (rootSet_finite ..).eventually_all.2 fun x' _ => eventually_imp_distrib_left.2 fun ne =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [sub_eq_zero] using ne)
  obtain ⟨y, hy, near⟩ := dense_isIntegral_rat.inter_nhds_nonempty this
  exact ⟨y, hy, IsKrasner.krasner (Algebra.IsSeparable.isSeparable _ x) (IsAlgClosed.splits _)
    (Algebra.IsIntegral.isIntegral y) fun x' conj =>
      near x' ((isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral x)).1 conj)⟩

variable (ℓ) in
def largeBases : Filter (AdicBase ℓ) where
  sets := {s | ∃ E : IntermediateField ℚ (PadicAlgCl ℓ), FiniteDimensional ℚ E ∧ ∀ B : AdicBase ℓ, (E : Set _) ⊆ Set.range B.j → B ∈ s}
  univ_sets := ⟨⊥, inferInstance, by simp⟩
  sets_of_superset := fun ⟨E, fin, h⟩ sub => ⟨E, fin, fun B hB => sub (h B hB)⟩
  inter_sets := fun ⟨E, _, h⟩ ⟨F, _, k⟩ => ⟨E ⊔ F, inferInstance, fun B hB =>
    ⟨h B fun _ m => hB (le_sup_left (a := E) m), k B fun _ m => hB (le_sup_right (a := E) m)⟩⟩

theorem frequently_embedding (σ : PadicAlgCl ℓ →+* ℂ) : ∃ᶠ B in largeBases ℓ, ∃ ι, B.embedding ι = σ.comp B.j :=
  fun ⟨E, _, h⟩ => have ⟨B, ι, sub, eq, _⟩ := exists_adicBase E σ one_pos; h B sub ⟨ι, eq⟩

instance : (largeBases ℓ).NeBot := ⟨fun h => by simpa [h] using frequently_embedding (nonempty_complexEmbedding ℓ).some⟩

theorem eventually_mem_range {y : PadicAlgCl ℓ} (h : IsIntegral ℚ y) : ∀ᶠ B in largeBases ℓ, y ∈ Set.range B.j :=
  ⟨ℚ⟮y⟯, adjoin.finiteDimensional h, fun _ sub => sub (mem_adjoin_simple_self ℚ y)⟩

theorem eventually_integers (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] L] :
    ∀ᶠ B in largeBases ℓ, ∀ x ∈ L, ‖x‖ ≤ 1 → ∃ a, B.toCl a = x := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ_[ℓ] L
  obtain ⟨y, hy, mem⟩ := exists_mem_adjoin z.1
  filter_upwards [eventually_mem_range hy] with B hB x hx le
  let C : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := B.j.fieldRange.topologicalClosure.toIntermediateField fun a =>
    map_mem_closure (continuous_algebraMap ..) (Padic.denseRange_ratCast ℓ a) (by rintro _ ⟨r, rfl⟩; exact ⟨r, by simp⟩)
  have sub : L ≤ C := by
    rw [← lift_top _ L, ← hz, lift_adjoin_simple, adjoin_simple_le_iff]
    exact (adjoin_simple_le_iff (K := C)).2 (subset_closure hB) mem
  rw [← RingHom.mem_range, B.range_eq]
  refine closure_minimal ?_ (Adic.isClosed_integers B.j)
    ((IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).inter_closure ⟨mem_closedBall_zero_iff.2 le, sub hx⟩)
  rintro _ ⟨le, a, rfl⟩
  exact Adic.apply_mem (mem_closedBall_zero_iff.1 le)

theorem eventually_integer {x : PadicAlgCl ℓ} (le : ‖x‖ ≤ 1) : ∀ᶠ B in largeBases ℓ, ∃ a, B.toCl a = x :=
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) x)
  (eventually_integers ℚ_[ℓ]⟮x⟯).mono fun _ h => h x (mem_adjoin_simple_self ℚ_[ℓ] x) le

theorem eventually_fraction (x : PadicAlgCl ℓ) : ∀ᶠ B in largeBases ℓ, ∃ a, ∃ d ≠ 0, B.toCl a = B.toCl d * x := by
  obtain le | lt := le_or_gt ‖x‖ 1
  · exact (eventually_integer le).mono fun _ h => h.imp fun _ h => ⟨1, one_ne_zero, by simpa⟩
  · have ne : x ≠ 0 := norm_pos_iff.1 (one_pos.trans lt)
    filter_upwards [eventually_integer (x := x⁻¹) (by simpa using inv_le_one_of_one_le₀ lt.le)] with B ⟨d, hd⟩
    exact ⟨1, d, ne_zero_of_map (f := B.toCl) (by simpa [hd]), by simp [hd, ne]⟩

variable {G : Type} [Group G] {r : ℕ}

theorem eventually_span {ρ : G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} (span : Submodule.span (PadicAlgCl ℓ) (Set.range ρ) = ⊤) :
    ∀ᶠ B in largeBases ℓ, ∀ R : G → Matrix (Fin r) (Fin r) B.Adic, (∀ g, (R g).map B.toCl = ρ g) →
      ∃ e : ℕ, ∀ X : Matrix (Fin r) (Fin r) B.Adic, B.gen ^ e • X ∈ Submodule.span B.Adic (Set.range R) := by
  have each (X) (hX : X ∈ Submodule.span (PadicAlgCl ℓ) (Set.range ρ)) : ∀ᶠ B in largeBases ℓ,
      ∀ R : G → Matrix (Fin r) (Fin r) B.Adic, (∀ g, (R g).map B.toCl = ρ g) →
        ∃ d ≠ 0, ∃ Y ∈ Submodule.span B.Adic (Set.range R), ∀ i j, B.toCl (Y i j) = B.toCl d * X i j := by
    induction hX using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨g, rfl⟩ := h
      exact .of_forall fun B R h => ⟨1, one_ne_zero, _, Submodule.subset_span ⟨g, rfl⟩, by simp [← h]⟩
    | zero => exact .of_forall fun B R h => ⟨1, one_ne_zero, 0, zero_mem _, by simp⟩
    | add _ _ _ _ a b =>
      filter_upwards [a, b] with B a b R h
      obtain ⟨d, hd, Y, hY, eq⟩ := a R h
      obtain ⟨d', hd', Y', hY', eq'⟩ := b R h
      exact ⟨_, mul_ne_zero hd hd', _, add_mem (Submodule.smul_mem _ d' hY) (Submodule.smul_mem _ d hY'),
        fun i j => by simp [eq, eq']; ring⟩
    | smul c _ _ a =>
      filter_upwards [a, eventually_fraction c] with B a ⟨b, d', hd', eq'⟩ R h
      obtain ⟨d, hd, Y, hY, eq⟩ := a R h
      exact ⟨_, mul_ne_zero hd hd', _, Submodule.smul_mem _ b hY, fun i j => by simp [eq, eq']; ring⟩
  filter_upwards [eventually_all.2 fun p : _ × _ => each (single p.1 p.2 1) (span ▸ trivial)] with B all R h
  choose d hd Y mem eq using fun p => all p R h
  obtain ⟨e, he⟩ := (eventually_all.2 fun p => (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) B.norm_gen_lt).eventually_le_const
    (norm_pos_iff.2 ((map_ne_zero_iff _ B.toCl_injective).2 (hd p)))).exists
  refine ⟨e, fun X => X.induction_on' (by simp) (fun _ _ a b => by simpa using add_mem a b) fun i j x => ?_⟩
  obtain ⟨c, hc⟩ : d (i, j) ∣ B.gen ^ e := B.dvd_iff.2 (by simpa using he (i, j))
  convert Submodule.smul_mem _ (c * x) (mem (i, j)) using 1
  ext a b
  apply B.toCl_injective
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, eq, hc, single_apply]
  split_ifs
  · ring
  · simp

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

omit [IsTopologicalGroup G] [T2Space G] in
theorem exists_integral_conj (ρ : G →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) (hρ : Continuous ρ) :
    ∃ P : GL (Fin r) (PadicAlgCl ℓ), ∀ g i j, ‖(P.val * ρ g * P⁻¹.val) i j‖ ≤ 1 := by
  let M (x : Fin r → G × Fin r) := Matrix.of fun a b => ρ (x b).1 a (x b).2
  have cont : Continuous M := continuous_matrix fun a b =>
    (continuous_prod_of_discrete_right (f := fun p : G × Fin r => ρ p.1 a p.2) |>.2 (hρ.matrix_elem a)).comp (continuous_apply b)
  obtain ⟨x, -, best⟩ := isCompact_univ.exists_isMaxOn ⟨fun b => (1, b), trivial⟩ cont.matrix_det.norm.continuousOn
  rw [isMaxOn_univ_iff] at best
  have pos : 0 < ‖(M x).det‖ := (best fun b => (1, b)).trans_lt' (by simp [show M (fun b => (1, b)) = 1 from ρ.map_one])
  have ne := norm_pos_iff.1 pos
  refine ⟨(GeneralLinearGroup.mkOfDetNeZero _ ne)⁻¹, fun g i j => (mul_le_iff_le_one_right pos).1 ?_⟩
  refine le_of_eq_of_le ?_ (best (Function.update x i (g * (x j).1, (x j).2)))
  rw [← norm_mul, inv_inv, coe_units_inv, mul_assoc]
  refine congrArg norm ((congrFun ((M x).det_smul_inv_mulVec_eq_cramer (fun a => (ρ g * M x) a j) ne.isUnit) i).trans ?_)
  rw [cramer_apply]
  congr 1
  ext a b
  by_cases h : b = i <;> simp [M, h, Matrix.mul_apply]

theorem exists_integralForm (ρ : G →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) (hρ : Continuous ρ) :
    ∃ P : GL (Fin r) (PadicAlgCl ℓ), ∀ᶠ B in largeBases ℓ, ∃ R : G →* Matrix (Fin r) (Fin r) B.Adic,
      ∀ g, (R g).map B.toCl = P.val * ρ g * P⁻¹.val := by
  refine (exists_integral_conj ρ hρ).imp fun P le => ?_
  let ρ' := (MulAut.conj P).toMonoidHom.comp ρ.toHomUnits
  obtain ⟨L, _, mem⟩ := LatticeLemmas.LatticeOfBounded.exists_finite_field ρ' ((continuous_const.mul hρ).mul continuous_const)
  filter_upwards [eventually_integers L] with B hB
  choose R hR using fun g i j => hB _ (mem g i j) (le g i j)
  have eq g : B.toCl.mapMatrix (.of (R g)) = (ρ' g).val := Matrix.ext (hR g)
  have inj : Function.Injective (B.toCl.mapMatrix (m := Fin r)) := Matrix.map_injective B.toCl_injective
  exact ⟨⟨⟨fun g => .of (R g), inj (by simp only [eq, map_one, Units.val_one])⟩,
    fun a b => inj (by simp only [map_mul, eq, Units.val_mul])⟩, eq⟩

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {w : ℕ}

structure IsIntegralForm (B : AdicBase ℓ) (bad : Finset ℕ) (w : ℕ) (R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic) : Prop where
  isArithmetic : IsArithmetic bad ⊤ w fun g => B.toCl (R g).trace
  continuous : Continuous fun g => (R g).map B.toCl
  eventually_dvd : ∀ k : ℕ, ∀ᶠ g in 𝓝 1, ∀ i j, B.gen ^ k ∣ (R g - 1) i j
  unramified : ∀ g ∈ inertiaOutside Ω bad, R g = 1
  span : ∃ e : ℕ, ∀ X : Matrix (Fin r) (Fin r) B.Adic, B.gen ^ e • X ∈ Submodule.span B.Adic (Set.range R)
  trace : ∀ {p φ}, IsGoodFrobenius bad p φ → ∀ i : ℕ, ∃ a : 𝓞 B.E,
    algebraMap _ _ a = (R (φ ^ i)).trace ∧ ‖B.emb a‖ ≤ r * √p ^ (i * w)

theorem exists_isIntegralForm (ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) (hρ : Continuous ρ)
    (span : Submodule.span (PadicAlgCl ℓ) (Set.range ρ) = ⊤) (ar : IsArithmetic bad ⊤ w fun g => (ρ g).trace) :
    ∃ P : GL (Fin r) (PadicAlgCl ℓ), ∀ᶠ B in largeBases ℓ, ∃ R, IsIntegralForm B bad w R ∧
      ∀ g, (R g).map B.toCl = P.val * ρ g * P⁻¹.val := by
  refine (exists_integralForm ρ hρ).imp fun P hP => ?_
  obtain ⟨E, fin, mem⟩ := ar.rational
  have field : ∀ᶠ B in largeBases ℓ, (E : Set _) ⊆ Set.range B.j := ⟨E, fin, fun _ => id⟩
  filter_upwards [hP, field, eventually_span (Linear.span_range_comp span
    (MulSemiringAction.toAlgEquiv (PadicAlgCl ℓ) _ (ConjAct.toConjAct P)))] with B ⟨R, hR⟩ sub order
  have tr g : B.toCl (R g).trace = (ρ g).trace := by rw [AddMonoidHom.map_trace, hR, trace_units_conj]
  have cont : Continuous fun g => (R g).map B.toCl := by simp only [hR]; fun_prop
  refine ⟨R, ⟨by simpa only [tr], cont, fun k => ?_, fun g hg => ?_, order R hR, fun hφ i => ?_⟩, hR⟩
  · simp only [eventually_all, B.dvd_iff, Matrix.sub_apply, map_sub]
    exact fun i j => (((cont.matrix_elem i j).sub continuous_const).norm.tendsto 1).eventually_le_const
      (by simpa [-Matrix.map_one] using pow_pos B.norm_gen_pos k)
  · have : (traceLinearMap (Fin r) (PadicAlgCl ℓ) (PadicAlgCl ℓ)).comp (.mulRight _ (ρ g)) = traceLinearMap _ _ _ :=
      LinearMap.ext_on_range span fun a => by simpa using ar.unramified g hg a
    have one : ρ g = 1 := ext_iff_trace_mul_left.2 fun X => by simpa using LinearMap.congr_fun this X
    exact Matrix.map_injective B.toCl_injective (by simp [hR, one])
  · obtain ⟨a, ha⟩ := exists_integer_eq B.j (sub (mem hφ i)) (ar.isIntegral hφ i)
    exact ⟨a, B.toCl_injective (by rw [tr, ha, B.toCl_algebraMap]),
      B.norm_emb_le fun σ => by simpa [← ha] using ar.norm_le σ hφ i⟩

theorem eigenvalueBound_of_integralForm (h : ∀ (B : AdicBase ℓ) ⦃bad : Finset ℕ⦄ ⦃w r : ℕ⦄
    (R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic), IsIntegralForm B bad w R →
    ∀ ⦃q : ℕ⦄ ⦃𝔔 : Ideal (𝓞 Ω)⦄ ⦃φ : Gal(Ω/ℚ)⦄, q.Prime → q ≠ ℓ → 𝔔.IsMaximal → (q : 𝓞 Ω) ∈ 𝔔 →
    (∀ x : 𝓞 Ω, φ⁻¹ • x - x ^ q ∈ 𝔔) → ∀ ⦃α : B.Adic⦄ ⦃v : Fin r → B.Adic⦄ ⦃i⦄, v i = 1 →
    (∀ ι ∈ 𝔔.inertia Gal(Ω/ℚ), R ι *ᵥ v = v) → R φ *ᵥ v = α • v →
    (IsAlgebraic ℤ α → ∃ a d : 𝓞 B.E, d ≠ 0 ∧ algebraMap _ _ d * α = algebraMap _ _ a) →
    ∃ a : 𝓞 B.E, algebraMap _ _ a = α ∧ ∀ ι : InfinitePlace B.E, ι a ^ 2 ≤ (q : ℝ) ^ w) : EigenvalueBound Ω ℓ := by
  intro bad w r ρ hρ span ar q 𝔔 φ prime away max mem frob α v ne fixed eigen
  obtain ⟨P, hP⟩ := exists_isIntegralForm ρ hρ span ar
  obtain ⟨j, hj⟩ := Function.ne_iff.1 fun zero : P.val *ᵥ v = 0 => ne (by simpa using congrArg (P⁻¹.val *ᵥ ·) zero)
  have : Nonempty (Fin r) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖(P.val *ᵥ v) i‖
  have pos := (norm_pos_iff.2 hj).trans_le (hi j)
  obtain ⟨B, ⟨R, form, hR⟩, entries, field⟩ := (hP.and ((eventually_all.2 fun j =>
    eventually_integer (x := (((P.val *ᵥ v) i)⁻¹ • P.val *ᵥ v) j) (by simpa [inv_mul_le_iff₀ pos] using hi j)).and
      (eventually_imp_distrib_left.2 (eventually_mem_range (y := α))))).exists
  choose u hu using entries
  have one : u i = 1 := B.toCl_injective (by simp [hu, norm_pos_iff.1 pos])
  have acts {g} {c : PadicAlgCl ℓ} (eq : ρ g *ᵥ v = c • v) j : B.toCl ((R g *ᵥ u) j) = c * B.toCl (u j) := by
    rw [RingHom.map_mulVec, hR, show B.toCl ∘ u = _ from funext hu, mulVec_smul, mulVec_mulVec, Units.inv_mul_cancel_right,
      ← mulVec_mulVec, eq, mulVec_smul, hu]
    exact mul_left_comm ..
  have value : B.toCl ((R φ *ᵥ u) i) = α := by simp [acts eigen, one]
  obtain ⟨a, ha, le⟩ := h B R form prime away max mem frob (α := (R φ *ᵥ u) i) one
    (fun ι hι => funext fun j => B.toCl_injective (by simpa using acts (c := 1) (by simpa using fixed ι hι) j))
    (funext fun j => B.toCl_injective (by simp [acts eigen, one])) fun alg => by
      obtain ⟨z, hz⟩ := field (value ▸ ((alg.algHom B.toCl.toIntAlgHom).extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral)
      obtain ⟨⟨a, d⟩, eq⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 B.E)) z
      exact ⟨a, d, nonZeroDivisors.coe_ne_zero d, B.toCl_injective (by simpa [value, hz, mul_comm] using congrArg B.j eq)⟩
  rw [← value, ← ha, B.toCl_algebraMap]
  exact ⟨a.isIntegral_coe.map B.j.toIntAlgHom, fun σ => le (.mk (σ.comp B.j))⟩

end FontaineMazurTheory.Local
