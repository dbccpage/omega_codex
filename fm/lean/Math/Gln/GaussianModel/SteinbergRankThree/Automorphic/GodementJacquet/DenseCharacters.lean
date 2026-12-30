import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.FunctionalEquations
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalKernels
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.CharacterEulerFactors
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.FourierSeries

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Density

open NumberField GaussianFoundations.Ideles Filter Topology Set Function
open MeasureTheory hiding integral

theorem kronecker {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (H : AddSubgroup V)
    (h : ∀ l : V →ₗ[ℝ] ℝ, (∀ x ∈ H, Circle.exp (l x) = 1) → l = 0) : Dense (H : Set V) := by
  have s : Submodule.span ℝ (H : Set V) = ⊤ := by_contra fun n => by
    obtain ⟨l, z, k⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top n)
    exact z (h l fun x m => by rw [k (Submodule.subset_span m), Circle.exp_zero])
  let b := Module.Basis.ofSpan s.ge
  have := Module.Finite.finite_basis b
  let K := H.topologicalClosure
  have : IsClosed (K : Set V) := isClosed_closure
  have : CompactSpace (V ⧸ K) := by
    have := Fintype.ofFinite (LinearIndepOn.extend (linearIndepOn_empty ℝ id) (empty_subset (H : Set V)))
    refine ⟨((ZSpan.fundamentalDomain_isBounded b).isCompact_closure.image (QuotientAddGroup.continuous_mk (N := K))).of_isClosed_subset isClosed_univ ?_⟩
    rintro ⟨x⟩ -
    refine ⟨_, subset_closure (ZSpan.fract_mem_fundamentalDomain b x), QuotientAddGroup.eq.2 (subset_closure ?_)⟩
    rw [ZSpan.fract, neg_sub, sub_add_cancel]
    exact (Submodule.span_le (p := H.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) (ZSpan.floor b x).2
  refine fun x => by_contra fun n => ?_
  have : T2Space (Multiplicative (V ⧸ K)) := inferInstanceAs (T2Space (V ⧸ K))
  obtain ⟨χ, k⟩ := GaussianFoundations.HeckeCharacters₂.exists_char (a := Multiplicative.ofAdd (x : V ⧸ K)) (mt (QuotientAddGroup.eq_zero_iff (N := K) x).1 n)
  obtain ⟨l, e⟩ := GaussianFoundations.HeckeCharacters₂.exists_linear (E := V) ⟨fun x => χ (.ofAdd x), map_one χ, fun x y => map_mul χ (.ofAdd x) (.ofAdd y)⟩
    (χ.continuous.comp (QuotientAddGroup.continuous_mk (N := K)))
  have := h l fun y m => (e y).symm.trans ((congrArg χ ((QuotientAddGroup.eq_zero_iff (N := K) y).2 (subset_closure m))).trans (map_one χ))
  exact k ((e x).trans (by rw [show l x = 0 from DFunLike.congr_fun this x, Circle.exp_zero]))

theorem exists_extension {Y C : Type} [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [CompactSpace Y] [CommGroup C] [TopologicalSpace C]
    (j : Y →ₜ* C) (h : ∀ y, (∀ χ : C →ₜ* Circle, χ (j y) = 1) → y = 1) (θ : Y →ₜ* Circle) : ∃ χ : C →ₜ* Circle, ∀ y, χ (j y) = θ y := by
  by_contra! n
  borelize Y
  let μ : Measure Y := Measure.haarMeasure ⊤
  let e : AddChar (Additive (C →ₜ* Circle)) C(Y, ℂ) := ⟨fun χ => ⟨fun y => χ.toMul (j y), by fun_prop⟩, rfl, fun _ _ => rfl⟩
  let t : C(Y, ℂ) := ⟨fun y => θ y, by fun_prop⟩
  let l : C(Y, ℂ) →L[ℂ] ℂ := innerSL ℂ (t.toLp 2 μ ℂ) ∘L ContinuousMap.toLp 2 μ ℂ
  have v (f) : l f = ∫ y, f y / θ y ∂μ := by simp [l, ContinuousMap.inner_toLp, t, ← Circle.coe_inv_eq_conj, div_eq_mul_inv]
  have d := Automorphic.Tate.dense_span e (fun χ => by ext y; exact Circle.coe_inv_eq_conj _) fun x y k =>
    div_eq_one.1 (h _ fun χ => by rw [map_div, map_div, div_eq_one]; exact Circle.ext (k (.ofMul χ)))
  have : l t = 0 := Submodule.topologicalClosure_minimal _ (t := l.ker) (Submodule.span_le.2 (range_subset_iff.2 fun χ => by
    obtain ⟨y, k⟩ := n χ.toMul
    refine (v _).trans (eq_zero_of_mul_eq_self_left (b := (χ.toMul (j y) / θ y : ℂ)) (fun o => k (Circle.ext (eq_of_div_eq_one o))) ?_)
    rw [← integral_const_mul, eq_comm, ← integral_mul_left_eq_self _ y]
    simp [show ∀ y, e χ y = χ.toMul (j y) from fun _ => rfl, mul_div_mul_comm])) l.isClosed_ker (d.ge trivial)
  simp [v, t, measureReal_univ_ne_zero] at this

variable [Datum]

theorem infinite_primes : Infinite (Place E) := by
  have (p : Nat.Primes) : ∃ v : Place E, v.asIdeal.under ℤ = .span {(p.1 : ℤ)} := by
    have := Fact.mk p.2
    obtain ⟨P, m, o⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) (.span {(p.1 : ℤ)})
    exact ⟨⟨P, m.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField m (RingOfIntegers.not_isField E)⟩, o.1.symm⟩
  choose v h using this
  exact .of_injective v fun p q e => Subtype.ext ((Int.associated_iff_natAbs (a := p.1) (b := q.1)).1
    (Ideal.span_singleton_eq_span_singleton.1 ((h p).symm.trans (e ▸ h q))))

theorem separate {S : Subgroup (Class E)} (k : IsCompact (S : Set (Class E))) {c} (h : ∀ χ : Global, (∀ u ∈ S, χ u = 1) → χ c = 1) : c ∈ S := by
  have z (u) (m : u ∈ S) : pos u = 0 := by_contra fun n => by
    obtain ⟨C, b⟩ := k.exists_bound_of_continuousOn continuous_pos.continuousOn
    obtain ⟨N, l⟩ := exists_lt_nsmul (abs_pos.2 n) C
    exact l.not_ge (by simpa using b _ (pow_mem m N))
  have : pos c = 0 := by_contra fun n => Circle.exp_pi_ne_one <| by
    rw [← div_mul_cancel₀ Real.pi n]
    exact h (GaussianFoundations.HeckeCharacters₂.normChar E _) fun u m => show Circle.exp (_ * _) = 1 by simp [z u m]
  by_contra n
  obtain ⟨χ, a, b⟩ := Decomposition.exists_separating k.isClosed this n
  exact b (h χ fun u m => a u m (z u m))

def val : ∀ p : Spot, Adele E →+* (loc p).K
  | .inl v => ev v
  | .inr w => ((Pi.evalRingHom _ ⟨w, IsTotallyReal.isReal w⟩).comp (RingHom.fst _ _)).comp (arch (K := E))

theorem arch_single (w w' : InfinitePlace E) (a : ℝ) :
    (arch ((Local.real w').single a)).1 ⟨w, IsTotallyReal.isReal w⟩ = open Classical in if w = w' then a else 0 := by
  classical
  rw [show (Local.real w').single a = withArch (Pi.single ⟨w', IsTotallyReal.isReal w'⟩ a, 0) 0 from rfl]
  simp [Pi.single_apply]

theorem val_unit (p a) : val p ((loc p).unit a).1 = a.1 := by
  have (a : (loc p).K) : val p ((loc p).single a) = a := by
    classical
    obtain v | w := p
    exacts [ev_adeleAt (v := v) a, (arch_single w w a).trans (by simp)]
  simp [Local.unit, byOne_apply, this]

theorem val_unit_ne {p q} (n : q ≠ p) (a) : val p ((loc q).unit a).1 = 1 := by
  have (a : (loc q).K) : val p ((loc q).single a) = 0 := by
    classical
    obtain v | w := p <;> obtain v' | w' := q
    exacts [ev_adeleAt_ne (show v ≠ v' from fun e => n (e ▸ rfl)) a, rfl, congrArg (·.1 ⟨w, IsTotallyReal.isReal w⟩) (arch_adeleAt (v := v') a),
      (arch_single w w' a).trans (ite_eq_right (show w ≠ w' from fun e => n (e ▸ rfl)))]
  simp [Local.unit, byOne_apply, this]

theorem exists_twist {p : Spot} {χ θ : Char (loc p).K} (h : ∀ u, ‖u.1‖ = 1 → χ u = θ u) : ∃ t, χ = twist θ t := by
  suffices ∃ t : ℝ, ∀ a : (loc p).Kˣ, ∃ b : (loc p).Kˣ, ‖b.1‖ = ‖a.1‖ ∧ (χ * θ⁻¹) b = Circle.exp (t * Real.log ‖b.1‖) from this.imp fun t k => by
    ext1 a
    obtain ⟨b, e, k : χ b * (θ b)⁻¹ = _⟩ := k a
    have := h (a / b) (by simp [e])
    rw [map_div, map_div, div_eq_iff_eq_mul] at this
    rw [twist_apply, ← e, ← k, this, div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc]
  generalize χ * θ⁻¹ = η
  obtain v | w := p
  · obtain ⟨ϖ, e⟩ : ∃ ϖ : (loc (.inl v)).Kˣ, ‖ϖ.1‖ = (pnorm v : ℝ)⁻¹ := ⟨fin v (primeIdele v), norm_ev_primeIdele v⟩
    obtain ⟨t, k⟩ := Circle.exp_surjective (η ϖ)
    refine ⟨t / Real.log ‖ϖ.1‖, fun a => ?_⟩
    obtain ⟨n, a⟩ := exists_norm_eq_zpow (v := v) a.ne_zero
    have := (Real.log_pos (one_lt_pnorm' v)).ne'
    refine ⟨ϖ ^ (-n), .trans (by simp [e]) a.symm, ?_⟩
    rw [map_zpow, ← k, ← Circle.exp_intCast_mul]; congr 1; simp [e, field]
  · refine (exists_frequency η).imp fun t k (a : ℝˣ) => ⟨(.mk0 |a.1| (by simp) : ℝˣ), abs_abs a.1, (k _ (abs_pos.2 a.ne_zero)).trans ?_⟩
    exact congrArg (fun x => Circle.exp (t * x)) (Real.log_abs _).symm

theorem exists_log {p : Spot} {x : ℝ} (h : ∀ t, twist (1 : Char (loc p).K) t = 1 → Circle.exp (t * x) = 1) : ∃ a : (loc p).Kˣ, Real.log ‖a.1‖ = x := by
  obtain v | w := p
  · obtain ⟨ϖ, e⟩ : ∃ ϖ : (loc (.inl v)).Kˣ, ‖ϖ.1‖ = (pnorm v : ℝ)⁻¹ := ⟨fin v (primeIdele v), norm_ev_primeIdele v⟩
    have := (Real.log_pos (one_lt_pnorm' v)).ne'
    obtain ⟨n, k⟩ := Circle.exp_eq_one.1 <| h (2 * Real.pi / Real.log (pnorm v)) <| by
      ext1 a
      obtain ⟨n, k⟩ : ∃ n : ℤ, ‖a.1‖ = (pnorm v : ℝ) ^ n := exists_norm_eq_zpow (v := v) a.ne_zero
      exact mul_eq_left.2 (Circle.exp_eq_one.2 ⟨n, by simp [k, field]⟩)
    exact ⟨ϖ ^ (-n), by field_simp at k; simp [e, k, mul_comm]⟩
  · exact ⟨(.mk0 _ (Real.exp_ne_zero x) : ℝˣ), (Real.log_abs _).trans (Real.log_exp x)⟩

theorem twist_mul {K : Type} [NormedField K] (χ θ : Char K) (t u) : twist χ t * twist θ u = twist (χ * θ) (t + u) := by
  ext1; simp [twist_apply, add_mul, mul_mul_mul_comm]

instance : HasDense := by
  classical
  refine ⟨fun P θ => ?_⟩
  let J : (∀ p : P, (loc p).Kˣ) →* Idele E := .mk' (fun y => ∏ p : P, (loc p).unit (y p)) (by simp [Finset.prod_mul_distrib])
  let j : (∀ p : P, (loc p).Kˣ) →ₜ* Class E := ⟨(QuotientGroup.mk' _).comp J,
    QuotientGroup.continuous_mk.comp (continuous_finsetProd _ fun p _ => (Local.continuous_unit _).comp (continuous_apply p))⟩
  have e (χ : Global) (y) : χ (j y) = ∏ p : P, (loc p).comp χ (y p) := map_prod (χ.toMonoidHom.comp (QuotientGroup.mk' _)) ..
  have inj : Injective j := (injective_iff_map_eq_one j).2 fun y o => by
    obtain ⟨a, k : diag a = J y⟩ := (QuotientGroup.eq_one_iff _).1 o
    replace k (q) : val q (algebraMap E _ a) = ∏ p : P, val q ((loc p).unit (y p)).1 := by rw [← diag_val, k]; simp [J]
    have : Infinite (Place E) := infinite_primes
    obtain ⟨q, n⟩ := P.exists_notMem
    have : a.1 = 1 := ((val q).comp (algebraMap E _)).injective
      ((k q).trans (by simpa using Finset.prod_eq_one fun p _ => val_unit_ne (ne_of_mem_of_not_mem p.2 n) (y p)))
    ext p
    replace k := k p
    rwa [Fintype.prod_eq_single p fun q n => val_unit_ne (by simpa) _, val_unit, this, map_one, map_one, eq_comm] at k
  let Y : Subgroup (∀ p : P, (loc p).Kˣ) := .pi univ fun p => (normHom.toMonoidHom.comp (Units.coeHom (loc p).K)).ker
  have mem {y} : y ∈ Y ↔ ∀ p, ‖(y p).1‖ = 1 := mem_univ_pi
  have c : IsCompact (Y : Set (∀ p : P, (loc p).Kˣ)) := isCompact_univ_pi fun p => by
    convert (Units.isEmbedding_val₀.isInducing.isCompact_preimage_iff fun a m => ?_).2 (isCompact_sphere (0 : (loc p).K) 1)
    · ext; simp
    · exact (Metric.ne_of_mem_sphere m one_ne_zero).isUnit
  have : CompactSpace Y := isCompact_iff_compactSpace.1 c
  have same {χ : Global} (θ : ∀ p : P, Char (loc p).K) (h : ∀ y ∈ Y, χ (j y) = ∏ p, θ p (y p)) : ∃ t : P → ℝ, ∀ p : P, (loc p).comp χ = twist (θ p) (t p) :=
    Classical.skolem.1 fun p => exists_twist fun u o => by
      have := h (Pi.mulSingle p u) (Subgroup.mulSingle_mem_pi _ _ |>.2 fun _ => o)
      rwa [e, Fintype.prod_eq_single p (by simp +contextual), Fintype.prod_eq_single p (by simp +contextual), Pi.mulSingle_eq_same] at this
  let H : AddSubgroup (P → ℝ) :=
    { carrier := {t | ∃ χ, ∀ p : P, (loc p).comp χ = twist 1 (t p)}
      zero_mem' := ⟨1, fun _ => (twist_zero 1).symm⟩
      add_mem' := fun ⟨χ, a⟩ ⟨η, b⟩ => ⟨χ * η, fun p => (congrArg₂ (· * ·) (a p) (b p)).trans (by simp [twist_mul])⟩
      neg_mem' := fun ⟨χ, a⟩ => ⟨χ⁻¹, fun p => (congrArg (·⁻¹) (a p)).trans (inv_eq_of_mul_eq_one_right (by simp [twist_mul]))⟩ }
  have d := kronecker H fun l h => by
    have (p : P) := exists_log (p := p) (x := l (Pi.single p 1)) fun t o => by
      rw [← smul_eq_mul, ← map_smul]
      refine h _ ⟨1, fun q => show 1 = _ from ?_⟩
      obtain rfl | n := eq_or_ne q p <;> simp [*]
    choose y k using this
    obtain ⟨z, m, o⟩ := separate (S := Y.map j) (c.image j.continuous) (c := j y) fun χ o => by
      obtain ⟨t, a⟩ := same (χ := χ) 1 fun y m => by simpa using o _ ⟨y, m, rfl⟩
      rw [e, ← h t ⟨χ, a⟩]
      conv_rhs => rw [pi_eq_sum_univ' t]
      refine Circle.ext ((map_prod Circle.coeHom ..).trans ?_)
      simp [a, twist_apply, k, Finset.sum_mul, Complex.exp_sum, show ∀ z, Circle.coeHom z = (z : ℂ) from fun _ => rfl]
    ext p
    simp [← k, ← inj o, mem.1 m]
  obtain ⟨χ, k⟩ := exists_extension (j.comp ⟨Y.subtype, continuous_subtype_val⟩)
    (fun y h => Subtype.ext (inj ((separate (S := ⊥) isCompact_singleton fun χ _ => h χ).trans (map_one j).symm)))
    ⟨.mk' (fun y => ∏ p, θ p (y.1 p)) (by simp [Finset.prod_mul_distrib]), 
      continuous_finsetProd _ fun p _ => (θ p).continuous.comp ((continuous_apply p).comp continuous_subtype_val)⟩
  obtain ⟨t, a⟩ := same θ fun y m => k ⟨y, m⟩
  refine (d.preimage (isOpenMap_sub_right t)).mono ?_
  exact fun u ⟨η, b⟩ => ⟨χ * η, fun p => (congrArg₂ (· * ·) (a p) (b p)).trans (by simp [twist_mul])⟩

end SteinbergRankThree.Analysis.Standard.Density
